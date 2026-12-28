const std = @import("std");
const web_demo_fixtures = @import("tests/web_demo_fixtures.zig");

const WebPackageInstall = struct {
    source_dir: []const u8,
    package_name: []const u8,
};

const WEB_PACKAGE_INSTALLS = [_]WebPackageInstall{
    .{ .source_dir = "web/packages/compiler", .package_name = "compiler" },
    .{ .source_dir = "web/packages/verifier", .package_name = "verifier" },
    .{ .source_dir = "web/packages/lsp", .package_name = "lsp" },
    .{ .source_dir = "web/packages/editor", .package_name = "editor" },
};

const WebWasmInstall = struct {
    artifact: *std.Build.Step.Compile,
    package_name: []const u8,
    file_name: []const u8,
};

fn readProjectVersion(b: *std.Build) []const u8 {
    b.dependOnFileContents(b.path("VERSION"));
    const version_path = b.root.join(b.allocator, "VERSION") catch @panic("OOM");
    const contents = version_path.root_dir.handle.readFileAlloc(
        b.graph.io,
        version_path.sub_path,
        b.allocator,
        .limited(64),
    ) catch |err| {
        std.debug.panic("unable to read VERSION: {s}", .{@errorName(err)});
    };
    const version = std.mem.trim(u8, contents, " \t\r\n");
    _ = std.SemanticVersion.parse(version) catch |err| {
        std.debug.panic("invalid VERSION: {s}", .{@errorName(err)});
    };
    return version;
}

fn installWebPackageSet(
    b: *std.Build,
    step: *std.Build.Step,
    install_root: []const u8,
    compiler_wasm: *std.Build.Step.Compile,
    verifier_wasm: *std.Build.Step.Compile,
    lsp_server_wasm: *std.Build.Step.Compile,
) void {
    for (WEB_PACKAGE_INSTALLS) |pkg| {
        const install_pkg = b.addInstallDirectory(.{
            .source_dir = b.path(pkg.source_dir),
            .install_dir = .prefix,
            .install_subdir = b.fmt(
                "{s}/@aufbau/{s}",
                .{ install_root, pkg.package_name },
            ),
        });
        step.dependOn(&install_pkg.step);

        const install_license = b.addInstallFile(
            b.path("LICENSE"),
            b.fmt(
                "{s}/@aufbau/{s}/LICENSE",
                .{ install_root, pkg.package_name },
            ),
        );
        step.dependOn(&install_license.step);
    }
    // The two with Lua in their wasm file.
    for ([_][]const u8{ "compiler", "lsp" }) |name| {
        const install_license = b.addInstallFile(
            b.path("web/packages/shared/LICENSE-lua"),
            b.fmt("{s}/@aufbau/{s}/LICENSE-lua", .{ install_root, name }),
        );
        step.dependOn(&install_license.step);
    }

    const wasm_installs = [_]WebWasmInstall{
        .{
            .artifact = compiler_wasm,
            .package_name = "compiler",
            .file_name = "compiler.wasm",
        },
        .{
            .artifact = verifier_wasm,
            .package_name = "verifier",
            .file_name = "verifier.wasm",
        },
        .{
            .artifact = lsp_server_wasm,
            .package_name = "lsp",
            .file_name = "lsp.wasm",
        },
    };

    const strip_wasm = b.addExecutable(.{
        .name = "strip_wasm",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/bin/strip_wasm.zig"),
            .target = b.graph.host,
        }),
    });
    for (wasm_installs) |wasm| {
        const strip = b.addRunArtifact(strip_wasm);
        strip.addFileArg(wasm.artifact.getEmittedBin());
        const install_wasm = b.addInstallFile(
            strip.addOutputFileArg(wasm.file_name),
            b.fmt(
                "{s}/@aufbau/{s}/{s}",
                .{ install_root, wasm.package_name, wasm.file_name },
            ),
        );
        step.dependOn(&install_wasm.step);

        // The wasm-hosting glue (instantiation, input/result buffers) is one
        // source shared by the three wasm packages, copied into each as a
        // private module so the packages stay independently installable.
        const install_host = b.addInstallFile(
            b.path("web/packages/shared/host.js"),
            b.fmt(
                "{s}/@aufbau/{s}/host.js",
                .{ install_root, wasm.package_name },
            ),
        );
        step.dependOn(&install_host.step);
    }
}

fn installWebDemoFixtures(b: *std.Build, step: *std.Build.Step) void {
    const install_web_assets = b.addInstallDirectory(.{
        .source_dir = b.path("web"),
        .install_dir = .prefix,
        .install_subdir = "web-demo",
    });
    step.dependOn(&install_web_assets.step);

    const install_web_fonts = b.addInstallDirectory(.{
        .source_dir = b.path("web/fonts"),
        .install_dir = .prefix,
        .install_subdir = "web-demo/fonts",
    });
    step.dependOn(&install_web_fonts.step);

    var manifest: std.ArrayList(u8) = .empty;
    manifest.append(b.allocator, '[') catch @panic("OOM");

    for (web_demo_fixtures.fixtures, 0..) |fixture, index| {
        const install_mm0 = b.addInstallFile(
            b.path(b.fmt("tests/proof_cases/{s}.mm0", .{fixture.name})),
            b.fmt("web-demo/fixtures/{s}.mm0", .{fixture.name}),
        );
        step.dependOn(&install_mm0.step);

        const install_proof = b.addInstallFile(
            b.path(b.fmt("tests/proof_cases/{s}.auf", .{fixture.name})),
            b.fmt("web-demo/fixtures/{s}.auf", .{fixture.name}),
        );
        step.dependOn(&install_proof.step);

        // Names and labels are hand-written identifiers, so a plain quoted
        // form is enough — no JSON escaping is needed.
        manifest.print(b.allocator, "{s}{{\"name\":\"{s}\",\"label\":\"{s}\"}}", .{
            if (index == 0) "" else ",",
            fixture.name,
            fixture.label orelse fixture.name,
        }) catch @panic("OOM");
    }

    manifest.appendSlice(b.allocator, "]\n") catch @panic("OOM");

    const write_manifest = b.addWriteFiles();
    const manifest_file = write_manifest.add("manifest.json", manifest.items);
    const install_manifest = b.addInstallFile(
        manifest_file,
        "web-demo/fixtures/manifest.json",
    );
    step.dependOn(&install_manifest.step);
}

// The test in src/tests/proof_cases.zig that runs every proof-case fixture;
// a filtered build keeps it (see `-Dtest-filter`). check-test-wiring.mjs
// checks that the test still exists under this name.
const proof_case_loop_test = "compiler proof cases from files";

/// The tactic providers a build can take (`-Dproviders`), in the order
/// their tactics are offered. Each is a file under `src/frontend/tactics/`.
const known_providers = [_][]const u8{ "search", "conversion", "lua" };

/// The providers `-Dproviders=a,b` names, in `known_providers` order; all
/// of them when the option is not given, none when it is empty.
fn selectedProviders(b: *std.Build) []const []const u8 {
    const requested = b.option(
        []const u8,
        "providers",
        "Tactic providers to compile in, comma-separated (default: search,conversion,lua; empty for none)",
    ) orelse return &known_providers;
    var names = std.mem.tokenizeScalar(u8, requested, ',');
    while (names.next()) |name| {
        for (known_providers) |known| {
            if (std.mem.eql(u8, known, name)) break;
        } else std.debug.panic("-Dproviders: no tactic provider named '{s}'", .{name});
    }
    var selected: std.ArrayListUnmanaged([]const u8) = .empty;
    for (known_providers) |known| {
        names.reset();
        while (names.next()) |name| {
            if (!std.mem.eql(u8, known, name)) continue;
            selected.append(b.allocator, known) catch @panic("OOM");
            break;
        }
    }
    return selected.items;
}

/// Link Lua into `module` when the `lua` provider is compiled in. It is a
/// library of its own, so an executable whose code never calls it, the
/// verifier's, takes nothing from it.
fn linkLua(b: *std.Build, module: *std.Build.Module, providers: []const []const u8) void {
    for (providers) |name| {
        if (std.mem.eql(u8, name, "lua")) break;
    } else return;
    const source = b.dependency("lua", .{}).path("src");
    const target = module.resolved_target.?;
    const is_wasm = target.result.cpu.arch.isWasm();
    const libc = b.path("src/frontend/tactics/lua/libc");
    const lua = b.createModule(.{
        .root_source_file = if (is_wasm) libc.path(b, "libc.zig") else null,
        .target = target,
        .optimize = module.optimize.?,
        .link_libc = !is_wasm,
    });
    // Lua seeds its string hashes, and the pivots of a long sort, from the
    // clock and an address; with fixed ones a script does the same on
    // every run.
    const fixed = [_][]const u8{ "-Dluai_makeseed(L)=1", "-Dl_randomizePivot()=0u" };
    if (is_wasm) {
        const flags = fixed ++ [_][]const u8{
            "-Dfree=lua_c_free",
            "-Drealloc=lua_c_realloc",
            "-mllvm",
            "-wasm-enable-sjlj",
            "-mexception-handling",
            "-fvisibility=hidden",
            // Lua casts the address of its main thread, a multiple of four
            // here, to a union that is aligned to eight, but reads nothing
            // through it that is.
            "-fno-sanitize=alignment",
        };
        lua.addIncludePath(libc);
        lua.addCSourceFiles(.{ .root = source, .files = &lua_sources, .flags = &flags });
        lua.addCSourceFiles(.{ .root = libc, .files = &.{"libc.c"}, .flags = &flags });
    } else {
        lua.addCSourceFiles(.{ .root = source, .files = &lua_sources, .flags = &fixed });
    }
    module.linkLibrary(b.addLibrary(.{ .name = "lua", .linkage = .static, .root_module = lua }));
}

/// Lua's core with its `base` and `table` libraries.
const lua_sources = [_][]const u8{
    "lapi.c",    "lcode.c",    "lctype.c",  "ldebug.c", "ldo.c",
    "ldump.c",   "lfunc.c",    "lgc.c",     "llex.c",   "lmem.c",
    "lobject.c", "lopcodes.c", "lparser.c", "lstate.c", "lstring.c",
    "ltable.c",  "ltm.c",      "lundump.c", "lvm.c",    "lzio.c",
    "lauxlib.c", "lbaselib.c", "ltablib.c",
};

fn addSearchBuildOptions(
    b: *std.Build,
    module: *std.Build.Module,
    enable_search_timers: bool,
    providers: []const []const u8,
) void {
    const options = b.addOptions();
    options.addOption(bool, "enable_search_timers", enable_search_timers);
    options.addOption([]const []const u8, "providers", providers);
    module.addOptions("build_options", options);
}

pub fn build(b: *std.Build) void {
    const target = b.standardTargetOptions(.{});
    const optimize = b.standardOptimizeOption(.{});
    const project_version = readProjectVersion(b);
    const version_options = b.addOptions();
    version_options.addOption([]const u8, "version", project_version);
    const search_timers = b.option(
        bool,
        "search-timers",
        "Enable proof-search timing counters",
    ) orelse true;
    const providers = selectedProviders(b);
    const lsp_dep = b.dependency("lsp_kit", .{
        .target = target,
        .optimize = optimize,
    });
    const lsp_module = lsp_dep.module("lsp");

    const mm0_lib = b.createModule(.{
        .root_source_file = b.path("src/lib.zig"),
        .target = target,
        .optimize = optimize,
    });
    addSearchBuildOptions(b, mm0_lib, search_timers, providers);
    linkLua(b, mm0_lib, providers);

    const wasm_target = b.resolveTargetQuery(.{
        .cpu_arch = .wasm32,
        .os_tag = .freestanding,
        // Lua raises its errors as wasm exceptions.
        .cpu_features_add = std.Target.wasm.featureSet(&.{ .exception_handling, .bulk_memory }),
    });
    const lsp_wasm_module = b.dependency("lsp_kit", .{
        .target = wasm_target,
        .optimize = optimize,
    }).module("lsp");
    const mm0_wasm_lib = b.createModule(.{
        .root_source_file = b.path("src/lib.zig"),
        .target = wasm_target,
        .optimize = optimize,
    });
    addSearchBuildOptions(b, mm0_wasm_lib, false, providers);
    linkLua(b, mm0_wasm_lib, providers);

    const verifier_module = b.createModule(.{
        .root_source_file = b.path("src/bin/verifier/main.zig"),
        .target = target,
        .optimize = optimize,
    });
    verifier_module.addImport("mm0", mm0_lib);
    verifier_module.addOptions("build_options", version_options);

    const verifier_exe = b.addExecutable(.{
        .name = "mm0-zig",
        .root_module = verifier_module,
    });
    b.installArtifact(verifier_exe);

    const compiler_module = b.createModule(.{
        .root_source_file = b.path("src/bin/compiler/main.zig"),
        .target = target,
        .optimize = optimize,
    });
    compiler_module.addImport("mm0", mm0_lib);
    compiler_module.addImport("lsp", lsp_module);
    compiler_module.addOptions("build_options", version_options);

    const compiler_exe = b.addExecutable(.{
        .name = "abc",
        .root_module = compiler_module,
    });
    b.installArtifact(compiler_exe);

    const compiler_wasm_module = b.createModule(.{
        .root_source_file = b.path("src/bin/compiler/wasm.zig"),
        .target = wasm_target,
        .optimize = optimize,
    });
    compiler_wasm_module.addImport("mm0", mm0_wasm_lib);

    const compiler_wasm = b.addExecutable(.{
        .name = "abc-web",
        .root_module = compiler_wasm_module,
    });
    compiler_wasm.entry = .disabled;
    compiler_wasm.rdynamic = true;
    compiler_wasm.export_memory = true;
    // The default wasm shadow stack is far smaller than a native thread
    // stack; the search's recursive descent overflows it into unrelated
    // linear memory (no guard page in wasm). Match a native 8 MiB stack.
    compiler_wasm.stack_size = 8 * 1024 * 1024;

    const verifier_wasm_module = b.createModule(.{
        .root_source_file = b.path("src/bin/verifier/wasm.zig"),
        .target = wasm_target,
        .optimize = optimize,
    });
    verifier_wasm_module.addImport("mm0", mm0_wasm_lib);

    const verifier_wasm = b.addExecutable(.{
        .name = "mm0-zig-web",
        .root_module = verifier_wasm_module,
    });
    verifier_wasm.entry = .disabled;
    verifier_wasm.rdynamic = true;
    verifier_wasm.export_memory = true;
    verifier_wasm.stack_size = 8 * 1024 * 1024;

    const lsp_server_wasm_module = b.createModule(.{
        .root_source_file = b.path("src/bin/compiler/lsp_wasm.zig"),
        .target = wasm_target,
        .optimize = optimize,
    });
    lsp_server_wasm_module.addImport("mm0", mm0_wasm_lib);
    lsp_server_wasm_module.addImport("lsp", lsp_wasm_module);
    lsp_server_wasm_module.addOptions("build_options", version_options);

    const lsp_server_wasm = b.addExecutable(.{
        .name = "abc-lsp-web",
        .root_module = lsp_server_wasm_module,
    });
    lsp_server_wasm.entry = .disabled;
    lsp_server_wasm.rdynamic = true;
    lsp_server_wasm.export_memory = true;
    lsp_server_wasm.stack_size = 8 * 1024 * 1024;

    const web_demo_step = b.step("web-demo", "Build the browser demo");
    const web_packages_step = b.step(
        "web-packages",
        "Build the redistributable JS/wasm packages",
    );

    installWebPackageSet(
        b,
        web_demo_step,
        "web-demo",
        compiler_wasm,
        verifier_wasm,
        lsp_server_wasm,
    );
    installWebPackageSet(
        b,
        web_packages_step,
        "npm",
        compiler_wasm,
        verifier_wasm,
        lsp_server_wasm,
    );
    installWebDemoFixtures(b, web_demo_step);

    const node_wasm_test_cmd = b.addSystemCommand(&.{"node"});
    node_wasm_test_cmd.addFileArg(b.path("tests/node_wasm_loading.mjs"));
    node_wasm_test_cmd.addDirectoryArg(
        b.graph.path(.install_prefix, "npm/@aufbau"),
    );
    node_wasm_test_cmd.step.dependOn(web_packages_step);
    const node_wasm_test_step = b.step(
        "test-node-wasm",
        "Test packed npm WASM packages under Node",
    );
    node_wasm_test_step.dependOn(&node_wasm_test_cmd.step);

    const wasm_host_test_cmd = b.addSystemCommand(&.{"node"});
    wasm_host_test_cmd.addFileArg(b.path("tests/wasm_host_mock.mjs"));
    wasm_host_test_cmd.addDirectoryArg(b.graph.path(.install_prefix, "npm/@aufbau"));
    wasm_host_test_cmd.step.dependOn(web_packages_step);
    const wasm_host_test_step = b.step(
        "test-wasm-host",
        "Test the packages' wasm hosting against mock instances",
    );
    wasm_host_test_step.dependOn(&wasm_host_test_cmd.step);

    const editor_browser_test_cmd = b.addSystemCommand(&.{"node"});
    editor_browser_test_cmd.addFileArg(
        b.path("tests/editor_browser_smoke.mjs"),
    );
    editor_browser_test_cmd.addDirectoryArg(
        b.graph.path(.install_prefix, "npm/@aufbau"),
    );
    editor_browser_test_cmd.step.dependOn(web_packages_step);
    const editor_browser_test_step = b.step(
        "test-editor-browser",
        "Test the packed editor package in Chromium",
    );
    editor_browser_test_step.dependOn(&editor_browser_test_cmd.step);

    const lsp_cross_origin_test_cmd = b.addSystemCommand(&.{"node"});
    lsp_cross_origin_test_cmd.addFileArg(
        b.path("tests/lsp_cross_origin_worker.mjs"),
    );
    lsp_cross_origin_test_cmd.addDirectoryArg(
        b.graph.path(.install_prefix, "npm/@aufbau"),
    );
    lsp_cross_origin_test_cmd.step.dependOn(web_packages_step);
    const lsp_cross_origin_test_step = b.step(
        "test-lsp-cross-origin",
        "Test the LSP worker transport across origins in Chromium",
    );
    lsp_cross_origin_test_step.dependOn(&lsp_cross_origin_test_cmd.step);

    const run_step = b.step("run", "Run the mm0-zig verifier");
    const run_cmd = b.addRunArtifact(verifier_exe);
    run_step.dependOn(&run_cmd.step);
    run_cmd.step.dependOn(b.getInstallStep());

    const run_compiler_step = b.step(
        "run-compiler",
        "Run the abc compiler",
    );
    const run_compiler_cmd = b.addRunArtifact(compiler_exe);
    run_compiler_step.dependOn(&run_compiler_cmd.step);
    run_compiler_cmd.step.dependOn(b.getInstallStep());

    run_cmd.addPassthruArgs();
    run_compiler_cmd.addPassthruArgs();

    // `-Dtest-filter` narrows every unit test root to the tests whose names
    // contain one of the given substrings; Zig filters at compile time.
    // The proof-case fixtures all run inside one test, so the root keeps
    // that test and the fixture loop narrows by stem instead.
    const test_filters = b.option(
        []const []const u8,
        "test-filter",
        "Run only unit tests and proof-case fixtures whose names contain this substring (repeatable)",
    ) orelse &.{};
    const test_options = b.addOptions();
    test_options.addOption([]const []const u8, "test_filters", test_filters);
    test_options.addOption([]const u8, "proof_case_loop_test", proof_case_loop_test);
    const root_test_filters = if (test_filters.len == 0)
        test_filters
    else
        std.mem.concat(b.allocator, []const u8, &.{
            test_filters,
            &.{proof_case_loop_test},
        }) catch @panic("OOM");

    const trusted_test_module = b.createModule(.{
        .root_source_file = b.path("src/trusted/tests.zig"),
        .target = target,
        .optimize = optimize,
    });
    trusted_test_module.addImport("mm0", mm0_lib);

    const trusted_tests = b.addTest(.{
        .root_module = trusted_test_module,
        .filters = test_filters,
    });
    const run_trusted_tests = b.addRunArtifact(trusted_tests);

    const root_test_module = b.createModule(.{
        .root_source_file = b.path("src/tests.zig"),
        .target = target,
        .optimize = optimize,
    });
    root_test_module.addImport("mm0", mm0_lib);
    root_test_module.addImport("web_demo_fixtures", b.createModule(.{
        .root_source_file = b.path("tests/web_demo_fixtures.zig"),
    }));
    addSearchBuildOptions(b, root_test_module, search_timers, providers);
    linkLua(b, root_test_module, providers);
    root_test_module.addOptions("test_options", test_options);

    const root_tests = b.addTest(.{
        .root_module = root_test_module,
        .filters = root_test_filters,
    });
    const run_root_tests = b.addRunArtifact(root_tests);

    // The proof-search scenario table: run as a unit test by the frontend
    // root, timed by `bench-search`.
    const search_scenarios_module = b.createModule(.{
        .root_source_file = b.path("tests/search_scenarios.zig"),
        .target = target,
        .optimize = optimize,
    });
    search_scenarios_module.addImport("mm0", mm0_lib);

    const frontend_test_module = b.createModule(.{
        .root_source_file = b.path("src/frontend/tests.zig"),
        .target = target,
        .optimize = optimize,
    });
    frontend_test_module.addImport("mm0", mm0_lib);
    frontend_test_module.addImport("search_scenarios", search_scenarios_module);

    const frontend_tests = b.addTest(.{
        .root_module = frontend_test_module,
        .filters = test_filters,
    });
    const run_frontend_tests = b.addRunArtifact(frontend_tests);

    const compiler_test_module = b.createModule(.{
        .root_source_file = b.path("src/frontend/compiler/tests.zig"),
        .target = target,
        .optimize = optimize,
    });
    compiler_test_module.addImport("mm0", mm0_lib);

    const compiler_tests = b.addTest(.{
        .root_module = compiler_test_module,
        .filters = test_filters,
    });
    const run_compiler_tests = b.addRunArtifact(compiler_tests);

    const search_bench_module = b.createModule(.{
        .root_source_file = b.path("src/search_bench.zig"),
        .target = target,
        .optimize = optimize,
    });
    search_bench_module.addImport("mm0", mm0_lib);
    search_bench_module.addImport("search_scenarios", search_scenarios_module);
    const search_bench_exe = b.addExecutable(.{
        .name = "search-bench",
        .root_module = search_bench_module,
    });
    const run_search_bench = b.addRunArtifact(search_bench_exe);
    run_search_bench.addPassthruArgs();

    // Frontier regression guards (test-frontier-smoke); the table and its
    // rationale live in tests/frontier_guards.zig.
    const frontier_guards = @import("tests/frontier_guards.zig");
    const frontier_smoke_step = b.step(
        "test-frontier-smoke",
        "Regression guard: targeted breadth frontier lines must stay found",
    );
    for (frontier_guards.guards) |guard| {
        const run = b.addRunArtifact(search_bench_exe);
        run.addArgs(&.{
            b.fmt("--frontier={s}", .{guard.mode}),
            b.fmt("--files={s}", .{guard.files}),
            "--require-no-miss",
        });
        if (guard.filter) |needle| run.addArg(b.fmt("--filter={s}", .{needle}));
        if (guard.max_depth) |d| run.addArg(b.fmt("--max-depth={d}", .{d}));
        if (guard.max_k) |k| run.addArg(b.fmt("--max-k={d}", .{k}));
        if (guard.global_budget) |g| run.addArg(b.fmt("--global-budget={d}", .{g}));
        if (guard.expect_miss) |pins| run.addArg(b.fmt("--expect-miss={s}", .{pins}));
        frontier_smoke_step.dependOn(&run.step);
    }

    const compiler_bin_test_module = b.createModule(.{
        .root_source_file = b.path("src/bin/compiler/tests.zig"),
        .target = target,
        .optimize = optimize,
    });
    compiler_bin_test_module.addImport("mm0", mm0_lib);
    compiler_bin_test_module.addImport("lsp", lsp_module);
    compiler_bin_test_module.addOptions("build_options", version_options);

    const compiler_bin_tests = b.addTest(.{
        .root_module = compiler_bin_test_module,
        .filters = test_filters,
    });
    const run_compiler_bin_tests = b.addRunArtifact(compiler_bin_tests);

    const verifier_bin_test_module = b.createModule(.{
        .root_source_file = b.path("src/bin/verifier/tests.zig"),
        .target = target,
        .optimize = optimize,
    });
    verifier_bin_test_module.addImport("mm0", mm0_lib);
    verifier_bin_test_module.addOptions("build_options", version_options);

    const verifier_bin_tests = b.addTest(.{
        .root_module = verifier_bin_test_module,
        .filters = test_filters,
    });
    const run_verifier_bin_tests = b.addRunArtifact(verifier_bin_tests);

    const integration_test_module = b.createModule(.{
        .root_source_file = b.path("tests/integration_examples.zig"),
        .target = target,
        .optimize = optimize,
    });
    integration_test_module.addImport("mm0", mm0_lib);

    const integration_tests = b.addTest(.{
        .root_module = integration_test_module,
    });
    const run_integration_tests = b.addRunArtifact(integration_tests);

    // Fuzz targets (docs/fuzzing.md). A plain run tries each target once
    // as a smoke check; `zig build fuzz --fuzz[=N]` fuzzes them. Fuzzing
    // needs LLVM's instrumentation, which the self-hosted Debug backend
    // lacks. Any optimize mode fuzzes; see docs/fuzzing.md for keeping
    // ReleaseSafe fuzz builds clear of an LLVM hang (#430).
    const fuzz_target = b.option(
        []const u8,
        "fuzz-target",
        "Run only this fuzz target (e.g. compile)",
    );
    const fuzz_replay = b.option(
        []const u8,
        "fuzz-replay",
        "Replay a saved fuzz input instead of fuzzing",
    );
    const fuzz_test_module = b.createModule(.{
        .root_source_file = b.path("tests/fuzz.zig"),
        .target = target,
        .optimize = optimize,
    });
    fuzz_test_module.addImport("mm0", mm0_lib);
    fuzz_test_module.addImport("lsp", lsp_module);
    const fuzz_lsp_server_module = b.createModule(.{
        .root_source_file = b.path("src/bin/compiler/lsp.zig"),
        .target = target,
        .optimize = optimize,
    });
    fuzz_lsp_server_module.addImport("mm0", mm0_lib);
    fuzz_lsp_server_module.addImport("lsp", lsp_module);
    fuzz_lsp_server_module.addOptions("build_options", version_options);
    fuzz_test_module.addImport("lsp_server", fuzz_lsp_server_module);

    const fuzz_tests = b.addTest(.{
        .root_module = fuzz_test_module,
        .use_llvm = true,
        .filters = if (fuzz_target) |name| &.{name} else test_filters,
    });
    const run_fuzz_tests = b.addRunArtifact(fuzz_tests);
    if (fuzz_replay) |path| {
        run_fuzz_tests.setEnvironmentVariable("FUZZ_REPLAY", path);
        run_fuzz_tests.has_side_effects = true;
    }
    const fuzz_step = b.step(
        "fuzz",
        "Run the fuzz targets once (--fuzz to fuzz them)",
    );
    fuzz_step.dependOn(&run_fuzz_tests.step);

    const unit_step = b.step("test-unit", "Run unit tests");
    unit_step.dependOn(&run_trusted_tests.step);
    unit_step.dependOn(&run_root_tests.step);
    unit_step.dependOn(&run_frontend_tests.step);
    unit_step.dependOn(&run_compiler_tests.step);
    unit_step.dependOn(&run_compiler_bin_tests.step);
    unit_step.dependOn(&run_verifier_bin_tests.step);
    unit_step.dependOn(&run_fuzz_tests.step);

    // The C library of the browser's Lua, on this machine.
    const lua_libc_tests = b.addTest(.{ .root_module = b.createModule(.{
        .root_source_file = b.path("src/frontend/tactics/lua/libc/libc.zig"),
        .target = target,
        .optimize = optimize,
    }) });
    unit_step.dependOn(&b.addRunArtifact(lua_libc_tests).step);

    const cli_smoke_step = b.step(
        "test-cli",
        "Smoke-test native CLI help, version, and I/O errors",
    );

    const abc_usage_text =
        "Usage:\n" ++
        "  abc compile INPUT.mm0 INPUT.auf OUTPUT.mmb " ++
        "[--debug SYSTEMS] [-Werror] [--lang LANG]\n" ++
        "  abc search INPUT.mm0 INPUT.auf [--fill] [--json] [-v | -vv]\n" ++
        "             [--only THEOREM[:LABEL]] [--retry N] [--depth N] " ++
        "[--budget N]\n" ++
        "             [--lang LANG]\n" ++
        "  abc join INPUT.mm0 [OUTPUT.mm0]\n" ++
        "  abc lsp [--lang LANG]\n" ++
        "  abc [--help | --version]\n" ++
        "\nAn INPUT.auf of - reads standard input; an OUTPUT.mmb of - writes\n" ++
        "standard output.\n" ++
        "\nOptions:\n" ++
        "  -h, --help       Show this help and exit\n" ++
        "  -V, --version    Show the version and exit\n" ++
        "  --debug SYSTEMS  Enable debug output (comma-separated:\n" ++
        "                   inference,views,dependency,freshen," ++
        "normalization,boundary,tactics,all)\n" ++
        "  -Werror          Treat compiler warnings as errors\n" ++
        "  --fill           Write INPUT.auf to standard output with every proof\n" ++
        "                   found put in place; the report goes to standard error\n" ++
        "  --json           Report each search marker as one line of JSON\n" ++
        "  -v, -vv          Report what each search cost; -vv adds why it\n" ++
        "                   missed\n" ++
        "  --only THEOREM[:LABEL]\n" ++
        "                   Search only the markers of THEOREM, or of its line\n" ++
        "                   LABEL\n" ++
        "  --retry N        Search a missed auto? again with the parameters\n" ++
        "                   its report advises, up to N times\n" ++
        "  --depth N        Depth limit for each auto? that does not set its own\n" ++
        "  --budget N       Work budget for each search that does not set its own\n" ++
        "  --lang LANG      Diagnostic language (en, de); also read from\n" ++
        "                   the ABC_LANG environment variable\n" ++
        "\nExit status:\n" ++
        "  0  compiled, or found a proof for every search marker\n" ++
        "  1  failed\n" ++
        "  3  compiled, but a proof line is admitted with sorry!\n" ++
        "  4  searched, but a search marker has no proof\n";

    const abc_help = b.addRunArtifact(compiler_exe);
    abc_help.addArg("--help");
    abc_help.expectStdOutEqual(abc_usage_text);
    cli_smoke_step.dependOn(&abc_help.step);

    const abc_invalid = b.addRunArtifact(compiler_exe);
    abc_invalid.expectExitCode(1);
    abc_invalid.expectStdErrEqual(abc_usage_text);
    cli_smoke_step.dependOn(&abc_invalid.step);

    const abc_version = b.addRunArtifact(compiler_exe);
    abc_version.addArg("--version");
    abc_version.expectStdOutEqual(b.fmt("abc {s}\n", .{project_version}));
    cli_smoke_step.dependOn(&abc_version.step);

    const abc_missing = b.addRunArtifact(compiler_exe);
    abc_missing.addArgs(&.{
        "compile",
        "does-not-exist.mm0",
        "does-not-exist.auf",
        "unused.mmb",
    });
    abc_missing.expectExitCode(1);
    abc_missing.expectStdErrEqual(
        "abc: unable to read 'does-not-exist.mm0': FileNotFound\n",
    );
    cli_smoke_step.dependOn(&abc_missing.step);

    // `abc search` is tested on `exact?` and `auto?`: only in a build with
    // the search provider.
    const has_search = for (providers) |name| {
        if (std.mem.eql(u8, name, "search")) break true;
    } else false;
    // One marker found and one missed: every record, then exit status 4.
    const abc_search = b.addRunArtifact(compiler_exe);
    abc_search.setCwd(b.path("tests/cli"));
    abc_search.addArgs(&.{ "search", "search.mm0", "search.auf" });
    abc_search.expectExitCode(4);
    abc_search.expectStdOutEqual(
        "search.auf:3  found l1  auto?  found\n" ++
            "  use [p []]\n" ++
            "search.auf:7  missed l1  exact?  missed\n" ++
            "1 found, 1 missed\n",
    );
    if (has_search) cli_smoke_step.dependOn(&abc_search.step);

    // A marker after a line that does not check is not searched (the line's
    // error fails the run).
    const abc_search_blocked = b.addRunArtifact(compiler_exe);
    abc_search_blocked.setCwd(b.path("tests/cli"));
    abc_search_blocked.addArgs(&.{ "search", "search.mm0", "blocked.auf" });
    abc_search_blocked.expectExitCode(1);
    abc_search_blocked.expectStdOutEqual(
        "blocked.auf:4  found l2  exact?  not searched: l1 does not check\n" ++
            "0 found, 0 missed, 1 not searched\n",
    );
    abc_search_blocked.expectStdErrEqual(
        "error: proof line assertion does not match the rule conclusion\n" ++
            "  theorem: found\n" ++
            "  line: l1\n" ++
            "  rule: p\n" ++
            "  phase: theorem application\n" ++
            "  note: expected: P\n" ++
            "  note: actual: Q\n" ++
            "  --> blocked.auf:3:5\n" ++
            "  | l1: $ Q $ by p []\n" ++
            "  |     ^^^^^\n",
    );
    if (has_search) cli_smoke_step.dependOn(&abc_search_blocked.step);

    // Markers in an imported theory's proof file and in an included file;
    // the root proof comes from standard input, and its include resolves
    // beside the `.mm0`, not the working directory.
    const abc_search_multi = b.addRunArtifact(compiler_exe);
    abc_search_multi.setCwd(b.path("tests/cli"));
    abc_search_multi.addArgs(&.{ "search", "multi/main.mm0", "-" });
    abc_search_multi.setStdIn(.{ .lazy_path = b.path("tests/cli/multi/main.auf") });
    abc_search_multi.expectExitCode(4);
    abc_search_multi.expectStdOutEqual(
        "multi/base.auf:3  base_q l1  auto?  found\n" ++
            "  use [p []]\n" ++
            "multi/lemmas.auf:3  lq l1  exact?  found\n" ++
            "  p []\n" ++
            "<stdin>:9  main_s l1  exact?  missed\n" ++
            "2 found, 1 missed\n",
    );
    if (has_search) cli_smoke_step.dependOn(&abc_search_multi.step);

    // `--fill` writes the proof file with its finds in place; the report
    // goes to standard error.
    const abc_search_fill = b.addRunArtifact(compiler_exe);
    abc_search_fill.setCwd(b.path("tests/cli"));
    abc_search_fill.addArgs(&.{ "search", "--fill", "search.mm0", "search.auf" });
    abc_search_fill.expectExitCode(4);
    abc_search_fill.expectStdOutEqual(
        "found\n-----\nl1: $ Q $ by use [p []]\n" ++
            "\nmissed\n------\nl1: $ S $ by exact?\n",
    );
    abc_search_fill.expectStdErrEqual(
        "search.auf:3  found l1  auto?  found\n" ++
            "  use [p []]\n" ++
            "search.auf:7  missed l1  exact?  missed\n" ++
            "1 found, 1 missed\n",
    );
    if (has_search) cli_smoke_step.dependOn(&abc_search_fill.step);

    // `--fill` writes only the root proof file, and warns about each proof
    // it found elsewhere.
    const abc_search_fill_multi = b.addRunArtifact(compiler_exe);
    abc_search_fill_multi.setCwd(b.path("tests/cli"));
    abc_search_fill_multi.addArgs(&.{ "search", "--fill", "multi/main.mm0", "-" });
    abc_search_fill_multi.setStdIn(.{ .lazy_path = b.path("tests/cli/multi/main.auf") });
    abc_search_fill_multi.expectExitCode(4);
    abc_search_fill_multi.expectStdOutEqual(
        "include \"lemmas.auf\";\n" ++
            "\nmain_q\n------\nl1: $ Q $ by lq []\n" ++
            "\nmain_s\n------\nl1: $ S $ by exact?\n",
    );
    abc_search_fill_multi.addCheck(.{ .expect_stderr_match = "abc: warning: multi/base.auf:3: " ++
        "a proof was found for base_q l1, but --fill writes only <stdin>\n" ++
        "abc: warning: multi/lemmas.auf:3: " ++
        "a proof was found for lq l1, but --fill writes only <stdin>\n" });
    if (has_search) cli_smoke_step.dependOn(&abc_search_fill_multi.step);

    // `--json`: one object per marker. Wall time varies, so match the
    // rest.
    const abc_search_json = b.addRunArtifact(compiler_exe);
    abc_search_json.setCwd(b.path("tests/cli"));
    abc_search_json.addArgs(&.{ "search", "--json", "search.mm0", "search.auf" });
    abc_search_json.expectExitCode(4);
    abc_search_json.addCheck(.{ .expect_stdout_match = "{\"file\":\"search.auf\"," ++
        "\"line\":3,\"theorem\":\"found\",\"label\":\"l1\",\"kind\":\"auto?\"," ++
        "\"status\":\"found\",\"exhaustive\":null,\"stop\":null," ++
        "\"suggestions\":[\"use [p []]\"],\"holes\":[]," ++
        "\"retry\":null,\"blocked_by\":null,\"failure\":null,\"detail\":null," });
    abc_search_json.addCheck(.{ .expect_stdout_match = "\"depth\":1," ++
        "\"rounds\":[]}\n" ++
        "{\"file\":\"search.auf\",\"line\":7," });
    // A miss says whether larger limits could help: `exact?` tried every
    // proof of one step.
    abc_search_json.addCheck(.{ .expect_stdout_match = "\"status\":\"missed\"," ++
        "\"exhaustive\":true,\"stop\":null," });
    if (has_search) cli_smoke_step.dependOn(&abc_search_json.step);

    // `-vv`: each search's cost and why it missed. The search core finds
    // `found`, and it tallies no rules.
    const abc_search_verbose = b.addRunArtifact(compiler_exe);
    abc_search_verbose.setCwd(b.path("tests/cli"));
    abc_search_verbose.addArgs(&.{ "search", "-vv", "search.mm0", "search.auf" });
    abc_search_verbose.expectExitCode(4);
    abc_search_verbose.addCheck(.{ .expect_stdout_match = "  use [p []]\n  cost: " });
    abc_search_verbose.addCheck(.{ .expect_stdout_match = " ms wall, depth 1\n" ++
        "search.auf:7  missed l1  exact?  missed\n" ++
        "  cost: 0 ticks, 0 candidates, " });
    abc_search_verbose.addCheck(.{ .expect_stdout_match = " ms wall, depth 1\n" ++
        "  why: no rule application closes this goal" });
    if (has_search) cli_smoke_step.dependOn(&abc_search_verbose.step);

    // `--retry`: a miss whose report advises a retry is searched
    // again with its parameters, and the find replaces the marker.
    const abc_search_retry = b.addRunArtifact(compiler_exe);
    abc_search_retry.setCwd(b.path("tests/cli"));
    abc_search_retry.addArgs(&.{ "search", "--retry", "1", "retry.mm0", "retry.auf" });
    abc_search_retry.expectExitCode(0);
    abc_search_retry.expectStdOutEqual(
        "retry.auf:3  near l1  auto?  found\n" ++
            "  qr [pq [p []]]\n" ++
            "retry.auf:7  far l1  auto?  found after 1 retry\n" ++
            "  st [rs [near []]]\n" ++
            "2 found, 0 missed\n",
    );
    if (has_search) cli_smoke_step.dependOn(&abc_search_retry.step);

    // `--depth` limits each marker that sets no depth of its own.
    const abc_search_depth = b.addRunArtifact(compiler_exe);
    abc_search_depth.setCwd(b.path("tests/cli"));
    abc_search_depth.addArgs(&.{ "search", "--depth", "1", "retry.mm0", "retry.auf" });
    abc_search_depth.expectExitCode(4);
    abc_search_depth.expectStdOutEqual(
        "retry.auf:3  near l1  auto?  missed\n" ++
            "  retry: auto? (depth: 3, budget: 6)\n" ++
            "retry.auf:7  far l1  auto?  missed\n" ++
            "  retry: auto? (depth: 3, budget: 6)\n" ++
            "0 found, 2 missed\n",
    );
    if (has_search) cli_smoke_step.dependOn(&abc_search_depth.step);

    // `--only` searches one theorem's markers; a marker's own depth wins
    // over `--depth`.
    const abc_search_only = b.addRunArtifact(compiler_exe);
    abc_search_only.setCwd(b.path("tests/cli"));
    abc_search_only.addArgs(&.{ "search", "--only", "far", "--depth", "4", "retry.mm0", "retry.auf" });
    abc_search_only.expectExitCode(4);
    abc_search_only.expectStdOutEqual(
        "retry.auf:7  far l1  auto?  missed\n" ++
            "  retry: auto? (depth: 3, budget: 6)\n" ++
            "0 found, 1 missed\n",
    );
    if (has_search) cli_smoke_step.dependOn(&abc_search_only.step);

    // `--json` lists the rounds before the last. Wall time varies, so
    // match the rest.
    const abc_search_retry_json = b.addRunArtifact(compiler_exe);
    abc_search_retry_json.setCwd(b.path("tests/cli"));
    abc_search_retry_json.addArgs(&.{ "search", "--json", "--retry", "1", "--only", "far:l1", "retry.mm0", "retry.auf" });
    abc_search_retry_json.expectExitCode(0);
    abc_search_retry_json.addCheck(.{ .expect_stdout_match = "\"status\":\"found\"," ++
        "\"exhaustive\":null,\"stop\":null,\"suggestions\":[\"st [rs [near []]]\"]," });
    abc_search_retry_json.addCheck(.{ .expect_stdout_match = "\"rounds\":[{\"status\":\"missed\"," ++
        "\"retry\":\"auto? (depth: 3, budget: 6)\",\"ticks\":" });
    if (has_search) cli_smoke_step.dependOn(&abc_search_retry_json.step);

    const abc_search_only_none = b.addRunArtifact(compiler_exe);
    abc_search_only_none.setCwd(b.path("tests/cli"));
    abc_search_only_none.addArgs(&.{ "search", "--only", "far:l2", "retry.mm0", "retry.auf" });
    abc_search_only_none.expectExitCode(1);
    abc_search_only_none.expectStdErrEqual("abc: no search marker matches --only far:l2\n");
    if (has_search) cli_smoke_step.dependOn(&abc_search_only_none.step);

    const abc_search_bad_depth = b.addRunArtifact(compiler_exe);
    abc_search_bad_depth.setCwd(b.path("tests/cli"));
    abc_search_bad_depth.addArgs(&.{ "search", "--depth", "0", "retry.mm0", "retry.auf" });
    abc_search_bad_depth.expectExitCode(1);
    abc_search_bad_depth.expectStdErrEqual("abc: 'depth' must be between 1 and 64\n");
    if (has_search) cli_smoke_step.dependOn(&abc_search_bad_depth.step);

    // The proof file from standard input, the MMB to standard output.
    const sorry_auf = "found\n-----\nl1: $ Q $ by use [p []]\n" ++
        "\nmissed\n------\nl1: $ S $ by sorry!\n";
    // Diagnostics name the proof file `<stdin>`.
    const sorry_warning =
        "warning: proof line is admitted with sorry!; " ++
        "the theorem is not verified\n" ++
        "  theorem: missed\n" ++
        "  line: l1\n" ++
        "  rule: sorry!\n" ++
        "  --> <stdin>:7:14\n" ++
        "  | l1: $ S $ by sorry!\n" ++
        "  |              ^^^^^^\n";
    const abc_compile_stdin = b.addRunArtifact(compiler_exe);
    abc_compile_stdin.setCwd(b.path("tests/cli"));
    abc_compile_stdin.addArgs(&.{ "compile", "search.mm0", "-", "-" });
    abc_compile_stdin.setStdIn(.{ .bytes = sorry_auf });
    abc_compile_stdin.expectExitCode(3);
    abc_compile_stdin.expectStdErrEqual(sorry_warning);
    cli_smoke_step.dependOn(&abc_compile_stdin.step);

    // The script beside a theory: its tactic called, searched for, and one
    // that does not load.
    const has_lua = for (providers) |name| {
        if (std.mem.eql(u8, name, "lua")) break true;
    } else false;
    const abc_compile_tactic = b.addRunArtifact(compiler_exe);
    abc_compile_tactic.setCwd(b.path("tests/cli"));
    abc_compile_tactic.addArgs(&.{ "compile", "tactic.mm0", "tactic.auf" });
    _ = abc_compile_tactic.addOutputFileArg("tactic.mmb");
    abc_compile_tactic.expectStdErrEqual("");
    if (has_lua) cli_smoke_step.dependOn(&abc_compile_tactic.step);

    const abc_search_tactic = b.addRunArtifact(compiler_exe);
    abc_search_tactic.setCwd(b.path("tests/cli"));
    abc_search_tactic.addArgs(&.{ "search", "tactic.mm0", "tactic_marker.auf" });
    abc_search_tactic.expectStdOutEqual(
        "tactic_marker.auf:3  called l1  easy?  found\n" ++
            "  p\n" ++
            "1 found, 0 missed\n",
    );
    if (has_lua) cli_smoke_step.dependOn(&abc_search_tactic.step);

    // `--budget` is the script's too, which cannot go without a limit.
    const abc_search_tactic_budget = b.addRunArtifact(compiler_exe);
    abc_search_tactic_budget.setCwd(b.path("tests/cli"));
    abc_search_tactic_budget.addArgs(&.{ "search", "--budget", "0", "tactic.mm0", "tactic_marker.auf" });
    abc_search_tactic_budget.expectExitCode(1);
    abc_search_tactic_budget.expectStdErrEqual("abc: 'budget' must be between 1 and 100000\n");
    if (has_lua) cli_smoke_step.dependOn(&abc_search_tactic_budget.step);

    const abc_compile_broken = b.addRunArtifact(compiler_exe);
    abc_compile_broken.setCwd(b.path("tests/cli"));
    abc_compile_broken.addArgs(&.{ "compile", "broken/main.mm0", "broken/main.auf", "-" });
    abc_compile_broken.expectExitCode(1);
    abc_compile_broken.expectStdErrEqual(
        "abc: unexpected symbol near '='\n" ++
            "  --> broken/main.lua:2\n",
    );
    if (has_lua) cli_smoke_step.dependOn(&abc_compile_broken.step);

    const verifier_usage_text =
        "Usage: mm0-zig [OPTIONS] FILE.mmb < FILE.mm0\n" ++
        "\nOptions:\n" ++
        "  -h, --help     Show this help and exit\n" ++
        "  -V, --version  Show the version and exit\n";

    const verifier_help = b.addRunArtifact(verifier_exe);
    verifier_help.addArg("--help");
    verifier_help.expectStdOutEqual(verifier_usage_text);
    cli_smoke_step.dependOn(&verifier_help.step);

    const verifier_invalid = b.addRunArtifact(verifier_exe);
    verifier_invalid.expectExitCode(1);
    verifier_invalid.expectStdErrEqual(verifier_usage_text);
    cli_smoke_step.dependOn(&verifier_invalid.step);

    const verifier_version = b.addRunArtifact(verifier_exe);
    verifier_version.addArg("--version");
    verifier_version.expectStdOutEqual(b.fmt(
        "mm0-zig {s}\n",
        .{project_version},
    ));
    cli_smoke_step.dependOn(&verifier_version.step);

    const verifier_missing = b.addRunArtifact(verifier_exe);
    verifier_missing.addArg("does-not-exist.mmb");
    verifier_missing.expectExitCode(1);
    verifier_missing.expectStdErrEqual(
        "mm0-zig: unable to read 'does-not-exist.mmb': FileNotFound\n",
    );
    cli_smoke_step.dependOn(&verifier_missing.step);

    // End-to-end verdicts and exit codes, as mm0-c reports them: 0 verified,
    // 1 rejected, 3 verified except for statements admitted with sorry.
    const verifier_ok = b.addRunArtifact(verifier_exe);
    verifier_ok.addFileArg(b.path("tests/mmb_mutants/tutorial.mmb"));
    verifier_ok.setStdIn(.{ .lazy_path = b.path("tests/mmb_mutants/tutorial.mm0") });
    verifier_ok.expectExitCode(0);
    verifier_ok.expectStdOutEqual("Verification successful!\n");
    cli_smoke_step.dependOn(&verifier_ok.step);

    const verifier_rejected = b.addRunArtifact(verifier_exe);
    verifier_rejected.addFileArg(b.path("tests/mmb_mutants/wrong_conclusion.mmb"));
    verifier_rejected.setStdIn(.{ .lazy_path = b.path("tests/mmb_mutants/tutorial.mm0") });
    verifier_rejected.expectExitCode(1);
    verifier_rejected.expectStdErrEqual(
        "Verification failed in theorem a1i: ExpectedTermApp\n",
    );
    cli_smoke_step.dependOn(&verifier_rejected.step);

    // `abc compile` an admitted line, then verify its MMB.
    const sorry_compile = b.addRunArtifact(compiler_exe);
    sorry_compile.setCwd(b.path("tests/cli"));
    sorry_compile.addArgs(&.{ "compile", "search.mm0", "-" });
    const sorry_mmb = sorry_compile.addOutputFileArg("sorry.mmb");
    sorry_compile.setStdIn(.{ .bytes = sorry_auf });
    sorry_compile.expectExitCode(3);
    sorry_compile.expectStdErrEqual(sorry_warning);

    const verifier_sorry = b.addRunArtifact(verifier_exe);
    verifier_sorry.addFileArg(sorry_mmb);
    verifier_sorry.setStdIn(.{ .lazy_path = b.path("tests/cli/search.mm0") });
    verifier_sorry.expectExitCode(3);
    verifier_sorry.expectStdErrEqual("theorem missed uses sorry\n" ++
        "Verification incomplete: 1 statement(s) use sorry\n");
    cli_smoke_step.dependOn(&verifier_sorry.step);

    unit_step.dependOn(cli_smoke_step);

    const integration_step = b.step(
        "test-integration",
        "Run integration tests against mm0 examples",
    );
    integration_step.dependOn(&run_integration_tests.step);

    const search_bench_step = b.step(
        "bench-search",
        "Run proof-search benchmark scenarios",
    );
    search_bench_step.dependOn(&run_search_bench.step);

    const test_step = b.step("test", "Run all tests");
    test_step.dependOn(unit_step);
    test_step.dependOn(integration_step);
    test_step.dependOn(frontier_smoke_step);
    test_step.dependOn(node_wasm_test_step);
    test_step.dependOn(wasm_host_test_step);
}
