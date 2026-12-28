//! The search core's prover (`docs/design_notes/shared_witness.md` D1, D4):
//! one agenda of open goals, solved most recent first, one stack of the
//! choices the run can go back to (`Choice`), and one proof record.
//!
//! A goal is tried with the facts that state it and the closers, then
//! the safe rules, and only when no safe rule applies, the unsafe rules one
//! depth lower (with depth left), those with fewer premises no fact
//! might close first. A goal with an `@rewrite` normal form is tried in
//! that form too, and one headed by a definition with the rules for each
//! head its unfoldings reach, at no cost: each is a conversion the checker
//! makes. Safe rules cost no depth, so they apply at depth 0 too. A rule's
//! premises go on the agenda ahead of the goal's close marker; when the run
//! reaches the marker the goal is proved, and the run goes on with the rest
//! of the agenda. Each way of closing a goal is tried with its witness
//! bindings in force, so a later goal sees what an earlier one bound.
//!
//! A rule whose conclusion bag has several rest binders splits the goal's
//! context between its premises (`Split`): each such binder is a share, a
//! wvar a fact may bind to the part of the context it needs. A goal that
//! still holds a share when its rules come up binds it first, to what the
//! other shares leave of the context or to the whole context, and once the
//! premises are proved the shares must make up the context again, a member
//! holding a wvar counting as any it unifies with. A share a step binds
//! must hold only members of its context from then on. Without a set law
//! that binding would guess how the context divides while another share is
//! still open, so the goal's rules see its shares open instead: a
//! conclusion node facing one takes the members it names of what the
//! share may hold, and the node's rest binders become fresh wvars in the
//! share's value. Such a wvar is a part of the context like a share
//! (`openParts`) and takes what the others leave. Members are counted
//! then: no two shares hold one copy of a member. A step the line itself
//! writes (`Planned`) sees its shares open under a set law too, and may
//! divide one between its premises: it is no guess, as the premises, which
//! the line writes as well, say what each part holds. The bag of such a
//! step may hold an open part of a step further out, which stands for any
//! members of that step's bag: the step takes the ones it needs out of it
//! (`draw`), and leaves the rest open for the others.
//!
//! A conclusion node the match postponed with binders it left unbound
//! (`Terms.postponed`) is checked once the premises are proved and have
//! bound those cuts: instantiated, in normal form, it must unify with the
//! goal node it stood against. An instance whose wvars keep it from a
//! normal form (`[x/?t] φ` with `?t` still open) first meets the goal in
//! the normal form with those wvars as stand-ins (`Terms.openNormalForm`),
//! which binds what the goal fixes; then its own normal form must meet the
//! goal, or, where a wvar is still open, the wvar keeps out of the
//! instance's bound variables as its stand-in did.
//!
//! A cut wvar is chosen by the proof: a goal that holds one unbound is
//! closed by a fact or a closer, or by a rule whose conclusion match binds
//! one of its cut wvars or leaves a postponed node over a part of the goal
//! holding one, which the node's check binds. Any other rule without cuts
//! of its own passes the goal's cut wvars on to its premises
//! (`Goal.pass`): each premise holding one is closed by facts only, and
//! none may be the bare wvar, which any fact closes. The step then reads
//! the cut's value off a fact one rule away, as a bridge does; a cut rule
//! never passes one on, which would stack one guess on another. A
//! narrowing that leaves binders of its node unbound gives each a cut
//! wvar of its own (`Terms.invented`) when the rule is unsafe, a premise
//! mentions the binder and the node holds a binder the match bound; the
//! step passes those on too. A narrowing of a hole gives hole wvars
//! instead, which it does not pass on: rules fix them as they fix the hole
//! (`wvars.zig`). So a rule's premises that a fact might close come first, and
//! an unbound wvar premise waits for a sibling that fixes it. When no fact
//! closes that sibling, a lone such premise is still closed by a fact
//! first, which guesses the wvar from the facts; two or more wait, since
//! their guesses would multiply (`mp2`'s `a`, `b` behind `a → b → c`).
//! When the premise that went first fails, another holding its cut wvars
//! goes first in its stead: one a fact might close and holding one of
//! them, or one no fact might close and holding all of them, which a rule
//! may fix where the first only guessed.
//!
//! Those limits on a passed cut keep the search small but lose proofs: of
//! a premise holding it that only a rule closes, or of a cut only another
//! cut rule fixes. So a search that runs out of alternatives at a depth
//! without cutting a goal short there (`depth_cut`) runs once more from
//! depth 1 without them (`relaxed`): a premise holding a passed cut takes
//! rules too, whether or not a fact might close it, and a cut rule may
//! pass one on. A premise that is the bare wvar stays barred. The first
//! run's memos hold only under the limits, so the second starts without
//! them. The first run is the search as it would be without the second,
//! which only adds proofs; a run the depth limit or the budget stops never
//! gets one, unless the call asks for the limits to be off from the first
//! depth (`root.Request.relaxed`).
//!
//! A proof of one step (`one_step`) applies a rule to the root goal, any
//! rule, and closes its premises by facts and closers only. A safe rule
//! that applies does not commit the goal then: its premises may need more
//! than one step where another rule's do not.
//!
//! A bridge's premises are closed by facts only, never by a rule: the
//! step costs no depth, and `weak`'s premise, with a fresh share for the
//! part of the context it keeps, is a new goal each time, so a premise
//! open to rules could take the bridge again without end. A fact that
//! states the bridge's goal itself is skipped, since it closes that goal
//! directly, unless that goal is the root, which a fact closes in no proof
//! line; and a step whose premise no fact might close is not taken. A
//! bridge is not tried at all at a goal whose facts could fit none of its
//! premises, its binders left open (`bridgeMayClose`, once per fact set):
//! `efq`'s conclusion fits every goal, but only a fact that states `⊥`
//! feeds its premise.
//! A premise that no fact closes has failed only as a bridge's, so it is
//! not memoized; neither is a premise a passing step left to facts.
//!
//! A goal no safe rule applies to, and that holds no unknown, is split into
//! cases by a rule marked `@auto cases` before its unsafe rules are tried
//! (`takeCases`). The **major** premise says what the cases are of
//! (`or_elim`'s `g ⊢ a ∨ b`); it is closed at once, by facts, closers and
//! bridges alone. A closer whose statement holds in any context is left
//! out: a lemma `g ⊢ ∃ x p` would open its existential at every goal, and
//! commit the goal to it, where nothing in the goal calls for it. Every case
//! keeps the whole context, so no proof of the goal is lost, and the goal is
//! committed to the split, as to a safe rule. A split is taken only where at
//! most one case is not closed at once: more would multiply the search, and
//! the rule is left to its turn as an unsafe one. As splits cost no depth,
//! two limits keep a branch from splitting for ever: a statement is split
//! once on a path, whatever the variables bound in it are called, and the
//! facts that close the majors are those of the goal where the first split
//! was taken since the last step that cost depth (`Goal.case_facts`). From
//! `∀ x ∃ y R x y` each variable opened gives forward rules another
//! existential to open; those wait for the next such step.
//!
//! A step by a rule whose view abstracts a binder (`catalog.Abstraction`)
//! reads that binder off the view's two sides once its premises are
//! proved, before the goal's close marker. The walk's sides and plugs
//! must be fixed by then, so the step fails as soon as one holds a wvar
//! that none of its premises still to come holds.
//!
//! When the continuation of a proved goal fails, and proving the goal bound
//! or narrowed no witness variable that existed when it was entered, the
//! goal's other alternatives are cut (the W5 prune): they could only bind
//! more. Likewise a proof that leaves the older witness variables as an
//! earlier proof of the goal did, whose continuation failed, is skipped
//! (W5 dedupe). A failure that includes a rejected close-out does neither.
//!
//! A step whose bound binder is fixed to an eigenvariable bars it from the
//! step's other arguments that do not depend on the binder
//! (`WVars.bar`), so no later merge, binding or name breaks MM0's condition
//! for that step. A bar does not count as constraining the eigenvariable
//! for the W5 prune or W9: a proof that bars an older one is remembered,
//! and its bars are applied again where it is reused. This leaves a gap:
//! when a continuation fails only because a bar refused something, the
//! W5 prune still skips the goal's other proofs, one of which might not
//! have barred. The corpus shows no case of it; counting bars closes it at
//! a large cost in re-search.
//!
//! A goal that runs out of alternatives without reaching its marker has no
//! proof at its depth; a goal proved without binding or narrowing a witness
//! variable older than it has that proof at every depth at least its own,
//! whatever its witness variables later become (W9). Both are memoized for
//! the whole run, under the goal itself when it is ground and under its key
//! up to renaming its witness variables (`keys.zig`) when not. A
//! remembered proof is reused with the goal's witness variables in place
//! of the original's and fresh copies of those the proof introduced. A
//! goal that holds shares is remembered under its key together with the
//! splits whose shares it holds (`sharedKey`), which fix what its rules see.
//!
//! A goal holding witness variables that runs out of alternatives after
//! reaching its marker, every proof only binding the goal's own witness
//! variables to terms over its others, has exactly those proofs at its
//! depth. They are memoized too (`Answers`), and a later goal with its key
//! at that depth takes them in the order found instead of searching. The
//! memo keeps the proofs the W5 dedupe skips too, since which those are
//! depends on how the continuations of earlier ones ended, and the replay
//! skips as the search does: a proof binding the goal's witness variables
//! as an earlier one did whose continuation failed.
//!
//! A search for a line that already says part of its proof runs to a plan
//! (`Plan`): the line's rule, and each rule written beneath it, is a step
//! the search takes and no other, with the bindings the line gives; a
//! reference it cites closes its goal, and each `auto?` is a hole, a goal
//! the search proves as any other. The holes share the witness variables
//! of the steps above them, so one fixes what another needs (`mp`'s `a`
//! in `a → b` and `a`). A step to plan costs no depth, which is for what
//! the search adds, and is no guess: it neither passes a cut on nor
//! leaves its premises to facts as a bridge does, and a binder it leaves
//! open is a hole wvar, whose value the line asks for, where the search's
//! own step would make a cut wvar. So a premise that is such a wvar always
//! waits for the siblings holding it, whose rules may fix it. A hole
//! holding a wvar the step's abstraction reads is closed by a fact only:
//! the walk ties the wvar to the step's goal, which no rule sees, so a
//! search for the hole would look for any theorem at all. What the search
//! remembers of a goal says nothing of one proved to plan, so such a goal
//! reads and writes no memo, and it is no goal of the path: a hole may
//! state it again.
//!
//! A search that collects proofs to a plan (`exact?`'s) is after the ways to
//! fill the holes, and one proof of the line for each is enough: the line's
//! own steps often check with many bindings, and those of each multiply. So
//! once a proof is collected, the choices made since the last hole was
//! filled are dropped (`finish`), and when a later one fills the holes with
//! the same rules and references, it goes no further (`proceed`).

const std = @import("std");
const ExprId = @import("../../../expr.zig").ExprId;
const ProofScript = @import("../../../proof_script.zig");
const Rules = @import("../../../rules.zig");
const RuleDecl = @import("../../../env.zig").RuleDecl;
const ArgInfo = @import("../../../parse_recovery.zig").ArgInfo;
const TemplateExpr = Rules.TemplateExpr;
const ViewDecl = @import("../../../views.zig").ViewDecl;
const types = @import("../../../tactic/types.zig");
const Context = types.Context;
const GlobalBudget = types.GlobalBudget;
const NameExprMap = types.NameExprMap;
const catalog_mod = @import("./catalog.zig");
const Catalog = catalog_mod.Catalog;
const terms_mod = @import("./terms.zig");
const Terms = terms_mod.Terms;
const WVars = @import("./wvars.zig").WVars;
const Keys = @import("./keys.zig").Keys;
const term_index = @import("./term_index.zig");
const TermIndex = term_index.TermIndex;
const AcuiBag = @import("../../../acui_bag.zig");
const DerivedBindings = @import("../../../derived_bindings.zig");
const AbstractDecl = DerivedBindings.AbstractDecl;
const ArenaAllocator = @import("../../../arena_allocator.zig").ArenaAllocator;

pub const Error = terms_mod.Error || error{
    SearchBudgetExhausted,
    SearchNestingExhausted,
    SearchMemoryExhausted,
};
const ProveError = Error;

/// One applied step of the proof record.
pub const Node = struct {
    step: Step,
    /// One slot per premise, filled as the premise is proved.
    children: []?*const Node,
    /// Not zero for a record the run keeps (`Prover.arena`) that holds no
    /// wvar, and then how many steps deep it nests. Such a record never
    /// changes and outlives every other, so a proof that holds it points
    /// at it where it would copy another.
    kept: usize = 0,
};

pub const Step = union(enum) {
    /// The rule's binder values; witnesses may still be wvars.
    rule: struct { rule_id: u32, bindings: []const ExprId },
    /// A fact that states the goal.
    ref: ProofScript.Ref,
};

/// A fact the search may close a goal with: the canonical expression it
/// states, and what proves it.
pub const Fact = struct {
    expr: ExprId,
    shape: terms_mod.Shape,
    proof: Proof,
    /// The wvars standing for what a derived fact leaves open (`∀ x p`
    /// gives `[t/x] p` for any `t`). Each use takes a copy with wvars of
    /// its own (`Prover.freshCopy`), so that two uses may differ.
    vars: []const ExprId = &.{},

    pub const Proof = union(enum) {
        /// A pool ref, or the recipe of a fact forward saturation derived.
        ref: ProofScript.Ref,
        /// The proof of a fact a combined forward rule derived
        /// (`root.forwardFacts`).
        derived: *const Node,
    };
};

/// The facts a goal may be closed with, and their index.
pub const FactSet = struct {
    facts: []const Fact,
    /// Over `facts`, in order.
    index: *const TermIndex,
    /// For a query of `index` whose loop starts no other query.
    scratch: []u64,
};

/// A bridge rule with the fact set it was weighed against
/// (`Prover.bridgeMayClose`).
const BridgeKey = struct { facts: *const FactSet, rule: *const catalog_mod.Rule };

/// Gives a goal its facts: those of the goal above (`inherited`), or what
/// the theory's `@auto trigger` rules and forward rules make of the goal's
/// own parts (`root.zig` `Seeder`).
pub const Seeder = struct {
    ctx: *anyopaque,
    func: *const fn (ctx: *anyopaque, goal: ExprId, inherited: *const FactSet) Error!*const FactSet,
};

/// A copy of a fact that leaves binders open, and its wvars in the order
/// of the fact's.
const Copy = struct { expr: ExprId, vars: []const ExprId };

/// What becomes of a finished proof.
pub const Verdict = enum {
    /// It ends the search.
    accepted,
    /// It does not check.
    rejected,
    /// It is one of the proofs asked for: the search goes on for others.
    collected,
};

/// Called once the agenda is empty, with the root of the finished proof
/// record.
pub const CloseOut = struct {
    ctx: *anyopaque,
    tryFn: *const fn (ctx: *anyopaque, root: *const Node) Error!Verdict,
};

pub const Stats = struct {
    /// Goals expanded (memo hits and path repeats excluded).
    nodes: usize = 0,
    /// Finished proofs that did not end the search.
    rejects: usize = 0,
    /// Those among them that were collected, or fill a plan's holes as one
    /// that was.
    collected: usize = 0,
    /// Bridges not tried at a goal: no fact there fits a premise.
    bridges_skipped: usize = 0,
};

/// What a line says of the proof of a goal (see the module doc).
pub const Plan = union(enum) {
    /// An `auto?`: the search's to prove.
    hole,
    /// A reference the line cites, and the canonical expression it states;
    /// null for a marker the search leaves as it is (`root.Outline.other`),
    /// which closes its goal whatever that is.
    fact: struct { ref: ProofScript.Ref, expr: ?ExprId },
    step: Planned,
};

/// A rule a line applies.
pub const Planned = struct {
    entry: *const catalog_mod.Rule,
    /// The canonical values the line writes for the binders of the entry's
    /// statement; null for one it leaves out.
    bindings: []const ?ExprId,
    /// One per premise of the entry.
    premises: []const Plan,
};

/// A binder value of a step to plan that must be the value its line
/// writes: the two are unified before the step's premises are proved.
const Pin = struct {
    value: ExprId,
    written: ExprId,
};

const Goal = struct {
    expr: ExprId,
    depth: usize,
    slot: *?*const Node,
    /// The goals this one was reached through.
    path: ?*const PathCell,
    /// For a bridge's premise, the bridge's goal: only a fact closes the
    /// premise, and not one that states that goal, which closes it directly.
    bridged: ?ExprId = null,
    /// For a premise of a step that left the goal's cut wvars `pass`
    /// unbound: while it holds one unbound, only a fact closes it.
    pass: []const u32 = &.{},
    /// For a hole of a step to plan, the wvars the step's abstraction
    /// reads (`Prover.readByWalk`): while it holds one unbound, only a fact
    /// closes it.
    read: []const u32 = &.{},
    /// What the line says of the goal's proof; null for a hole, and for
    /// every goal of a search without a plan.
    plan: ?*const Plan = null,
    /// The hole the goal is, in a search with a plan.
    hole: ?*const Plan = null,
    /// For the major premise of a case split, and a case tried before the
    /// split is taken (`Prover.takeCases`): only facts, closers and bridges
    /// close it.
    at_once: bool = false,
    /// For the major premise of a case split: a closer closes it only if
    /// its context bears on what it states (`catalog.Rule.of_context`).
    major: bool = false,
    /// The facts the majors of its case splits may be closed by: those of
    /// the goal where the first split was taken since the last step that
    /// cost depth. Null before one.
    case_facts: ?*const FactSet = null,
    /// The facts of the goal it is a premise of, until it is expanded and
    /// has its own (`Prover.seeder`); null for the root.
    facts: ?*const FactSet = null,
};

const PathCell = struct {
    expr: ExprId,
    /// The number of goals above this one.
    level: usize,
    next: ?*const PathCell,
    /// The major premise of the case split the goal took.
    taken: ?ExprId = null,
};

/// A goal being solved. `reached` is set once the run passes its marker.
const Frame = struct {
    id: u32,
    goal: Goal,
    /// The goal is remembered under its key rather than itself (`enter`).
    keyed: bool,
    /// The wvar log length, wvar count and eigenvariable count at entry.
    mark: usize,
    wvars: u32,
    eigens: u32,
    /// The cut wvars the goal holds unbound; on `records`.
    cuts: []const u32 = &.{},
    reached: bool = false,
    /// Signatures (`WVars.signature`) of the proofs of the goal whose
    /// continuation failed; owned by the prover's allocator.
    seen: std.StringHashMapUnmanaged(void) = .empty,
    /// For a keyed goal, its key and its wvars in key order; on `records`.
    key: []const u8 = &.{},
    order: []const u32 = &.{},
    /// The proofs of the goal reached so far, while each has only bound
    /// the goal's wvars (`tabulable`); the list is owned by the prover's
    /// allocator, the records by `store`.
    answers: std.ArrayListUnmanaged(Answer) = .empty,
    tabulable: bool = true,
    /// Owns the records of `answers` while the goal is open; its table
    /// keeps copies (`keepAnswers`). Made for the first answer.
    store: ?*ArenaAllocator = null,
};

/// One proof of a goal holding wvars: its record with every binding
/// resolved, how many steps deep the record nests, and the value each of
/// the goal's wvars took, in key order (null for one it left unbound), over
/// the wvars it left unbound.
const Answer = struct {
    node: *const Node,
    height: usize,
    values: []const ?ExprId,
};

/// Answer values compared by content (`Replay.failed`).
const ValuesContext = struct {
    pub fn hash(_: ValuesContext, values: []const ?ExprId) u64 {
        var hasher = std.hash.Wyhash.init(0);
        for (values) |value| std.hash.autoHash(&hasher, value);
        return hasher.final();
    }

    pub fn eql(_: ValuesContext, a: []const ?ExprId, b: []const ?ExprId) bool {
        return std.mem.eql(?ExprId, a, b);
    }
};

/// Every proof of a goal at `depth`, in the order the search found them,
/// over the goal's wvars `positions` in key order.
const Answers = struct {
    depth: usize,
    positions: []const u32,
    answers: []const Answer,
};

const Agenda = struct {
    item: Item,
    next: ?*const Agenda,

    const Item = union(enum) {
        goal: Goal,
        /// The premises of the rule that made `split` are proved.
        settle: *const Split,
        check: *const Check,
        abstract: *const Abstract,
        /// The premises of a step whose witnesses are read back are proved.
        recover: []const Recover,
        /// The premises of a step whose eigenvariables `@freshen` lets an
        /// argument hold bound are proved.
        free: []const Free,
        /// Some of an abstraction's premises are proved.
        ready: *const Ready,
        /// The major premise of a case split is proved.
        cases: *const CaseStep,
        /// Ahead of the premises of a step to plan.
        pin: *const Pin,
        close: *Frame,
    };
};

/// A step set up as the proof of its goal (`Prover.prepare`), for the run
/// to go on with (`Prover.tryNext`): its premises, the order to prove them
/// in, and what the agenda holds after them, down to the goal's close
/// marker. On `records`.
const Attempt = struct {
    /// The premises, instantiated, one per premise of the step's rule.
    exprs: []const ExprId,
    order: []const usize,
    /// The premises to put first in turn when the first of `order` fails
    /// (`Prover.orderPremises`).
    firsts: []const usize,
    children: []?*const Node,
    /// For a combined rule, where each premise's proof goes: a premise of
    /// one of the rules it is made of (`Prover.combinedNodes`).
    slots: ?[]const *?*const Node = null,
    after: *const Agenda,
    split: ?*const Split,
    abstract: ?*const Abstract,
};

/// A case split by an `@auto cases` rule, set up as a step for the goal of
/// `solving` (`Prover.takeCases`).
const CaseStep = struct {
    solving: *Solving,
    made: *const Attempt,
    major: usize,
};

/// The shares of one rule application (`catalog.Rule.shares`), which split
/// the members of a goal bag between the premises. A share is a wvar that
/// a fact may bind to a part of the bag; a goal that still holds one when
/// rules come to it binds it first (`Prover.nextWay`).
const Split = struct {
    shares: []const u32,
    bag: terms_mod.SplitBag,
    /// The split whose premises were being proved when this one was made.
    outer: ?*const Split,
    /// The line writes the step and the bag has a set law: steps inside may
    /// divide its open parts, as it may those of splits further out.
    divides: bool,
    /// Per share, the ground value `sharesFit` last accepted over a ground
    /// bag, which it need not check again. Undoing a binding the bag relied
    /// on only skips that prune: `settle` still decides.
    fitted: []?ExprId,
};

/// A postponed conclusion node (`terms_mod.Postponed`) to check once a
/// step's premises are proved: `template` with the step's binder values
/// against the goal node `goal`.
const Check = struct {
    template: TemplateExpr,
    values: []const ExprId,
    goal: ExprId,
};

/// A step by an abstraction (`catalog.Abstraction`), whose target is read
/// off once its premises are proved: the view's binder values, the hole an
/// eigenvariable and the target a wvar.
const Abstract = struct {
    abstraction: *const catalog_mod.Abstraction,
    values: []const ExprId,
};

/// A witness of a step whose view instance has no syntactic form: with
/// `p: wff x`, the instance `[x/t] p` is no swap of `t` for `x` in `p`;
/// nor has it one while a premise is still to fix the pattern or the hole
/// (`ex_elim_sub`'s `p` and `x`). The premise holds a cut wvar for the
/// view's source instead, which a closure fixes, and the witness is read
/// off it once the premises are proved, as the checker reads the
/// `@recover` (`Prover.readBack`).
const Recover = struct {
    witness: catalog_mod.Witness,
    /// The step's rule binder values.
    values: []const ExprId,
    source: ExprId,
    /// The witness binder's sort.
    sort_name: []const u8,
};

/// An eigenvariable of a step's δ binder and an argument that may hold it
/// only under a binder of its own (`@freshen c x`, which the checker
/// applies by renaming): once the premises are proved, the argument must
/// not hold the eigenvariable's variable free (`Prover.keptFree`).
const Free = struct {
    eigen: ExprId,
    value: ExprId,
};

/// The view binders an abstraction's walk reads: its two sides, then its
/// two plugs.
fn abstractInputs(decl: AbstractDecl) [4]usize {
    return .{ decl.left_view_idx, decl.right_view_idx, decl.left_plug.template.binder, decl.right_plug.template.binder };
}

/// An abstraction step whose premises `rest` are still to be proved.
const Ready = struct {
    abstract: *const Abstract,
    rest: []const ExprId,
};

/// What the run does next: take the first cell of an agenda, go back to
/// the innermost choice because the branch failed, or stop with the proof
/// accepted.
const Move = union(enum) {
    on: ?*const Agenda,
    failed,
    proved,
};

/// A point the run goes back to when what followed it failed: a goal it
/// entered (`Solving`), a goal's close marker it passed, or a unifier it
/// took. The choices make a stack, innermost first, which stands where the
/// call stack of a recursive search would: it is as deep as the branch has
/// goals, and it is on the heap. Each choice is on `records`, below
/// everything recorded after it.
const Choice = struct {
    below: ?*Choice,
    /// What going back restores: the wvar log's length, the extent of
    /// `records` and the innermost split, as they were when the run last
    /// went on from here (`Prover.hold`); and the close-outs rejected by
    /// then.
    mark: usize = undefined,
    records: ArenaAllocator.Mark = undefined,
    splits: ?*const Split = undefined,
    rejects: usize = undefined,
    what: What,

    const What = union(enum) {
        goal: *Solving,
        close: Closed,
        unifier: Unifier,
    };
};

/// A goal the run has entered, and what is left to try for it.
const Solving = struct {
    choice: Choice,
    /// The goal, resolved as it stood when entered.
    goal: Goal,
    /// The agenda after the goal.
    next: ?*const Agenda,
    /// The goal is remembered under its key rather than itself.
    keyed: bool = false,
    /// The goal can fail for reasons outside it: the shares it holds take
    /// their values from the rest of their split.
    shared: bool = false,
    /// The cut wvars the goal holds unbound, and for a keyed goal its key
    /// and its wvars in key order; on `records`.
    cuts: []const u32 = &.{},
    key: []const u8 = &.{},
    order: []const u32 = &.{},
    /// The key a keyed goal is remembered under when it fails or runs out
    /// of proofs: a shared goal's adds the splits whose shares it holds
    /// (`sharedKey`), and is null when that cannot be told.
    memo_key: ?[]const u8 = null,
    /// Rules may close the goal. One only facts may close has not run out
    /// of proofs as the same goal closed by rules would.
    full: bool = false,
    /// `Prover.prune_floor` when the goal was entered, which the goal's
    /// own is merged into when the run leaves it.
    outer_floor: usize,
    stage: union(enum) {
        /// Nothing is tried yet.
        entered,
        /// The run went on with a remembered proof of the goal (W9).
        reused,
        replayed: Replay,
        expanded: Expansion,
    } = .entered,
};

/// The proofs a goal takes from its table in turn (`Prover.replayNext`).
const Replay = struct {
    table: Answers,
    /// The next answer to try.
    at: usize = 0,
    /// The table's wvars as the goal's, and the terms renamed so far;
    /// owned by the prover's allocator, as `failed` is.
    map: std.AutoHashMapUnmanaged(u32, ExprId) = .empty,
    memo: std.AutoHashMapUnmanaged(ExprId, ExprId) = .empty,
    /// The values of the answers whose continuation failed.
    failed: std.HashMapUnmanaged([]const ?ExprId, void, ValuesContext, std.hash_map.default_max_load_percentage) = .empty,
};

/// How far the ways of closing a goal are tried (`Prover.nextWay`): the
/// facts for the goal and its normal form, then its rules, when it holds
/// shares once for each value they are bound to. What it lists is on
/// `records`.
const Expansion = struct {
    frame: Frame,
    /// The goal's close marker, which ends the agenda of every step for it.
    close: Agenda,
    /// The goal on the path of the goals below it.
    path: PathCell,
    at: enum { start, cited, facts, gates, rules, shares } = .start,
    /// The goal and its normal form, which the facts meet, and the one of
    /// them the facts are being tried on.
    targets: [2]ExprId = undefined,
    target_count: usize = 0,
    target: usize = 0,
    /// The step a goal to plan takes.
    planned: ?*const Planned = null,
    /// The facts that might close the target, and the target's screen;
    /// null until the target's query is made.
    picks: ?term_index.Picks = null,
    screen: terms_mod.Screen = undefined,
    scratch: []u64 = &.{},
    shares: Shares = undefined,
    rules: RuleWalk = undefined,
    /// The way being tried, while `trying`: a fact or rule, what its
    /// target is matched against, and where the wvar log and `records`
    /// stood before the match in force.
    trying: bool = false,
    applier: Prover.Applier = undefined,
    against: Prover.Against = undefined,
    start: usize = undefined,
    records: ArenaAllocator.Mark = undefined,
    /// The next of the step's `Attempt.firsts` to put first.
    first: usize = 0,
    /// The path of the match in force (`Tally`).
    route: std.ArrayListUnmanaged(u32) = .empty,
    /// The goal took a case split, and is tried no other way.
    committed: bool = false,
};

/// The values the shares a goal holds are bound to in turn, for its rules
/// to see it with (`Prover.nextWay`).
const Shares = struct {
    held: []const u32,
    split: *const Split,
    /// What the other shares leave of the bag, the first value; the second
    /// is the whole bag (`Prover.wholeBag`).
    rest: ?ExprId,
    /// How many of the two values were tried.
    at: usize = 0,
    /// The wvar log's length before the shares took the value being
    /// tried.
    bound: ?usize = null,
};

/// How far the rules for a goal, or for the goal with its shares bound,
/// are tried (`Prover.nextRule`).
const RuleWalk = struct {
    /// The goal, its normal form and the unfoldings of the last.
    targets: []const ExprId,
    sort: ?[]const u8,
    any_safe: bool = false,
    /// The next of the rules for the goal's head to try as a case split.
    case_at: usize = 0,
    /// The unsafe alternatives, which are tried after the closers and safe
    /// rules, those whose premises the facts might close first.
    alts: std.ArrayListUnmanaged(Prover.Alt) = .empty,
    /// The target whose rules are being tried, its rule lists once made,
    /// and the list in turn.
    target: usize = 0,
    lists: ?[]Prover.Picked = null,
    list: usize = 0,
    /// `alts` are in order, and the next of them to try.
    sorted: bool = false,
    alt: usize = 0,
};

/// A goal's close marker the run went on from (`Prover.close`).
const Closed = struct {
    frame: *Frame,
    /// The goal's record when the marker was reached, which the goal's
    /// slot holds again when the run goes back (`Prover.remember`).
    record: *const Node,
    /// The signature of the proof when it constrained older wvars, on
    /// `records`; null for one that did not.
    sig: ?[]const u8,
};

/// A unifier the run went on with, where there may be others.
const Unifier = struct {
    of: Of,
    /// The agenda after it.
    next: ?*const Agenda,
    /// The unifiers tried so far, and the path of the last (`Tally`).
    tried: usize = 0,
    route: std.ArrayListUnmanaged(u32) = .empty,

    const Of = union(enum) {
        /// A binder value of a step to plan with the value its line writes.
        pin: *const Pin,
        /// A postponed conclusion node with its goal node (`Prover.check`).
        check: *const Check,
        /// The members of a split's shares that are no members of its bag
        /// as they stand, each with one (`Prover.placeStrays`).
        strays: struct { split: *const Split, list: []const ExprId },
    };
};

/// One enumeration by the matcher that the run can take up again where it
/// stopped. So no match stays on the call stack while the rest of the proof
/// runs, the matcher runs again, straight down the path of the match it
/// stopped at (`terms.Choices`), and goes on from there. Coming down the
/// path again costs time but no ticks: the search is charged for each match
/// once. An enumeration the matcher says stopped at its last match is not
/// made again (`Applier.last`).
const Tally = struct {
    /// The matches reported so far, the one the enumeration stopped at
    /// before among them.
    seen: usize,
    /// The work counters when the enumeration began.
    began: types.Ticks,
    route: terms_mod.Choices,

    pub const Error = ProveError;

    /// Take up an enumeration that has reported `tried` matches, the last
    /// with the path `kept` (`Prover.keepPath`); the run records its path
    /// on the prover's `trail`.
    fn after(prover: *Prover, tried: usize, kept: *const std.ArrayListUnmanaged(u32)) Tally {
        std.debug.assert(prover.trail.items.len == 0);
        return .{
            .seen = tried -| 1,
            .began = .now(),
            .route = .{
                .from = if (tried == 0) &.{} else kept.items,
                .reached = tried == 0,
                .trail = &prover.trail,
                .allocator = prover.allocator,
            },
        };
    }

    /// Count a match; true for the one the enumeration stopped at before,
    /// at the end of its path.
    fn passes(self: *Tally) bool {
        self.seen += 1;
        if (self.route.reached) return false;
        // The match was found, and charged, before.
        std.debug.assert(self.route.at == self.route.from.len);
        self.route.reached = true;
        self.began.restore();
        return true;
    }

    pub fn choices(self: *Tally) *terms_mod.Choices {
        return &self.route;
    }

    /// The tally as a unifier's sink: it stops at the first unifier not
    /// reported before.
    pub fn match(self: *Tally, _: []const ?ExprId) ProveError!bool {
        return !self.passes();
    }
};

/// A remembered proof (W9): `node` with its bindings resolved, holding the
/// wvars of the goal it proved (`positions`, in key order) and those the
/// proof itself minted or introduced (`internals`, oldest first). The
/// record nests `height` steps deep.
const Proved = struct {
    depth: usize,
    node: *const Node,
    height: usize,
    positions: []const u32,
    internals: []const Internal,
};

const Internal = struct {
    wvar: u32,
    /// For an eigenvariable, its introduction goal and the arguments it
    /// may not occur in, resolved.
    introduced_at: ?ExprId,
    fresh_in: ?[]const ExprId,
    name: bool,
};

const no_prune = std.math.maxInt(usize);

pub const Prover = struct {
    allocator: std.mem.Allocator,
    /// Owns what the run remembers: the memos, the answer tables and the
    /// naming pools.
    arena: std.mem.Allocator,
    /// The arena `arena` allocates from, for its extent
    /// (`types.SearchGuards.memory`).
    kept: *const ArenaAllocator,
    /// Owns the records of the steps being tried and the choices the run
    /// can go back to. Going back to a choice rewinds it to where the run
    /// went on from there (`retry`), so it holds only what the branch the
    /// run is on recorded. What outlives that is copied: a remembered
    /// proof to `arena`, an answer to its frame's `store`.
    records: ArenaAllocator,
    /// The path of the match an enumeration's run is on (`Tally`).
    trail: std.ArrayListUnmanaged(u32) = .empty,
    context: *const Context,
    terms: *Terms,
    wvars: *WVars,
    keys: *Keys,
    /// Names the theorem's variables, and the pool tokens close-out has
    /// taken as dummies (`poolVar`).
    theorem_vars: *NameExprMap,
    catalog: *const Catalog,
    /// The facts of the goal being worked on (`tryNext`).
    facts: *const FactSet,
    /// The facts of a goal that has none of its own: the pool's, and what
    /// forward rules derived from them.
    base: *const FactSet,
    seeder: ?Seeder = null,
    budget: ?*GlobalBudget,
    close_out: CloseOut,
    /// How deep one branch may nest and how much the run may hold before
    /// it stops (`GenerateOptions.guards`).
    guards: types.SearchGuards,
    /// The pass stopped a goal at depth 0 short of an unsafe rule. A pass that
    /// did not has searched all there is, and a deeper one would find nothing.
    /// A memo hit hides nothing here: a goal's deepest route through a pass is
    /// one deeper than through the pass before, so that route misses the memo
    /// and searches the goal's rules.
    depth_cut: bool = false,
    /// The limits on a passed cut are off (`relax`).
    relaxed: bool = false,
    /// Only the root goal takes rules other than closers: its premises are
    /// closed by facts and closers, a proof of one step (`exact?`).
    one_step: bool = false,
    /// Per goal not keyed: the greatest depth at which it has no proof.
    failed: std.AutoHashMapUnmanaged(ExprId, usize) = .empty,
    /// The same per key of a keyed goal.
    failed_open: std.StringHashMapUnmanaged(usize) = .empty,
    /// The same per shared key (`sharedKey`) of a goal holding shares.
    failed_shared: std.StringHashMapUnmanaged(usize) = .empty,
    /// Per goal not keyed: a proof, and the depth it was found at.
    proved: std.AutoHashMapUnmanaged(ExprId, Proved) = .empty,
    /// The same per key of a keyed goal.
    proved_open: std.StringHashMapUnmanaged(Proved) = .empty,
    /// Per key of a goal holding wvars (its shared key when it holds
    /// shares): all its proofs at one depth (`Answers`).
    answers_open: std.StringHashMapUnmanaged(Answers) = .empty,
    answers_shared: std.StringHashMapUnmanaged(Answers) = .empty,
    /// Each sort's naming pool (`pool`).
    pools: std.StringHashMapUnmanaged([]const PoolName) = .empty,
    /// The innermost split whose premises are being proved.
    splits: ?*const Split = null,
    /// The innermost choice the run can go back to (`search`).
    choices: ?*Choice = null,
    next_frame: u32 = 0,
    /// The root goal's slot during `solve`.
    root: ?*const ?*const Node = null,
    /// What the line being proved says of the root goal's proof.
    plan: ?*const Plan = null,
    /// The lowest path level a pruned path repeat has hit in the current
    /// goal's search so far. A goal that repeats itself or a goal below it
    /// is pruned without loss: a proof of a goal that uses the goal again
    /// contains a smaller proof of it. Only a repeat of a goal above makes
    /// a failure depend on the path, and then it is not memoized.
    prune_floor: usize = no_prune,
    stats: Stats = .{},
    /// The copies made of each fact that leaves binders open, by the
    /// fact's statement.
    copies: std.AutoHashMapUnmanaged(ExprId, std.ArrayListUnmanaged(Copy)) = .empty,
    /// Per bridge rule and fact set: whether some fact might close each of
    /// the rule's premises, its binders all open (`bridgeMayClose`).
    bridge_open: std.AutoHashMapUnmanaged(BridgeKey, bool) = .empty,
    /// How the proofs collected fill the holes of the plan (`fillKey`).
    fills: std.StringHashMapUnmanaged(void) = .empty,
    /// `sameStatement`'s scratch.
    same_names: Terms.SameNames = .{},

    /// Whether `expr` is an unbound wvar a closure may fix; it goes to
    /// `out`.
    fn unknown(self: *Prover, expr: ExprId, out: ?*std.ArrayListUnmanaged(u32)) Error!bool {
        const idx = self.wvars.of(self.wvars.resolve(expr)) orelse return false;
        if (self.wvars.isEigen(idx)) return false;
        if (out) |list| try list.append(self.allocator, idx);
        return true;
    }

    /// Whether `expr` states nothing, so that every fact fits it: an
    /// unknown, or an `@auto judgement` whose statement arguments are
    /// unknowns, whatever its context. The unknowns go to `out`.
    fn statesNothing(self: *Prover, expr: ExprId, out: ?*std.ArrayListUnmanaged(u32)) Error!bool {
        if (try self.unknown(expr, out)) return true;
        const app = switch (self.terms.theorem.interner.node(self.wvars.resolve(expr)).*) {
            .app => |app| app,
            else => return false,
        };
        const stated = self.catalog.auto_rules.statementArgs(app.term_id) orelse return false;
        for (app.args, 0..) |arg, idx| {
            if (idx >= 64 or (stated >> @intCast(idx)) & 1 == 0) continue;
            if (!try self.unknown(arg, out)) return false;
        }
        return true;
    }

    /// The same of a premise `template` under a match's `bindings`.
    fn premiseStatesNothing(self: *Prover, template: TemplateExpr, bindings: []const ?ExprId) Error!bool {
        const app = switch (template) {
            .binder => |idx| return if (bindings[idx]) |value| self.statesNothing(value, null) else true,
            .app => |app| app,
        };
        const stated = self.catalog.auto_rules.statementArgs(app.term_id) orelse return false;
        for (app.args, 0..) |arg, idx| {
            if (idx >= 64 or (stated >> @intCast(idx)) & 1 == 0) continue;
            switch (arg) {
                .app => return false,
                .binder => |binder| if (bindings[binder]) |value| {
                    if (!try self.unknown(value, null)) return false;
                },
            }
        }
        return true;
    }

    /// Lift the limits on a passed cut for the rest of the run, and forget
    /// what the search under them remembered.
    pub fn relax(self: *Prover) void {
        self.relaxed = true;
        self.forget();
    }

    /// Forget what the search remembered: it holds only under the limits
    /// in force when it was found.
    pub fn forget(self: *Prover) void {
        self.failed.clearRetainingCapacity();
        self.failed_open.clearRetainingCapacity();
        self.failed_shared.clearRetainingCapacity();
        self.proved.clearRetainingCapacity();
        self.proved_open.clearRetainingCapacity();
        self.answers_open.clearRetainingCapacity();
        self.answers_shared.clearRetainingCapacity();
    }

    pub fn deinit(self: *Prover) void {
        self.failed.deinit(self.allocator);
        self.failed_open.deinit(self.allocator);
        self.failed_shared.deinit(self.allocator);
        self.proved.deinit(self.allocator);
        self.proved_open.deinit(self.allocator);
        self.answers_open.deinit(self.allocator);
        self.answers_shared.deinit(self.allocator);
        self.pools.deinit(self.allocator);
        self.bridge_open.deinit(self.allocator);
        self.fills.deinit(self.allocator);
        self.same_names.deinit(self.allocator);
        self.records.deinit();
        self.trail.deinit(self.allocator);
        self.* = undefined;
    }

    /// Search for a proof of the canonical `goal` within `depth` unsafe
    /// steps per branch; true once the close-out accepted one.
    pub fn solve(self: *Prover, goal: ExprId, depth: usize) Error!bool {
        var root: ?*const Node = null;
        self.root = &root;
        self.depth_cut = false;
        defer self.root = null;
        const agenda = Agenda{
            .item = .{ .goal = .{
                .expr = goal,
                .depth = depth,
                .slot = &root,
                .path = null,
                .plan = planOf(self.plan),
                .hole = holeOf(self.plan),
            } },
            .next = null,
        };
        return self.search(&agenda);
    }

    /// `plan` as a goal carries it.
    fn planOf(plan: ?*const Plan) ?*const Plan {
        const at = plan orelse return null;
        return if (at.* == .hole) null else at;
    }

    fn holeOf(plan: ?*const Plan) ?*const Plan {
        const at = plan orelse return null;
        return if (at.* == .hole) at else null;
    }

    /// Run `agenda` until the close-out accepts a proof or no choice is
    /// left. The run takes one cell after another (`advance`). A cell that
    /// can go on in several ways leaves a choice (`Choice`), and a branch
    /// that fails goes back to the innermost one, which undoes what
    /// followed it and goes on in its next way (`retry`). So the search is
    /// a loop, and what a branch has open is on the heap. A branch that
    /// comes to a term the core does not read (`Terms.Error`), as when the
    /// context outgrows a bag, fails there, and so does a choice whose next
    /// way comes to one.
    fn search(self: *Prover, agenda: *const Agenda) Error!bool {
        std.debug.assert(self.choices == null);
        const start = self.wvars.mark();
        const records = self.records.mark();
        const splits = self.splits;
        defer {
            while (self.choices != null) self.pop();
            self.wvars.rollback(start);
            self.records.rewind(records);
            self.splits = splits;
        }
        var move: Move = .{ .on = agenda };
        while (true) {
            // The choices left when the move comes to such a term.
            var back = self.choices;
            const made = switch (move) {
                .on => |cells| self.advance(cells),
                .failed => retried: {
                    const choice = back orelse return false;
                    back = choice.below;
                    break :retried self.retry(choice);
                },
                .proved => return true,
            };
            move = made catch |err| switch (err) {
                error.Unsupported => unread: {
                    while (self.choices != back) self.pop();
                    break :unread .failed;
                },
                else => |e| return e,
            };
        }
    }

    /// Take the first cell of `agenda`. What a cell binds stays in force
    /// for the cells after it; going back to a choice undoes it.
    fn advance(self: *Prover, agenda: ?*const Agenda) Error!Move {
        const cell = agenda orelse return self.finish();
        const held = switch (cell.item) {
            .goal => |goal| return self.enter(goal, cell.next),
            .settle => |split| return self.settle(split, cell.next),
            .cases => |step| return self.takeCases(step, cell.next),
            .check => |made| return self.unifyFirst(.{ .check = made }, cell.next),
            .pin => |pin| return self.unifyFirst(.{ .pin = pin }, cell.next),
            .close => |frame| return self.close(frame, cell.next),
            .abstract => |made| try self.abstractTarget(made),
            .recover => |reads| try self.readBack(reads),
            .free => |frees| try self.keptFree(frees),
            .ready => |ready| try self.inputsFixed(ready.abstract.abstraction.decl, ready.abstract.values, ready.rest),
        };
        return if (held) .{ .on = cell.next } else .failed;
    }

    /// The agenda is empty: every goal is proved.
    fn finish(self: *Prover) Error!Move {
        switch (try self.close_out.tryFn(self.close_out.ctx, self.root.?.*.?)) {
            .accepted => return .proved,
            .rejected => {},
            .collected => {
                self.stats.collected += 1;
                // The choices made since the last hole was filled give the
                // proof again, with other bindings in the line's own steps.
                if (self.plan != null) {
                    const fill = (try self.fillKey()).?;
                    try self.fills.put(self.allocator, try self.arena.dupe(u8, fill), {});
                    while (filledBy(self.choices.?) == null) self.pop();
                }
            },
        }
        self.stats.rejects += 1;
        return .failed;
    }

    /// Go on with `next` after a proof of `goal`, unless that fills the last
    /// hole of the plan and a proof with the holes filled so was collected.
    fn proceed(self: *Prover, goal: Goal, next: ?*const Agenda) Error!Move {
        if (goal.hole != null and self.fills.count() != 0) {
            if (try self.fillKey()) |fill| if (self.fills.contains(fill)) {
                // It is no failure of the goal's proof, whose others may
                // fill the hole in another way.
                self.stats.collected += 1;
                self.stats.rejects += 1;
                return .failed;
            };
        }
        return .{ .on = next };
    }

    const Fill = struct { hole: *const Plan, node: *const Node };

    /// The hole that was filled when the run went on from `choice`.
    fn filledBy(choice: *const Choice) ?Fill {
        switch (choice.what) {
            .close => |closed| if (closed.frame.goal.hole) |hole| return .{ .hole = hole, .node = closed.record },
            .goal => |solving| if (solving.goal.hole) |hole| switch (solving.stage) {
                // Proved from memory: it has no close marker.
                .reused, .replayed => return .{ .hole = hole, .node = solving.goal.slot.*.? },
                .entered, .expanded => {},
            },
            .unifier => {},
        }
        return null;
    }

    /// The rules and references the plan's holes are filled with, on
    /// `records`; null while one is open.
    fn fillKey(self: *Prover) Error!?[]const u8 {
        const allocator = self.records.allocator();
        var filled: std.ArrayListUnmanaged(Fill) = .empty;
        var at = self.choices;
        while (at) |choice| : (at = choice.below) {
            if (filledBy(choice)) |fill| try filled.append(allocator, fill);
        }
        if (filled.items.len != holeCount(self.plan.?)) return null;
        std.mem.sort(Fill, filled.items, {}, struct {
            fn before(_: void, a: Fill, b: Fill) bool {
                return @intFromPtr(a.hole) < @intFromPtr(b.hole);
            }
        }.before);
        var key: std.ArrayListUnmanaged(u8) = .empty;
        for (filled.items) |fill| try writeSteps(allocator, fill.node, &key);
        return key.items;
    }

    fn holeCount(plan: *const Plan) usize {
        switch (plan.*) {
            .hole => return 1,
            .fact => return 0,
            .step => |step| {
                var count: usize = 0;
                for (step.premises) |*premise| count += holeCount(premise);
                return count;
            },
        }
    }

    fn writeSteps(allocator: std.mem.Allocator, node: *const Node, out: *std.ArrayListUnmanaged(u8)) Error!void {
        switch (node.step) {
            .ref => |ref| switch (ref) {
                .hyp => |hyp| try out.print(allocator, "#{d},", .{hyp.index}),
                .line => |line| try out.print(allocator, "{s},", .{line.label}),
                // The recipe of a derived fact.
                .application => |recipe| try out.print(allocator, "@{x},", .{@intFromPtr(recipe.refs.ptr)}),
            },
            .rule => |rule| {
                try out.print(allocator, "{d}(", .{rule.rule_id});
                for (node.children) |child| try writeSteps(allocator, child.?, out);
                try out.append(allocator, ')');
            },
        }
    }

    /// What followed `choice`, the innermost, failed: undo it and go on
    /// in the choice's next way, or fail the choice in turn.
    fn retry(self: *Prover, choice: *Choice) Error!Move {
        self.wvars.rollback(choice.mark);
        self.records.rewind(choice.records);
        self.splits = choice.splits;
        switch (choice.what) {
            .goal => |solving| switch (solving.stage) {
                .entered => unreachable,
                // As for the W5 prune: the proof bound nothing older, so no
                // other proof can help the continuation.
                .reused => return if (self.stats.rejects == choice.rejects) self.fail() else self.begin(solving),
                .replayed => |*replay| {
                    // As the search did (W5 dedupe): an answer binding as
                    // an earlier one did whose continuation failed fails
                    // the same way.
                    if (self.stats.rejects == choice.rejects) {
                        try replay.failed.put(self.allocator, replay.table.answers[replay.at - 1].values, {});
                    }
                    return self.replayNext(solving);
                },
                .expanded => return self.tryNext(solving),
            },
            .close => |closed| {
                self.pop();
                closed.frame.goal.slot.* = closed.record;
                // A rejected close-out may hinge on more than bindings (how
                // many eigenvariables need names), so it neither cuts nor
                // counts as seen.
                if (self.stats.rejects != choice.rejects) return .failed;
                const sig = closed.sig orelse return self.cutTo(closed.frame.id);
                const owned = try self.allocator.dupe(u8, sig);
                errdefer self.allocator.free(owned);
                try closed.frame.seen.put(self.allocator, owned, {});
                return .failed;
            },
            .unifier => return self.unifyNext(choice),
        }
    }

    /// Leave a choice for the run to go back to, innermost.
    fn push(self: *Prover, what: Choice.What) Error!*Choice {
        const choice = try self.records.allocator().create(Choice);
        choice.* = .{ .below = self.choices, .what = what };
        self.hold(choice);
        self.choices = choice;
        return choice;
    }

    /// The run goes on from `choice`: going back to it restores what
    /// stands now. A choice is held each time the run takes a new way from
    /// it, and has nothing to restore before the first: so what is
    /// recorded for the choice itself is never rewound with what follows
    /// it.
    fn hold(self: *Prover, choice: *Choice) void {
        choice.mark = self.wvars.mark();
        choice.records = self.records.mark();
        choice.splits = self.splits;
        choice.rejects = self.stats.rejects;
    }

    /// Drop the innermost choice. What the run bound and recorded since
    /// is left for the choice it goes back to, which undoes it.
    fn pop(self: *Prover) void {
        const top = self.choices.?;
        self.choices = top.below;
        const solving = switch (top.what) {
            .goal => |solving| solving,
            .close => return,
            .unifier => |*unifier| return unifier.route.deinit(self.allocator),
        };
        switch (solving.stage) {
            .entered, .reused => {},
            .replayed => |*replay| {
                replay.map.deinit(self.allocator);
                replay.memo.deinit(self.allocator);
                replay.failed.deinit(self.allocator);
            },
            .expanded => |*expansion| {
                const frame = &expansion.frame;
                var it = frame.seen.keyIterator();
                while (it.next()) |sig| self.allocator.free(sig.*);
                frame.seen.deinit(self.allocator);
                frame.answers.deinit(self.allocator);
                if (frame.store) |store| self.dropStore(store);
                expansion.route.deinit(self.allocator);
            },
        }
        self.prune_floor = @min(solving.outer_floor, self.prune_floor);
    }

    /// The innermost choice has no way left.
    fn fail(self: *Prover) Move {
        self.pop();
        return .failed;
    }

    /// The continuation of the goal of frame `id` failed after a proof of
    /// it that bound nothing older (the W5 prune): its other alternatives
    /// are skipped, with every choice made since it was entered. A goal
    /// cut short has not run out of proofs, so nothing is remembered of it
    /// or of the goals entered under it.
    fn cutTo(self: *Prover, id: u32) Move {
        while (true) {
            const found = switch (self.choices.?.what) {
                .goal => |solving| solving.stage == .expanded and solving.stage.expanded.frame.id == id,
                .close, .unifier => false,
            };
            self.pop();
            if (found) return .failed;
        }
    }

    /// Enter the goal `raw`, with `next` the agenda after it: fail it from
    /// memory, go on with a proof the run remembers (W9), or start on its
    /// proofs (`begin`). A goal to plan is proved as its line says
    /// (`Goal.plan`): no memo is read or written.
    fn enter(self: *Prover, raw: Goal, next: ?*const Agenda) Error!Move {
        if (self.budget) |budget| try budget.check();
        if (levelBelow(raw.path) > self.guards.nesting) return error.SearchNestingExhausted;
        if (self.records.extent() + self.kept.extent() > self.guards.memory) return error.SearchMemoryExhausted;
        const allocator = self.records.allocator();
        const solving = try allocator.create(Solving);
        solving.* = .{
            .choice = .{ .below = self.choices, .what = .{ .goal = solving } },
            .goal = raw,
            .next = next,
            .outer_floor = if (raw.plan == null) self.prune_floor else no_prune,
        };
        if (raw.plan == null) self.prune_floor = no_prune;
        self.choices = &solving.choice;
        const goal = &solving.goal;
        goal.expr = try self.terms.resolveGoal(raw.expr);
        if (goal.plan != null) return self.expand(solving);
        const holds = try self.wvars.holdsWVar(goal.expr);
        solving.keyed = holds;
        if (holds) {
            var cuts = std.ArrayListUnmanaged(u32).empty;
            try self.wvars.collectUnbound(allocator, goal.expr, &cuts);
            var kept: usize = 0;
            for (cuts.items) |idx| {
                if (try self.splitOf(self.splits, idx) != null) solving.shared = true;
                if (!self.wvars.vars.items[idx].cut) continue;
                cuts.items[kept] = idx;
                kept += 1;
            }
            solving.cuts = cuts.items[0..kept];
        }
        const known = if (!solving.keyed) known: {
            if (self.failed.get(goal.expr)) |failed_at| {
                if (failed_at >= goal.depth) return self.fail();
            }
            break :known self.proved.get(goal.expr);
        } else known: {
            solving.key = try allocator.dupe(u8, try self.keys.key(goal.expr));
            solving.order = try allocator.dupe(u32, self.keys.order.items);
            solving.memo_key = if (solving.shared) try self.sharedKey(solving.key, solving.order) else solving.key;
            const failures = if (solving.shared) &self.failed_shared else &self.failed_open;
            if (solving.memo_key) |at| if (failures.get(at)) |failed_at| {
                if (failed_at >= goal.depth) return self.fail();
            };
            break :known self.proved_open.get(solving.key);
        };
        if (known) |proof| if (proof.depth <= goal.depth) {
            // The proof nests as deep here as its search would.
            if (levelBelow(goal.path) + proof.height - 1 > self.guards.nesting) return error.SearchNestingExhausted;
            const choice = &solving.choice;
            self.hold(choice);
            if (try self.reuse(proof, solving.order)) |node| {
                goal.slot.* = node;
                solving.stage = .reused;
                return self.proceed(goal.*, next);
            }
            self.wvars.rollback(choice.mark);
            self.records.rewind(choice.records);
        };
        return self.begin(solving);
    }

    /// Start on the proofs of `solving`'s goal: those its table holds
    /// (`Answers`), or a search for them.
    fn begin(self: *Prover, solving: *Solving) Error!Move {
        const goal = solving.goal;
        if (self.repeats(goal.path, goal.expr)) return self.fail();
        solving.full = goal.bridged == null and goal.pass.len == 0 and goal.read.len == 0 and !goal.at_once and !self.closersOnly(goal);
        const tables = if (solving.shared) &self.answers_shared else &self.answers_open;
        if (solving.memo_key) |at| if (solving.full) if (tables.get(at)) |table| if (table.depth == goal.depth) {
            solving.stage = .{ .replayed = .{ .table = table } };
            const replay = &solving.stage.replayed;
            for (table.positions, solving.order) |old, new| {
                try replay.map.put(self.allocator, old, self.wvars.vars.items[new].expr);
            }
            return self.replayNext(solving);
        };
        return self.expand(solving);
    }

    /// Start on the ways of closing `solving`'s goal (`tryNext`).
    fn expand(self: *Prover, solving: *Solving) Error!Move {
        const inherited = solving.goal.facts orelse self.base;
        solving.goal.facts = if (self.seeder) |seeder|
            try seeder.func(seeder.ctx, solving.goal.expr, inherited)
        else
            inherited;
        const goal = solving.goal;
        self.stats.nodes += 1;
        solving.stage = .{ .expanded = .{
            .frame = .{
                .id = self.next_frame,
                .goal = goal,
                .keyed = solving.keyed,
                .mark = self.wvars.mark(),
                .wvars = self.wvars.count(),
                .eigens = self.wvars.eigen_count,
                .cuts = solving.cuts,
                .key = solving.key,
                .order = solving.order,
            },
            .close = undefined,
            .path = .{
                .expr = goal.expr,
                .level = levelBelow(goal.path),
                .next = goal.path,
            },
        } };
        self.next_frame += 1;
        const expansion = &solving.stage.expanded;
        expansion.close = .{ .item = .{ .close = &expansion.frame }, .next = solving.next };
        return self.tryNext(solving);
    }

    /// No way of closing `solving`'s goal is left: remember what that
    /// says of the goal, and fail it.
    fn giveUp(self: *Prover, solving: *Solving) Error!Move {
        const goal = solving.goal;
        const expansion = &solving.stage.expanded;
        const frame = &expansion.frame;
        // Nothing is remembered of a goal proved to plan, and a repeat of
        // a goal above made the failure depend on the path (`prune_floor`).
        if (goal.plan != null or !solving.full or self.prune_floor < expansion.path.level) return self.fail();
        // Elsewhere the goal may split on facts of its own.
        if (goal.case_facts != null) return self.fail();
        if (frame.reached) {
            // The goal ran out of proofs after all of them: they are all it
            // has at its depth.
            const at = solving.memo_key orelse return self.fail();
            if (!frame.tabulable) return self.fail();
            const tables = if (solving.shared) &self.answers_shared else &self.answers_open;
            const gop = try tables.getOrPut(self.allocator, at);
            if (gop.found_existing and gop.value_ptr.depth == goal.depth) return self.fail();
            if (!gop.found_existing) gop.key_ptr.* = try self.arena.dupe(u8, at);
            gop.value_ptr.* = .{
                .depth = goal.depth,
                .positions = try self.arena.dupe(u32, solving.order),
                .answers = try self.keepAnswers(frame.answers.items),
            };
            return self.fail();
        }
        if (!solving.keyed or solving.memo_key != null) {
            // Every binding made below is undone, so the key is the
            // entry's again.
            const failed_at = if (!solving.keyed) blk: {
                const gop = try self.failed.getOrPut(self.allocator, goal.expr);
                if (!gop.found_existing) gop.value_ptr.* = 0;
                break :blk gop.value_ptr;
            } else blk: {
                const failures = if (solving.shared) &self.failed_shared else &self.failed_open;
                const gop = try failures.getOrPut(self.allocator, solving.memo_key.?);
                if (!gop.found_existing) {
                    gop.key_ptr.* = try self.arena.dupe(u8, gop.key_ptr.*);
                    gop.value_ptr.* = 0;
                }
                break :blk gop.value_ptr;
            };
            failed_at.* = @max(failed_at.*, goal.depth);
        }
        return self.fail();
    }

    /// Go on with the next proof `solving`'s goal takes from its table, as
    /// its search would: the proof binds the goal's wvars as it bound the
    /// original's, then the rest of the agenda runs.
    fn replayNext(self: *Prover, solving: *Solving) Error!Move {
        const replay = &solving.stage.replayed;
        const choice = &solving.choice;
        while (replay.at < replay.table.answers.len) {
            const answer = replay.table.answers[replay.at];
            replay.at += 1;
            if (replay.failed.contains(answer.values)) continue;
            // The proof nests as deep here as its search would.
            if (levelBelow(solving.goal.path) + answer.height - 1 > self.guards.nesting) return error.SearchNestingExhausted;
            self.hold(choice);
            const bound = for (answer.values, solving.order) |value, idx| {
                const made = value orelse continue;
                if (self.wvars.vars.items[idx].value != null) break false;
                if (!try self.wvars.bind(idx, try self.rename(made, &replay.map, &replay.memo))) break false;
            } else true;
            if (!bound) {
                self.wvars.rollback(choice.mark);
                self.records.rewind(choice.records);
                continue;
            }
            solving.goal.slot.* = try self.renameNode(answer.node, &replay.map, &replay.memo);
            return self.proceed(solving.goal, solving.next);
        }
        return self.fail();
    }

    /// The run has reached the close marker of `frame`'s goal: the goal is
    /// proved, and the run goes on with `next`, unless the proof leaves
    /// the older wvars as an earlier one did whose continuation failed.
    fn close(self: *Prover, frame: *Frame, next: ?*const Agenda) Error!Move {
        frame.reached = true;
        // Nothing is remembered of a goal proved to plan.
        if (frame.goal.plan != null) return .{ .on = next };
        // Bars do not count: a proof that only barred older
        // eigenvariables is reused with its bars (`reuse`).
        const constrained = self.wvars.constrainedOlderSince(frame.mark, frame.wvars);
        const record = frame.goal.slot.*.?;
        // Such a proof is reused whole, and cuts the goal's others.
        if (!constrained) frame.tabulable = false;
        if (!constrained) try self.remember(frame);
        // A proof that left the older wvars as an earlier one did,
        // whose continuation failed, fails the same way (W5 dedupe).
        // Its goal's table keeps it all the same (`replayNext`).
        var sig: ?[]const u8 = null;
        if (constrained) {
            var bytes = std.ArrayListUnmanaged(u8).empty;
            defer bytes.deinit(self.allocator);
            try self.wvars.signature(self.allocator, frame.mark, frame.wvars, frame.eigens, &bytes);
            if (frame.tabulable) try self.noteAnswer(frame);
            if (frame.seen.contains(bytes.items)) return .failed;
            sig = try self.records.allocator().dupe(u8, bytes.items);
        }
        _ = try self.push(.{ .close = .{ .frame = frame, .record = record, .sig = sig } });
        return self.proceed(frame.goal, next);
    }

    /// Add the proof of `frame`'s goal just reached to its answers, or mark
    /// the goal untabulable when the proof did more to the older wvars than
    /// bind the goal's to terms over its others still unbound.
    fn noteAnswer(self: *Prover, frame: *Frame) Error!void {
        frame.tabulable = false;
        if (!frame.keyed) return;
        var kept: usize = 0;
        for (self.wvars.log.items[frame.mark..]) |entry| switch (entry) {
            .bound => |idx| if (idx < frame.wvars and std.mem.indexOfScalar(u32, frame.order, idx) == null) return,
            .narrowed => |old| if (old.wvar < frame.wvars) return,
            .barred => |old| if (old.wvar < frame.wvars) return,
            .named => return,
            .kept => kept += 1,
            .introduced => {},
        };
        var held = std.ArrayListUnmanaged(u32).empty;
        defer held.deinit(self.allocator);
        // A name the proof keeps out of an older wvar.
        for (self.wvars.kept.items[self.wvars.kept.items.len - kept ..]) |name| {
            for (name.exprs) |expr| try self.wvars.collectUnbound(self.allocator, expr, &held);
        }
        for (held.items) |idx| if (idx < frame.wvars) return;
        held.clearRetainingCapacity();
        if (frame.store == null) {
            const made = try self.allocator.create(ArenaAllocator);
            made.* = ArenaAllocator.init(self.allocator);
            frame.store = made;
        }
        const store = frame.store.?.allocator();
        const values = try store.alloc(?ExprId, frame.order.len);
        for (frame.order, values) |idx, *out| {
            const value = self.wvars.vars.items[idx].value orelse {
                out.* = null;
                continue;
            };
            out.* = try self.wvars.deref(value, null);
            try self.wvars.collectUnbound(self.allocator, out.*.?, &held);
        }
        var height: usize = 0;
        const node = try self.resolveNode(store, false, frame.goal.slot.*.?, &held, &height);
        for (held.items) |idx| {
            if (std.mem.indexOfScalar(u32, frame.order, idx) == null) return;
        }
        try frame.answers.append(self.allocator, .{ .node = node, .height = height, .values = values });
        frame.tabulable = true;
    }

    /// Remember the proof of `frame`'s goal just reached (W9), unless one at
    /// the same or a smaller depth is known. When what is remembered holds
    /// no wvar, the goal's slot takes it for the goal's record, so a proof
    /// the goal is part of is remembered without another copy of it; going
    /// back through the goal's close marker undoes that (`Closed.record`).
    fn remember(self: *Prover, frame: *const Frame) Error!void {
        const depth = frame.goal.depth;
        if (!frame.keyed) {
            if (self.proved.get(frame.goal.expr)) |known| if (known.depth <= depth) return;
        } else if (self.proved_open.get(frame.key)) |known| if (known.depth <= depth) return;

        var leftovers = std.ArrayListUnmanaged(u32).empty;
        defer leftovers.deinit(self.allocator);
        var height: usize = 0;
        const node = try self.resolveNode(self.arena, true, frame.goal.slot.*.?, &leftovers, &height);
        if (node.kept != 0) frame.goal.slot.* = node;
        std.mem.sort(u32, leftovers.items, {}, std.sort.asc(u32));
        var internals = std.ArrayListUnmanaged(Internal).empty;
        for (leftovers.items) |idx| {
            if (idx < frame.wvars) {
                // An older wvar the goal does not hold: nothing to map it to.
                if (std.mem.indexOfScalar(u32, frame.order, idx) == null) return;
                continue;
            }
            const wvar = self.wvars.vars.items[idx];
            var fresh_in: ?[]const ExprId = null;
            if (wvar.fresh_in) |exprs| {
                const resolved = try self.arena.alloc(ExprId, exprs.len);
                for (resolved, exprs) |*out, expr| out.* = try self.wvars.deref(expr, null);
                fresh_in = resolved;
            }
            try internals.append(self.arena, .{
                .wvar = idx,
                .introduced_at = if (wvar.introduced_at) |goal| try self.wvars.deref(goal, null) else null,
                .fresh_in = fresh_in,
                .name = wvar.name,
            });
        }
        const proof = Proved{
            .depth = depth,
            .node = node,
            .height = height,
            .positions = try self.arena.dupe(u32, frame.order),
            .internals = internals.items,
        };
        if (!frame.keyed) {
            try self.proved.put(self.allocator, frame.goal.expr, proof);
        } else {
            const gop = try self.proved_open.getOrPut(self.allocator, frame.key);
            if (!gop.found_existing) gop.key_ptr.* = try self.arena.dupe(u8, frame.key);
            gop.value_ptr.* = proof;
        }
    }

    /// A copy of `node` on `allocator`, the run's arena when `lasting`,
    /// with every binding resolved; the unbound wvars it holds go to
    /// `leftovers`, and how many steps deep it nests to `height`. What is
    /// kept of it already is not copied (`Node.kept`), and what a lasting
    /// copy holds with no wvar is kept from now on.
    fn resolveNode(
        self: *Prover,
        allocator: std.mem.Allocator,
        lasting: bool,
        node: *const Node,
        leftovers: *std.ArrayListUnmanaged(u32),
        height: *usize,
    ) Error!*const Node {
        if (node.kept != 0) {
            height.* = node.kept;
            return node;
        }
        const copy = try allocator.create(Node);
        const children = try allocator.alloc(?*const Node, node.children.len);
        var below: usize = 0;
        var keep = lasting;
        for (children, node.children) |*out, child| {
            var under: usize = 0;
            out.* = try self.resolveNode(allocator, lasting, child.?, leftovers, &under);
            below = @max(below, under);
            if (out.*.?.kept == 0) keep = false;
        }
        height.* = below + 1;
        copy.* = .{ .step = node.step, .children = children };
        switch (node.step) {
            .ref => {},
            .rule => |step| {
                const bindings = try allocator.alloc(ExprId, step.bindings.len);
                for (bindings, step.bindings) |*out, value| {
                    out.* = try self.wvars.deref(value, null);
                    if (!try self.wvars.holdsWVar(out.*)) continue;
                    keep = false;
                    try self.wvars.collectUnbound(self.allocator, out.*, leftovers);
                }
                copy.step = .{ .rule = .{ .rule_id = step.rule_id, .bindings = bindings } };
            },
        }
        if (keep) copy.kept = height.*;
        return copy;
    }

    fn dropStore(self: *Prover, store: *ArenaAllocator) void {
        store.deinit();
        self.allocator.destroy(store);
    }

    /// A copy of a goal's `answers` for its table, which lives for the run.
    fn keepAnswers(self: *Prover, answers: []const Answer) Error![]const Answer {
        const kept = try self.arena.alloc(Answer, answers.len);
        for (kept, answers) |*out, answer| out.* = .{
            .node = try self.keepNode(answer.node),
            .height = answer.height,
            .values = try self.arena.dupe(?ExprId, answer.values),
        };
        return kept;
    }

    /// A copy of an answer's record `node`, whose bindings are resolved,
    /// on the run's arena, kept as `resolveNode` keeps a lasting copy.
    fn keepNode(self: *Prover, node: *const Node) Error!*const Node {
        if (node.kept != 0) return node;
        const copy = try self.arena.create(Node);
        const children = try self.arena.alloc(?*const Node, node.children.len);
        var below: usize = 0;
        var keep = true;
        for (children, node.children) |*out, child| {
            out.* = try self.keepNode(child.?);
            below = @max(below, out.*.?.kept);
            if (out.*.?.kept == 0) keep = false;
        }
        copy.* = .{ .step = node.step, .children = children };
        switch (node.step) {
            .ref => {},
            .rule => |step| {
                for (step.bindings) |value| {
                    if (try self.wvars.holdsWVar(value)) keep = false;
                }
                copy.step = .{ .rule = .{
                    .rule_id = step.rule_id,
                    .bindings = try self.arena.dupe(ExprId, step.bindings),
                } };
            },
        }
        if (keep) copy.kept = below + 1;
        return copy;
    }

    /// `proof` for the goal whose wvars in key order are `order`: its goal's
    /// wvars replaced by those, and its own by fresh ones minted or
    /// introduced now, so each is younger than every wvar the goal holds.
    /// The goal's eigenvariables are barred as the proof's steps barred the
    /// original's (`freshBound`); null when one now occurs where it is
    /// barred.
    fn reuse(self: *Prover, proof: Proved, order: []const u32) Error!?*const Node {
        if (proof.positions.len == 0 and proof.internals.len == 0) return proof.node;
        var map = std.AutoHashMapUnmanaged(u32, ExprId).empty;
        defer map.deinit(self.allocator);
        for (proof.positions, order) |old, new| try map.put(self.allocator, old, self.wvars.vars.items[new].expr);
        for (proof.internals) |internal| {
            const wvar = self.wvars.vars.items[internal.wvar];
            const fresh = if (internal.name)
                try self.wvars.introduceName(wvar.sort_name, null)
            else if (internal.introduced_at) |at|
                try self.wvars.introduce(wvar.sort_name, at, null)
            else if (wvar.hole)
                try self.wvars.mintHole(wvar.sort_name, wvar.capture)
            else
                try self.wvars.mint(wvar.sort_name, wvar.capture, wvar.cut);
            try map.put(self.allocator, internal.wvar, fresh);
        }
        var memo = std.AutoHashMapUnmanaged(ExprId, ExprId).empty;
        defer memo.deinit(self.allocator);
        // An introduction goal may hold eigenvariables introduced after it
        // (an unfolding holds all its dummies), so it is renamed once every
        // copy exists.
        for (proof.internals) |internal| {
            const at = internal.introduced_at orelse continue;
            const copy = &self.wvars.vars.items[self.wvars.of(map.get(internal.wvar).?).?];
            copy.introduced_at = try self.rename(at, &map, &memo);
            // The copy keeps the list after the rollback (`WVars.arena`).
            copy.fresh_in = if (internal.fresh_in) |exprs| blk: {
                const renamed = try self.wvars.arena.alloc(ExprId, exprs.len);
                for (renamed, exprs) |*out, expr| out.* = try self.rename(expr, &map, &memo);
                break :blk renamed;
            } else null;
        }
        const node = try self.renameNode(proof.node, &map, &memo);
        return if (try self.rebar(node, order)) node else null;
    }

    /// Bar each eigenvariable of `order` that a bound binder of a step of
    /// `node`'s proof holds, and keep each variable one is out of the
    /// step's other arguments, as `freshBound` did when the step was made.
    fn rebar(self: *Prover, node: *const Node, order: []const u32) Error!bool {
        // No eigenvariable is in it.
        if (node.kept != 0) return true;
        switch (node.step) {
            .ref => {},
            .rule => |step| {
                const args = self.context.env.rules.items[step.rule_id].args;
                for (args, step.bindings, 0..) |arg, value, idx| {
                    if (!arg.bound) continue;
                    const at = self.wvars.resolve(value);
                    const wvar = self.wvars.of(at) orelse {
                        if (self.wvars.isBound(at)) try self.keepNameOut(step.rule_id, args, step.bindings, idx, at);
                        continue;
                    };
                    if (!self.wvars.isEigen(wvar) or std.mem.indexOfScalar(u32, order, wvar) == null) continue;
                    if (!try self.barFrom(args, step.bindings, idx, wvar)) return false;
                }
            },
        }
        for (node.children) |child| {
            if (!try self.rebar(child.?, order)) return false;
        }
        return true;
    }

    /// A copy of `node` on `records` with each wvar `map` names replaced;
    /// what is kept of it holds none, and is not copied (`Node.kept`).
    fn renameNode(
        self: *Prover,
        node: *const Node,
        map: *const std.AutoHashMapUnmanaged(u32, ExprId),
        memo: *std.AutoHashMapUnmanaged(ExprId, ExprId),
    ) Error!*const Node {
        if (node.kept != 0) return node;
        const records = self.records.allocator();
        const copy = try records.create(Node);
        const children = try records.alloc(?*const Node, node.children.len);
        for (children, node.children) |*out, child| out.* = try self.renameNode(child.?, map, memo);
        copy.* = .{ .step = node.step, .children = children };
        switch (node.step) {
            .ref => {},
            .rule => |step| {
                const bindings = try records.alloc(ExprId, step.bindings.len);
                for (bindings, step.bindings) |*out, value| out.* = try self.rename(value, map, memo);
                copy.step = .{ .rule = .{ .rule_id = step.rule_id, .bindings = bindings } };
            },
        }
        return copy;
    }

    /// `expr` with each wvar leaf `map` names replaced.
    fn rename(
        self: *Prover,
        expr: ExprId,
        map: *const std.AutoHashMapUnmanaged(u32, ExprId),
        memo: *std.AutoHashMapUnmanaged(ExprId, ExprId),
    ) Error!ExprId {
        if (!try self.wvars.holdsWVar(expr)) return expr;
        if (memo.get(expr)) |done| return done;
        const interner = &self.terms.theorem.interner;
        const result = switch (interner.node(expr).*) {
            .variable => expr,
            .placeholder => map.get(self.wvars.of(expr).?) orelse expr,
            .app => |app| blk: {
                const args = try self.allocator.alloc(ExprId, app.args.len);
                defer self.allocator.free(args);
                for (app.args, args) |arg, *out| out.* = try self.rename(arg, map, memo);
                break :blk interner.internApp(app.term_id, args) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => return error.TooManyTheoremExprs,
                };
            },
        };
        try memo.put(self.allocator, expr, result);
        return result;
    }

    /// Whether only facts and closers close `goal`: a premise of a
    /// one-step proof.
    fn closersOnly(self: *const Prover, goal: Goal) bool {
        return self.one_step and goal.path != null;
    }

    /// The level of a goal reached through `path`.
    fn levelBelow(path: ?*const PathCell) usize {
        return if (path) |above| above.level + 1 else 0;
    }

    /// Whether `expr` is a goal on `path`, which prunes it (`prune_floor`).
    fn repeats(self: *Prover, path: ?*const PathCell, expr: ExprId) bool {
        var on_path = path;
        while (on_path) |cell| : (on_path = cell.next) {
            if (cell.expr == expr) {
                self.prune_floor = @min(self.prune_floor, cell.level);
                return true;
            }
        }
        return false;
    }

    /// Find the next way of closing `solving`'s goal, for `tryNext` to
    /// match (`Expansion.applier`, `Expansion.against`); false when none is
    /// left.
    fn nextWay(self: *Prover, solving: *Solving) Error!bool {
        const expansion = &solving.stage.expanded;
        const frame = &expansion.frame;
        const goal = frame.goal;
        const allocator = self.records.allocator();
        while (true) switch (expansion.at) {
            .start => {
                // Facts meet the goal and its normal form, and unification
                // unfolds definitions itself.
                expansion.targets[0] = goal.expr;
                expansion.target_count = 1;
                if (try self.terms.normalForm(goal.expr)) |normal| {
                    expansion.targets[1] = normal;
                    expansion.target_count = 2;
                }
                // A goal to plan is closed as its line says: by the fact it
                // cites, or by its rule alone, whatever the goals above it
                // are.
                if (goal.plan) |plan| switch (plan.*) {
                    .hole => unreachable,
                    .fact => expansion.at = .cited,
                    .step => |*step| {
                        expansion.planned = step;
                        expansion.at = .gates;
                    },
                } else {
                    expansion.scratch = try allocator.alloc(u64, self.facts.index.scratchLen());
                    expansion.at = .facts;
                }
            },
            .cited => {
                if (expansion.target == expansion.target_count) return false;
                const fact = goal.plan.?.fact;
                expansion.applier = .{
                    .prover = self,
                    .frame = frame,
                    .target = expansion.targets[expansion.target],
                    .how = .{ .ref = fact.ref },
                    .close = &expansion.close,
                    .path = goal.path,
                };
                if (fact.expr) |expr| {
                    expansion.against = .{ .fact = expr };
                    expansion.target += 1;
                } else {
                    // The goal as it stands: nothing of it is fixed here.
                    expansion.against = .{ .fact = goal.expr };
                    expansion.target = expansion.target_count;
                }
                return true;
            },
            .facts => {
                if (expansion.target == expansion.target_count) {
                    expansion.at = .gates;
                    continue;
                }
                const target = expansion.targets[expansion.target];
                if (expansion.picks == null) {
                    expansion.screen = try self.terms.screen(target);
                    expansion.picks = self.facts.index.query(self.terms, target, expansion.scratch);
                }
                while (expansion.picks.?.next()) |n| {
                    const fact = self.facts.facts[n];
                    if (try self.terms.excludes(expansion.screen, fact.expr, fact.shape)) continue;
                    // Except at the root, whose close by a fact is no proof
                    // line (`CloseOut.tryRoot`).
                    if (goal.bridged) |bridged| if (goal.path.?.level != 0 and try self.states(fact.expr, bridged)) continue;
                    const copy: ?Copy = if (fact.vars.len != 0) try self.freshCopy(fact) else null;
                    expansion.applier = .{
                        .prover = self,
                        .frame = frame,
                        .target = target,
                        .how = switch (fact.proof) {
                            .ref => |ref| .{ .ref = ref },
                            .derived => |node| .{ .derived = .{
                                .node = node,
                                .from = fact.vars,
                                .to = if (copy) |made| made.vars else &.{},
                            } },
                        },
                        .close = &expansion.close,
                        .path = &expansion.path,
                    };
                    expansion.against = .{ .screened = if (copy) |made| made.expr else fact.expr };
                    return true;
                }
                expansion.picks = null;
                expansion.target += 1;
            },
            .gates => {
                if (goal.bridged != null) return false;
                if (goal.read.len != 0 and try self.holdsOpen(goal.expr, goal.read)) return false;
                // While it holds a cut its step passed on, only a fact
                // closes it, until the search relaxes.
                if (expansion.planned == null and goal.pass.len != 0 and !self.relaxed) {
                    if (try self.holdsOpen(goal.expr, goal.pass)) return false;
                }
                var held = std.ArrayListUnmanaged(u32).empty;
                defer held.deinit(self.allocator);
                const split = try self.heldShares(goal.expr, &held) orelse {
                    try self.startRules(expansion, goal.expr);
                    expansion.at = .rules;
                    continue;
                };
                // Without a set law, while another share of the split is
                // open, binding the goal's now would guess how the bag
                // divides: a rule's conclusion takes what it names of the
                // bag instead, and its rest binder becomes a part too
                // (`openParts`). Under a set law a share may take the
                // whole bag, as below, which the others may hold too; but
                // a step the line writes need not guess that either.
                const open = if (split.bag.combiner.law.isIdempotent())
                    expansion.planned != null
                else
                    try self.othersOpen(split, held.items);
                if (open) {
                    try self.startRules(expansion, goal.expr);
                    expansion.at = .rules;
                    continue;
                }
                // The rules see the goal with its shares bound: to what
                // the other shares leave of the bag, or to the whole bag.
                expansion.shares = .{
                    .held = try allocator.dupe(u32, held.items),
                    .split = split,
                    .rest = try self.remainder(split),
                };
                expansion.at = .shares;
            },
            .rules => return self.nextRule(expansion),
            .shares => {
                const shares = &expansion.shares;
                if (shares.bound) |start| {
                    if (try self.nextRule(expansion)) return true;
                    expansion.path.expr = goal.expr;
                    self.wvars.rollback(start);
                    shares.bound = null;
                }
                if (shares.at == 2) return false;
                shares.at += 1;
                const start = self.wvars.mark();
                const value = if (shares.at == 1) shares.rest else try self.wholeBag(shares.split);
                const skip = value == null or (shares.at == 2 and value == shares.rest);
                const fits = !skip and for (shares.held) |idx| {
                    if (!try self.wvars.bind(idx, value.?)) break false;
                } else true;
                // With its shares bound, the goal may be one it was reached
                // through, and the goals below it repeat it in this form:
                // under an idempotent law a share may take the whole bag, so
                // a safe rule could otherwise grow a goal without end.
                const bound = if (fits) try self.terms.resolveGoal(goal.expr) else goal.expr;
                if (!fits or (expansion.planned == null and self.repeats(&expansion.path, bound))) {
                    self.wvars.rollback(start);
                    continue;
                }
                expansion.path.expr = bound;
                shares.bound = start;
                try self.startRules(expansion, bound);
            },
        };
    }

    /// Whether `expr` holds one of the wvars `list` unbound.
    fn holdsOpen(self: *Prover, expr: ExprId, list: []const u32) Error!bool {
        var open = std.ArrayListUnmanaged(u32).empty;
        defer open.deinit(self.allocator);
        try self.wvars.collectUnbound(self.allocator, expr, &open);
        for (open.items) |idx| if (std.mem.indexOfScalar(u32, list, idx) != null) return true;
        return false;
    }

    /// A head's rules, or the ones its index picks for a goal, in
    /// catalog order.
    const Picked = struct {
        rules: []const catalog_mod.Rule,
        picks: ?term_index.Picks = null,
        n: usize = 0,

        fn next(self: *Picked) ?*const catalog_mod.Rule {
            if (self.picks) |*picks| return &self.rules[picks.next() orelse return null];
            if (self.n == self.rules.len) return null;
            self.n += 1;
            return &self.rules[self.n - 1];
        }
    };

    /// Whether the goal's facts might close every premise of the bridge
    /// `entry`, whatever its binders are: no step by it can be taken
    /// otherwise (`setUp`), so it is not tried. Once per fact set.
    fn bridgeMayClose(self: *Prover, entry: *const catalog_mod.Rule) Error!bool {
        if (entry.view != null) return true;
        const got = try self.bridge_open.getOrPut(self.allocator, .{ .facts = self.facts, .rule = entry });
        if (got.found_existing) return got.value_ptr.*;
        got.value_ptr.* = true;
        const args = entry.statement(self.context).args;
        const mark = self.wvars.mark();
        defer self.wvars.rollback(mark);
        const values = try self.allocator.alloc(ExprId, args.len);
        defer self.allocator.free(values);
        for (values, args) |*value, arg| value.* = try self.wvars.mint(arg.sort_name, &.{}, false);
        for (entry.premises) |premise| {
            const expr = self.terms.instantiate(premise, values) catch |err| switch (err) {
                error.Unsupported => return true,
                else => |e| return e,
            };
            if (!try self.factMightEqual(expr)) {
                got.value_ptr.* = false;
                return false;
            }
        }
        return true;
    }

    /// Whether some fact might equal `expr` (`Terms.mightEqual`).
    fn factMightEqual(self: *Prover, expr: ExprId) Error!bool {
        var picks = self.facts.index.query(self.terms, expr, self.facts.scratch);
        while (picks.next()) |n| {
            if (try self.terms.mightEqual(self.facts.facts[n].expr, expr, .unfolding)) return true;
        }
        return false;
    }

    /// Whether `fact` unifies with `goal`; the bindings are undone.
    fn states(self: *Prover, fact: ExprId, goal: ExprId) Error!bool {
        const mark = self.wvars.mark();
        defer self.wvars.rollback(mark);
        var probe = Probe{};
        return self.terms.unify(fact, goal, Probe, &probe);
    }

    const Probe = struct {
        pub const Error = ProveError;

        pub fn match(_: *Probe, _: []const ?ExprId) ProveError!bool {
            return true;
        }
    };

    /// Start on the rules for `expr`, the goal or the goal with its shares
    /// bound (`nextRule`). The goal, its normal form and the unfoldings of
    /// the last are each tried with the rules for its head: each is a
    /// conversion, which the checker makes.
    fn startRules(self: *Prover, expansion: *Expansion, expr: ExprId) Error!void {
        const allocator = self.records.allocator();
        var targets = std.ArrayListUnmanaged(ExprId).empty;
        try targets.append(allocator, expr);
        if (try self.terms.normalForm(expr)) |normal| try targets.append(allocator, normal);
        while (try self.terms.unfold(targets.getLast())) |unfolded| try targets.append(allocator, unfolded);
        expansion.rules = .{ .targets = targets.items, .sort = self.wvars.sortOf(expr) };
    }

    /// Find the next rule to try on the goal, as `nextWay` does; false
    /// when none is left. An unsafe rule's matches are only listed as they
    /// come up (`Scorer`), and tried in their order once the closers and
    /// safe rules are through, unless a safe rule applied. A goal to plan
    /// takes only the rule `Expansion.planned`, whatever its role, at no
    /// depth.
    fn nextRule(self: *Prover, expansion: *Expansion) Error!bool {
        const rules = &expansion.rules;
        const frame = &expansion.frame;
        const goal = frame.goal;
        const planned = expansion.planned;
        // A goal to plan is no goal of the path.
        const path: ?*const PathCell = if (planned != null) goal.path else &expansion.path;
        const allocator = self.records.allocator();
        while (!rules.sorted) {
            if (rules.target == rules.targets.len) {
                if (rules.any_safe) return false;
                if (planned == null) if (try self.nextCases(expansion)) |entry| {
                    expansion.applier = .{
                        .prover = self,
                        .frame = frame,
                        .target = rules.targets[0],
                        .how = .{ .rule = entry },
                        .premise_depth = goal.depth,
                        .close = &expansion.close,
                        .path = path,
                        .cases = true,
                    };
                    expansion.against = .{ .rule = entry.statement(self.context) };
                    return true;
                };
                std.mem.sort(Alt, rules.alts.items, {}, Alt.lessThan);
                rules.sorted = true;
                break;
            }
            const target = rules.targets[rules.target];
            const lists = rules.lists orelse lists: {
                const head = self.terms.headOf(target);
                const index = if (head) |id| self.catalog.indexes.getPtr(id) else null;
                const scratch = try allocator.alloc(u64, if (index) |found| found.scratchLen() else 0);
                // A bare-binder or rewritten-head conclusion matches the
                // goal as it stands; one headed by a definition that
                // unfolds to the goal's head matches it unfolded.
                var made = std.ArrayListUnmanaged(Picked).empty;
                try made.append(allocator, .{
                    .rules = if (head) |id| self.catalog.forHead(id) else &.{},
                    .picks = if (index) |found| found.query(self.terms, target, scratch) else null,
                });
                try made.append(allocator, .{ .rules = if (rules.target == 0) self.catalog.forHead(catalog_mod.bare_head) else &.{} });
                // Not where an earlier target, which this one unfolds, has
                // that head: its rules were tried there.
                if (head) |id| folds: for (self.catalog.foldsInto(id)) |def| {
                    for (rules.targets[0..rules.target]) |earlier| if (self.terms.headOf(earlier) == def) continue :folds;
                    try made.append(allocator, .{ .rules = self.catalog.forHead(def) });
                };
                rules.lists = made.items;
                rules.list = 0;
                break :lists made.items;
            };
            if (rules.list == lists.len) {
                rules.lists = null;
                rules.target += 1;
                continue;
            }
            const from_bare = rules.list == 1;
            const entry = lists[rules.list].next() orelse {
                rules.list += 1;
                continue;
            };
            if (planned) |step| {
                if (entry != step.entry) continue;
            } else {
                if (entry.written_only) continue;
                if (self.closersOnly(goal) and entry.role != .closer) continue;
                if (goal.at_once and entry.role != .closer and entry.role != .bridge) continue;
                if (goal.major and entry.role == .closer and !entry.of_context) continue;
                // The rest of the list waits with it.
                if (entry.role == .unsafe and (rules.any_safe or goal.depth == 0)) {
                    if (!rules.any_safe) self.depth_cut = true;
                    rules.list += 1;
                    continue;
                }
            }
            const rule = entry.statement(self.context);
            // A bare-binder or rewritten-head conclusion matches only goals
            // of its sort.
            const sort: ?[]const u8 = switch (rule.concl) {
                .app => |app| if (from_bare) self.context.env.terms.items[app.term_id].ret_sort_name else null,
                .binder => |idx| rule.args[idx].sort_name,
            };
            if (sort) |name| {
                const goal_sort = rules.sort orelse {
                    rules.list += 1;
                    continue;
                };
                if (!std.mem.eql(u8, name, goal_sort)) continue;
            }
            if (planned == null and entry.role == .unsafe) {
                var scorer = Scorer{
                    .prover = self,
                    .entry = entry,
                    .target = target,
                    .alts = &rules.alts,
                    .mark = self.wvars.mark(),
                };
                _ = try self.terms.matchConclusion(rule, target, Scorer, &scorer);
                continue;
            }
            if (planned == null and entry.role == .bridge and !try self.bridgeMayClose(entry)) {
                self.stats.bridges_skipped += 1;
                continue;
            }
            expansion.applier = .{
                .prover = self,
                .frame = frame,
                .target = target,
                .how = .{ .rule = entry },
                .premise_depth = goal.depth,
                .close = &expansion.close,
                .path = path,
                .plan = planned,
            };
            expansion.against = .{ .rule = rule };
            return true;
        }
        if (rules.alt == rules.alts.items.len) return false;
        const alt = rules.alts.items[rules.alt];
        rules.alt += 1;
        expansion.applier = .{
            .prover = self,
            .frame = frame,
            .target = alt.target,
            .how = .{ .rule = alt.entry },
            .premise_depth = goal.depth - 1,
            .close = &expansion.close,
            .path = path,
            .only = if (alt.bindings == null) alt.index else null,
        };
        expansion.against = if (alt.bindings) |bindings| .{ .kept = bindings } else .{ .rule = alt.entry.statement(self.context) };
        return true;
    }

    /// One way an unsafe rule's conclusion matches a goal: the `index`th
    /// match and how many of its premises no fact might close. The more
    /// specific conclusion (`catalog.Rule.specificity`), then the rule's
    /// declaration order break ties.
    const Alt = struct {
        entry: *const catalog_mod.Rule,
        /// The goal or unfolding of it the rule matched.
        target: ExprId,
        index: usize,
        open: usize,
        /// The match's bindings when making it bound no wvar, so it
        /// needs no redoing; on `records`.
        bindings: ?[]const ?ExprId,

        fn lessThan(_: void, lhs: Alt, rhs: Alt) bool {
            if (lhs.open != rhs.open) return lhs.open < rhs.open;
            if (lhs.entry.specificity != rhs.entry.specificity) return lhs.entry.specificity > rhs.entry.specificity;
            if (lhs.entry.rule_id != rhs.entry.rule_id) return lhs.entry.rule_id < rhs.entry.rule_id;
            return lhs.index < rhs.index;
        }
    };

    /// Whether `entry` may invent `binder`: only an unsafe rule makes a
    /// guess, and only for a binder a premise holds, which a fact closes.
    fn inventable(entry: *const catalog_mod.Rule, binder: usize) bool {
        if (entry.role != .unsafe) return false;
        if (entry.view != null or entry.abstraction != null) return true;
        for (entry.premises) |premise| {
            if (Rules.templateMentionsBinder(premise, binder)) return true;
        }
        return false;
    }

    /// The matcher's sink that lists an unsafe rule's matches as `Alt`s.
    const Scorer = struct {
        prover: *Prover,
        entry: *const catalog_mod.Rule,
        target: ExprId,
        alts: *std.ArrayListUnmanaged(Alt),
        /// The wvar log length before the match.
        mark: usize,
        index: usize = 0,

        pub const Error = ProveError;

        /// Whether the match may invent `binder` (`Terms.invented`).
        pub fn mayInvent(self: *const Scorer, binder: usize) bool {
            return inventable(self.entry, binder);
        }

        pub fn shareMembers(self: *const Scorer, idx: u32, out: *AcuiBag.ExprBag) ProveError!?AcuiBag.Combiner {
            return self.prover.shareMembers(idx, false, out);
        }

        pub fn dividesShares(_: *const Scorer) bool {
            return false;
        }

        pub fn match(self: *Scorer, bindings: []const ?ExprId) ProveError!bool {
            const prover = self.prover;
            const rule = self.entry.statement(prover.context);
            var open: usize = 0;
            for (rule.hyps) |hyp| {
                // A premise the match leaves unfixed takes any fact: a guess.
                if (hyp == .binder and bindings[hyp.binder] == null) {
                    open += 1;
                    continue;
                }
                // Every fact fits a premise that states nothing, and none
                // says what it is.
                if (try prover.premiseStatesNothing(hyp, bindings)) {
                    open += 1;
                    continue;
                }
                for (prover.facts.facts) |fact| {
                    if (try prover.terms.mightFit(hyp, bindings, fact.expr)) break;
                } else open += 1;
            }
            // A rule with shares is matched again: the match reports its
            // split only while it runs.
            // So is one with postponed nodes, which it reports only then too.
            const kept = if (prover.wvars.mark() == self.mark and self.entry.shares.len == 0 and
                prover.terms.postponed == null)
                try prover.records.allocator().dupe(?ExprId, bindings)
            else
                null;
            try self.alts.append(prover.records.allocator(), .{
                .entry = self.entry,
                .target = self.target,
                .index = self.index,
                .open = open,
                .bindings = kept,
            });
            self.index += 1;
            return false;
        }
    };

    /// The matcher's sink: sets up each way of closing a goal while its
    /// witness bindings hold, and stops at the first that applies, for
    /// the run to go on with once the matcher has returned (`matchNext`).
    const Applier = struct {
        prover: *Prover,
        frame: *Frame,
        /// The frame's goal, or the conversion of it the step proves.
        target: ExprId,
        how: union(enum) {
            rule: *const catalog_mod.Rule,
            ref: ProofScript.Ref,
            /// A fact a forward rule derived: its proof, and the wvars
            /// `to` of the copy in use for the fact's own `from`.
            derived: struct { node: *const Node, from: []const ExprId, to: []const ExprId },
        },
        premise_depth: usize = 0,
        close: *const Agenda,
        /// The goals the step's premises are reached through.
        path: ?*const PathCell,
        /// For a step to plan, what its line says of it.
        plan: ?*const Planned = null,
        /// The step is a case split (`Prover.takeCases`).
        cases: bool = false,
        /// Some match applied.
        matched: bool = false,
        /// The match that stopped the enumeration, set up.
        made: ?*const Attempt = null,
        /// The enumeration in progress, and the matches tried before it,
        /// which it passes over.
        tally: Tally = undefined,
        tried: usize = 0,
        /// The match the enumeration stopped at was its last (`last`).
        spent: bool = false,
        /// The one match to apply, by its place in the enumeration
        /// (`Alt.index`); null for every match.
        only: ?usize = null,
        /// The cut wvars the step leaves open: the goal's, when the match
        /// left them unbound, and the ones it invented.
        pass: []const u32 = &.{},
        /// The binder values of a step to plan still to unify with the
        /// values its line writes (`Prover.pinWritten`).
        pins: []const Pin = &.{},
        /// The wvars the abstraction of a step to plan reads
        /// (`Prover.readByWalk`).
        read: []const u32 = &.{},

        pub const Error = ProveError;

        /// Whether the match may invent `binder` (`Terms.invented`).
        pub fn mayInvent(self: *const Applier, binder: usize) bool {
            return switch (self.how) {
                .rule => |entry| inventable(entry, binder),
                .ref, .derived => false,
            };
        }

        /// A rule's conclusion may take members of a share it faces
        /// (`Terms` `growShare`); a fact unifies with the share instead.
        pub fn shareMembers(self: *const Applier, idx: u32, out: *AcuiBag.ExprBag) ProveError!?AcuiBag.Combiner {
            return switch (self.how) {
                .rule => self.prover.shareMembers(idx, self.plan != null, out),
                .ref, .derived => null,
            };
        }

        /// Whether the step may take members out of the unbound wvar `idx`
        /// in the bag it matches (`draw`), and then which, into `out`.
        pub fn mayDraw(self: *const Applier, idx: u32, out: *AcuiBag.ExprBag) ProveError!bool {
            return self.plan != null and try self.prover.mayHold(self.prover.splits, idx, out);
        }

        pub fn draw(self: *const Applier, idx: u32, member: ExprId) ProveError!?ExprId {
            return self.prover.draw(self.prover.splits, idx, member);
        }

        /// Whether a conclusion node of rest binders alone divides an open
        /// share: only of a step the line writes, whose premises say how.
        pub fn dividesShares(self: *const Applier) bool {
            return self.plan != null;
        }

        /// The value the line writes for binder `binder` of the step.
        pub fn written(self: *const Applier, binder: usize) ?ExprId {
            return if (self.plan) |plan| plan.bindings[binder] else null;
        }

        /// Whether the step is a bridge the search takes of itself, whose
        /// premises only facts close.
        fn bridges(self: *const Applier) bool {
            return self.plan == null and self.how == .rule and self.how.rule.role == .bridge;
        }

        pub fn choices(self: *Applier) *terms_mod.Choices {
            return &self.tally.route;
        }

        pub fn match(self: *Applier, bindings: []const ?ExprId) ProveError!bool {
            if (self.tally.passes()) return false;
            if (self.only) |index| if (self.tally.seen - 1 != index) return false;
            self.made = (try self.prover.prepare(self, bindings)) orelse return false;
            return true;
        }

        /// The matcher had nothing left to try when it stopped: matching
        /// again would pass over every match and report none.
        pub fn last(self: *Applier) void {
            self.spent = true;
        }
    };

    /// What an applier's target is matched against.
    const Against = union(enum) {
        /// A fact (`Terms.unify`).
        fact: ExprId,
        /// A fact the goal's screen let through (`Terms.unifyScreened`).
        screened: ExprId,
        /// A rule's conclusion (`Terms.matchConclusion`).
        rule: *const RuleDecl,
        /// Nothing: the bindings of a match of its rule made already
        /// (`Alt.bindings`), its only one to try.
        kept: []const ?ExprId,
    };

    /// Go on with the next way of proving `solving`'s goal: the premises
    /// of the step being tried in another order (`Attempt.firsts`), the
    /// next match of its rule or fact that sets up, or the first of the
    /// next rule or fact; when none is left the goal fails (`giveUp`).
    fn tryNext(self: *Prover, solving: *Solving) Error!Move {
        const expansion = &solving.stage.expanded;
        const applier = &expansion.applier;
        self.facts = expansion.frame.goal.facts.?;
        while (true) {
            if (expansion.trying) {
                if (applier.made) |made| {
                    // Another premise holding a cut of the first may be the
                    // one whose fact fixes it: `le_trans_ax`'s `y` in
                    // `suc a ≤ y` and `y ≤ c` is `suc b` when `suc b ≤ c`
                    // is a fact and `suc a ≤ b` is the only one for the
                    // first. Or whose rule does: `eqmp`'s `P` in `P ⇔ Q`
                    // and `P` is `a = a` by `bineq1` when the fact `a = b`
                    // that `P` guessed fails.
                    if (!applier.cases and expansion.first < made.firsts.len) {
                        const first = made.firsts[expansion.first];
                        expansion.first += 1;
                        const order = try self.records.allocator().alloc(usize, made.order.len);
                        order[0] = first;
                        var at: usize = 1;
                        for (made.order) |idx| {
                            if (idx == first) continue;
                            order[at] = idx;
                            at += 1;
                        }
                        return .{ .on = try self.premiseAgenda(applier, made, order) };
                    }
                    if (made.split) |split| self.splits = split.outer;
                    applier.made = null;
                    self.wvars.rollback(expansion.start);
                    self.records.rewind(expansion.records);
                    if (expansion.committed) return self.giveUp(solving);
                }
                if (try self.matchNext(expansion)) |made| {
                    if (made.split) |split| self.splits = split;
                    expansion.first = 0;
                    self.hold(&solving.choice);
                    if (applier.cases) return .{ .on = try self.caseAgenda(solving, made) };
                    return .{ .on = try self.premiseAgenda(applier, made, made.order) };
                }
                expansion.trying = false;
                // One step leaves the premises to facts, so a safe rule
                // that matched says nothing of the others.
                if (expansion.planned == null and applier.matched and applier.how == .rule and
                    applier.how.rule.role == .safe and !self.one_step) expansion.rules.any_safe = true;
            }
            if (!try self.nextWay(solving)) return self.giveUp(solving);
            expansion.trying = true;
        }
    }

    /// Set up the next match of the way being tried that applies
    /// (`prepare`), with its bindings in force; null when no match is
    /// left, and then nothing is bound. The matcher reports the match
    /// while it runs and has returned by the time the run goes on, so no
    /// match stays on the call stack for the rest of the proof (`Tally`).
    fn matchNext(self: *Prover, expansion: *Expansion) Error!?*const Attempt {
        const applier = &expansion.applier;
        expansion.start = self.wvars.mark();
        expansion.records = self.records.mark();
        if (applier.spent) return null;
        applier.tally = .after(self, applier.tried, &expansion.route);
        const stopped = switch (expansion.against) {
            .fact => |fact| try self.terms.unify(fact, applier.target, Applier, applier),
            .screened => |fact| try self.terms.unifyScreened(fact, applier.target, Applier, applier),
            .rule => |rule| try self.terms.matchConclusion(rule, applier.target, Applier, applier),
            .kept => |bindings| kept: {
                // No match is in force here, and a kept match postponed
                // and invented nothing.
                std.debug.assert(self.terms.postponed == null and self.terms.invented == null);
                break :kept applier.tried == 0 and try applier.match(bindings);
            },
        };
        std.debug.assert(expansion.against == .kept or applier.tally.seen >= applier.tried);
        if (!stopped) {
            self.wvars.rollback(expansion.start);
            self.records.rewind(expansion.records);
            return null;
        }
        applier.tried = applier.tally.seen;
        self.keepPath(&expansion.route);
        return applier.made.?;
    }

    /// Set up the applier's step as the proof of its goal, with `bindings`
    /// from the match; null when the step does not apply, and then nothing
    /// it bound or recorded is left. Called while the matcher reports the
    /// match, whose postponed nodes, split and invented wvars it reads;
    /// what it returns is on `records` and outlives the match.
    fn prepare(self: *Prover, applier: *Applier, bindings: []const ?ExprId) Error!?*const Attempt {
        const start = self.wvars.mark();
        const records = self.records.mark();
        const made = self.setUp(applier, bindings) catch |err| {
            self.wvars.rollback(start);
            self.records.rewind(records);
            return err;
        };
        if (made == null) {
            self.wvars.rollback(start);
            self.records.rewind(records);
        }
        return made;
    }

    /// `prepare`, leaving what a step that does not apply bound and
    /// recorded for `prepare` to undo.
    fn setUp(self: *Prover, applier: *Applier, bindings: []const ?ExprId) Error!?*const Attempt {
        var step: Step = undefined;
        var premises: []const TemplateExpr = &.{};
        var values: []const ExprId = &.{};
        var split: ?*Split = null;
        var checks: []const Check = &.{};
        var abstract: ?*Abstract = null;
        // On `records`, as the step's other records are.
        var reads = std.ArrayListUnmanaged(Recover).empty;
        var frees = std.ArrayListUnmanaged(Free).empty;
        if (!try self.sharesFit()) return null;
        applier.pass = &.{};
        applier.pins = &.{};
        applier.read = &.{};
        const invented = self.terms.invented;
        // The proof a derived fact stands for, in place of a step.
        var proved: ?*const Node = null;
        switch (applier.how) {
            .ref => |ref| step = .{ .ref = ref },
            .derived => |derived| {
                const node = (try self.renamedNode(derived.node, derived.from, derived.to)) orelse return null;
                step = node.step;
                proved = node;
            },
            .rule => |entry| {
                if (entry.role != .closer and entry.role != .bridge and !try self.bindsCut(applier.frame.cuts)) {
                    // A cut rule passing the goal's cut on would stack one
                    // guess on another.
                    if (entry.cuts.len != 0 and !self.relaxed) return null;
                    applier.pass = applier.frame.cuts;
                }
                const full = try self.records.allocator().alloc(ExprId, bindings.len);
                for (full, bindings) |*value, binding| value.* = binding orelse undefined;
                premises = entry.premises;
                values = full;
                const filled = try self.records.allocator().alloc(bool, bindings.len);
                for (filled, bindings) |*known, binding| known.* = binding != null;
                // A share goes before the eigenvariables the step
                // introduces, so none can end up in it, unless it depends
                // on one (`ex_elim`'s `G: ctx x`).
                const eigen_deps = self.eigenDeps(entry);
                var shares = std.ArrayListUnmanaged(u32).empty;
                try self.share(entry, eigen_deps, false, full, filled, &shares);
                var view_values: []ExprId = &.{};
                const holes = applier.plan != null;
                const eigens = self.wvars.eigen_count;
                const live = self.wvars.live;
                if (entry.view) |view| view_values = try self.witness(entry, view, full, filled, applier.target, holes, &reads);
                if (entry.cuts.len != 0) try self.cut(entry, full, filled, applier.target, holes, &frees);
                if (self.wvars.eigen_count != eigens) try self.openToEigens(entry, full, filled, eigens, live);
                try self.share(entry, eigen_deps, true, full, filled, &shares);
                if (!try self.barShares(entry, eigen_deps, full, &frees)) return null;
                if (entry.view) |view| {
                    for (view.binder_map, view_values) |mapped, *value| {
                        if (mapped) |arg| value.* = full[arg];
                    }
                    values = view_values;
                    if (!try self.barWitnesses(entry, full, &frees)) return null;
                }
                // An abstraction's hole and target are made once its
                // premises can fix the walk's inputs: the hole after the
                // cuts, so none can hold it, and the target after the hole,
                // which it holds.
                if (entry.abstraction) |*abstraction| {
                    var held = std.ArrayListUnmanaged(ExprId).empty;
                    defer held.deinit(self.allocator);
                    for (full, 0..) |value, idx| {
                        if ((abstraction.premise_binders >> @intCast(idx)) & 1 != 0) try held.append(self.allocator, value);
                    }
                    // A line may write what a premise would fix
                    // (`pinWritten`); the walk asks again (`Ready`).
                    if (applier.plan == null and !try self.inputsFixed(abstraction.decl, full, held.items)) return null;
                    const args = entry.statement(self.context).args;
                    const hole = abstraction.decl.hole_view_idx;
                    full[hole] = try self.wvars.introduce(args[hole].sort_name, applier.target, null);
                    filled[hole] = true;
                    const target = abstraction.decl.target_view_idx;
                    full[target] = try self.wvars.mint(args[target].sort_name, &.{}, false);
                    filled[target] = true;
                    abstract = try self.records.allocator().create(Abstract);
                    abstract.?.* = .{ .abstraction = abstraction, .values = full };
                }
                if (applier.plan) |plan| {
                    var pins = std.ArrayListUnmanaged(Pin).empty;
                    if (!try self.pinWritten(plan, full, filled, &pins)) return null;
                    applier.pins = pins.items;
                    if (entry.abstraction) |*abstraction| applier.read = try self.readByWalk(abstraction.decl, full);
                }
                if (shares.items.len != 0) {
                    const fitted = try self.records.allocator().alloc(?ExprId, shares.items.len);
                    @memset(fitted, null);
                    // The matcher's copy of the bag's members goes with the match.
                    var bag = self.terms.split.?;
                    bag.members = try self.records.allocator().dupe(ExprId, bag.members);
                    split = try self.records.allocator().create(Split);
                    split.?.* = .{
                        .shares = shares.items,
                        .bag = bag,
                        .outer = self.splits,
                        .divides = applier.plan != null and bag.combiner.law.isIdempotent(),
                        .fitted = fitted,
                    };
                }
                if (self.terms.postponed) |list| checks = (try self.postponedChecks(list, full, filled)) orelse return null;
                if (!try self.freshBound(entry, bindings, full)) return null;
                const rule_bindings = if (entry.abstraction != null) try self.ruleBindings(entry, full) else full;
                step = .{ .rule = .{ .rule_id = entry.rule_id, .bindings = rule_bindings } };
            },
        }
        // Only an unsafe rule, which charges depth, invents (`inventable`).
        std.debug.assert(invented == null or (applier.how == .rule and applier.how.rule.role == .unsafe));
        if (invented) |first| {
            var list = std.ArrayListUnmanaged(u32).empty;
            try list.appendSlice(self.records.allocator(), applier.pass);
            var cell: ?*const terms_mod.Invented = first;
            while (cell) |c| : (cell = c.next) try list.append(self.records.allocator(), c.wvar);
            applier.pass = list.items;
        }
        // The cuts the step leaves open, passed on from the goal or
        // invented, are each held by a premise a fact closes
        // (`Goal.pass`): a rule closing it would guess their values, and
        // so would any fact closing a bare one.
        var instantiated: ?[]const ExprId = null;
        if (applier.pass.len != 0) {
            const exprs = try self.records.allocator().alloc(ExprId, premises.len);
            const held = try self.records.allocator().alloc(bool, applier.pass.len);
            @memset(held, false);
            var open = std.ArrayListUnmanaged(u32).empty;
            defer open.deinit(self.allocator);
            for (exprs, premises) |*expr, premise| {
                expr.* = self.terms.instantiate(premise, values) catch |err| switch (err) {
                    error.Unsupported => return null,
                    else => |e| return e,
                };
                if (self.wvars.of(expr.*)) |idx| if (std.mem.indexOfScalar(u32, applier.pass, idx) != null) return null;
                open.clearRetainingCapacity();
                try self.wvars.collectUnbound(self.allocator, expr.*, &open);
                var holds = false;
                for (open.items) |idx| if (std.mem.indexOfScalar(u32, applier.pass, idx)) |at| {
                    held[at] = true;
                    holds = true;
                };
                if (!holds or self.relaxed) continue;
                if (!try self.factMightEqual(expr.*)) return null;
            }
            for (applier.pass, held) |pass_wvar, is_held| {
                if (!is_held and self.wvars.vars.items[pass_wvar].value == null) return null;
            }
            instantiated = exprs;
        }
        applier.matched = true;

        const frame = applier.frame;
        const children = if (proved) |made| made.children else none: {
            const none = try self.records.allocator().alloc(?*const Node, premises.len);
            @memset(none, null);
            break :none none;
        };
        const node = try self.records.allocator().create(Node);
        node.* = .{ .step = step, .children = children };
        var slots: ?[]const *?*const Node = null;
        if (applier.how == .rule) if (applier.how.rule.combined) |combined| {
            slots = self.combinedNodes(combined, values, node) catch |err| switch (err) {
                error.Unsupported => return null,
                else => |e| return e,
            };
        };
        frame.goal.slot.* = node;

        const exprs = try self.records.allocator().alloc(ExprId, premises.len);
        if (instantiated) |made| @memcpy(exprs, made) else for (exprs, premises) |*expr, premise| {
            expr.* = self.terms.instantiate(premise, values) catch |err| switch (err) {
                error.Unsupported => return null,
                else => |e| return e,
            };
        }
        // Only a fact closes a bridge's premise.
        if (applier.bridges()) for (exprs) |expr| {
            if (!try self.factMightEqual(expr)) return null;
        };
        const order = try self.records.allocator().alloc(usize, premises.len);
        var firsts = std.ArrayListUnmanaged(usize).empty;
        defer firsts.deinit(self.allocator);
        try self.orderPremises(exprs, order, &firsts);
        // The facts a line cites go first: each closes its premise in one
        // way, and fixes what the holes share with it.
        if (applier.plan) |plan| {
            var at: usize = 0;
            for (order, 0..) |idx, from| {
                if (plan.premises[idx] != .fact) continue;
                std.mem.copyBackwards(usize, order[at + 1 .. from + 1], order[at..from]);
                order[at] = idx;
                at += 1;
            }
        }
        var head: *const Agenda = applier.close;
        const check_cells = try self.records.allocator().alloc(Agenda, checks.len);
        for (check_cells, checks) |*check_cell, *made| {
            check_cell.* = .{ .item = .{ .check = made }, .next = head };
            head = check_cell;
        }
        if (abstract) |made| head = try self.agendaCell(.{ .abstract = made }, head);
        // After the read-back, which may name an eigenvariable.
        if (frees.items.len != 0) head = try self.agendaCell(.{ .free = frees.items }, head);
        // A witness is read off its source once the premises fixed it.
        if (reads.items.len != 0) head = try self.agendaCell(.{ .recover = reads.items }, head);
        if (split) |made| head = try self.agendaCell(.{ .settle = made }, head);
        const ready = try self.records.allocator().create(Attempt);
        ready.* = .{
            .exprs = exprs,
            .order = order,
            .firsts = try self.records.allocator().dupe(usize, firsts.items),
            .children = children,
            .slots = slots,
            .after = head,
            .split = split,
            .abstract = abstract,
        };
        return ready;
    }

    /// The next rule to split the goal of `expansion` into cases with
    /// (`takeCases`); null when none is left, or the goal holds an unknown.
    fn nextCases(self: *Prover, expansion: *Expansion) Error!?*const catalog_mod.Rule {
        const goal = expansion.frame.goal;
        const rules = &expansion.rules;
        if (self.one_step or goal.at_once or goal.pass.len != 0 or goal.read.len != 0) return null;
        const list = self.catalog.forHead(self.terms.headOf(rules.targets[0]) orelse return null);
        while (rules.case_at < list.len) {
            const entry = &list[rules.case_at];
            rules.case_at += 1;
            if (entry.major == null) continue;
            if (try self.holdsUnknown(goal.expr)) return null;
            return entry;
        }
        return null;
    }

    /// Whether `expr` holds an unbound wvar other than an eigenvariable.
    fn holdsUnknown(self: *Prover, expr: ExprId) Error!bool {
        if (!try self.wvars.holdsWVar(expr)) return false;
        var open = std.ArrayListUnmanaged(u32).empty;
        defer open.deinit(self.allocator);
        try self.wvars.collectUnbound(self.allocator, expr, &open);
        for (open.items) |idx| if (!self.wvars.isEigen(idx)) return true;
        return false;
    }

    /// The agenda of the case split `made` sets up: its major premise, to
    /// be closed at once, and then `takeCases`.
    fn caseAgenda(self: *Prover, solving: *Solving, made: *const Attempt) Error!*const Agenda {
        const applier = &solving.stage.expanded.applier;
        const major = applier.how.rule.major.?;
        const step = try self.records.allocator().create(CaseStep);
        step.* = .{ .solving = solving, .made = made, .major = major };
        return self.agendaCell(.{ .goal = .{
            .expr = made.exprs[major],
            .depth = applier.premise_depth,
            .slot = &made.children[major],
            .path = applier.path,
            .at_once = true,
            .major = true,
            .facts = applier.frame.goal.case_facts orelse applier.frame.goal.facts,
        } }, try self.agendaCell(.{ .cases = step }, made.after));
    }

    /// The major premise of the case split `step` is proved: take the split
    /// if at most one of its cases is not closed at once (see the module
    /// doc).
    fn takeCases(self: *Prover, step: *const CaseStep, next: ?*const Agenda) Error!Move {
        const made = step.made;
        const expansion = &step.solving.stage.expanded;
        const goal = expansion.frame.goal;
        const allocator = self.records.allocator();
        // Every case keeps the whole context, as only a set law allows.
        if (made.split) |split| {
            if (!split.bag.combiner.law.isIdempotent()) return .failed;
            const whole = (try split.bag.combiner.build(self.terms.theorem, split.bag.members)) orelse return .failed;
            for (split.shares) |idx| {
                if (self.wvars.vars.items[idx].value != null) continue;
                if (!try self.wvars.bind(idx, whole)) return .failed;
            }
        }
        const exprs = try allocator.alloc(ExprId, made.exprs.len);
        for (exprs, made.exprs, 0..) |*out, expr, idx| {
            out.* = try self.terms.resolveGoal(expr);
            if (try self.holdsUnknown(out.*)) return .failed;
            if (idx != step.major and out.* == goal.expr) return .failed;
        }
        // Split again in one of its own cases, a statement gives that case
        // back, or the same one under other names for its variables,
        // whatever the variables bound in the statement are called. So
        // refusing that loses nothing, and the goal's failure does not
        // depend on the path.
        var above: ?*const PathCell = expansion.path.next;
        while (above) |cell| : (above = cell.next) {
            if (cell.taken) |taken| if (try self.sameStatement(taken, exprs[step.major])) return .failed;
        }
        // The case left to prove: one that is not closed at once, or the
        // last when the others are.
        const last = if (step.major == exprs.len - 1) exprs.len - 2 else exprs.len - 1;
        var open: ?usize = null;
        for (exprs, 0..) |expr, idx| {
            if (idx == step.major) continue;
            if (open == null and idx == last) {
                open = idx;
            } else if (!try self.closesAtOnce(expr, expansion)) {
                if (open != null) return .failed;
                open = idx;
            }
        }
        while (self.choices.? != &step.solving.choice) self.pop();
        expansion.committed = true;
        expansion.path.taken = exprs[step.major];
        var head = try self.caseCell(step, exprs, open.?, false, next);
        for (0..exprs.len) |idx| {
            if (idx == step.major or idx == open.?) continue;
            head = try self.caseCell(step, exprs, idx, true, head);
        }
        return .{ .on = head };
    }

    /// The agenda cell that proves case `idx` of `step`, and then goes on
    /// with `next`.
    fn caseCell(
        self: *Prover,
        step: *const CaseStep,
        exprs: []const ExprId,
        idx: usize,
        at_once: bool,
        next: ?*const Agenda,
    ) Error!*const Agenda {
        const expansion = &step.solving.stage.expanded;
        const goal = expansion.frame.goal;
        return self.agendaCell(.{ .goal = .{
            .expr = exprs[idx],
            .depth = goal.depth,
            .slot = &step.made.children[idx],
            .path = &expansion.path,
            .at_once = at_once,
            .facts = goal.facts,
            .case_facts = goal.case_facts orelse goal.facts,
        } }, next);
    }

    /// Whether `a` and `b` state the same up to the names of bound
    /// variables, whatever their contexts.
    fn sameStatement(self: *Prover, a: ExprId, b: ExprId) Error!bool {
        const interner = &self.terms.theorem.interner;
        if (a == b) return true;
        const one = interner.node(a).*;
        const two = interner.node(b).*;
        if (one != .app or two != .app or one.app.term_id != two.app.term_id) return false;
        const stated = self.catalog.auto_rules.statementArgs(one.app.term_id) orelse return false;
        for (one.app.args, two.app.args, 0..) |x, y, idx| {
            if (idx >= 64 or (stated >> @intCast(idx)) & 1 == 0) continue;
            self.same_names.reset();
            if (!try self.terms.sameUpToNames(self.allocator, &self.same_names, x, y, null)) return false;
        }
        return true;
    }

    /// Whether the goal `expr`, a case of the goal of `expansion`, is
    /// closed by facts, closers and bridges alone. A search of its own,
    /// which leaves nothing behind.
    fn closesAtOnce(self: *Prover, expr: ExprId, expansion: *const Expansion) Error!bool {
        const choices = self.choices;
        const root = self.root;
        const close_out = self.close_out;
        defer {
            self.choices = choices;
            self.root = root;
            self.close_out = close_out;
        }
        var slot: ?*const Node = null;
        self.choices = null;
        self.root = &slot;
        self.close_out = .{ .ctx = self, .tryFn = acceptAny };
        const agenda = Agenda{ .item = .{ .goal = .{
            .expr = expr,
            .depth = 0,
            .slot = &slot,
            .path = &expansion.path,
            .at_once = true,
            .facts = expansion.frame.goal.facts,
        } }, .next = null };
        return self.search(&agenda);
    }

    fn acceptAny(_: *anyopaque, _: *const Node) Error!Verdict {
        return .accepted;
    }

    /// The record of a step by the combined rule `combined` with binder
    /// `values`: one node per rule it is made of, the outermost in `node`,
    /// each proving the major premise of the one above. Returns where the
    /// proof of each of the combined rule's premises goes.
    fn combinedNodes(self: *Prover, combined: *const catalog_mod.Combined, values: []const ExprId, node: *Node) Error![]const *?*const Node {
        const allocator = self.records.allocator();
        const kids = try allocator.alloc([]?*const Node, combined.layers.len);
        var below: ?*const Node = null;
        for (combined.layers, kids, 0..) |layer, *children, at| {
            const bindings = try allocator.alloc(ExprId, layer.args.len);
            for (bindings, layer.args) |*out, arg| out.* = try self.terms.instantiate(arg, values);
            children.* = try allocator.alloc(?*const Node, layer.premises);
            @memset(children.*, null);
            if (layer.major) |major| children.*[major] = below;
            const made = if (at + 1 == combined.layers.len) node else try allocator.create(Node);
            made.* = .{ .step = .{ .rule = .{ .rule_id = layer.rule_id, .bindings = bindings } }, .children = children.* };
            below = made;
        }
        const slots = try allocator.alloc(*?*const Node, combined.slots.len);
        for (slots, combined.slots) |*out, slot| out.* = &kids[slot.layer][slot.child];
        return slots;
    }

    /// A copy of `fact`, which leaves binders open, that no step in force
    /// has fixed: one made before whose wvars are all unbound again, or a
    /// new one.
    fn freshCopy(self: *Prover, fact: Fact) Error!Copy {
        const gop = try self.copies.getOrPut(self.arena, fact.expr);
        if (!gop.found_existing) gop.value_ptr.* = .empty;
        search: for (gop.value_ptr.items) |copy| {
            for (copy.vars) |variable| {
                if (self.wvars.resolve(variable) != variable) continue :search;
            }
            return copy;
        }
        const vars = try self.arena.alloc(ExprId, fact.vars.len);
        var expr = fact.expr;
        for (vars, fact.vars) |*out, old| {
            out.* = try self.wvars.mint(self.wvars.sortOf(old) orelse return error.Unsupported, &.{}, false);
            expr = (try self.terms.swap(expr, old, out.*)) orelse expr;
        }
        const copy = Copy{ .expr = expr, .vars = vars };
        try gop.value_ptr.append(self.arena, copy);
        return copy;
    }

    /// The proof `node` of a derived fact with the fact's wvars `from`
    /// replaced by a copy's `to`, on `records`; null when a binding does
    /// not take the replacement.
    fn renamedNode(self: *Prover, node: *const Node, from: []const ExprId, to: []const ExprId) Error!?*const Node {
        if (from.len == 0) return node;
        const allocator = self.records.allocator();
        const children = try allocator.alloc(?*const Node, node.children.len);
        for (children, node.children) |*child, old| {
            child.* = if (old) |below| (try self.renamedNode(below, from, to)) orelse return null else null;
        }
        const step: Step = switch (node.step) {
            .ref => node.step,
            .rule => |rule| step: {
                const bindings = try allocator.alloc(ExprId, rule.bindings.len);
                for (bindings, rule.bindings) |*value, old| {
                    var at = old;
                    for (from, to) |was, now| at = (try self.terms.swap(at, was, now)) orelse return null;
                    value.* = at;
                }
                break :step .{ .rule = .{ .rule_id = rule.rule_id, .bindings = bindings } };
            },
        };
        const out = try allocator.create(Node);
        out.* = .{ .step = step, .children = children };
        return out;
    }

    /// An agenda cell on `records`.
    fn agendaCell(self: *Prover, item: Agenda.Item, next: ?*const Agenda) Error!*const Agenda {
        const made = try self.records.allocator().create(Agenda);
        made.* = .{ .item = item, .next = next };
        return made;
    }

    /// Hold a step to the values its line writes for its binders
    /// (`plan.bindings`), given the step's binder values `full`. A binder
    /// still an unbound wvar takes its value now, in the one way it can; any
    /// other is unified with it ahead of the premises (`pins`, on
    /// `records`). False when a wvar refuses its value, or the step leaves
    /// a written binder unfilled.
    fn pinWritten(
        self: *Prover,
        plan: *const Planned,
        full: []const ExprId,
        filled: []const bool,
        pins: *std.ArrayListUnmanaged(Pin),
    ) Error!bool {
        for (plan.bindings, full, filled) |binding, value, known| {
            const written = binding orelse continue;
            if (!known) return false;
            const at = self.wvars.resolve(value);
            if (at == written) continue;
            if (self.wvars.of(at)) |wvar| {
                if (!try self.wvars.bind(wvar, written)) return false;
                continue;
            }
            try pins.append(self.records.allocator(), .{ .value = value, .written = written });
        }
        return true;
    }

    /// Whether each bound binder of `entry` the match fixed to a variable
    /// keeps it, and the theorem variables that depend on it, out of the
    /// other arguments that do not depend on the binder, as MM0 requires.
    /// A binder fixed to an unbound eigenvariable bars it from those
    /// arguments (`WVars.bar`), and one fixed to a variable keeps it out of
    /// the wvars they hold (`Terms.keepOut`), so no later binding or name
    /// breaks the condition either. The match's `bindings` say which binders
    /// it fixed; `full` holds every binder's value.
    fn freshBound(self: *Prover, entry: *const catalog_mod.Rule, bindings: []const ?ExprId, full: []const ExprId) Error!bool {
        const args = entry.statement(self.context).args;
        for (args, bindings, 0..) |arg, binding, idx| {
            if (!arg.bound or binding == null) continue;
            const value = self.wvars.resolve(full[idx]);
            switch (self.terms.theorem.interner.node(value).*) {
                .variable => {
                    try self.keepNameOut(entry.rule_id, args, full, idx, value);
                    for (args, full, 0..) |other, other_value, other_idx| {
                        if (other_idx == idx or other.deps & arg.deps != 0) continue;
                        if (self.wvars.mentions(other_value, value)) {
                            // `@freshen` renames a variable the argument holds
                            // under a binder when the checker applies the step.
                            const renames = entry.abstraction == null and self.freshens(entry.rule_id, other_idx, idx);
                            if (!renames or self.terms.holdsFree(other_value, value)) return false;
                        }
                        try self.terms.keepOut(other_value, value);
                    }
                },
                .placeholder => {
                    const wvar = self.wvars.of(value) orelse continue;
                    if (!self.wvars.isEigen(wvar)) continue;
                    if (!try self.barFrom(args, full, idx, wvar)) return false;
                },
                .app => {},
            }
        }
        return true;
    }

    /// Keep the variable `variable`, the value of bound binder `idx` of a
    /// step by rule `rule_id`, out of the step's other arguments that do not
    /// depend on the binder (`WVars.keepName`), but for those `@freshen`
    /// renames it in.
    fn keepNameOut(self: *Prover, rule_id: u32, args: []const ArgInfo, values: []const ExprId, idx: usize, variable: ExprId) Error!void {
        const allocator = self.records.allocator();
        var others = std.ArrayListUnmanaged(ExprId).empty;
        for (args, values, 0..) |other, value, other_idx| {
            if (other_idx == idx or other.deps & args[idx].deps != 0) continue;
            if (self.freshens(rule_id, other_idx, idx)) continue;
            try others.append(allocator, value);
        }
        try self.wvars.keepName(variable, others.items);
    }

    /// Whether rule `rule_id` declares `@freshen target blocker`.
    fn freshens(self: *const Prover, rule_id: u32, target: usize, blocker: usize) bool {
        const decls = self.context.freshen_bindings.get(rule_id) orelse return false;
        for (decls) |decl| {
            if (decl.target_arg_idx == target and decl.blocker_arg_idx == blocker) return true;
        }
        return false;
    }

    /// Bar the eigenvariable `wvar` that bound binder `idx` holds from the
    /// step's other arguments that do not depend on the binder; false when
    /// one holds it.
    fn barFrom(self: *Prover, args: []const ArgInfo, values: []const ExprId, idx: usize, wvar: u32) Error!bool {
        var others = std.ArrayListUnmanaged(ExprId).empty;
        defer others.deinit(self.allocator);
        for (args, values, 0..) |other, other_value, other_idx| {
            if (other_idx == idx or other.deps & args[idx].deps != 0) continue;
            try others.append(self.allocator, other_value);
        }
        return self.wvars.bar(wvar, others.items);
    }

    /// The checks of the postponed conclusion nodes `list` with the step's
    /// binder values `full`; null when one holds a binder the step leaves
    /// unfilled (`filled`).
    fn postponedChecks(self: *Prover, list: *const terms_mod.Postponed, full: []const ExprId, filled: []const bool) Error!?[]const Check {
        var count: usize = 0;
        var at: ?*const terms_mod.Postponed = list;
        while (at) |node| : (at = node.next) count += 1;
        const checks = try self.records.allocator().alloc(Check, count);
        at = list;
        for (checks) |*made| {
            const node = at.?;
            at = node.next;
            for (filled, 0..) |known, idx| {
                if (!known and Rules.templateMentionsBinder(node.template, idx)) return null;
            }
            made.* = .{ .template = node.template, .values = full, .goal = node.goal };
        }
        return checks;
    }

    /// The premises of a step are proved: its postponed node `made`,
    /// instantiated and in normal form, must unify with its goal node.
    /// Stops at the first unifier `tally` does not pass, which stays in
    /// force.
    fn check(self: *Prover, made: *const Check, tally: *Tally) Error!bool {
        const instance = self.terms.instantiate(made.template, made.values) catch |err| switch (err) {
            error.Unsupported => return false,
            else => |e| return e,
        };
        const resolved = try self.terms.resolveGoal(instance);
        const normal = (try self.terms.normalForm(resolved)) orelse resolved;
        // A substitution of a term still open has no normal form yet; the
        // one taken over stand-ins binds what the goal fixes.
        if (try self.wvars.holdsWVar(normal)) if (try self.terms.openNormalForm(normal)) |open| {
            var verifier = Verifier{ .prover = self, .instance = resolved, .goal = made.goal, .tally = tally };
            return self.terms.unify(open, made.goal, Verifier, &verifier);
        };
        return self.terms.unify(normal, made.goal, Tally, tally);
    }

    /// The premises of an abstraction's step are proved: the checker's
    /// walk reads the target off the view's two sides as they stand, the
    /// hole's eigenvariable at each site of the plugs. A side or plug
    /// still holding a wvar would make the walk guess, so the step fails
    /// then.
    fn abstractTarget(self: *Prover, made: *const Abstract) Error!bool {
        const decl = made.abstraction.decl;
        if (!try self.inputsFixed(decl, made.values, &.{})) return false;
        const bindings = try self.allocator.alloc(?ExprId, made.abstraction.view.num_binders);
        defer self.allocator.free(bindings);
        @memset(bindings, null);
        for (abstractInputs(decl)) |idx| bindings[idx] = try self.terms.resolveGoal(made.values[idx]);
        bindings[decl.hole_view_idx] = made.values[decl.hole_view_idx];
        const value = (DerivedBindings.abstractAsIs(self.terms.theorem, self.context.env, decl, bindings) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return false,
        }) orelse return false;
        // A line may have written the target (`pinWritten`).
        const target = self.wvars.resolve(made.values[decl.target_view_idx]);
        if (self.wvars.of(target)) |idx| return self.wvars.bind(idx, value);
        return target == value;
    }

    /// The premises of a step whose witnesses `reads` have no syntactic
    /// instance are proved: each witness is read off the source a closure
    /// fixed, as the checker reads the rule's `@recover`. A source or
    /// pattern still holding a wvar would make the reading a guess, so the
    /// step fails then. A pattern that accepts the source without showing
    /// the hole leaves the witness to close-out.
    fn readBack(self: *Prover, reads: []const Recover) Error!bool {
        for (reads) |read| {
            const source = try self.terms.resolveGoal(read.source);
            const pattern = try self.terms.resolveGoal(read.values[read.witness.pattern]);
            const hole = self.wvars.resolve(read.values[read.witness.hole]);
            if (try self.wvars.holdsWVar(source) or try self.wvars.holdsWVar(pattern) or self.wvars.of(hole) != null) return false;
            const reading = DerivedBindings.concreteRecoverCandidate(
                self.terms.theorem,
                self.context.env,
                self.context.registry,
                source,
                pattern,
                hole,
                read.sort_name,
                false,
            ) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => return false,
            };
            const value = switch (reading) {
                .found => |found| found,
                .vacuous => continue,
                .none => return false,
            };
            const target = self.wvars.resolve(read.values[read.witness.arg]);
            if (self.wvars.of(target)) |idx| {
                if (!try self.wvars.bind(idx, value)) return false;
            } else if (target != value) return false;
        }
        return true;
    }

    /// The wvars a step by `decl` reads (`walkInputs`), on `records`.
    /// The walk ties each to the step's goal, which a rule closing a
    /// premise does not see: a proof the search made up for a hole that
    /// holds one would be any theorem at all, kept only if the walk then
    /// happens to accept it. So a fact fixes it (`Goal.read`).
    fn readByWalk(self: *Prover, decl: AbstractDecl, values: []const ExprId) Error![]const u32 {
        var held = std.ArrayListUnmanaged(u32).empty;
        try self.walkInputs(self.records.allocator(), decl, values, &held);
        return held.items;
    }

    /// The wvars, other than eigenvariables, that the inputs of `decl`'s
    /// walk hold unbound in the view binder values `values`, to `out`.
    fn walkInputs(
        self: *Prover,
        allocator: std.mem.Allocator,
        decl: AbstractDecl,
        values: []const ExprId,
        out: *std.ArrayListUnmanaged(u32),
    ) Error!void {
        for (abstractInputs(decl)) |idx| try self.wvars.collectUnbound(allocator, values[idx], out);
        var kept: usize = 0;
        for (out.items) |wvar| {
            if (self.wvars.isEigen(wvar)) continue;
            out.items[kept] = wvar;
            kept += 1;
        }
        out.shrinkRetainingCapacity(kept);
    }

    /// Whether every wvar the inputs of `decl`'s walk hold unbound in the
    /// view binder values `values`, other than an eigenvariable, is one
    /// `rest` holds: the premises still to come, as no other goal is
    /// proved before the walk.
    fn inputsFixed(self: *Prover, decl: AbstractDecl, values: []const ExprId, rest: []const ExprId) Error!bool {
        var pending = std.ArrayListUnmanaged(u32).empty;
        defer pending.deinit(self.allocator);
        for (rest) |expr| try self.wvars.collectUnbound(self.allocator, expr, &pending);
        var held = std.ArrayListUnmanaged(u32).empty;
        defer held.deinit(self.allocator);
        try self.walkInputs(self.allocator, decl, values, &held);
        for (held.items) |wvar| {
            if (std.mem.indexOfScalar(u32, pending.items, wvar) == null) return false;
        }
        return true;
    }

    /// The binder values `full` of a step by `entry`, an abstraction, over
    /// the view's binders, as the rule's.
    fn ruleBindings(self: *Prover, entry: *const catalog_mod.Rule, full: []const ExprId) Error![]const ExprId {
        const out = try self.records.allocator().alloc(ExprId, self.context.env.rules.items[entry.rule_id].args.len);
        for (entry.abstraction.?.view.binder_map, full) |arg, value| {
            if (arg) |idx| out[idx] = value;
        }
        return out;
    }

    /// The unifier's sink for a check taken over stand-ins: with the wvars
    /// the goal bound, the instance's normal form must meet the goal. Where
    /// a wvar is left open, it keeps out of the instance's bound variables,
    /// as its stand-in did, and the normal form over stand-ins stands.
    const Verifier = struct {
        prover: *Prover,
        instance: ExprId,
        goal: ExprId,
        tally: *Tally,

        pub const Error = ProveError;

        pub fn choices(self: *Verifier) *terms_mod.Choices {
            return &self.tally.route;
        }

        pub fn match(self: *Verifier, _: []const ?ExprId) ProveError!bool {
            const terms = self.prover.terms;
            const wvars = self.prover.wvars;
            const resolved = try terms.resolveGoal(self.instance);
            const normal = (try terms.normalForm(resolved)) orelse resolved;
            const open = if (try wvars.holdsWVar(normal)) (try terms.openNormalForm(normal)) orelse normal else normal;
            if (open == normal) return terms.unify(normal, self.goal, Tally, self.tally);
            const mark = wvars.mark();
            var bound = std.ArrayListUnmanaged(ExprId).empty;
            defer bound.deinit(self.prover.allocator);
            try wvars.collectBound(self.prover.allocator, resolved, &bound);
            var held = std.ArrayListUnmanaged(u32).empty;
            defer held.deinit(self.prover.allocator);
            try wvars.collectUnbound(self.prover.allocator, normal, &held);
            for (held.items) |idx| try wvars.narrowCapture(idx, bound.items);
            // The unifier the tally stops at stays in force, and so does
            // what it stands on.
            const stopped = try terms.unify(open, self.goal, Tally, self.tally);
            if (!stopped) wvars.rollback(mark);
            return stopped;
        }
    };

    /// The agenda that proves the premises of the step `made` sets up, in
    /// `order`, and then goes on as the step says (`Attempt.after`); the
    /// cells are on `records`.
    fn premiseAgenda(self: *Prover, applier: *const Applier, made: *const Attempt, order: []const usize) Error!*const Agenda {
        const allocator = self.records.allocator();
        const exprs = made.exprs;
        const cells = try allocator.alloc(Agenda, exprs.len);
        // An abstraction's inputs are checked after each premise against
        // those still to come.
        const ready_cells = try allocator.alloc(Agenda, if (made.abstract != null) exprs.len else 0);
        const ordered = try allocator.alloc(ExprId, ready_cells.len);
        for (ordered, 0..) |*expr, at| expr.* = exprs[order[at]];
        const readies = try allocator.alloc(Ready, ready_cells.len);
        var head = made.after;
        var at = exprs.len;
        while (at > 0) {
            at -= 1;
            const idx = order[at];
            // After the last premise, the abstraction itself checks them.
            if (made.abstract) |abstract| if (at + 1 < exprs.len) {
                readies[at] = .{ .abstract = abstract, .rest = ordered[at + 1 ..] };
                ready_cells[at] = .{ .item = .{ .ready = &readies[at] }, .next = head };
                head = &ready_cells[at];
            };
            cells[at] = .{
                .item = .{ .goal = .{
                    .expr = exprs[idx],
                    .depth = applier.premise_depth,
                    .slot = if (made.slots) |slots| slots[idx] else &made.children[idx],
                    .path = applier.path,
                    .bridged = if (applier.bridges()) applier.target else null,
                    .pass = applier.pass,
                    .read = if (applier.plan) |plan| (if (plan.premises[idx] == .hole) applier.read else &.{}) else &.{},
                    .plan = if (applier.plan) |plan| planOf(&plan.premises[idx]) else null,
                    .hole = if (applier.plan) |plan| holeOf(&plan.premises[idx]) else null,
                    .facts = applier.frame.goal.facts,
                    .case_facts = if (applier.premise_depth == applier.frame.goal.depth) applier.frame.goal.case_facts else null,
                } },
                .next = head,
            };
            head = &cells[at];
        }
        const pin_cells = try allocator.alloc(Agenda, applier.pins.len);
        for (pin_cells, applier.pins) |*cell, *pin| {
            cell.* = .{ .item = .{ .pin = pin }, .next = head };
            head = cell;
        }
        return head;
    }

    /// The order to prove the premises `exprs` in, as indices into `order`.
    /// Those a fact might close go first: closing them binds the cut
    /// wvars the others share, and the more of those a premise holds, the
    /// earlier it goes (`or_elim`'s major premise fixes what both minor
    /// ones take). A fact that might close a premise only once a
    /// definition unfolds (`cb_branch` for `p ∨ q`) breaks no tie. A
    /// premise that states nothing (`statesNothing`: `mp`'s `p`) goes
    /// last when a sibling that states something holds one of its
    /// unknowns: any fact fits it, so closing it first only guesses what
    /// the sibling fixes. The
    /// other premises a fact might close that hold
    /// an unbound cut wvar of the first go to `firsts`, to go first in its
    /// stead if it fails, and so does one no fact might close that holds
    /// every such wvar of the first: a rule closing it fixes what the first
    /// only guessed from the facts.
    fn orderPremises(
        self: *Prover,
        exprs: []const ExprId,
        order: []usize,
        firsts: *std.ArrayListUnmanaged(usize),
    ) Error!void {
        const Rank = struct {
            /// 0: a fact might close the premise; 1: none might; 2: it
            /// states nothing, and a sibling that states something holds
            /// one of its unknowns.
            class: u2,
            cuts: usize,
            /// A fact might close it without unfolding.
            strict: bool,

            fn before(ranks: []const @This(), lhs: usize, rhs: usize) bool {
                const a = ranks[lhs];
                const b = ranks[rhs];
                if (a.class != b.class) return a.class < b.class;
                if (a.cuts != b.cuts) return a.cuts > b.cuts;
                if (a.strict != b.strict) return a.strict;
                return lhs < rhs;
            }
        };
        const ranks = try self.allocator.alloc(Rank, exprs.len);
        defer self.allocator.free(ranks);
        var held = std.ArrayListUnmanaged(u32).empty;
        defer held.deinit(self.allocator);
        for (ranks, exprs) |*rank, expr| {
            rank.* = .{ .class = 1, .cuts = 0, .strict = false };
            var picks = self.facts.index.query(self.terms, expr, self.facts.scratch);
            while (picks.next()) |n| {
                const fact = self.facts.facts[n];
                if (try self.terms.mightEqual(fact.expr, expr, .strict)) {
                    rank.* = .{ .class = 0, .cuts = 0, .strict = true };
                    break;
                }
                if (try self.terms.mightEqual(fact.expr, expr, .unfolding)) rank.class = 0;
            }
            if (rank.class != 0) continue;
            held.clearRetainingCapacity();
            try self.wvars.collectUnbound(self.allocator, expr, &held);
            for (held.items) |idx| {
                if (self.wvars.vars.items[idx].cut) rank.cuts += 1;
            }
        }
        // A premise that states nothing waits for any sibling that says
        // something of one of its unknowns.
        const nothing = try self.allocator.alloc(bool, exprs.len);
        defer self.allocator.free(nothing);
        for (nothing, exprs) |*flag, expr| flag.* = try self.statesNothing(expr, null);
        var unknowns = std.ArrayListUnmanaged(u32).empty;
        defer unknowns.deinit(self.allocator);
        for (ranks, exprs, nothing, 0..) |*rank, expr, waits, idx| {
            if (!waits) continue;
            unknowns.clearRetainingCapacity();
            _ = try self.statesNothing(expr, &unknowns);
            siblings: for (exprs, nothing, 0..) |sibling, also, sibling_idx| {
                if (sibling_idx == idx or also) continue;
                held.clearRetainingCapacity();
                try self.wvars.collectUnbound(self.allocator, sibling, &held);
                for (unknowns.items) |wvar| {
                    if (std.mem.indexOfScalar(u32, held.items, wvar) == null) continue;
                    rank.class = 2;
                    break :siblings;
                }
            }
        }
        for (order, 0..) |*slot, idx| slot.* = idx;
        std.mem.sort(usize, order, @as([]const Rank, ranks), Rank.before);

        if (order.len < 2 or ranks[order[0]].cuts == 0) return;
        var first_cuts = std.ArrayListUnmanaged(u32).empty;
        defer first_cuts.deinit(self.allocator);
        try self.wvars.collectUnbound(self.allocator, exprs[order[0]], &first_cuts);
        for (order[1..]) |idx| {
            if (ranks[idx].class == 2) continue;
            held.clearRetainingCapacity();
            try self.wvars.collectUnbound(self.allocator, exprs[idx], &held);
            var holds_one = false;
            var holds_all = true;
            for (first_cuts.items) |wvar| {
                if (!self.wvars.vars.items[wvar].cut) continue;
                if (std.mem.indexOfScalar(u32, held.items, wvar) != null) holds_one = true else holds_all = false;
            }
            if (if (ranks[idx].class == 0) holds_one else holds_all) try firsts.append(self.allocator, idx);
        }
    }

    /// Fill `entry`'s witnesses in `full` (a fresh wvar for each γ, an
    /// eigenvariable introduced at `goal` for each δ) and return the view's
    /// binder values with the witnesses' sources set; the caller sets the
    /// others once the step's cuts and shares are filled. A witness whose
    /// instance has no syntactic form yet (`Terms.swap`, or a pattern or
    /// hole a cut leaves to a premise) gets a cut wvar for its source
    /// instead, and goes on `reads`. With `holes`, a step to plan, the
    /// wvars are hole wvars.
    fn witness(
        self: *Prover,
        entry: *const catalog_mod.Rule,
        view: *const ViewDecl,
        full: []ExprId,
        filled: []bool,
        goal: ExprId,
        holes: bool,
        reads: *std.ArrayListUnmanaged(Recover),
    ) Error![]ExprId {
        const rule = &self.context.env.rules.items[entry.rule_id];
        // Null for a witness whose pattern or hole a cut fills.
        const patterns = try self.records.allocator().alloc(?ExprId, entry.witnesses.len);
        for (entry.witnesses, patterns) |w, *pattern| {
            const known = filled[w.pattern] and filled[w.hole];
            pattern.* = if (known) try self.wvars.deref(full[w.pattern], null) else null;
            const sort_name = rule.args[w.arg].sort_name;
            switch (w.kind) {
                .gamma => {
                    var capture = std.ArrayListUnmanaged(ExprId).empty;
                    if (pattern.*) |at| try self.terms.boundAround(self.records.allocator(), at, full[w.hole], &capture);
                    full[w.arg] = if (holes)
                        try self.wvars.mintHole(sort_name, capture.items)
                    else
                        try self.wvars.mint(sort_name, capture.items, false);
                },
                // Kept out of the goal, or, when an argument may hold it
                // (`ex_elim_sub`'s `g: ctx x u`), out of the arguments that
                // do not depend on it once all are filled (`barWitnesses`).
                .delta => {
                    const fresh_in: ?[]const ExprId = if (Rules.isEigenvariable(rule.args, w.arg)) null else &.{};
                    full[w.arg] = try self.wvars.introduce(sort_name, goal, fresh_in);
                },
            }
            filled[w.arg] = true;
        }
        const values = try self.records.allocator().alloc(ExprId, view.num_binders);
        for (entry.witnesses, patterns) |w, pattern| {
            if (pattern) |at| if (try self.terms.swap(at, full[w.hole], full[w.arg])) |instance| {
                values[w.source] = instance;
                continue;
            };
            const source_sort = view.arg_infos[w.source].sort_name;
            values[w.source] = if (holes)
                try self.wvars.mintHole(source_sort, &.{})
            else
                try self.wvars.mint(source_sort, &.{}, true);
            try reads.append(self.records.allocator(), .{
                .witness = w,
                .values = full,
                .source = values[w.source],
                .sort_name = rule.args[w.arg].sort_name,
            });
        }
        return values;
    }

    /// Bar each δ witness of `entry` that an argument may hold from the
    /// step's arguments `full` that do not depend on it, but for those
    /// that `@freshen` lets hold it bound, which go on `frees`; false when
    /// one holds it.
    fn barWitnesses(self: *Prover, entry: *const catalog_mod.Rule, full: []const ExprId, frees: *std.ArrayListUnmanaged(Free)) Error!bool {
        const args = self.context.env.rules.items[entry.rule_id].args;
        var others = std.ArrayListUnmanaged(ExprId).empty;
        defer others.deinit(self.allocator);
        for (entry.witnesses) |w| {
            if (w.kind != .delta or Rules.isEigenvariable(args, w.arg)) continue;
            others.clearRetainingCapacity();
            for (args, full, 0..) |other, value, idx| {
                if (idx == w.arg or other.deps & args[w.arg].deps != 0) continue;
                if (self.freshens(entry.rule_id, idx, w.arg)) {
                    try frees.append(self.records.allocator(), .{ .eigen = full[w.arg], .value = value });
                } else try others.append(self.allocator, value);
            }
            if (!try self.wvars.bar(self.wvars.of(full[w.arg]).?, others.items)) return false;
        }
        return true;
    }

    /// The premises of a step are proved: each eigenvariable of `frees`
    /// is held by its argument only under the argument's own binders,
    /// which the checker's `@freshen` renames. One still unnamed is kept
    /// out of the argument altogether.
    fn keptFree(self: *Prover, frees: []const Free) Error!bool {
        for (frees) |free| {
            const variable = self.wvars.resolve(free.eigen);
            if (self.wvars.of(variable)) |idx| {
                if (!try self.wvars.bar(idx, &.{free.value})) return false;
                continue;
            }
            if (self.terms.holdsFree(free.value, variable)) return false;
            try self.terms.keepOut(free.value, variable);
        }
        return true;
    }

    /// Whether a goal whose unbound cut wvars were `cuts` has none, or the
    /// match just made binds one, or postponed a conclusion node against a
    /// part of the goal holding one, which the node's check binds.
    fn bindsCut(self: *Prover, cuts: []const u32) Error!bool {
        if (cuts.len == 0) return true;
        for (cuts) |idx| {
            if (self.wvars.vars.items[idx].value != null) return true;
        }
        var held = std.ArrayListUnmanaged(u32).empty;
        defer held.deinit(self.allocator);
        var node = self.terms.postponed;
        while (node) |cell| : (node = cell.next) {
            held.clearRetainingCapacity();
            try self.wvars.collectUnbound(self.allocator, cell.goal, &held);
            for (held.items) |idx| {
                if (std.mem.indexOfScalar(u32, cuts, idx) != null) return true;
            }
        }
        return false;
    }

    /// The binders of `entry`'s eigenvariables, as a dependency mask.
    fn eigenDeps(self: *const Prover, entry: *const catalog_mod.Rule) u64 {
        const args = entry.statement(self.context).args;
        var deps: u64 = 0;
        for (entry.cuts) |c| {
            if (c.kind == .delta) deps |= args[c.arg].deps;
        }
        for (entry.witnesses) |w| {
            if (w.kind == .delta) deps |= args[w.arg].deps;
        }
        return deps;
    }

    /// The step by `entry` has introduced eigenvariables, those of level
    /// `first` and above among its binder values `full`. An argument that
    /// depends on a binder may hold that binder's variable, so a wvar the
    /// match left in such an argument, older than the eigenvariable, may
    /// hold it too (`clam_elim_mem`'s `G H: hyps x`, matched to parts of a
    /// line's context hole before `x` has its eigenvariable): its level
    /// rises above the eigenvariables the argument depends on. Not where
    /// that would let in another eigenvariable the wvar must stay clear
    /// of: one of the step the argument does not depend on, or one the
    /// branch introduced before the step (`live`, `WVars.live` then) that
    /// the wvar is too old to hold. Nor a wvar that an argument which must
    /// stay clear of the eigenvariable holds as well.
    ///
    /// Whether a goal's own wvar is too old turns on what the branch
    /// introduced before the goal, which the goal's key does not say. A
    /// goal that fails with one kept so is memoized all the same, and may
    /// then fail from memory on a branch where the raise would go
    /// through, as it failed before there was a raise: leaving such
    /// failures out of the memo costs the search a tenth of its work and
    /// more where eigenvariables nest (Pelletier 36 goes over budget).
    fn openToEigens(
        self: *Prover,
        entry: *const catalog_mod.Rule,
        full: []const ExprId,
        filled: []const bool,
        first: u32,
        live: u32,
    ) Error!void {
        const args = entry.statement(self.context).args;
        var held = std.ArrayListUnmanaged(u32).empty;
        defer held.deinit(self.allocator);
        next_arg: for (args, full, filled, 0..) |arg, value, known, idx| {
            if (!known or arg.bound) continue;
            // One above the youngest eigenvariable the argument depends on.
            var top: u32 = 0;
            for (args, full, filled) |binder, eigen, made| {
                if (!made or !binder.bound or arg.deps & binder.deps == 0) continue;
                const level = self.stepEigen(eigen, first) orelse continue;
                top = @max(top, level + 1);
            }
            if (top == 0) continue;
            for (args, full, filled) |binder, eigen, made| {
                if (!made or !binder.bound or arg.deps & binder.deps != 0) continue;
                const level = self.stepEigen(eigen, first) orelse continue;
                if (level < top) continue :next_arg;
            }
            held.clearRetainingCapacity();
            try self.wvars.collectUnbound(self.allocator, value, &held);
            next_wvar: for (held.items) |wvar| {
                const at = self.wvars.vars.items[wvar];
                if (at.introduced_at != null or at.level >= top) continue;
                for (args, full, filled, 0..) |other, other_value, other_known, other_idx| {
                    if (!other_known or other_idx == idx or other.bound) continue;
                    // An argument some eigenvariable below `top` is kept
                    // out of.
                    const clear = for (args, full, filled) |binder, eigen, made| {
                        if (!made or !binder.bound or other.deps & binder.deps != 0) continue;
                        const level = self.stepEigen(eigen, first) orelse continue;
                        if (level < top) break true;
                    } else false;
                    if (clear and self.wvars.mentions(other_value, at.expr)) continue :next_wvar;
                }
                if (at.level < live) continue;
                try self.wvars.raise(wvar, top);
            }
        }
    }

    /// The level of `value`, when it is an unbound eigenvariable
    /// introduced at level `first` or above; null for any other value.
    fn stepEigen(self: *const Prover, value: ExprId, first: u32) ?u32 {
        const wvar = self.wvars.of(self.wvars.resolve(value)) orelse return null;
        const at = self.wvars.vars.items[wvar];
        if (at.introduced_at == null or at.name or at.level < first) return null;
        return at.level;
    }

    /// Fill the shares of `entry` the match left unbound with fresh wvars:
    /// those that depend on an eigenvariable of the step when `dependent`,
    /// the others otherwise.
    fn share(
        self: *Prover,
        entry: *const catalog_mod.Rule,
        eigen_deps: u64,
        dependent: bool,
        full: []ExprId,
        filled: []bool,
        shares: *std.ArrayListUnmanaged(u32),
    ) Error!void {
        const args = entry.statement(self.context).args;
        for (entry.shares) |arg| {
            if (filled[arg] or (args[arg].deps & eigen_deps != 0) != dependent) continue;
            full[arg] = try self.wvars.mint(args[arg].sort_name, &.{}, false);
            filled[arg] = true;
            try shares.append(self.records.allocator(), self.wvars.of(full[arg]).?);
        }
    }

    /// `key`, the key of a goal holding shares whose wvars in key order are
    /// `order`, extended by each split on the chain whose unbound shares it
    /// holds: which of the goal's wvars those are, the values of the bound
    /// ones, the bag's members and the ones its template took. What the
    /// goal's rules see (`nextWay`) and the checks its steps make
    /// (`sharesFit`) depend on no more. Null when the shares do not fit
    /// now, or a member or bound share of a split holds a wvar, which the
    /// goal's search might bind.
    fn sharedKey(self: *Prover, key: []const u8, order: []const u32) Error!?[]const u8 {
        if (!try self.sharesFit()) return null;
        const allocator = self.records.allocator();
        var out = std.ArrayListUnmanaged(u8).empty;
        try out.appendSlice(allocator, key);
        var at = self.splits;
        while (at) |split| : (at = split.outer) {
            var holds = false;
            for (split.shares) |idx| {
                if (self.wvars.vars.items[idx].value == null and std.mem.indexOfScalar(u32, order, idx) != null) holds = true;
            }
            for (split.shares) |idx| {
                if (self.wvars.vars.items[idx].value) |value| {
                    const resolved = try self.terms.resolveGoal(value);
                    if (try self.wvars.holdsWVar(resolved)) return null;
                    if (holds) try appendTagged(allocator, &out, 'v', resolved);
                } else if (holds) {
                    const pos: u32 = if (std.mem.indexOfScalar(u32, order, idx)) |found| @intCast(found) else std.math.maxInt(u32);
                    try appendTagged(allocator, &out, 'h', pos);
                }
            }
            for (split.bag.members) |member| {
                const resolved = try self.terms.resolveGoal(member);
                if (try self.wvars.holdsWVar(resolved)) return null;
                if (holds) try appendTagged(allocator, &out, 'm', resolved);
            }
            if (holds) try appendTagged(allocator, &out, 't', split.bag.taken);
        }
        return out.items;
    }

    fn appendTagged(allocator: std.mem.Allocator, out: *std.ArrayListUnmanaged(u8), tag: u8, value: anytype) Error!void {
        try out.append(allocator, tag);
        try out.appendSlice(allocator, std.mem.asBytes(&value));
    }

    /// The split the unbound wvar `idx` is an open part of (`openParts`),
    /// if any, from `first` outwards.
    fn splitOf(self: *Prover, first: ?*const Split, idx: u32) Error!?*const Split {
        var parts = std.ArrayListUnmanaged(u32).empty;
        defer parts.deinit(self.allocator);
        var at = first;
        while (at) |split| : (at = split.outer) {
            if (std.mem.indexOfScalar(u32, split.shares, idx) != null) return split;
            if (!std.mem.eql(u8, self.wvars.vars.items[idx].sort_name, self.wvars.vars.items[split.shares[0]].sort_name)) continue;
            parts.clearRetainingCapacity();
            try self.openParts(split, &parts);
            if (std.mem.indexOfScalar(u32, parts.items, idx) != null) return split;
        }
        return null;
    }

    /// The open parts of `split`'s bag, into `out`: its unbound shares,
    /// and the unbound wvars of the bag's sort that a bound share holds and
    /// the bag does not. Such a wvar stands for a part of the bag (`Terms`
    /// `pairBags`), such as the rest of a share a rule's conclusion took
    /// members of (`Terms` `growShare`), and is settled like a share.
    fn openParts(self: *Prover, split: *const Split, out: *std.ArrayListUnmanaged(u32)) Error!void {
        for (split.shares) |idx| {
            if (self.wvars.vars.items[idx].value == null) try out.append(self.allocator, idx);
        }
        const bag = split.bag;
        const sort = self.wvars.vars.items[split.shares[0]].sort_name;
        var members: ?AcuiBag.ExprBag = null;
        for (split.shares) |idx| {
            const value = self.wvars.vars.items[idx].value orelse continue;
            var held: AcuiBag.ExprBag = undefined;
            try self.terms.bagMembers(bag.combiner, try self.terms.resolveGoal(value), &held);
            for (held.slice()) |member| {
                const part = self.wvars.of(member) orelse continue;
                if (!std.mem.eql(u8, self.wvars.vars.items[part].sort_name, sort)) continue;
                if (members == null) {
                    members = .{};
                    _ = try self.bagNow(split, &members.?);
                }
                if (std.mem.indexOfScalar(ExprId, members.?.slice(), member) != null) continue;
                if (std.mem.indexOfScalar(u32, out.items, part) == null) try out.append(self.allocator, part);
            }
        }
    }

    /// Whether an open part of `split` other than those in `held` is left.
    fn othersOpen(self: *Prover, split: *const Split, held: []const u32) Error!bool {
        var parts = std.ArrayListUnmanaged(u32).empty;
        defer parts.deinit(self.allocator);
        try self.openParts(split, &parts);
        for (parts.items) |idx| {
            if (std.mem.indexOfScalar(u32, held, idx) == null) return true;
        }
        return false;
    }

    /// The members of `split`'s bag as they now stand, into `out`, which is
    /// empty, and which of them the template's own members took. A member
    /// that was an open part of a split further out counts as what it was
    /// bound to. Under a set law each member is there once.
    fn bagNow(self: *Prover, split: *const Split, out: *AcuiBag.ExprBag) Error!u64 {
        const bag = split.bag;
        const idempotent = bag.combiner.law.isIdempotent();
        var taken: u64 = 0;
        for (bag.members, 0..) |raw, from| {
            const was_taken = bag.taken & (@as(u64, 1) << @intCast(from)) != 0;
            var held: AcuiBag.ExprBag = .{};
            const now = try self.terms.resolveGoal(raw);
            if (now == raw) _ = held.append(raw) else try self.terms.bagMembers(bag.combiner, now, &held);
            for (held.slice()) |member| {
                const known = if (idempotent) std.mem.indexOfScalar(ExprId, out.slice(), member) else null;
                const at = known orelse out.len;
                if (known == null and !out.append(member)) return error.Unsupported;
                if (was_taken) taken |= @as(u64, 1) << @intCast(at);
            }
        }
        return taken;
    }

    /// The whole of `split`'s bag as one expression. A part of it that a
    /// split further out leaves open is bound to the whole of that one's
    /// bag. Null when that is refused, or for an empty bag with no unit.
    fn wholeBag(self: *Prover, split: *const Split) Error!?ExprId {
        var members: AcuiBag.ExprBag = .{};
        _ = try self.bagNow(split, &members);
        for (members.slice()) |member| {
            const part = self.wvars.of(member) orelse continue;
            const outer = try self.splitOf(split.outer, part) orelse continue;
            // The whole of an earlier part's bag may have bound this one.
            if (!outer.divides or self.wvars.vars.items[part].value != null) continue;
            const value = try self.wholeBag(outer) orelse return null;
            if (!try self.wvars.bind(part, value)) return null;
        }
        members = .{};
        _ = try self.bagNow(split, &members);
        return self.terms.buildBag(split.bag.combiner, &members);
    }

    /// What the unbound wvar `idx` may still come to hold, into `out`,
    /// which is empty, when it is an open part of a split, from `first`
    /// outwards, that others may divide: the split's bag, with what each
    /// open part in it may hold in the part's place. False when it is none.
    fn mayHold(self: *Prover, first: ?*const Split, idx: u32, out: *AcuiBag.ExprBag) Error!bool {
        const own = try self.splitOf(first, idx) orelse return false;
        if (!own.divides) return false;
        _ = try self.bagNow(own, out);
        var parts = std.ArrayListUnmanaged(u32).empty;
        defer parts.deinit(self.allocator);
        // The parts in a split's bag are of splits further out, so one walk
        // outwards replaces them all.
        var at = own.outer;
        while (at) |split| : (at = split.outer) {
            if (!split.divides) continue;
            parts.clearRetainingCapacity();
            try self.openParts(split, &parts);
            var kept: AcuiBag.ExprBag = .{};
            for (out.slice()) |member| {
                const part = self.wvars.of(member);
                if (part == null or std.mem.indexOfScalar(u32, parts.items, part.?) == null) _ = kept.append(member);
            }
            if (kept.len == out.len) continue;
            var members: AcuiBag.ExprBag = .{};
            _ = try self.bagNow(split, &members);
            for (members.slice()) |member| {
                if (!kept.appendDistinct(member)) return error.Unsupported;
            }
            out.* = kept;
        }
        return true;
    }

    /// Take `member`, which `mayHold` lists, out of the open part `idx` of a
    /// split, from `first` outwards: bind the part to the member and a new
    /// open part, and return that one. Null, binding nothing, when a part
    /// it is taken out of may not have it as its value.
    fn draw(self: *Prover, first: ?*const Split, idx: u32, member: ExprId) Error!?ExprId {
        const split = (try self.splitOf(first, idx)).?;
        const start = self.wvars.mark();
        var members: AcuiBag.ExprBag = .{};
        _ = try self.bagNow(split, &members);
        if (!try self.drawFromAny(split.outer, members.slice(), member)) return null;
        const rest = try self.wvars.mint(self.wvars.vars.items[idx].sort_name, &.{}, false);
        members = .{};
        _ = members.append(member);
        _ = members.append(rest);
        const value = (try self.terms.buildBag(split.bag.combiner, &members)).?;
        if (try self.wvars.bind(idx, value)) return rest;
        self.wvars.rollback(start);
        return null;
    }

    /// Whether `member` is one of the bag `members`, or can be made one by
    /// taking it out of an open part among them (`draw`), as is then done.
    fn drawFromAny(self: *Prover, first: ?*const Split, members: []const ExprId, member: ExprId) Error!bool {
        if (std.mem.indexOfScalar(ExprId, members, member) != null) return true;
        for (members) |other| {
            const part = self.wvars.of(other) orelse continue;
            var held: AcuiBag.ExprBag = .{};
            if (!try self.mayHold(first, part, &held)) continue;
            if (std.mem.indexOfScalar(ExprId, held.slice(), member) == null) continue;
            if (try self.draw(first, part, member) != null) return true;
        }
        return false;
    }

    /// Settle the parts of `split`'s bag that splits further out leave open:
    /// a member only a share holds, such as one of a context the line
    /// writes, is taken out of one of them, and what the shares then do not
    /// hold of them is nothing. False when a binding is refused.
    fn settleOuter(self: *Prover, split: *const Split) Error!bool {
        for (split.shares) |idx| {
            var held: AcuiBag.ExprBag = undefined;
            try self.terms.bagMembers(split.bag.combiner, try self.terms.resolveGoal(self.wvars.vars.items[idx].expr), &held);
            for (held.slice()) |member| {
                var members: AcuiBag.ExprBag = .{};
                _ = try self.bagNow(split, &members);
                // One that is in none may still unify with a member.
                _ = try self.drawFromAny(split.outer, members.slice(), member);
            }
        }
        var unheld: AcuiBag.ExprBag = .{};
        if (!try self.left(split, &unheld)) return false;
        for (unheld.slice()) |member| {
            const part = self.wvars.of(member) orelse continue;
            if (try self.splitOf(split.outer, part) == null) continue;
            const none = (try split.bag.combiner.build(self.terms.theorem, &.{})) orelse return false;
            if (!try self.wvars.bind(part, none)) return false;
        }
        return true;
    }

    /// The members the unbound wvar `idx` may take, into `out`, with its
    /// bag's combiner: those the remainder holds (`left`), or, under a set
    /// law, all the bag's. Null when `idx` is no open part of a split, a
    /// bound share holds more than the bag has, or the bag has a set law
    /// and the step is not `written` on the line (`nextWay`).
    fn shareMembers(self: *Prover, idx: u32, written: bool, out: *AcuiBag.ExprBag) Error!?AcuiBag.Combiner {
        const split = try self.splitOf(self.splits, idx) orelse return null;
        if (split.bag.combiner.law.isIdempotent()) {
            if (!written) return null;
            _ = try self.bagNow(split, out);
            return split.bag.combiner;
        }
        if (!try self.left(split, out)) return null;
        return split.bag.combiner;
    }

    /// The split of the first unbound share `expr` holds, with the unbound
    /// shares of that split it holds in `held`; null when it holds none.
    fn heldShares(self: *Prover, expr: ExprId, held: *std.ArrayListUnmanaged(u32)) Error!?*const Split {
        if (self.splits == null or !try self.wvars.holdsWVar(expr)) return null;
        try self.wvars.collectUnbound(self.allocator, expr, held);
        var found: ?*const Split = null;
        var kept: usize = 0;
        for (held.items) |idx| {
            const split = try self.splitOf(self.splits, idx) orelse continue;
            if (found == null) found = split;
            if (split != found.?) continue;
            held.items[kept] = idx;
            kept += 1;
        }
        held.shrinkRetainingCapacity(kept);
        return found;
    }

    /// The members of `split`'s bag, resolved, that neither the template's
    /// own members took nor a bound share holds, as one expression; null
    /// when there are none and the bag has no unit, or a bound share holds
    /// more than the bag has.
    fn remainder(self: *Prover, split: *const Split) Error!?ExprId {
        var members: AcuiBag.ExprBag = .{};
        if (!try self.left(split, &members)) return null;
        return self.terms.buildBag(split.bag.combiner, &members);
    }

    /// The members of `split`'s bag, resolved, that neither the template's
    /// own members took nor a bound share holds, into `out`, counted: each
    /// member a share holds takes one copy, or under a set law every copy. False
    /// when a share holds a bag member of which no copy is left without a
    /// set law. A share's member that is no bag member is left to `settle`.
    fn left(self: *Prover, split: *const Split, out: *AcuiBag.ExprBag) Error!bool {
        const bag = split.bag;
        var all: AcuiBag.ExprBag = .{};
        var used = try self.bagNow(split, &all);
        const idempotent = bag.combiner.law.isIdempotent();
        // An open part a share holds is held through it: only the
        // shares count.
        for (split.shares) |idx| {
            const value = self.wvars.vars.items[idx].value orelse continue;
            var held: AcuiBag.ExprBag = undefined;
            try self.terms.bagMembers(bag.combiner, try self.terms.resolveGoal(value), &held);
            held: for (held.slice()) |member| {
                var known = false;
                for (all.slice(), 0..) |candidate, at| {
                    if (candidate != member) continue;
                    known = true;
                    const bit = @as(u64, 1) << @intCast(at);
                    if (idempotent) {
                        used |= bit;
                        continue;
                    }
                    if (used & bit != 0) continue;
                    used |= bit;
                    continue :held;
                }
                if (known and !idempotent) return false;
            }
        }
        for (all.slice(), 0..) |member, at| {
            if (used & (@as(u64, 1) << @intCast(at)) == 0) _ = out.append(member);
        }
        return true;
    }

    /// Whether the shares hold every member of `split`'s bag the template's
    /// own members did not take (`left` leaves none).
    fn holdsRest(self: *Prover, split: *const Split) Error!bool {
        var unheld: AcuiBag.ExprBag = .{};
        return try self.left(split, &unheld) and unheld.len == 0;
    }

    /// Whether every bound share holds only members of its bag, as far as
    /// is known: a member that is none must still unify with one (`settle`),
    /// so it may not clash with them all (`Terms.mightEqual`).
    fn sharesFit(self: *Prover) Error!bool {
        var at = self.splits;
        while (at) |split| : (at = split.outer) {
            var members: AcuiBag.ExprBag = .{};
            // Null until a share needs the bag's members.
            var ground: ?bool = null;
            for (split.shares, split.fitted) |idx, *fitted| {
                const value = self.wvars.vars.items[idx].value orelse continue;
                if (fitted.* == value) continue;
                if (ground == null) {
                    ground = true;
                    _ = try self.bagNow(split, &members);
                    for (members.slice()) |member| {
                        if (try self.wvars.holdsWVar(member)) ground = false;
                    }
                }
                var held: AcuiBag.ExprBag = undefined;
                try self.terms.bagMembers(split.bag.combiner, try self.terms.resolveGoal(value), &held);
                for (held.slice()) |member| {
                    if (std.mem.indexOfScalar(ExprId, members.slice(), member) != null) continue;
                    for (members.slice()) |other| {
                        if (try self.terms.mightEqual(member, other, .unfolding)) break;
                    } else return false;
                }
                if (ground.? and !try self.wvars.holdsWVar(value)) fitted.* = value;
            }
        }
        return true;
    }

    /// The premises of `split`'s rule are proved: a share still unbound
    /// (one no premise holds) takes what the others leave, and then the
    /// shares must hold only members of the bag and every member the
    /// template's own members did not take. A share's member that is no
    /// bag member as it stands is one once it unifies with one: a fact may
    /// name the variable a step's eigenvariable in the bag becomes
    /// (`dvd_elim`'s `k` in `y = x * k`).
    fn settle(self: *Prover, split: *const Split, next: ?*const Agenda) Error!Move {
        var open = std.ArrayListUnmanaged(u32).empty;
        defer open.deinit(self.allocator);
        while (true) {
            open.clearRetainingCapacity();
            try self.openParts(split, &open);
            if (open.items.len == 0) break;
            const value = (try self.remainder(split)) orelse return .failed;
            if (!try self.wvars.bind(open.items[0], value)) return .failed;
        }
        if (split.divides and !try self.settleOuter(split)) return .failed;
        const bag = split.bag;
        var members: AcuiBag.ExprBag = .{};
        _ = try self.bagNow(split, &members);
        var strays = std.ArrayListUnmanaged(ExprId).empty;
        for (split.shares) |idx| {
            const value = try self.terms.resolveGoal(self.wvars.vars.items[idx].expr);
            var held: AcuiBag.ExprBag = undefined;
            try self.terms.bagMembers(bag.combiner, value, &held);
            for (held.slice()) |member| {
                if (std.mem.indexOfScalar(ExprId, members.slice(), member) == null) try strays.append(self.records.allocator(), member);
            }
        }
        // With no stray to place there is one way to go on, and no choice.
        if (strays.items.len == 0) return if (try self.holdsRest(split)) .{ .on = next } else .failed;
        return self.unifyFirst(.{ .strays = .{ .split = split, .list = strays.items } }, next);
    }

    /// Unify each share member in `strays` with a member of `split`'s bag,
    /// each way in turn, then check that the shares hold every member the
    /// template's own members did not take. Stops at the first way `tally`
    /// does not pass, which stays in force.
    fn placeStrays(self: *Prover, split: *const Split, strays: []const ExprId, tally: *Tally) Error!bool {
        if (strays.len == 0) return try self.holdsRest(split) and !tally.passes();
        // An earlier placement may have made it a member already.
        const stray = try self.terms.resolveGoal(strays[0]);
        var bag: AcuiBag.ExprBag = .{};
        _ = try self.bagNow(split, &bag);
        if (std.mem.indexOfScalar(ExprId, bag.slice(), stray) != null) return self.placeStrays(split, strays[1..], tally);
        const open = try self.wvars.holdsWVar(stray);
        const choices = &tally.route;
        const first = try choices.enter();
        errdefer choices.drop();
        for (bag.slice()[first..], first..) |member, at| {
            // Two distinct ground members never unify.
            if (!open and !try self.wvars.holdsWVar(member)) continue;
            choices.take(at);
            var placer = Placer{ .prover = self, .split = split, .rest = strays[1..], .tally = tally };
            if (try self.terms.unify(stray, member, Placer, &placer)) return true;
        }
        choices.leave();
        return false;
    }

    /// The unifier's sink that places the rest of a split's strays.
    const Placer = struct {
        prover: *Prover,
        split: *const Split,
        rest: []const ExprId,
        tally: *Tally,

        pub const Error = ProveError;

        pub fn choices(self: *Placer) *terms_mod.Choices {
            return &self.tally.route;
        }

        pub fn match(self: *Placer, _: []const ?ExprId) ProveError!bool {
            return self.prover.placeStrays(self.split, self.rest, self.tally);
        }
    };

    /// The run stopped at a match: keep its path (`trail`) in `route`, for
    /// the enumeration to be taken up again from. The old path is read no
    /// more, and its list is the next run's trail.
    fn keepPath(self: *Prover, route: *std.ArrayListUnmanaged(u32)) void {
        std.mem.swap(std.ArrayListUnmanaged(u32), route, &self.trail);
        self.trail.clearRetainingCapacity();
    }

    /// Go on with the first unifier of `of`, then `next`, leaving a
    /// choice for its others.
    fn unifyFirst(self: *Prover, of: Unifier.Of, next: ?*const Agenda) Error!Move {
        return self.unifyNext(try self.push(.{ .unifier = .{ .of = of, .next = next } }));
    }

    /// Go on with the next unifier of the innermost choice, `choice`: the
    /// unification is made again and stops at the first unifier not tried
    /// yet (`Tally`), which stays in force.
    fn unifyNext(self: *Prover, choice: *Choice) Error!Move {
        const unifier = &choice.what.unifier;
        var tally = Tally.after(self, unifier.tried, &unifier.route);
        const stopped = switch (unifier.of) {
            .pin => |pin| try self.terms.unify(pin.value, pin.written, Tally, &tally),
            .check => |made| try self.check(made, &tally),
            .strays => |strays| try self.placeStrays(strays.split, strays.list, &tally),
        };
        std.debug.assert(tally.seen >= unifier.tried);
        if (!stopped) return self.fail();
        unifier.tried = tally.seen;
        self.keepPath(&unifier.route);
        return .{ .on = unifier.next };
    }

    /// Keep each eigenvariable `cut` made out of the shares minted after it
    /// (`eigen_deps`) that do not depend on its binder, as `cut` kept it out
    /// of the arguments older than it. One `@freshen` renames it in must
    /// only not hold it free, and goes to `frees`.
    fn barShares(
        self: *Prover,
        entry: *const catalog_mod.Rule,
        eigen_deps: u64,
        full: []const ExprId,
        frees: *std.ArrayListUnmanaged(Free),
    ) Error!bool {
        const args = entry.statement(self.context).args;
        for (entry.cuts) |c| {
            if (c.kind != .delta) continue;
            const idx = self.wvars.of(self.wvars.resolve(full[c.arg])) orelse continue;
            if (!self.wvars.isEigen(idx)) continue;
            for (entry.shares) |arg| {
                const deps = args[arg].deps;
                if (deps & eigen_deps == 0 or deps & args[c.arg].deps != 0) continue;
                if (entry.abstraction == null and self.freshens(entry.rule_id, arg, c.arg)) {
                    try frees.append(self.records.allocator(), .{ .eigen = full[c.arg], .value = full[arg] });
                } else if (!try self.wvars.bar(idx, &.{full[arg]})) return false;
            }
        }
        return true;
    }

    /// Fill `entry`'s cuts in `full`: a fresh wvar for each γ, an
    /// eigenvariable introduced at `goal` for each δ. A γ cut that depends
    /// on no δ one is minted before them, so it cannot hold one; nor may it
    /// hold the variable of a bound binder of the conclusion it does not
    /// depend on. A δ cut may become a variable only the arguments that
    /// depend on it mention (`ex_elim`'s `x`, which `G` may hold but not
    /// `H` or `c`), except under an argument's own binders where `@freshen`
    /// renames it (`c` again), which goes on `frees`. One that every other
    /// argument may depend on (`all_elim`'s `x`) is no eigenvariable: the
    /// rule keeps it out of nothing but its other bound variables, so it is
    /// a bound name (`wvars.zig`).
    /// With `holes`, a step to plan, a γ cut is a hole wvar.
    fn cut(
        self: *Prover,
        entry: *const catalog_mod.Rule,
        full: []ExprId,
        filled: []bool,
        goal: ExprId,
        holes: bool,
        frees: *std.ArrayListUnmanaged(Free),
    ) Error!void {
        const args = entry.statement(self.context).args;
        var cut_mask: u64 = 0;
        var delta_deps: u64 = 0;
        for (entry.cuts) |c| {
            if (filled[c.arg]) continue;
            cut_mask |= @as(u64, 1) << @intCast(c.arg);
            if (c.kind == .delta) delta_deps |= args[c.arg].deps;
        }
        for (0..3) |pass| for (entry.cuts) |c| {
            const arg = args[c.arg];
            const stage: usize = switch (c.kind) {
                .gamma => if (arg.deps & delta_deps == 0) 0 else 2,
                .delta => 1,
            };
            // The match binds a cut it holds under a rewritten head when
            // the goal has that head too.
            if (stage != pass or filled[c.arg]) continue;
            full[c.arg] = switch (c.kind) {
                .gamma => blk: {
                    var capture = std.ArrayListUnmanaged(ExprId).empty;
                    for (args, full, filled, 0..) |other, value, known, idx| {
                        if (!other.bound or !known or (cut_mask >> @intCast(idx)) & 1 != 0) continue;
                        if (arg.deps & other.deps != 0) continue;
                        const variable = try self.wvars.deref(value, null);
                        if (self.terms.theorem.interner.node(variable).* != .variable) continue;
                        try capture.append(self.records.allocator(), variable);
                    }
                    if (holes) break :blk try self.wvars.mintHole(arg.sort_name, capture.items);
                    break :blk try self.wvars.mint(arg.sort_name, capture.items, true);
                },
                .delta => blk: {
                    if (allMayDependOn(args, c.arg)) {
                        const name = try self.wvars.introduceName(arg.sort_name, null);
                        // Two bound binders are never one variable.
                        var others = std.ArrayListUnmanaged(ExprId).empty;
                        for (args, full, filled) |other, value, known| {
                            if (known and other.bound) try others.append(self.records.allocator(), value);
                        }
                        const clear = try self.wvars.bar(self.wvars.of(name).?, others.items);
                        std.debug.assert(clear);
                        break :blk name;
                    }
                    var fresh_in = std.ArrayListUnmanaged(ExprId).empty;
                    const first = frees.items.len;
                    for (args, full, filled, 0..) |other, value, known, idx| {
                        if (!known or idx == c.arg or other.deps & arg.deps != 0) continue;
                        if (entry.abstraction == null and self.freshens(entry.rule_id, idx, c.arg)) {
                            try frees.append(self.records.allocator(), .{ .eigen = undefined, .value = value });
                        } else try fresh_in.append(self.records.allocator(), value);
                    }
                    const eigen = try self.wvars.introduce(arg.sort_name, goal, fresh_in.items);
                    for (frees.items[first..]) |*free| free.eigen = eigen;
                    break :blk eigen;
                },
            };
            filled[c.arg] = true;
        };
    }

    /// Whether every argument of `args` that is not itself a bound variable
    /// may depend on bound binder `idx`.
    fn allMayDependOn(args: []const ArgInfo, idx: usize) bool {
        for (args) |arg| {
            if (!arg.bound and arg.deps & args[idx].deps == 0) return false;
        }
        return true;
    }

    /// A name the naming pool offers: a variable of the theorem, or a
    /// `@vars` token it has no variable for yet.
    pub const PoolName = union(enum) {
        variable: ExprId,
        token: []const u8,
    };

    /// The names that may name a wvar of `sort_name` left unbound: its
    /// `@vars` pool in sorted token order, then the theorem's own bound
    /// variables of the sort by name (`forward.Namer` takes them too). A
    /// token becomes a variable only once close-out takes it (`poolVar`):
    /// each new variable spends one of the theorem's dependency slots, which
    /// the search's stand-ins need as well.
    pub fn pool(self: *Prover, sort_name: []const u8) Error![]const PoolName {
        if (self.pools.get(sort_name)) |known| return known;
        const theorem = self.terms.theorem;
        var out = std.ArrayListUnmanaged(PoolName).empty;
        var vars: std.ArrayListUnmanaged(ExprId) = .empty;
        defer vars.deinit(self.allocator);
        if (self.context.sort_vars.getPool(sort_name)) |declared| {
            const tokens = try self.allocator.dupe([]const u8, declared.tokens.items);
            defer self.allocator.free(tokens);
            std.mem.sort([]const u8, tokens, {}, stringLessThan);
            for (tokens) |token| {
                const parsed = self.theorem_vars.get(token) orelse {
                    try out.append(self.arena, .{ .token = token });
                    continue;
                };
                const expr = theorem.internParsedExpr(parsed) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => continue,
                };
                try out.append(self.arena, .{ .variable = expr });
                try vars.append(self.allocator, expr);
            }
        }
        var names = std.ArrayListUnmanaged([]const u8).empty;
        defer names.deinit(self.allocator);
        var it = self.theorem_vars.iterator();
        while (it.next()) |entry| {
            const var_id = theorem.parser_vars.get(entry.value_ptr.*) orelse continue;
            const idx = switch (var_id) {
                .theorem_var => |idx| idx,
                else => continue,
            };
            if (idx >= theorem.arg_infos.len) continue;
            const info = theorem.arg_infos[idx];
            if (!info.bound or !std.mem.eql(u8, info.sort_name, sort_name)) continue;
            try names.append(self.allocator, entry.key_ptr.*);
        }
        std.mem.sort([]const u8, names.items, {}, stringLessThan);
        for (names.items) |name| {
            const expr = theorem.internParsedExpr(self.theorem_vars.get(name).?) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => continue,
            };
            if (std.mem.indexOfScalar(ExprId, vars.items, expr) != null) continue;
            try vars.append(self.allocator, expr);
            try out.append(self.arena, .{ .variable = expr });
        }
        try self.pools.put(self.allocator, sort_name, out.items);
        return out.items;
    }

    /// `name` as a variable of the theorem: a token becomes a dummy now, the
    /// first time it is taken, named by it in `theorem_vars`. Null when the
    /// theorem has no dependency slot left for it.
    pub fn poolVar(self: *Prover, sort_name: []const u8, name: PoolName) Error!?ExprId {
        const token = switch (name) {
            .variable => |expr| return expr,
            .token => |token| token,
        };
        const theorem = self.terms.theorem;
        if (!self.theorem_vars.contains(token)) {
            const decl = self.context.sort_vars.getTokenDecl(token) orelse return null;
            theorem.ensureNamedDummyParserVar(self.context.parser.core.allocator, self.theorem_vars, token, sort_name, decl.sort_id, decl.rank) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => return null,
            };
        }
        return theorem.internParsedExpr(self.theorem_vars.get(token).?) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => null,
        };
    }

    fn stringLessThan(_: void, a: []const u8, b: []const u8) bool {
        return std.mem.order(u8, a, b) == .lt;
    }
};
