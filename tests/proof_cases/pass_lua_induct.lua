-- simp!, first!, induct!: rewriting by the equations of the theory, the first
-- of some proofs that holds, and induction by them.

-- The equations without premises, by the head of the left side. One that
-- would rewrite what it gives, as a + b = b + a does, is left out.
local equations = rule_index(function(name, conclusion, premise)
  local s = conclusion[2]
  if premise or conclusion.head ~= "nd" or s.head ~= "eq" then return end
  if s[1].head ~= s[2].head then return s[1].head end
  for i = 1, #s[1] do
    if s[1][i].head then return s[1].head end
  end
end)

local function members(g, out)
  if g.head == "join" then
    members(g[1], out)
    members(g[2], out)
  elseif g.head == "hyp" then
    out[#out + 1] = g[1]
  end
  return out
end

local function chain(p, q) return p and q and rule.trans { p, q } or p or q end

-- The normal form of `t`, and a proof of g ⊢ t = it, nil when it is `t`.
-- `facts` are the equations known besides the rules, with their proofs.
local function norm(g, facts, t)
  local function step(t)
    for _, fact in ipairs(facts) do
      if fact[1] == t then return fact[2], fact[3] end
    end
    if not t.head then return end
    for name in equations(t.head) do
      local goal = term.nd(g, term.eq(t, hole(t.sort)))
      local found = match(name, goal)
      if found then return statement(name, found)[2][2], rule[name](found) end
    end
    local body = unfold(t)
    if body then return body, rule.rfl { a = t } end
  end

  local now, p = t, nil
  local congruence = t.head and rule[t.head .. "_cong"]
  if congruence then
    local args, proofs = {}, {}
    local changed = false
    for i = 1, #t do
      local q
      args[i], q = norm(g, facts, t[i])
      proofs[i] = q or rule.rfl { a = t[i] }
      changed = changed or q
    end
    if changed then now, p = term[t.head](table.unpack(args)), congruence(proofs) end
  end
  local after, q = step(now)
  if after then
    local last, r = norm(g, facts, after)
    now, p = last, chain(p, chain(q, r))
  end
  return now, p and have(term.nd(g, term.eq(t, now)), p)
end

-- simp! [facts..]
tactic("simp", function(goal, ...)
  if goal.head ~= "nd" or goal[2].head ~= "eq" then fail "simp! proves an equation in a context" end
  local g, l, r = goal[1], goal[2][1], goal[2][2]
  local facts = {}
  for i, s in ipairs { ... } do
    if s.head ~= "nd" or s[1] ~= g or s[2].head ~= "eq" then fail("simp! cannot use " .. tostring(s)) end
    facts[i] = { s[2][1], s[2][2], cited[i] }
  end
  for _, h in ipairs(members(g, {})) do
    if h.head == "eq" then facts[#facts + 1] = { h[1], h[2], rule.ax { a = h } } end
  end
  local l1, p = norm(g, facts, l)
  local r1, q = norm(g, facts, r)
  if l1 ~= r1 then fail("left with " .. tostring(term.eq(l1, r1))) end
  return chain(p, q and rule.symm { q }) or rule.rfl()
end)

-- The first of `proofs` that proves `goal`.
local function first(goal, proofs)
  local reasons = ""
  for _, p in ipairs(proofs) do
    local q, why = try(goal, p)
    if q then return q end
    reasons = reasons .. "\n" .. why
  end
  fail("nothing proves " .. tostring(goal) .. reasons)
end

tactic("first", function(goal) return first(goal, cited) end)

-- induct! (at := $ n $) [proofs..]: each case is proved by the first of the
-- proofs that does, simp! and auto! when none are given.
tactic("induct", function(goal)
  local n = given "at" or fail "say what the induction is on: induct! (at := $ n $)"
  local x = fresh(n.sort, goal) or fail "no variable is left for the induction"
  local proofs = #cited > 0 and cited or { call.simp(), call.auto() }
  local g, p = goal[1], replace(goal[2], n, x)
  local function at(t) return replace(p, x, t) end
  return rule.ind {
    first(term.nd(g, at(term.z())), proofs),
    first(term.nd(term.join(g, term.hyp(p)), at(term.s(x))), proofs),
    x = x, p = p, t = n }
end)
