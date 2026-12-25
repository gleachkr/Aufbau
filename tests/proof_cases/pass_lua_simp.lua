-- simp!, simp! [fact]: an equation whose sides have one normal form, or a
-- statement with the normal form of the fact.

-- What equality is on each sort. Its rules are named after it.
local equality = { tm = "eq", wff = "iff" }

local function sides(s)
  if s.head == "eq" or s.head == "iff" then return s[1], s[2] end
end

annotations "simp"

-- By the term it rewrites, each rule marked `@simp`.
local equations = rule_index(function(name, conclusion)
  if annotation(name, "simp") then return sides(conclusion).head end
end)

-- By the term it is for, each congruence.
local congruences = rule_index(function(name, conclusion, ...)
  local a, b = sides(conclusion)
  if not ... or not a or not a.head or a.head ~= b.head then return end
  for _, premise in ipairs { ... } do
    if not sides(premise) then return end
  end
  return a.head
end)

local function equal(a, b) return term[equality[a.sort]](a, b) end
local function by(name, a, p) return rule[equality[a.sort] .. "_" .. name](p) end

-- From `p`, that a is b, and `q`, that b is c. Nil proves that nothing changed.
local function chain(a, p, q)
  return p and q and by("trans", a, { p, q }) or p or q
end

local function refl(a, p) return p or by("refl", a, { a = a }) end

local function rename(t)
  local x = t[1]
  local z = fresh(x.sort, t) or fail "no variable is left to rename one to"
  return term.lam(z, term.sb(x, z, t[2])), rule.alpha { y = x, z = z, t = t[2] }
end

-- One step at the head of `t`: what it becomes, and why.
local function step(t)
  for name in equations(t.head) do
    local found = match(name, equal(t, hole(t.sort)))
    if found then return statement(name, found)[2], rule[name](found) end
  end
  local hidden = { select(2, unfold(t)) }
  if unfold(t) then
    for i, h in ipairs(hidden) do
      hidden[i] = fresh(h.sort, t, table.unpack(hidden, 1, i - 1)) or fail "no variable is left to unfold with"
    end
    local body = unfold(t, table.unpack(hidden))
    return body, refl(body)
  end
  -- A substitution that would capture the variable of what it is done in.
  if t.head == "sb" and t[3].head == "lam" then
    local renamed, p = rename(t[3])
    return term.sb(t[1], t[2], renamed), rule.sb_congr { refl(t[2]), p, x = t[1] }
  end
end

local memo = {}

-- The normal form of `t`, and a proof that they are equal, nil when they are
-- the same.
local function norm(t)
  if not t.head then return t end
  local known = memo[t]
  if known then return known[1], known[2] end
  local now, p = t, nil
  for name in congruences(t.head) do
    local proofs, premises = {}, {}
    local changed = false
    local _, parts = statement(name, match(name, equal(t, hole(t.sort))))
    for i, part in ipairs(parts) do
      local a = part[1]
      local b, q = norm(a)
      changed = changed or q
      proofs[i] = refl(a, q)
      premises[2 * i - 1], premises[2 * i] = i, equal(a, b)
    end
    if changed then
      local found = match(name, equal(t, hole(t.sort)), table.unpack(premises))
      now = statement(name, found)[2]
      p = rule[name](proofs)
    end
    break
  end
  local after, q = step(now)
  if after then
    local last, r = norm(after)
    p = chain(t, p, chain(now, q, r))
    now = last
  end
  if p then p = have(equal(t, now), p) end
  memo[t] = { now, p }
  return now, p
end

-- That two normal forms are equal: they may differ in their bound variables.
local function alike(a, b)
  if a == b then return refl(a) end
  if a.head == "lam" and b.head == "lam" and a[1] ~= b[1] and not depends(a, b[1]) then
    local renamed = term.lam(b[1], term.sb(a[1], b[1], a[2]))
    local now, p = norm(renamed)
    return by("trans", a, { rule.alpha {}, chain(renamed, p, alike(now, b)), b = renamed })
  end
  for name in congruences(a.head or "") do
    local found = match(name, equal(a, b))
    if found then
      for i, premise in ipairs(found) do found[i] = alike(sides(premise)) end
      return rule[name](found)
    end
  end
  fail("left with " .. tostring(equal(a, b)))
end

tactic("simp", function(goal, fact)
  if fact then
    local a, p = norm(fact)
    local b, q = norm(goal)
    local r = chain(fact, p, chain(a, alike(a, b), q and by("sym", goal, { q })))
    return rule.iff_mp { r, cited[1] }
  end
  local a, b = sides(goal)
  if not a then fail "simp! proves an equation, or simplifies a fact: simp! [fact]" end
  local a1, p = norm(a)
  local b1, q = norm(b)
  return chain(a, p, chain(a1, alike(a1, b1), q and by("sym", b, { q })))
end)
