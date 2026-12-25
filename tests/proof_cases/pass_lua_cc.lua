-- cc!: an equation from the equations of the proof, by congruence closure.

local equations = fact_index(function(statement) return statement.head == "eq" and "equation" or nil end)

tactic("cc", function(goal)
  if goal.head ~= "eq" then fail "cc! proves an equation" end
  -- Every class has the term `class[t]` stands for, and its members. Two
  -- terms are congruent when their signatures are the same.
  local class, members, users, signed = {}, {}, {}, {}
  -- What makes terms equal: a tree for each class, whose edges have a reason.
  local edge = {}
  local pending = {}

  local function sign(t)
    local args = {}
    for i = 1, #t do args[i] = class[t[i]] end
    local signature = term[t.head](table.unpack(args))
    local other = signed[signature]
    if not other then
      signed[signature] = t
    elseif class[other] ~= class[t] then
      pending[#pending + 1] = { t, other }
    end
  end

  local function add(t)
    if class[t] then return end
    class[t], members[t], users[t] = t, { t }, {}
    if #t == 0 then return end
    for i = 1, #t do
      add(t[i])
      table.insert(users[class[t[i]]], t)
    end
    sign(t)
  end

  local function merge(reason)
    local a, b = reason[1], reason[2]
    local from, to = class[a], class[b]
    if from == to then return end
    if #members[from] > #members[to] then a, b, from, to = b, a, to, from end
    -- Turn the edges on the way from `a` to the root of its tree round.
    local t, next = a, { to = b, reason = reason }
    while t do
      local old = edge[t]
      edge[t] = next
      t, next = old and old.to, old and { to = t, reason = old.reason }
    end
    for _, t in ipairs(members[from]) do
      class[t] = to
      table.insert(members[to], t)
    end
    for _, t in ipairs(users[from]) do
      table.insert(users[to], t)
      sign(t)
    end
  end

  add(goal[1])
  add(goal[2])
  for statement, p in equations "equation" do
    add(statement[1])
    add(statement[2])
    pending[#pending + 1] = { statement[1], statement[2], p }
  end
  local done = 0
  while done < #pending and class[goal[1]] ~= class[goal[2]] do
    done = done + 1
    merge(pending[done])
  end
  if class[goal[1]] ~= class[goal[2]] then fail "it does not follow from the equations here" end

  local known = {}
  local explain

  -- That `t` is what its edge goes to.
  local function step(t)
    local to, reason = edge[t].to, edge[t].reason
    if reason[3] then return reason[1] == t and reason[3] or rule.eq_sym { reason[3] } end
    local premises = {}
    for i = 1, #t do premises[i] = explain(t[i], to[i]) end
    return rule[t.head .. "_congr"](premises)
  end

  -- That `t` is `to`, a node on its way to the root. Nil when it is `t`.
  local function climb(t, to)
    local p, at = nil, t
    while at ~= to do
      local q = step(at)
      at = edge[at].to
      p = have(term.eq(t, at), p and rule.eq_trans { p, q } or q)
    end
    return p
  end

  function explain(a, b)
    if a == b then return rule.eq_refl { a = a } end
    local statement = term.eq(a, b)
    if known[statement] then return known[statement] end
    local above, t = {}, a
    while t do
      above[t] = true
      t = edge[t] and edge[t].to
    end
    local common = b
    while not above[common] do common = edge[common].to end
    local p, q = climb(a, common), climb(b, common)
    q = q and rule.eq_sym { q }
    p = have(statement, p and q and rule.eq_trans { p, q } or p or q)
    known[statement] = p
    return p
  end
  return explain(goal[1], goal[2])
end)

-- taut!: by cases on the atoms, one at a time, until the rules decide the
-- formula.

-- The rules that prove c -> a compound formula, or c -> its negation, from
-- implications by the same c.
local rules = rule_index(function(name, conclusion, ...)
  if conclusion.head ~= "im" or conclusion[1].head or not ... then return end
  for _, premise in ipairs { ... } do
    if premise.head ~= "im" or premise[1] ~= conclusion[1] then return end
  end
  local a = conclusion[2]
  if a.head == "neg" then return a[1].head and "neg " .. a[1].head end
  return a.head
end)

-- The parts of `t` no rule is for.
local function atoms(t, out, seen)
  if seen[t] then return out end
  seen[t] = true
  local compound = t.head == "neg" or t.head and rules(t.head)()
  if not compound then
    out[#out + 1] = t
    return out
  end
  for i = 1, #t do atoms(t[i], out, seen) end
  return out
end

-- That the context of `case` implies `a`, or nil. A case is the one `up`
-- with one more atom, or its negation, assumed.
local function prove(case, a)
  local p = case.known[a]
  if p ~= nil then return p or nil end
  local goal = term.im(case.context, a)
  p = case.up and prove(case.up, a)
  if p then
    p = have(goal, rule.there { p })
  elseif case.assumed == a then
    p = rule.here()
  else
    local head = a.head == "neg" and "neg " .. (a[1].head or "") or a.head or ""
    for name in rules(head) do
      local proof = match(name, goal)
      for i, premise in ipairs(proof) do
        proof[i] = prove(case, premise[2])
        if not proof[i] then
          proof = nil
          break
        end
      end
      if proof then
        p = have(goal, rule[name](proof))
        break
      end
    end
  end
  case.known[a] = p or false
  return p
end

local function decide(case, goal, left, i)
  local p = prove(case, goal)
  if p then return p end
  if prove(case, term.neg(goal)) then fail("false when " .. tostring(case.context)) end
  local function assume(a)
    local below = { up = case, assumed = a, context = term.an(case.context, a), known = {} }
    return decide(below, goal, left, i + 1)
  end
  return have(term.im(case.context, goal), rule.split { assume(left[i]), assume(term.neg(left[i])) })
end

tactic("taut", function(goal)
  local start = { context = term.tru(), known = {} }
  return rule.done { decide(start, goal, atoms(goal, {}, {}), 1) }
end)
