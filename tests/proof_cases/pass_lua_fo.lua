-- fo!: first-order logic by a sequent calculus with unknowns. A witness is a
-- hole until an axiom says what it has to be. That may be a variable the
-- formula binds, when the goal has it free as well; the checker refuses it.

-- The formulas of a context.
local function members(context, out)
  if context.head == "join" then
    members(context[1], out)
    members(context[2], out)
  elseif context.head == "hyp" then
    out[#out + 1] = context[1]
  end
  return out
end

local function has(list, f)
  for _, g in ipairs(list) do
    if f == g then return true end
  end
end

-- The rules by the side and the head of the formula they are for, and the
-- number of their premises, or "again" when a premise still has the formula.
local rules = rule_index(function(name, conclusion, ...)
  if conclusion.head ~= "seq" or not ... then return end
  for side = 1, 2 do
    for _, f in ipairs(members(conclusion[side], {})) do
      if f.head then
        local kind = select("#", ...)
        for _, premise in ipairs { ... } do
          if has(members(premise[side], {}), f) then kind = "again" end
        end
        return side .. f.head .. kind
      end
    end
  end
end)

-- What the holes stand for, and the variables made after a hole, which it
-- cannot stand for: value[hole], later[hole][variable].
local value, later = {}, {}
local trail = {}

local function set(t, key, to)
  t[key] = to
  trail[#trail + 1] = { t, key }
end

local function undo(length)
  while #trail > length do
    local t, key = table.unpack(table.remove(trail))
    t[key] = nil
  end
end

local function resolve(t)
  while value[t] do t = value[t] end
  return t
end

local function known(t)
  t = resolve(t)
  if not t.head then return t end
  local args = {}
  for i = 1, #t do args[i] = known(t[i]) end
  return term[t.head](table.unpack(args))
end

-- Whether `h` can stand for `t`. The holes of `t` are then bound by what
-- `h` is.
local function allowed(h, t)
  t = resolve(t)
  if t == h or later[h][t] then return false end
  if t.kind == "hole" then
    for y in pairs(later[h]) do
      if not later[t][y] then set(later[t], y, true) end
    end
  end
  for i = 1, #t do
    if not allowed(h, t[i]) then return false end
  end
  return true
end

local function unify(a, b)
  a, b = resolve(a), resolve(b)
  if a == b then return true end
  if a.kind ~= "hole" then a, b = b, a end
  if a.kind == "hole" then
    if not allowed(a, b) then return false end
    set(value, a, b)
    return true
  end
  if not a.head or a.head ~= b.head then return false end
  for i = 1, #a do
    if not unify(a[i], b[i]) then return false end
  end
  return true
end

-- The context of `list`, with the formula `last` at its end if given and
-- not where it was.
local function context(list, last)
  local out, seen = nil, {}
  for _, f in ipairs(list) do
    if f ~= last and not seen[f] then
      seen[f] = true
      out = out and term.join(out, term.hyp(f)) or term.hyp(f)
    end
  end
  out = out or term.emp()
  return last and term.join(out, term.hyp(last)) or out
end

-- The formulas of a premise, with its substitution carried out.
local function formulas(context)
  local out = members(context, {})
  for i, f in ipairs(out) do
    if f.head == "sb" then out[i] = replace(f[3], f[2], f[1]) end
  end
  return out
end

local limit
local variables = {}

local prove

-- Prove by the rule `name`, for the formula `f` on `side`. `holes` are the
-- holes there are, `uses` how often each formula was used "again". When it is
-- proved, `rest` is called with a function that writes the proof down once
-- every hole has its value; false from it asks for another proof.
local function apply(name, sides, side, f, holes, uses, rest)
  local goal = term.seq(context(sides[1], side == 1 and f), context(sides[2], side == 2 and f))
  local found = match(name, goal)
  local _, parts = statement(name, found)
  for variable, h in pairs(parts) do
    if type(variable) == "string" and not found[variable] then
      if uses[f] then
        later[h] = {}
        holes = { h, table.unpack(holes) }
        found[variable] = h
      else
        local y = fresh(h.sort, known(goal)) or fail "no variable is left"
        for _, h in ipairs(holes) do
          if not later[h][y] then set(later[h], y, true) end
        end
        variables[#variables + 1] = y
        found[variable] = y
      end
    end
  end
  local _, premises = statement(name, found)
  local function each(i, proofs)
    if i > #premises then
      return rest(function()
        local proof = {}
        for variable, t in pairs(found) do
          if type(variable) == "string" then proof[variable] = known(t) end
        end
        for i, p in ipairs(proofs) do proof[i] = p() end
        return have(known(goal), rule[name](proof))
      end)
    end
    local premise = premises[i]
    return prove({ formulas(premise[1]), formulas(premise[2]) }, holes, uses, function(p)
      local next = { table.unpack(proofs) }
      next[i] = p
      return each(i + 1, next)
    end)
  end
  return each(1, {})
end

function prove(sides, holes, uses, rest)
  for _, a in ipairs(sides[1]) do
    for _, b in ipairs(sides[2]) do
      local mark = #trail
      if a.head == b.head and unify(a, b) then
        local goal = term.seq(context(sides[1]), context(sides[2]))
        if rest(function() return have(known(goal), rule.ax { a = known(a) }) end) then return true end
      end
      undo(mark)
    end
  end
  for premises = 1, 2 do
    for side = 1, 2 do
      for _, f in ipairs(sides[side]) do
        for name in rules(side .. (f.head or "") .. premises) do
          return apply(name, sides, side, f, holes, uses, rest)
        end
      end
    end
  end
  -- One more instance, of the formula that has the fewest.
  if #holes == limit then return false end
  local best, at, by
  for side = 1, 2 do
    for _, f in ipairs(sides[side]) do
      if not best or (uses[f] or 0) < (uses[best] or 0) then
        for name in rules(side .. (f.head or "") .. "again") do best, at, by = f, side, name end
      end
    end
  end
  if not best then return false end
  local more = {}
  for f, n in pairs(uses) do more[f] = n end
  more[best] = (more[best] or 0) + 1
  return apply(by, sides, at, best, holes, more, rest)
end

tactic("fo", function(goal)
  if goal.head ~= "seq" then fail "fo! proves a sequent" end
  local sides = { members(goal[1], {}), members(goal[2], {}) }
  for n = 0, 9 do
    limit = n
    local proof
    if prove(sides, {}, {}, function(p) proof = p return true end) then
      -- A witness nothing asked for can be anything.
      for h in pairs(later) do
        if not value[h] then
          value[h] = fresh(h.sort, goal, table.unpack(variables)) or fail "no variable is left"
        end
      end
      return proof()
    end
  end
  fail "no proof with 9 instances on a branch"
end)
