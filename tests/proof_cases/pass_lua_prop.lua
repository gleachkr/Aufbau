-- prop!: the propositional sequent calculus. Every rule but the axiom is
-- applied to a formula it can be applied to without loss, so there is
-- nothing to try twice.

-- The formulas of a context, each once.
local function members(t, out, seen)
  if t.head == "join" then
    members(t[1], out, seen)
    members(t[2], out, seen)
  elseif t.head == "hyp" and not seen[t[1]] then
    seen[t[1]] = true
    out[#out + 1] = t[1]
  end
  return out
end

local function context(list)
  local t = term.emp()
  for i, f in ipairs(list) do
    t = i == 1 and term.hyp(f) or term.join(t, term.hyp(f))
  end
  return t
end

-- `list` without its `i`th member and with the others given.
local function with(list, i, ...)
  local out, seen = { ... }, {}
  for _, f in ipairs(out) do seen[f] = true end
  for k, f in ipairs(list) do
    if k ~= i and not seen[f] then
      seen[f] = true
      out[#out + 1] = f
    end
  end
  return out
end

local prove

-- What a formula's connective asks for on each side, those with one
-- premise first.
local left = {
  { ["not"] = function(L, R, i, f) return rule.not_left { prove(with(L, i), with(R, 0, f[1])), a = f[1] } end,
    ["and"] = function(L, R, i, f) return rule.and_left { prove(with(L, i, f[1], f[2]), R), a = f[1], b = f[2] } end },
  { ["or"] = function(L, R, i, f)
      return rule.or_left { prove(with(L, i, f[1]), R), prove(with(L, i, f[2]), R), a = f[1], b = f[2] }
    end,
    ["imp"] = function(L, R, i, f)
      return rule.imp_left { prove(with(L, i), with(R, 0, f[1])), prove(with(L, i, f[2]), R), a = f[1], b = f[2] }
    end },
}
local right = {
  { ["not"] = function(L, R, i, f) return rule.not_right { prove(with(L, 0, f[1]), with(R, i)), a = f[1] } end,
    ["or"] = function(L, R, i, f) return rule.or_right { prove(L, with(R, i, f[1], f[2])), a = f[1], b = f[2] } end,
    ["imp"] = function(L, R, i, f)
      return rule.imp_right { prove(with(L, 0, f[1]), with(R, i, f[2])), a = f[1], b = f[2] }
    end },
  { ["and"] = function(L, R, i, f)
      return rule.and_right { prove(L, with(R, i, f[1])), prove(L, with(R, i, f[2])), a = f[1], b = f[2] }
    end },
}

local function axiom(L, R)
  for _, a in ipairs(L) do
    for _, b in ipairs(R) do
      if a == b then
        local p = rule.ax()
        for _, f in ipairs(L) do if f ~= a then p = rule.weak_left { p } end end
        for _, f in ipairs(R) do if f ~= a then p = rule.weak_right { p } end end
        return p
      end
    end
  end
end

local function step(L, R)
  for cost = 1, 2 do
    for i, f in ipairs(L) do
      local apply = left[cost][f.head]
      if apply then return apply(L, R, i, f) end
    end
    for i, f in ipairs(R) do
      local apply = right[cost][f.head]
      if apply then return apply(L, R, i, f) end
    end
  end
  fail("false when, of its atoms, exactly these are true: " .. tostring(context(L)))
end

function prove(L, R)
  return have(term.seq(context(L), context(R)), axiom(L, R) or step(L, R))
end

tactic("prop", function(goal)
  local p = prove(members(goal[1], {}, {}), members(goal[2], {}, {}))
  -- The checker rearranges the contexts.
  return rule.iff_mp { rule.iff_refl(), p }
end)
