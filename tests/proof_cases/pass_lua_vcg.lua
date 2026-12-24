-- vcg! (inv := $ .. $): prove a Hoare triple by weakest preconditions, from
-- the end of the program back. The logic that is left goes to `auto!`.

local function implies(p, q)
  if p == q then return rule.imp_refl_valid() end
  return have(term.valid(term.imp(p, q)), call.auto {})
end

-- The weakest precondition of `program` for `post`, and a proof of the
-- triple they make.
local function wp(program, post, invariant)
  local function triple(pre, p) return pre, have(term.ht(pre, program, post), p) end
  if program.head == "assign" then
    return triple(term.sb_f(program[1], program[2], post), rule.hoare_assign())
  elseif program.head == "sq" then
    local middle, second = wp(program[2], post, invariant)
    local pre, first = wp(program[1], middle, invariant)
    return triple(pre, rule.hoare_seq { first, second })
  elseif program.head == "while" then
    if not invariant then fail "a loop needs its invariant: vcg! (inv := $ .. $)" end
    local test, body = program[1], program[2]
    local pre, step = wp(body, invariant, invariant)
    local enter = term.an(invariant, test)
    local once = have(term.ht(enter, body, invariant),
      rule.hoare_conseq { implies(enter, pre), step, rule.imp_refl_valid() })
    local leave = term.an(invariant, term.neg(test))
    local loop = have(term.ht(invariant, program, leave), rule.hoare_while { once })
    return triple(invariant,
      rule.hoare_conseq { rule.imp_refl_valid(), loop, implies(leave, post) })
  end
  fail("no rule for the program " .. tostring(program))
end

tactic("vcg", function(goal)
  if goal.head ~= "ht" then fail "vcg! proves a Hoare triple" end
  local pre, p = wp(goal[2], goal[3], given "inv")
  return rule.hoare_conseq { implies(goal[1], pre), p, rule.imp_refl_valid() }
end)
