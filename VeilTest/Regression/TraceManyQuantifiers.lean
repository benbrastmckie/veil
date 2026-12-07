module

public import Veil

/-! `veil_bmc` introduces the quantifiers of a trace goal before it simplifies. `simp` visits a
goal again for each quantifier it stands under, so simplifying first takes a number of steps that
grows with the quantifiers times the size of the goal, and this trace then stops at the default
step limit before the solver is called. -/

veil module TraceManyQuantifiers

type node

relation r0 : node → Bool
relation r1 : node → Bool
relation r2 : node → Bool
relation r3 : node → Bool
relation r4 : node → Bool
relation r5 : node → Bool
relation r6 : node → Bool
relation r7 : node → Bool

#gen_state

after_init {
  r0 N := false
  r1 N := false
  r2 N := false
  r3 N := false
  r4 N := false
  r5 N := false
  r6 N := false
  r7 N := false
}

action mark (a0 a1 a2 a3 a4 a5 : node) {
  require ¬ r1 a1
  require ¬ r1 a2
  require ¬ r1 a3
  require ¬ r1 a4
  require ¬ r1 a5
  r0 a0 := true
}

invariant r1 N → r1 N

#gen_spec

#guard_msgs(drop warning, drop info) in
sat trace {
  mark
  mark
  mark
  mark
  mark
  mark
  mark
  mark
  mark
  mark
  mark
  mark
  mark
  mark
  mark
  mark
  mark
  mark
  mark
  mark
  assert (∃ n, r0 n)
}

end TraceManyQuantifiers
