module
/- Chapter 40: Finding your way around mathlib
   40.5 Swimming in the type class hierarchy -/
public import Mathlib

@[expose] public section

namespace Handbook.C40

-- BOOK: begin synth
-- #synth shows the instance term that Lean found.
#synth Ring ℤ
#synth Field ℚ
-- BOOK: end synth

-- BOOK: begin synth-chain
-- The hierarchy climbs on its own:
-- a field is a ring is an additive group
example : Ring ℚ := inferInstance
example : AddCommGroup ℚ := inferInstance

-- Truncated subtraction does not give additive inverses on ℕ.
-- example : Ring ℕ := inferInstance   -- fails
example : CommSemiring ℕ := inferInstance
-- BOOK: end synth-chain

-- BOOK: begin synth-use
-- Stated with a type class hypothesis,
-- a lemma serves every fitting type
example {R : Type*} [CommRing R] (a b : R) :
    (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring

-- and ℤ is one special case of it
example (a b : ℤ) :
    (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
-- BOOK: end synth-use

-- BOOK: begin order-signatures
#check @add_comm
#check @sub_le_sub_right
#check @Nat.sub_le_sub_right

example (a b c : ℕ) (hab : a ≤ b) : a - c ≤ b - c :=
  Nat.sub_le_sub_right hab c

example (a b c : ℤ) (hab : a ≤ b) : a - c ≤ b - c :=
  sub_le_sub_right hab c
-- BOOK: end order-signatures

end Handbook.C40
