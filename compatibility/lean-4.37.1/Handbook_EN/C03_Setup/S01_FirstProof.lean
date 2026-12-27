module
/- Chapter 3: Setting up the environment
   3.4 Your first proof -/
public import Mathlib

@[expose] public section

namespace Handbook.C03

-- BOOK: begin first-proof
-- This first proof needs only Lean itself.
theorem my_first_proof : 2 + 2 = 4 := rfl
-- BOOK: end first-proof

-- BOOK: begin check-mathlib
-- Put import Mathlib at the start of the file for these checks.
example : Nat.Prime 97 := by norm_num
-- are the reals and limits available? (the analysis part of mathlib)
#check @Real.sqrt
#check @Filter.Tendsto
-- BOOK: end check-mathlib

-- BOOK: begin first-tactic
-- The first proof written with tactics.
-- hp and hq are already in scope. constructor makes two goals.
example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  · exact hp
  · exact hq
-- BOOK: end first-tactic

-- BOOK: begin first-arrow
example (p q : Prop) : p → q → p ∧ q := by
  intro hp hq
  constructor
  · exact hp
  · exact hq
-- BOOK: end first-arrow

end Handbook.C03
