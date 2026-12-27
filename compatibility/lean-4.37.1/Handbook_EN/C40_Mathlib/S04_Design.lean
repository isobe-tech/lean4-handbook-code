module
/- English edition source: Handbook/C40_Mathlib/S04_Design.lean. -/
public import Mathlib

@[expose] public section

namespace Handbook.C40

-- BOOK: begin design-general
-- Inspect the assumptions behind the general theorem.
#check @add_comm

example {A : Type*} [AddCommMagma A] (a b : A) :
    a + b = b + a := add_comm a b

-- The same theorem serves all three concrete types.
example (a b : ℕ) : a + b = b + a := add_comm a b
example (a b : ℝ) : a + b = b + a := add_comm a b
example (a b : Polynomial ℤ) : a + b = b + a := add_comm a b
-- BOOK: end design-general

-- BOOK: begin design-cost
-- The cost of generality: the concrete type disappears from the name
-- and it becomes harder to search for.
-- The ℕ-specific name survives, with the same content as the
-- general version.
#check @Nat.add_comm
#check @add_comm

-- Written in the general form, a proof still works when the type is
-- changed later
example (R : Type) [AddCommMagma R] (a b c : R) :
    a + b + c = c + (b + a) := by
  rw [add_comm a b, add_comm (b + a) c]
-- BOOK: end design-cost

-- BOOK: begin no-cancellation
open scoped ENNReal in
example : (1 : ℝ≥0∞) + ∞ = 0 + ∞ ∧ (1 : ℝ≥0∞) ≠ 0 := by
  simp
-- BOOK: end no-cancellation

-- BOOK: begin reassociation
example {R : Type*} [AddCommSemigroup R] (a b c : R) :
    a + b + c = c + b + a := by
  rw [add_comm a b, add_comm (b + a) c, ← add_assoc]

example :
    let avg := fun x y : ℚ => (x + y) / 2
    (∀ a b, avg a b = avg b a) ∧
      avg (avg 0 0) 4 ≠ avg (avg 4 0) 0 := by
  dsimp
  constructor
  · intro a b
    rw [add_comm a b]
  · norm_num
-- BOOK: end reassociation

end Handbook.C40
