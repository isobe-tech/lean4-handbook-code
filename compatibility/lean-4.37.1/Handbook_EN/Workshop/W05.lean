module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W05

-- BOOK: begin w05-solve
theorem assign (P Q : Bool → Prop) :
    (∀ i, P i) ∨ (∀ i, Q i) → ∀ i, P i ∨ Q i := by
  intro h i
  cases h with
  | inl p => exact Or.inl (p i)
  | inr q => exact Or.inr (q i)

theorem splitShift :
    (∀ i : Bool, i = false ∨ i = true) ∧
    ¬ ((∀ i : Bool, i = false) ∨ (∀ i : Bool, i = true)) := by
  constructor
  · intro i
    cases i <;> simp
  · rintro (h | h)
    · exact Bool.noConfusion (h true)
    · exact Bool.noConfusion (h false)
-- BOOK: end w05-solve

end Handbook.Workshop.W05
