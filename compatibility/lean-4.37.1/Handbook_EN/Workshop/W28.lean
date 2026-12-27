module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W28

-- BOOK: begin w28-solve
theorem weakExcludedMiddle :
    (∀ P Q : Prop, ¬(P ∧ Q) → ¬P ∨ ¬Q) ↔
    (∀ P : Prop, ¬P ∨ ¬¬P) := by
  constructor
  · intro h P
    exact h P (¬P) (fun pair => pair.2 pair.1)
  · intro h P Q hn
    rcases h P with hp | hnp
    · exact Or.inl hp
    · right
      intro hq
      exact hnp (fun hp => hn ⟨hp, hq⟩)
-- BOOK: end w28-solve

#print axioms weakExcludedMiddle

end Handbook.Workshop.W28
