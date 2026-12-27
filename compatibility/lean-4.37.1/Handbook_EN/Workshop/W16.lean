module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W16

-- BOOK: begin w16-solve
theorem fullFibers {α β : Type*} (f : α → β) (S : Set α) :
    f ⁻¹' (f '' S) = S ↔
      ∀ x ∈ S, ∀ y, f x = f y → y ∈ S := by
  constructor
  · intro h x hx y he
    rw [← h]
    exact ⟨x, hx, he⟩
  · intro closed
    apply Set.Subset.antisymm
    · rintro y ⟨x, hx, he⟩
      exact closed x hx y he
    · intro x hx
      exact ⟨x, hx, rfl⟩
-- BOOK: end w16-solve

end Handbook.Workshop.W16
