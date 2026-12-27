module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W22

-- BOOK: begin w22-solve
theorem projectedPart {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (P : V →ₗ[K] V)
    (h : ∀ x, P (P x) = P x) (x : V) :
    ∃! y, P y = y ∧ P (x - y) = 0 := by
  refine ⟨P x, ⟨h x, ?_⟩, ?_⟩
  · rw [map_sub, h, sub_self]
  · rintro y ⟨hy, hz⟩
    rw [map_sub, hy] at hz
    exact (sub_eq_zero.mp hz).symm
-- BOOK: end w22-solve

end Handbook.Workshop.W22
