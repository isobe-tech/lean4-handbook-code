module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W06

-- BOOK: begin w06-solve
theorem splitFraction (x : ℚ) :
    1 / (x * (x + 1)) = 1 / x - 1 / (x + 1) ↔
      x ≠ 0 ∧ x ≠ -1 := by
  constructor
  · intro h
    constructor
    · rintro rfl
      norm_num at h
    · rintro rfl
      norm_num at h
  · rintro ⟨h, k⟩
    have h' : x + 1 ≠ 0 := by
      intro he
      apply k
      linarith
    field_simp
    ring
-- BOOK: end w06-solve

end Handbook.Workshop.W06
