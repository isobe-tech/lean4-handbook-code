module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W41

-- BOOK: begin w41-solve
theorem consecutive_product (n : ℤ) :
    ∃ k : ℤ, n * (n + 1) = 2 * k := by
  have split : n = 2 * (n / 2) ∨ n + 1 = 2 * ((n + 1) / 2) := by
    omega
  rcases split with h | h
  · refine ⟨(n / 2) * (n + 1), ?_⟩
    rw [← mul_assoc, ← h]
  · refine ⟨n * ((n + 1) / 2), ?_⟩
    rw [mul_left_comm 2 n, ← h]
-- BOOK: end w41-solve

end Handbook.Workshop.W41
