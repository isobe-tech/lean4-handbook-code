module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W44

-- BOOK: begin w44-solve
open Finset

theorem odd_cubes (n : ℕ) :
    ∑ k ∈ range n, (2 * (k : ℤ) + 1) ^ 3 =
      (n : ℤ) ^ 2 * (2 * (n : ℤ) ^ 2 - 1) := by
  let F : ℕ → ℤ := fun k => (k : ℤ) ^ 2 * (2 * (k : ℤ) ^ 2 - 1)
  have step (k : ℕ) :
      (2 * (k : ℤ) + 1) ^ 3 = F (k + 1) - F k := by
    unfold F
    push_cast
    ring
  simp_rw [step]
  rw [sum_range_sub]
  simp [F]
-- BOOK: end w44-solve

end Handbook.Workshop.W44
