module
/- English edition source: Handbook/C41_Automation/S05_Limits.lean. -/
public import Mathlib

@[expose] public section

namespace Handbook.C41

-- BOOK: begin limit-omega
-- Linear constraints determine n.
example (n m : ℕ) (h : 2 * n + 3 * m = 12) (h2 : m = 2) : n = 3 := by
  omega

-- A square needs information that linear arithmetic can lose.
example (x : ℤ) : x * x ≥ 0 := by
  fail_if_success omega
  exact mul_self_nonneg x

-- For a product of nonnegative reals, use the signs of the factors.
example (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ x * y := by
  positivity
-- BOOK: end limit-omega

-- BOOK: begin limit-ring
-- Both sides are identical polynomials.
example (a b : ℤ) : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring

-- This equality needs the hypothesis before normalization.
example (x y : ℚ) (h : x = y) : (x + 1) ^ 2 = y ^ 2 + 2 * y + 1 := by
  rw [h]
  ring

-- Use the order hypothesis for this inequality.
example (a b : ℝ) (h : a ≤ b) : a - b ≤ 0 := by linarith
-- BOOK: end limit-ring

-- BOOK: begin limit-decide
-- Here the decision procedure can enumerate the four values.
example : ∀ n : Fin 4, n.val < 4 := by decide

-- No enumeration is needed for the general result.
example : ∀ n : ℕ, 0 ≤ n := fun n => Nat.zero_le n
-- BOOK: end limit-decide

-- BOOK: begin limit-simp
-- Routine list simplification.
example (l : List ℕ) : (l ++ []).length = l.length := by simp

-- ring and abel are the tools for algebraic identities
example (a b : ℤ) : a + b = b + a := by ring
-- BOOK: end limit-simp

-- BOOK: begin verify-counterexample
example : ¬(∀ x : ℤ, 0 < x * x) := by
  intro h
  have h0 := h 0
  norm_num at h0
-- BOOK: end verify-counterexample

-- BOOK: begin inspect-claim
theorem square_of_positive (x : ℤ) (hx : 0 < x) : 0 < x * x :=
  mul_pos hx hx

theorem square_of_ne_zero (x : ℤ) (hx : x ≠ 0) : 0 < x * x := by
  rw [← pow_two]
  exact sq_pos_of_ne_zero hx

#check @square_of_ne_zero
#print axioms square_of_ne_zero
-- BOOK: end inspect-claim

end Handbook.C41
