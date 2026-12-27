module
/- English edition source: Handbook/C12_Induction/S09_Strengthen.lean. -/
public import Mathlib

@[expose] public section

namespace Handbook.C12

-- BOOK: begin str-target
-- The target: the sum of the odd numbers is a square,
-- 1+3+5+…+(2n-1) = n²
example (n : ℕ) :
    ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring
-- BOOK: end str-target

-- BOOK: begin str-weak
-- Add the same nonnegative term to the two sides of the bound.
example (n : ℕ) :
    ∑ i ∈ Finset.range n, (2 * i + 1) ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc
      _ ≤ n ^ 2 + (2 * n + 1) := Nat.add_le_add_right ih _
      _ = (n + 1) ^ 2 := by ring
-- BOOK: end str-weak

-- BOOK: begin str-general
-- Each step replaces the current value s by 2s + 1.
def advance : ℕ → ℕ → ℕ
  | 0, s => s
  | n + 1, s => advance n (2 * s + 1)

theorem advance_closed (n s : ℕ) :
    advance n s + 1 = 2 ^ n * (s + 1) := by
  induction n generalizing s with
  | zero => simp [advance]
  | succ n ih =>
    rw [advance, ih (2 * s + 1)]
    ring
-- BOOK: end str-general

-- BOOK: begin str-special
def a (n : ℕ) := advance n 0

example (n : ℕ) : a n = 2 ^ n - 1 := by
  have h := advance_closed n 0
  simp only [zero_add, mul_one] at h
  unfold a
  omega
-- BOOK: end str-special

end Handbook.C12
