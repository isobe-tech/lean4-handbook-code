module
/- English edition source: Handbook/C41_Automation/S02_Decide.lean. -/
public import Mathlib

@[expose] public section

namespace Handbook.C41

-- BOOK: begin decide
-- Evaluate the decision procedure supplied by each instance.
example : (2 : ℤ) ^ 10 = 1024 := by decide
example : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 ≠ 3 := by decide
example : Nat.Prime 97 := by decide
-- BOOK: end decide

-- BOOK: begin omega
-- Linear integer constraints, including truncated subtraction.
example (n : ℕ) : n % 3 < 3 := by omega
example (a b : ℤ) (h : 2 * a + 3 * b = 7) (h2 : a = 2) : b = 1 := by
  omega
example (n : ℕ) (h : 0 < n) : n - 1 + 1 = n := by omega
-- BOOK: end omega

-- BOOK: begin norm-num
-- norm_num combines proof-producing rules for numeric expressions.
example : (123 : ℝ) * 456 = 56088 := by norm_num
example : (7 : ℚ) / 2 > 3 := by norm_num
example : Nat.Prime 1000003 := by norm_num
-- BOOK: end norm-num

-- BOOK: begin decision-false
example : decide ((3 : ℕ) < 2) = false := by rfl

example : ¬((3 : ℕ) < 2) := by decide

example (x y : ℤ) : x * y < x * y + 1 := by omega
-- BOOK: end decision-false

end Handbook.C41
