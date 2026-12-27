module
/- English edition source: Handbook/C41_Automation/S03_Search.lean. -/
public import Mathlib

@[expose] public section

namespace Handbook.C41

-- BOOK: begin aesop
-- aesop: rule-based proof search, especially effective for routine
-- logic and set arguments.
example (P Q R : Prop) (h1 : P → Q) (h2 : Q → R) (hp : P) :
    R ∧ P := by
  aesop

example (s t : Set ℕ) (x : ℕ) (h : x ∈ s) : x ∈ s ∪ t := by
  aesop
-- BOOK: end aesop

-- BOOK: begin aesop-limit
-- The arithmetic structure suggests a specialized tactic.
example (a b : ℤ) (h : a ≤ b) : a - 1 < b := by
  omega

-- This goal is a polynomial identity.
example (x y : ℚ) : (x + y) ^ 2 - (x - y) ^ 2 = 4 * (x * y) := by
  ring
-- BOOK: end aesop-limit

end Handbook.C41
