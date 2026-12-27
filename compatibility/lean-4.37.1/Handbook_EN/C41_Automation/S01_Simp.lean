module
/- Chapter 41: Proof automation
   41.1 simp -- the simplifier -/
public import Mathlib

@[expose] public section

namespace Handbook.C41

-- BOOK: begin simp-basic
-- simp uses registered rewrites and built-in reductions.
example (a : ℕ) : a + 0 = a := by simp
example (l : List ℕ) : (l ++ []).length = l.length := by simp
-- Try replacing simp below with simp? to see a narrower proof.
example (a : ℕ) : a * 1 + 0 = a := by simp
-- BOOK: end simp-basic

-- BOOK: begin simp-only
-- simp only narrows the set of rewrite lemmas.
example (a b : ℕ) : a + b + 0 = a + b := by
  simp only [Nat.add_zero]
-- adding a lemma to simp
example (a : ℕ) (h : a = 5) : a + 0 = 5 := by simp [h]
-- BOOK: end simp-only

-- BOOK: begin simp-attr
-- Limit this choice of normal form to the current file.
@[local simp] theorem double_eq (n : ℕ) : 2 * n = n + n := by ring
example (n : ℕ) : 2 * n = n + n := by simp
-- BOOK: end simp-attr

-- BOOK: begin simp-loop
-- rw makes one directed rewrite.
example (a b : ℕ) : a + b = b + a := by
  rw [Nat.add_comm]

-- simp recognizes a permutation and orders its rewrites.
example (a b : ℕ) : a + b = b + a := by
  simp only [Nat.add_comm]
-- BOOK: end simp-loop

end Handbook.C41
