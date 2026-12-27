module
/- Chapter 40: Finding your way around mathlib
   40.2 Naming conventions -/
public import Mathlib

@[expose] public section

namespace Handbook.C40

-- BOOK: begin naming-read
-- Use the conclusion to propose a name, then check its type.
#check @Nat.add_comm      -- add is comm
#check @mul_pos           -- mul is pos
#check @abs_add_le        -- abs of add is le
#check @add_mul           -- add then mul (distributivity)
-- BOOK: end naming-read

-- BOOK: begin naming-dot
-- Here dot notation supplies the first explicit argument.
example {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} {g : Y → Z}
    (hg : Continuous g) (hf : Continuous f) :
    Continuous (g ∘ f) :=
  hg.comp hf
-- BOOK: end naming-dot

-- BOOK: begin naming-direction
-- "of" means "from the hypotheses on the right"
example (a b : ℝ) (h : a < b) : a ≤ b := le_of_lt h

-- an iff is used in either direction with .mp and .mpr
example (n m : ℕ) (h : n ≤ m) : n < m + 1 :=
  Nat.lt_succ_iff.mpr h

-- Which factor changes, and what can we infer about it?
#check @mul_le_mul_right
#check @mul_le_mul_of_nonneg_right
#check @mul_le_mul_iff_of_pos_right
-- BOOK: end naming-direction

-- BOOK: begin multiplication-order
example (a b c : ℝ) (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right hab hc

example (a b c : ℝ) (hc : 0 < c) :
    a * c ≤ b * c ↔ a ≤ b :=
  mul_le_mul_iff_of_pos_right hc

example : (1 : ℝ) * 0 ≤ 0 * 0 ∧ ¬(1 : ℝ) ≤ 0 := by
  norm_num
-- BOOK: end multiplication-order

-- BOOK: begin truncated-difference
#check @Nat.sub_lt_iff_lt_add

example (n m : ℕ) (hn : 1 ≤ n) :
    n - 1 < m ↔ n < m + 1 :=
  Nat.sub_lt_iff_lt_add hn

example : ¬((0 : ℕ) - 1 < 0 ↔ (0 : ℕ) < 0 + 1) := by
  decide
-- BOOK: end truncated-difference

end Handbook.C40
