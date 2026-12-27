module
/- Chapter 44: Case study -- formalizing one theorem
   44.2 Exploring and checking -/
public import Handbook_EN.C44_CaseStudy.S01_Nicomachus

@[expose] public section

namespace Handbook.C44

open Finset

-- BOOK: begin explore-eval
-- First check it numerically: the stage of doubting the claim
#eval (List.range 6).map fun n =>
  (∑ k ∈ range (n + 1), k ^ 3, (∑ k ∈ range (n + 1), k) ^ 2)
-- BOOK: end explore-eval

-- BOOK: begin explore-small
theorem nicomachus_small : ∀ i : Fin 5,
    ∑ k ∈ range (i.val + 1), k ^ 3 =
      (∑ k ∈ range (i.val + 1), k) ^ 2 := by decide
-- BOOK: end explore-small

-- BOOK: begin explore-closed
-- The closed form of Gauss's sum, from 2S = n(n+1) of Chapter 12
theorem sum_range_closed (n : ℕ) :
    2 * ∑ k ∈ range (n + 1), k = n * (n + 1) :=
  Handbook.C12.gauss_sum n
-- BOOK: end explore-closed

-- BOOK: begin explore-cubes
theorem nicomachus_closed (n : ℕ) :
    4 * ∑ k ∈ range (n + 1), k ^ 3 = (n * (n + 1)) ^ 2 := by
  rw [nicomachus, ← sum_range_closed]
  ring
-- BOOK: end explore-cubes

-- BOOK: begin explore-interval
theorem cube_interval {m n : ℕ} (hmn : m ≤ n) :
    (∑ k ∈ range (m + 1), k) ^ 2 +
      ∑ k ∈ Ico (m + 1) (n + 1), k ^ 3 =
      (∑ k ∈ range (n + 1), k) ^ 2 := by
  rw [← nicomachus, ← nicomachus]
  exact sum_range_add_sum_Ico _ (Nat.succ_le_succ hmn)
-- BOOK: end explore-interval

-- BOOK: begin explore-cast
theorem cube_cast {R : Type} [Semiring R] (n : ℕ) :
    (∑ k ∈ range (n + 1), (k : R) ^ 3) =
      (∑ k ∈ range (n + 1), (k : R)) ^ 2 := by
  have h := congrArg (fun t : ℕ => (t : R)) (nicomachus n)
  simpa only [Nat.cast_sum, Nat.cast_pow] using h

example : (∑ k ∈ range 3, (k : ZMod 2) ^ 3) = 1 := by
  rw [cube_cast]
  decide
-- BOOK: end explore-cast

-- BOOK: begin explore-axioms
#check nicomachus_small
#check nicomachus_closed
#print axioms nicomachus_small
#print axioms nicomachus
#print axioms sum_range_closed
#print axioms nicomachus_closed
#print axioms cube_interval
#print axioms cube_cast
-- BOOK: end explore-axioms

end Handbook.C44
