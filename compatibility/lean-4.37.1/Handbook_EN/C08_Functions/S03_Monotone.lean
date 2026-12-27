module
/- Chapter 8: The basics of functions
   8.4 Monotonicity -/
public import Mathlib

@[expose] public section

namespace Handbook.C08

-- BOOK: begin mono-def
-- A proof of strict monotonicity straight from the definition
example : StrictMono (fun x : ℚ => 2 * x + 1) := by
  intro a b hab
  dsimp only
  linarith
-- BOOK: end mono-def

-- BOOK: begin mono-constant
example : Monotone (fun _ : ℚ => (7 : ℚ)) := by
  intro a b _
  exact le_rfl

example : ¬ StrictMono (fun _ : ℚ => (7 : ℚ)) := by
  intro h
  exact (lt_irrefl (7 : ℚ)) (h (show (0 : ℚ) < 1 by norm_num))
-- BOOK: end mono-constant

-- BOOK: begin mono-inj
-- A strictly monotone function is injective
-- (the order forbids a collision of values)
example (f : ℚ → ℚ) (hf : StrictMono f) :
    Function.Injective f :=
  hf.injective
-- BOOK: end mono-inj

-- BOOK: begin mono-comp
-- A composition of monotone functions is monotone
example (f g : ℚ → ℚ) (hf : StrictMono f) (hg : StrictMono g) :
    StrictMono (g ∘ f) :=
  hg.comp hf
-- BOOK: end mono-comp

-- BOOK: begin fun-seq
-- Chapter 12 treats a sequence as a function on ℕ.
def seq (n : ℕ) : ℚ := n ^ 2

#eval [seq 0, seq 1, seq 2, seq 3]    -- output: [0, 1, 4, 9]
-- BOOK: end fun-seq

end Handbook.C08
