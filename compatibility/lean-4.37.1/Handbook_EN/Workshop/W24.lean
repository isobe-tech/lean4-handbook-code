module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W24

-- BOOK: begin w24-solve
theorem noLostDirection {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → E) (x : E)
    (A B : E →L[ℝ] E) (h : Function.Involutive f)
    (ha : HasFDerivAt f A x) (hb : HasFDerivAt f B (f x)) :
    Function.Injective A := by
  have chain := hb.comp x ha
  have twice : f ∘ f = id := funext h
  rw [twice] at chain
  have eqn := chain.unique (hasFDerivAt_id (𝕜 := ℝ) x)
  have left : Function.LeftInverse B A :=
    fun v => DFunLike.congr_fun eqn v
  exact left.injective
-- BOOK: end w24-solve

end Handbook.Workshop.W24
