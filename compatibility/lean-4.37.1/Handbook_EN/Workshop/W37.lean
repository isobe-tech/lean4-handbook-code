module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W37

-- BOOK: begin w37-solve
theorem erase_detour {X : Type*} [TopologicalSpace X]
    {a b c : X} (p : Path a b) (q : Path b c) :
    ((p.trans q).trans q.symm).Homotopic p := by
  have h₁ := Path.Homotopic.trans_assoc p q q.symm
  have h₂ : (p.trans (q.trans q.symm)).Homotopic
      (p.trans (Path.refl b)) :=
    Path.Homotopic.hcomp (Path.Homotopic.refl p)
      (Path.Homotopic.trans_symm q)
  exact h₁.trans (h₂.trans (Path.Homotopic.trans_refl p))
-- BOOK: end w37-solve

end Handbook.Workshop.W37
