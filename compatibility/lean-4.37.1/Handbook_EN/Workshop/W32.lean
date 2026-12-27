module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W32

-- BOOK: begin w32-solve
theorem agree_on_dense {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {s : Set X} (hs : Dense s) {f g : X → Y}
    (hf : Continuous f) (hg : Continuous g)
    (h : Set.EqOn f g s) : f = g := by
  have sub : s ⊆ {x | f x = g x} := fun _ hx => h hx
  have onClosure : closure s ⊆ {x | f x = g x} :=
    closure_minimal sub (isClosed_eq hf hg)
  funext x
  exact onClosure (hs x)
-- BOOK: end w32-solve

end Handbook.Workshop.W32
