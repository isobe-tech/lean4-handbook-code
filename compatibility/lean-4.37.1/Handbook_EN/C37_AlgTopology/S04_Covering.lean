module
/- English edition source: Handbook/C37_AlgTopology/S04_Covering.lean. -/
public import Mathlib

@[expose] public section

namespace Handbook.C37

-- BOOK: begin covering
-- A covering map: the fibre over each point is a stack of copies
#check @IsCoveringMap

-- Covering maps are locally homeomorphic and therefore open maps
example (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : IsCoveringMap f) : IsOpenMap f :=
  hf.isOpenMap
-- BOOK: end covering

-- BOOK: begin covering-continuous
-- Evenly covered neighborhoods give continuity.
example (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : IsCoveringMap f) : Continuous f :=
  hf.continuous
-- BOOK: end covering-continuous

-- BOOK: begin homology
-- Homology is formulated in the language of category theory
-- (Chapter 38)
#check @CategoryTheory.ShortComplex.homology

-- a chain complex
#check @HomologicalComplex
-- BOOK: end homology

-- BOOK: begin singular-homology
#check @AlgebraicTopology.singularHomologyFunctor
#check @TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
open AlgebraicTopology in
#check @isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
-- BOOK: end singular-homology

end Handbook.C37
