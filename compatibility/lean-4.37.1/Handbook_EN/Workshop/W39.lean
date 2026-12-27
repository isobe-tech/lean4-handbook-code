module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W39

-- BOOK: begin w39-solve
open PrimeSpectrum

theorem complementary_loci {R : Type*} [CommRing R] (x y : R)
    (hm : x * y = 0) (ha : x + y = 1) :
    (zeroLocus {x})ᶜ = zeroLocus {y} := by
  ext p
  simp only [Set.mem_compl_iff, mem_zeroLocus,
    Set.singleton_subset_iff, SetLike.mem_coe]
  have hp := p.isPrime
  have hxy : x * y ∈ p.asIdeal := by rw [hm]; exact p.asIdeal.zero_mem
  constructor
  · intro hx
    exact (hp.mul_mem_iff_mem_or_mem.mp hxy).resolve_left hx
  · intro hy hx
    have h := p.asIdeal.add_mem hx hy
    rw [ha] at h
    exact hp.one_notMem h
-- BOOK: end w39-solve

end Handbook.Workshop.W39
