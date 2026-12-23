import Canon.RepresentationTheory.Homological.GroupCohomology.Derived
import Mathlib.RepresentationTheory.Homological.Resolution

universe u

namespace Canon.GroupCohomologyDerived.CheckStandardResolution

open CategoryTheory MonoidAlgebra

variable {k G : Type u} [CommRing k] [Group G]

/-- The complex of Mathlib's standard resolution `Rep.standardResolution k G` of the trivial
representation `k` is Mathlib's standard complex `Rep.standardComplex k G`: `P_r = k[G^{r+1}]`
with the diagonal action and `d_r(g₀,…,g_r) = Σᵢ (-1)ⁱ (g₀,…,ĝᵢ,…,g_r)`.
Original citation: Milne, Class Field Theory, Chapter II.
See more: Sutherland, 18.785 Number theory I, Lecture 23 (Fall 2021), Definition 23.10; Sharifi,
Algebraic Number Theory, Definition 7.3.1; Sharifi, Homological Algebra.
Catalogue: nt-con-bar-resolution. -/
theorem standardResolution_complex_eq :
    (Rep.standardResolution k G).complex = Rep.standardComplex k G :=
  rfl

/-- The augmentation `π : P_• → k[0]` of Mathlib's standard resolution `Rep.standardResolution k G`
sends, in degree `0`, each basis element `(c₀)` of `P_0 = k[G¹]` to `1 ∈ k`: Milne's map
`ε : P_0 → ℤ` sending each basis element to `1`. The value is read in `k`, the carrier of the
trivial representation that the single complex bears in degree `0`.
Original citation: Milne, Class Field Theory, Chapter II.
See more: Sutherland, 18.785 Number theory I, Lecture 23 (Fall 2021), Definition 23.10; Wiese,
Computational Arithmetic of Modular Forms, arXiv:1809.04645; Sharifi, Group and Galois Cohomology,
Definition 1.3.1.
Catalogue: nt-con-bar-resolution. -/
theorem standardResolution_π_f_zero_single_one (c : Fin 1 → G) :
    ((Rep.standardResolution k G).π.f 0).hom (single c 1) = (1 : k) := by
  change (Rep.standardComplex.ε k G).hom (single c 1) = (1 : k)
  change Finsupp.linearCombination k (fun _ : Fin 1 → G => (1 : k)) (single c (1 : k)).coeff = 1
  rw [coeff_single, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

end Canon.GroupCohomologyDerived.CheckStandardResolution
