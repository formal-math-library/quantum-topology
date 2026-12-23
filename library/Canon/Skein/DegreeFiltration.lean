/-
The degree filtration of the skein algebra of a surface by the sum of the coordinates, and of
its centre.
-/
import Canon.Skein.IntersectionFiltration
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer

/-!
# The degree filtration of a skein algebra and of its centre

Let `e_1, …, e_r` be the edges of an ideal triangulation of a surface `F` with punctures, a
coordinate datum of `F`.  A simple diagram `α` of `F` has the coordinates `ν_i(α) = I(α, e_i)`,
its geometric intersection numbers with the edges.  The classes of the simple diagrams whose
coordinates add up to at most `k` span the term `F_k(K)` of the degree filtration of the skein
algebra `K` of `F`: this is the filtration associated to the set of the edges
(`Skein.intersectionFiltration`).  The centre `Z` of the skein algebra is filtered by its
intersections `F_k(Z) = F_k(K) ∩ Z` with these terms (Frohman, Kania-Bartoszynska and Lê).

## Main definitions

* `Skein.degreeFiltration o R A 𝒜 k`: the pair of the term `F_k(K)` and of the term `F_k(Z)`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The terms of degree `k` of the *degree filtration* of the skein algebra `K` of the oriented
surface `F` over `R` at `A`, and of its centre `Z`, for a finite set `𝒜` of subsets of `F`, in
the source the edges `e_1, …, e_r` of an ideal triangulation of `F`: the pair
`(F_k(K), F_k(Z))`.  The first term `F_k(K)` is the `R`-submodule spanned by the classes of the
simple diagrams `α` whose coordinates `ν_i(α) = I(α, e_i)` add up to at most `k`, the term of
index `k` of the filtration of the skein algebra associated to `𝒜`
(`Skein.intersectionFiltration`).  The second term `F_k(Z) = F_k(K) ∩ Z` is the `R`-submodule
of the elements of `F_k(K)` which lie in the centre.

See more: fkl-dimension-trace p.27
See more: fkl-dimension-trace p.9
See more: fkl-dimension-trace p.27
Convention: the two terms `F_k(K)` and `F_k(Z)` are given as a pair. Any commutative ring `R`, unit `A` of it, oriented manifold `F` and finite set `𝒜` of subsets of `F` are allowed; the source has the complex numbers, a root of unity and the edges of an ideal triangulation of a punctured surface with χ < 0. -/
def degreeFiltration [T2Space F] (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)
    (𝒜 : Finset (Set F)) (k : ℕ) :
    Submodule R (SkeinModule (thickenedOrientation o) R A) ×
      Submodule R (SkeinModule (thickenedOrientation o) R A) :=
  (intersectionFiltration o R A 𝒜 k,
    intersectionFiltration o R A 𝒜 k ⊓
      Subalgebra.toSubmodule (Subalgebra.center R (SkeinModule (thickenedOrientation o) R A)))

end Skein
