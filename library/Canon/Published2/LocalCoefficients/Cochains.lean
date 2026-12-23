import Canon.Lemmas.Links2.LocalCoefficients.Cochains
import Canon.Published2.LocalCoefficients.Cochain
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# The coboundary of singular cochains with local coefficients

Let `L` be a system of local coefficients on a space `X`.  The coboundary of a cochain has on a
simplex the alternating sum of its values on the faces; the value on the face opposite to the vertex
`0`, which lies over the vertex `1`, is transported back along the edge from `0` to `1`.

## Main definitions

* `Published2.LocalCoefficients.coboundary L n`: the coboundary of the `n`-cochains.
* `Published2.LocalCoefficients.cochainComplex L`: the cochain complex `S^*(X; L)`, whose
  cohomology is the cohomology of `X` with coefficients in `L`.
-/

universe u v w

open CategoryTheory

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)

/-- The **coboundary** of singular cochains with local coefficients, dual to the boundary of
chains.  The value of `δ c` on a simplex `σ` is the alternating sum `∑ᵢ (-1)ⁱ c (σ ∘ fᵢ)` of the
values of `c` on the faces, where `fᵢ` is the inclusion of the face of the standard simplex
opposite to the vertex `eᵢ`; the value on the face `σ ∘ f₀`, an element of the fibre over `σ(e₁)`,
is transported to the fibre over `σ(e₀)` along the edge of `σ` between the two.

See more: standard textbooks
See more: standard textbooks
See more: fnop-foundations-four-manifolds p.131
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.117.
See more: Kwasik, Sun, Local Coefficients Revisited, arXiv:1801.01148, §2, (2)
Convention: the signs are those of the first three sources; only Davis and Kirk put `(-1)ⁿ` in front of the sum, which changes neither cocycles nor coboundaries. -/
def coboundary (n : ℕ) : Cochain L n →ₗ[R] Cochain L (n + 1) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • coalong L (simplexMap i.succAbove)

/-- The cosimplicial module of the singular cochains with coefficients in `L`. -/
private def cosimplicialModule : CosimplicialObject (ModuleCat.{max u w} R) where
  obj n := ModuleCat.of R (Cochain L n.len)
  map θ := ModuleCat.ofHom (coalong L (simplexMap θ.toOrderHom))
  map_id n := ModuleCat.hom_ext <|
    (congrArg (coalong L) (simplexMap_id n.len)).trans (coalong_id L _)
  map_comp θ η := ModuleCat.hom_ext <|
    (congrArg (coalong L) (simplexMap_comp η.toOrderHom θ.toOrderHom)).trans (coalong_comp L _ _)

/-- The coboundary of a coboundary is zero. -/
theorem coboundary_comp_coboundary (n : ℕ) : coboundary L (n + 1) ∘ₗ coboundary L n = 0 := by
  have h : ∀ k, AlgebraicTopology.AlternatingCofaceMapComplex.objD (cosimplicialModule L) k =
      ModuleCat.ofHom (coboundary L k) := fun k => ModuleCat.hom_ext <| by
    simp [AlgebraicTopology.AlternatingCofaceMapComplex.objD, coboundary]
    rfl
  have := congrArg ModuleCat.Hom.hom
    (AlgebraicTopology.AlternatingCofaceMapComplex.d_squared (cosimplicialModule L) n)
  rw [h, h] at this
  exact this

/-- The **singular cochain complex with local coefficients** `S^*(X; L)` of a space `X` with a
system `L` of local coefficients: in degree `n` it has the module of singular `n`-cochains with
coefficients in `L`, and its differential is the coboundary.  Its cohomology is the cohomology of
`X` with coefficients in `L`.

See more: standard textbooks
See more: fnop-foundations-four-manifolds p.131
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.117.
See more: Kwasik, Sun, Local Coefficients Revisited, arXiv:1801.01148, §2, (2)
Convention: the signs are those of the first two sources; only Davis and Kirk put `(-1)ⁿ` in front of the coboundary, and the cohomology is the same. -/
def cochainComplex : CochainComplex (ModuleCat.{max u w} R) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of R (Cochain L n))
    (fun n => ModuleCat.ofHom (coboundary L n))
    fun n => ModuleCat.hom_ext (coboundary_comp_coboundary L n)

end Published2.LocalCoefficients
