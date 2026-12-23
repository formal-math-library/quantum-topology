import Canon.Lemmas.Links2.LocalCoefficients.Transport
import Canon.Published2.LocalCoefficients.Chain
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# The boundary of singular chains with local coefficients

Let `L` be a system of local coefficients on a space `X`.  The boundary of a singular simplex with a
coefficient in the fibre of `L` over its vertex `0` is the alternating sum of the faces.  All faces
but one keep the vertex `0`, and with it the coefficient; the face opposite to the vertex `0`
begins at the vertex `1`, and its coefficient is transported there along the edge.

## Main definitions

* `Published2.LocalCoefficients.boundary L n`: the boundary operator on `(n + 1)`-chains.
* `Published2.LocalCoefficients.chainComplex L`: the chain complex `S_*(X; L)`, whose homology is
  the homology of `X` with coefficients in `L`.
* `Published2.LocalCoefficients.cycles L n`: the module of `n`-cycles.
-/

universe u v w

open CategoryTheory

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)

/-- The **boundary** of singular chains with local coefficients.  It sends `a σ` to the
alternating sum of the faces `σ ∘ fᵢ`, where `fᵢ` is the inclusion of the face of the standard
simplex opposite to the vertex `eᵢ`.  For `i > 0` the face `σ ∘ fᵢ` has the coefficient `a`, over
the same point `σ(e₀)`; the coefficient of `σ ∘ f₀` is the transport of `a` along the edge of `σ`
from `σ(e₀)` to `σ(e₁)`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.117.
See more: Kwasik and Sun, Local Coefficients Revisited, arXiv:1801.01148, §2, (1)
See more: standard textbooks -/
def boundary (n : ℕ) : Chain L (n + 1) →ₗ[R] Chain L n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • along L (simplexMap i.succAbove)

/-- The simplicial module of the singular chains with coefficients in `L`. -/
private def simplicialModule : SimplicialObject (ModuleCat.{max u w} R) where
  obj n := ModuleCat.of R (Chain L n.unop.len)
  map θ := ModuleCat.ofHom (along L (simplexMap θ.unop.toOrderHom))
  map_id n := ModuleCat.hom_ext <|
    (congrArg (along L) (simplexMap_id n.unop.len)).trans (along_id L _)
  map_comp θ η := ModuleCat.hom_ext <|
    (congrArg (along L) (simplexMap_comp θ.unop.toOrderHom η.unop.toOrderHom)).trans
      (along_comp L _ _)

/-- The boundary of a boundary is zero. -/
theorem boundary_comp_boundary (n : ℕ) : boundary L n ∘ₗ boundary L (n + 1) = 0 := by
  have h : ∀ k, AlgebraicTopology.AlternatingFaceMapComplex.objD (simplicialModule L) k =
      ModuleCat.ofHom (boundary L k) := fun k => ModuleCat.hom_ext <| by
    simp [boundary]
    rfl
  have := congrArg ModuleCat.Hom.hom
    (AlgebraicTopology.AlternatingFaceMapComplex.d_squared (simplicialModule L) n)
  rw [h, h] at this
  exact this

/-- The **singular chain complex with local coefficients** `S_*(X; L)` of a space `X` with a
system `L` of local coefficients: in degree `n` it has the module of singular `n`-chains with
coefficients in `L`, and its differential is the boundary.  Its homology is the homology of `X`
with coefficients in `L`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.117.
See more: Kwasik and Sun, Local Coefficients Revisited, arXiv:1801.01148, §2, (1)
See more: standard textbooks -/
def chainComplex : ChainComplex (ModuleCat.{max u w} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (Chain L n)) (fun n => ModuleCat.ofHom (boundary L n))
    fun n => ModuleCat.hom_ext (boundary_comp_boundary L n)

/-- The module of **cycles** of singular chains with local coefficients: the chains whose boundary
is zero.  Every `0`-chain is a cycle.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.117.
See more: Kwasik and Sun, Local Coefficients Revisited, arXiv:1801.01148, §2, (1) -/
def cycles : (n : ℕ) → Submodule R (Chain L n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (boundary L n)

end Published2.LocalCoefficients
