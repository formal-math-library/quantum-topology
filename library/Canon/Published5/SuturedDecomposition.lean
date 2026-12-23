/-
Components of sutured manifold decompositions, and taut decompositions.
-/
import Canon.Manifold3.Incompressible
import Canon.Sutured.DecomposingSurface
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Taut decompositions of sutured manifolds

Cutting a sutured manifold along a decomposing surface gives a sutured manifold, in general with
several components.  The decomposition is taut when the sutured manifolds on both sides are and no
disc of the surface is superfluous.

## Main definitions

* `Published5.SuturedDecomposition.IsComponent γ' γ`: `(M', γ')` is a component of `(M, γ)`.
* `Published5.SuturedDecomposition.IsPiece S γ'`: `(M', γ')` is a component of the decomposition
  along the surface `S`.
* `Published5.SuturedDecomposition.IsReduced S`: no component of `S` is a disc with its boundary in
  `R(γ)`, and no boundary curve of `S` bounds a disc in `R(γ)`.
* `Published5.SuturedDecomposition.IsTaut S γ'`: cutting along `S` is a taut decomposition, with
  result `(M', γ')`.
* `Published5.SuturedDecomposition.IsCutting S γ'`: moreover `S` is incompressible and every
  component of `M'` has a suture.
-/

open scoped Manifold ContDiff
open Set Topology Sutured

universe u v

noncomputable section

namespace Published5.SuturedDecomposition

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {M' : Type v} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}

/-- The sutured manifold `(M', γ')` is a *component* of the sutured manifold `(M, γ)`: an
orientation preserving diffeomorphism carries `M'` onto a connected component of `M`, and the
annuli of `γ'`, with their collars and sutures, its tori, `R₊` and `R₋` onto those parts of `γ` that
lie in it. -/
def IsComponent (γ' : SuturedManifold o') (γ : SuturedManifold o) : Prop :=
  ∃ (h : M' → M) (a : Fin γ'.numAnnuli → Fin γ.numAnnuli),
    IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ h ∧ Function.Injective h ∧
      o'.Preserves o h ∧ (∃ x, range h = connectedComponent x) ∧
      (∀ i p, h (γ'.collar i p) = γ.collar (a i) p) ∧ h ⁻¹' γ.annuli = γ'.annuli ∧
      h ⁻¹' γ.tori = γ'.tori ∧ h ⁻¹' γ.rPlus = γ'.rPlus ∧ h ⁻¹' γ.rMinus = γ'.rMinus

variable {γ : SuturedManifold o}

/-- The sutured manifold `(M', γ')` is a component of the sutured manifold into which `(M, γ)`
decomposes along the surface `S`.

Original citation: Gabai, Foliations and the topology of 3-manifolds.
See more: Juhász, Floer homology and surface decompositions, arXiv:math/0609779, Definitions 2.6, 2.7
and 8.1 (after Gabai, 1983) -/
def IsPiece (S : DecomposingSurface γ) (γ' : SuturedManifold o') : Prop :=
  ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanHalfSpace 3) N)
    (_ : IsManifold (𝓡∂ 3) ∞ N) (_ : CompactSpace N) (_ : T2Space N)
    (p : Manifold.Orientation (𝓡∂ 3) N) (δ : SuturedManifold p),
    S.IsDecomposition δ ∧ IsComponent γ' δ

/-- The decomposing surface `S` of `(M, γ)` is *reduced*: none of its components is a disc with
boundary in `R(γ)`, and none of its boundary curves is the boundary of a disc in `R(γ)`.  Gabai's
decomposing surfaces are those that have this property too.

See more: ni-knot-floer-fibred p.5 ; ghiggini-genus-one-fibred p.12 -/
def IsReduced (S : DecomposingSurface γ) : Prop :=
  (∀ x ∈ S.carrier, Nonempty (connectedComponentIn S.carrier x ≃ₜ Metric.closedBall (0 : ℂ) 1) →
      ¬ connectedComponentIn S.carrier x ∩ (𝓡∂ 3).boundary M ⊆ γ.surfaceR) ∧
    ∀ y ∈ S.carrier ∩ (𝓡∂ 3).boundary M, ¬ Surface.BoundsDisk (X := ↥γ.surfaceR)
      (Subtype.val ⁻¹' connectedComponentIn (S.carrier ∩ (𝓡∂ 3).boundary M) y)

/-- Cutting `(M, γ)` along the surface `S` is a *taut decomposition* with result `(M', γ')`: the
surface is reduced and the sutured manifolds before and after the cut are taut.

See more: ghiggini-genus-one-fibred p.13 ; ni-knot-floer-fibred p.5 -/
def IsTaut (S : DecomposingSurface γ) (γ' : SuturedManifold o') : Prop :=
  S.IsDecomposition γ' ∧ IsReduced S ∧ γ.IsTaut ∧ γ'.IsTaut

/-- The surface `S` *cuts* `(M, γ)` into `(M', γ')`: this is a taut decomposition, `S` is
incompressible, in the sense that its fundamental groups inject into those of `M`, and every
component of `M'` contains a suture.  Such cuts serve in the hierarchies of sutured manifolds with
boundary.

Original citation: Gabai, Foliations and the topology of 3-manifolds.
See more: Juhász, Floer homology and surface decompositions, arXiv:math/0609779, Definitions 2.6, 2.7
and 8.1; Lackenby, Algorithms in 3-manifold theory, arXiv:2002.02179 (after Gabai, 1983) -/
def IsCutting (S : DecomposingSurface γ) (γ' : SuturedManifold o') : Prop :=
  IsTaut S γ' ∧ Manifold3.IsPi1Injective S.carrier ∧
    ∀ x : M', (connectedComponent x ∩ γ'.annuli).Nonempty

end Published5.SuturedDecomposition
