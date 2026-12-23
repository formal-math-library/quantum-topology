import Canon.AlgebraicGeometry.CharacterVariety.Goldman
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.AlgebraicTopology.HQFT.XManifold
import Canon.Topology.MappingClassGroup.CentralExtension
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

open Set CategoryTheory
open scoped Manifold ContDiff Real

noncomputable section

/-- `ℤℒ`, the free abelian group (as finitely supported functions `ConjClasses G →₀ ℤ`) on the
set `ℒ` of conjugacy classes of a group `G`; for `G = π₁(S)` these classes correspond to the
free homotopy classes of closed curves on `S`.
See more: goldman-invariant-functions, §5.1, prose.
Catalogue: qt-def-free-abelian-group-on-free-homotopy-classes-of-closed-curves. -/
abbrev FreeLoopModule (G : Type*) [Group G] : Type _ := ConjClasses G →₀ ℤ

namespace FreeLoopModule

variable {G : Type*} [Group G]

/-- `|·| : ℤG → ℤℒ`, the linear extension of `α ↦ |α|` (the conjugacy class of `α`).
See more: goldman-invariant-functions, §5.1, prose.
Catalogue: qt-def-free-abelian-group-on-free-homotopy-classes-of-closed-curves. -/
def classMap : (G →₀ ℤ) →ₗ[ℤ] FreeLoopModule G := Finsupp.lmapDomain ℤ ℤ ConjClasses.mk

/-- `|α| ↦ |α⁻¹|` on conjugacy classes, reversing the orientation of a free loop.
See more: goldman-invariant-functions, §5.12, unnumbered.
Catalogue: qt-def-orientation-reversal-involution-on-free-homotopy-classes. -/
def invClass : ConjClasses G → ConjClasses G :=
  Quotient.map' (·⁻¹) fun a b h => by
    obtain ⟨c, rfl⟩ := isConj_iff.1 (show IsConj a b from h); exact isConj_iff.2 ⟨c, by group⟩

/-- The involution `ι : ℤℒ → ℤℒ`, `ι|α| = |α⁻¹|`, extended linearly.
See more: goldman-invariant-functions, §5.12, unnumbered.
Catalogue: qt-def-orientation-reversal-involution-on-free-homotopy-classes. -/
def reverse : FreeLoopModule G →ₗ[ℤ] FreeLoopModule G := Finsupp.lmapDomain ℤ ℤ invClass

/-- `Zπ̂`, the stationary set `{x | ι x = x}` of `ι`, the Lie algebra of unoriented curves.
See more: goldman-invariant-functions, §5.12, unnumbered.
Catalogue: qt-con-the-lie-algebra-z-of-unoriented-curves. -/
def unoriented : Submodule ℤ (FreeLoopModule G) := LinearMap.eqLocus reverse LinearMap.id

/-- The unoriented class `α̂ = α + ι(α)` of `α ∈ ℒ`. They span `Zπ̂` only after inverting `2`
(`|1| ∈ Zπ̂`, `1̂ = 2|1|`): a `ℤ`-basis is `α̂` for `|α| ≠ |α⁻¹|` and `|α|` for `|α| = |α⁻¹|`.
See more: goldman-invariant-functions, §5.12, unnumbered.
Catalogue: qt-con-the-lie-algebra-z-of-unoriented-curves. -/
def unorientedClass (a : ConjClasses G) : FreeLoopModule G :=
  Finsupp.single a 1 + reverse (Finsupp.single a 1)

/-- `|γ| ∈ ℒ` for `γ ∈ π₁(S; p)`: the class in `π₁(S)` of `γ` moved along a path (any path).
See more: goldman-invariant-functions, §5.1, prose.
Catalogue: qt-def-free-abelian-group-on-free-homotopy-classes-of-closed-curves. -/
def ofLoop {S : Type*} [TopologicalSpace S] [PathConnectedSpace S] {p : S}
    (γ : FundamentalGroup.Concat S p) : ConjClasses (PathConnectedSpace.FundamentalGroup S) :=
  ConjClasses.mk ((PathConnectedSpace.fundamentalGroupMulEquiv S p).symm γ)

end FreeLoopModule

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
  [IsManifold (𝓡 1) ∞ M]

/-- A smooth map `f : M → S` of a one-dimensional manifold into a surface is a generic immersion:
its differential is injective at every point, no point of `S` has more than two preimages, and at
two preimages of one point the tangent lines span the tangent plane of `S`.
See more: standard textbooks
See more: goldman-invariant-functions p.29
Convention: `M` is not asked to be compact; the closed manifolds are the case of the source. -/
structure IsGenericImmersion (f : M → S) : Prop where
  contMDiff : ContMDiff (𝓡 1) (𝓡 2) ∞ f
  injective_mfderiv : ∀ x, Function.Injective (mfderiv (𝓡 1) (𝓡 2) f x)
  encard_fiber_le : ∀ p, (f ⁻¹' {p}).encard ≤ 2
  transverse : ∀ x y, x ≠ y → f x = f y →
    LinearMap.range (show _ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) (𝓡 2) f x).toLinearMap ⊔
      LinearMap.range (show _ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) (𝓡 2) f y).toLinearMap = ⊤

/-- An oriented smooth closed curve `α : S¹ → S` on the surface.
See more: goldman-invariant-functions, §2.3, unnumbered.
Catalogue: qt-def-simple-point-of-an-immersed-curve. -/
abbrev ClosedCurve (S : Type*) [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] :=
  C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯

namespace ClosedCurve

/-- `p` is a simple point of `α`: `α⁻¹(p)` is a single point.
See more: goldman-invariant-functions, §2.3, unnumbered.
Catalogue: qt-def-simple-point-of-an-immersed-curve. -/
def IsSimplePoint (α : ClosedCurve S) (p : S) : Prop := ∃! s, α s = p

/-- The based loop `t ↦ α(s e^{2πit})` of `α` at `p = α(s)`, once around in `α`'s direction.
See more: goldman-invariant-functions, §2.3, unnumbered.
Catalogue: qt-def-simple-point-of-an-immersed-curve. -/
def loopAt (α : ClosedCurve S) {s : Circle} {p : S} (hs : α s = p) : Path p p where
  toFun t := α (s * Circle.exp (2 * π * t))
  continuous_toFun := α.contMDiff.continuous.comp (by fun_prop)
  source' := by simp only [Icc.coe_zero, mul_zero, Circle.exp_zero, mul_one, hs]
  target' := by simp only [Icc.coe_one, mul_one, Circle.exp_two_pi, hs]

/-- `α_p ∈ π₁(S; p)` for a simple point `p` of `α`: the class of the loop of `α` at `p`.
See more: goldman-invariant-functions, §2.3, unnumbered.
Catalogue: qt-def-simple-point-of-an-immersed-curve. -/
def simpleLoop (α : ClosedCurve S) (p : S) (h : α.IsSimplePoint p) :
    FundamentalGroup.Concat S p :=
  FundamentalGroup.Concat.mk (α.loopAt (Classical.choose_spec h).1)

/-- The free homotopy class `|α| ∈ ℒ` of a closed curve: the class of its loop at `α(1)`.
See more: goldman-invariant-functions, §5.1, prose.
Catalogue: qt-def-free-abelian-group-on-free-homotopy-classes-of-closed-curves. -/
def freeClass [PathConnectedSpace S] (α : ClosedCurve S) :
    ConjClasses (PathConnectedSpace.FundamentalGroup S) :=
  FreeLoopModule.ofLoop (FundamentalGroup.Concat.mk (α.loopAt (s := 1) rfl))

/-- The velocity `α'(s) ∈ ℝ²` of `u ↦ α(s e^{iu})` at `0`, in the preferred chart at `α(s)`.
See more: goldman-invariant-functions, §2.3, unnumbered.
Catalogue: qt-def-transverse-double-point-intersection-of-curves. -/
def velocity (α : ClosedCurve S) (s : Circle) : (EuclideanSpace ℝ (Fin 2)) :=
  (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
    mfderiv 𝓘(ℝ) (𝓡 2) (fun u : ℝ => α (s * Circle.exp u)) 0) 1

/-- `det(α'(s), β'(t))`, the determinant of the two velocities in the chart at `α(s)`.
See more: goldman-invariant-functions, §2.3, unnumbered.
Catalogue: qt-def-transverse-double-point-intersection-of-curves. -/
def velocityDet (α β : ClosedCurve S) (s t : Circle) : ℝ :=
  α.velocity s 0 * β.velocity t 1 - α.velocity s 1 * β.velocity t 0

/-- `ε(p; α, β)` at `p = α(s) = β(t)`: `+1` iff `(α', β')` is positive for `o` (`0` if tangent).
See more: goldman-invariant-functions, §2.3, equation (2.3).
Catalogue: qt-con-intersection-product-of-two-curve-cycles-with-respect-to-a-c. -/
def intersectionSign (o : HQFT.ManifoldOrientation (𝓡 2) S) (α β : ClosedCurve S)
    (s t : Circle) : ℤ :=
  (o.sign (α s) : ℤ) * (SignType.sign (α.velocityDet β s t) : ℤ)

/-- `Σ_{p ∈ α#β} ε(p; α, β) κ(v_ξ(p), v_η(p))` for cycles `α ⊗ s_ξ`, `β ⊗ s_η` (flat sections)
of flat bundles `ξ, η` (local systems) with a pairing `κ`.
See more: goldman-invariant-functions, §2.3, equation (2.3).
Catalogue: qt-con-intersection-product-of-two-curve-cycles-with-respect-to-a-c. -/
def intersectionProduct (o : HQFT.ManifoldOrientation (𝓡 2) S)
    {ξ η : FundamentalGroupoid S ⥤ ModuleCat ℝ} (κ : ∀ x, ξ.obj x →ₗ[ℝ] η.obj x →ₗ[ℝ] ℝ)
    (α β : ClosedCurve S)
    (σ : (FundamentalGroupoid.map ⟨α, α.contMDiff.continuous⟩ ⋙ ξ ⋙ forget _).sections)
    (τ : (FundamentalGroupoid.map ⟨β, β.contMDiff.continuous⟩ ⋙ η ⋙ forget _).sections) : ℝ :=
  ∑ᶠ st : {st : Circle × Circle // α st.1 = β st.2},
    (intersectionSign o α β st.1.1 st.1.2 : ℝ) * κ _
      ((ξ.map (eqToHom (congrArg FundamentalGroupoid.mk st.2))).hom (σ.1 ⟨st.1.1⟩)) (τ.1 ⟨st.1.2⟩)

/-- `[α, β] = Σ_{p ∈ α#β} ε(p; α, β) |α_p β_p| ∈ ℤℒ` (`α_p β_p`: first `α_p`, then `β_p`).
See more: goldman-invariant-functions, §5.1, prose.
Catalogue: qt-con-goldman-bracket. -/
def goldmanBracket [PathConnectedSpace S] (o : HQFT.ManifoldOrientation (𝓡 2) S)
    (α β : ClosedCurve S) : FreeLoopModule (PathConnectedSpace.FundamentalGroup S) :=
  ∑ᶠ st : {st : Circle × Circle // α st.1 = β st.2}, intersectionSign o α β st.1.1 st.1.2 •
    Finsupp.single (FreeLoopModule.ofLoop (FundamentalGroup.Concat.mk (α.loopAt st.2) *
      FundamentalGroup.Concat.mk (β.loopAt rfl))) 1

end ClosedCurve

end
