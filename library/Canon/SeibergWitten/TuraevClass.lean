/-
The class in first homology of a vector field on a framed three-manifold (Turaev's convention
for half the first Chern class of the determinant line bundle).
-/
import Mathlib.GroupTheory.Torsion
import Canon.SeibergWitten.Chamber

/-!
# The homology class of a vector field on a framed three-manifold

Let `M` be a closed oriented three-manifold with a positively oriented frame `e` of the tangent
bundle, and let `u` be a smooth vector field without zeros.  Read in the frame, the direction
`n = u / |u|` of `u` is a smooth map from `M` to the unit sphere of `ℝ³`.  With a smooth map `θ`
from `M` to the unit circle it gives a map `(θ, n)` from `M` to `S¹ × S²`, which has a degree.
The class attached to `u` is the class `g` in the first homology of `M`, taken modulo torsion,
on which the homomorphism `θ_* : H₁(M) → ℤ` induced by every such `θ` takes the value
`deg (θ, n)`.

## Main definitions

* `SeibergWitten.IsTuraevClass.degree o he θ u`: the degree of `(θ, n) : M → S¹ × S²`, as the
  integral over `M` of the pull-back of the product of the forms of integral one of the circle
  and of the sphere.
* `SeibergWitten.IsTuraevClass o he u g`: the homology class `g ∈ H₁(M)` is the class attached to
  `u`, modulo torsion.
* `SeibergWitten.IsHalfChernClass o S c`: the element `c` of `H = H₁(M) / Torsion` is
  `c₁(det S) / 2` for the spin-c structure `S`, the class attached to any field of class `S`.
-/

universe u

open scoped Manifold ContDiff
open Set Manifold Module

noncomputable section

namespace SeibergWitten

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The degree `deg (θ, n)` of the map `(θ, n)` from the oriented three-manifold `M` to
`S¹ × S²`, for a function `θ` with values in the unit circle of `ℂ` and the direction
`n = u / |u|` of the vector field `u` read in the frame `e` (`SeibergWitten.direction`), a map
to the unit sphere of `ℝ³`.  The circle is oriented counterclockwise, the sphere as the boundary
of the ball, and `S¹ × S²` as a product.  The degree is the integral over `M` of the pull-back by
`(θ, n)` of the product of the forms of integral one of the two factors: of the three-form
`θ^* (dθ / 2π) ∧ n^* (area form / 4π)`, the wedge product of the form `(1 / 2π) Im (conj θ dθ)`
of `Manifold.angularForm` with the form of `SeibergWitten.IsHalfChernClass.halfChernForm`. -/
def IsTuraevClass.degree (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (θ : M → ℂ)
    (u : (x : M) → TangentSpace I x) : ℝ :=
  Manifold.integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I θ)
    (IsHalfChernClass.halfChernForm he u))

/-- The homology class `g ∈ H₁(M)` is, modulo torsion, the class attached to the vector field
`u` on the closed oriented three-manifold `M` with the frame `e`: the element of
`H₁(M) / Torsion` which Turaev's convention takes for `c₁(det S) / 2`, for the spin-c structure
`S` of `u`.  By `SeibergWitten.isTuraevClass_iff_mappingDegree` this says that `θ_* g` is the
mapping degree of `(θ, n) : M → S¹ × S²` for every smooth map `θ` to the circle, with `n` the
direction of `u`: the map carries the fundamental class of `M` to `θ_* g` times that of `S¹ × S²`.
The conditions are: `M` is compact without boundary; the frame `e` is positively
oriented at every point; `u` is smooth and has no zeros; and for every smooth map `θ` from `M`
to the unit circle, with induced homomorphism `θ_* = α : H₁(M) → ℤ`
(`AlgebraicTopology.IsWindingHom`), the value `θ_* g` is the degree of the map
`(θ, n) : M → S¹ × S²`, where `n = u / |u|` is the direction of `u` read in the frame
(`SeibergWitten.IsTuraevClass.degree`, an integral).  The values on all `θ` determine `g` modulo
torsion.

See more: standard textbooks
Convention: the metric is the one making the frame `e` orthonormal; `u` need not have norm one, its direction `u / |u|` is used; `g ∈ H₁(M)` stands for its class modulo torsion; `M` need not be connected; no `g` is a value unless `M` is closed, `e` positive and `u` smooth without zeros. -/
def IsTuraevClass (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : M) → TangentSpace I x)
    (g : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) : Prop :=
  CompactSpace M ∧ BoundarylessManifold I M ∧
    (∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
    ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧
    (∀ x, u x ≠ 0) ∧
    ∀ (θ : M → ℂ)
      (α : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ),
      ContMDiff I 𝓘(ℝ, ℂ) ∞ θ → AlgebraicTopology.IsWindingHom θ α →
        IsTuraevClass.degree o he θ u = α g

/-- The element `c` of `H = H₁(M) / Torsion` is half the first Chern class of the determinant
line bundle of the spin-c structure `S` of the closed oriented three-manifold `M`.  By
`SeibergWitten.isHalfChernClass_iff` this says that `2 c` is the Poincaré dual of the first Chern
class of the planes complementary to `u`, for a field `u` which represents `S`.  Spin-c
structures are smooth Euler structures.  If the field `u` represents `S` then `det S` is the
plane bundle `u^⊥` with the orientation completed by `u`; a positive global frame makes it the
pull-back of the tangent bundle of the sphere by the direction `n` of `u`, so half its Chern
class is the pull-back of the generator of `H²(S²; ℤ)`, read in `H` by Poincaré duality: this is
the class attached to `u` in the frame (`SeibergWitten.IsTuraevClass`).  The definition asks for
one frame and one field; any other choice gives the same `c`, and `c` is unique.

See more: hutchings-lee-circle-valued-morse-sw p.32
See more: ozsvath-szabo-holomorphic-disks p.18
See more: ozsvath-szabo-holomorphic-disks p.15
Convention: `det S = u^⊥`, `u` of class `S`, oriented by `M` and `u`: in a positive frame `n^* TS²`, `n` the direction of `u`, so `θ_* c = deg (θ, n)`; the framed `S_u = ℂ² ⊗ L_u`, of half class `-c`, is conjugate to `S`; no choice matters mod torsion; `M` may be disconnected; no `c` unless `M` is closed. -/
def IsHalfChernClass {M : Type u} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (S : SmoothEulerStructure (𝓡∂ 3) M)
    (c : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) : Prop :=
  ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
    (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : M) → TangentSpace (𝓡∂ 3) x)
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u)
    (g : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)),
    SmoothEulerStructure.mk u hu = S ∧ IsTuraevClass o he u g ∧ QuotientAddGroup.mk g = c

end SeibergWitten
