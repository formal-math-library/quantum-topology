import Canon.Surface.TrainTrack.Thickening
import Canon.Lemmas.Surface.TrainTrackTangent
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The orientation double cover of a train track

A train track has a tangent line at each of its points and so two local orientations there.  They
form a double cover of the track with the swap of the two orientations as its involution.  A
thickening of the track shrinks onto it, and the cover extends to the thickening by pulling back.

## Main definitions

* `Surface.TrainTrack.OrientationCover τ`, with `OrientationCover.proj` and
  `OrientationCover.involution`.
* `Surface.TrainTrack.Thickening.DoubleCover U`, with `DoubleCover.proj` and
  `DoubleCover.involution`.

The whole structure, with the canonical orientation, is
`Surface.TrainTrack.OrientationDoubleCover`.
-/

open Filter Set Topology
open scoped Manifold

universe u

namespace Surface.TrainTrack

variable {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]

/-- The vector `v` is tangent to the track at `x`: in the chart at `x` it lies in the positive
tangent cone of the track.  At a point of the track these vectors form its tangent line. -/
def IsTangent (τ : TrainTrack S) (x : S) (v : EuclideanSpace ℝ (Fin 2)) : Prop :=
  v ∈ posTangentConeAt
    (chartAt (EuclideanSpace ℝ (Fin 2)) x ''
      (τ.carrier ∩ (chartAt (EuclideanSpace ℝ (Fin 2)) x).source))
    (chartAt (EuclideanSpace ℝ (Fin 2)) x x)

/-- The non-zero tangent vectors of the track, inside the tangent bundle of the surface. -/
def tangentVectors (τ : TrainTrack S) : Set (TangentBundle (𝓡 2) S) :=
  {p | p.proj ∈ τ.carrier ∧ p.2 ≠ 0 ∧ τ.IsTangent p.proj p.2}

/-- The points of the orientation cover: the pairs `(x, o)` of a point of the track and an
orientation of its tangent line there, a non-zero tangent vector up to positive factors, with the
quotient topology. -/
abbrev OrientationCover (τ : TrainTrack S) : Type u :=
  Quot fun p q : τ.tangentVectors =>
    p.1.proj = q.1.proj ∧ SameRay ℝ (p.1.2 : EuclideanSpace ℝ (Fin 2)) q.1.2

namespace OrientationCover

variable {τ : TrainTrack S}

/-- The projection `(x, o) ↦ x` of the **orientation double cover** of a train track onto the
track, a continuous map from the space of the points of the track with a local orientation.

Convention: a local orientation at a point is a direction of the tangent line of the track there, so that it is carried along the branches and through the switches; at the point `(x, o)` the cover is oriented by `o` itself, which is its canonical orientation.

See more: bonahon-wong-representations-II p.20 -/
def proj : C(τ.OrientationCover, τ.carrier) where
  toFun := Quot.lift (fun p => ⟨p.1.proj, p.2.1⟩) fun _ _ h => Subtype.ext h.1
  continuous_toFun := isQuotientMap_quot_mk.continuous_iff.2
    (((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2))
      (TangentSpace (𝓡 2) : S → Type _)).comp continuous_subtype_val).subtype_mk _)

/-- With a vector its negative is tangent to a track. -/
theorem isTangent_neg {x : S} (hx : x ∈ τ.carrier) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : τ.IsTangent x v) : τ.IsTangent x (-v) := by
  obtain ⟨u, -, hu⟩ := τ.exists_posTangentConeAt_eq hx
  rw [IsTangent, hu] at hv ⊢
  exact Submodule.neg_mem _ hv

/-- The reversal of the non-zero tangent vectors of a track. -/
noncomputable def reverse (p : τ.tangentVectors) : τ.tangentVectors :=
  ⟨⟨p.1.proj, -p.1.2⟩, p.2.1, neg_ne_zero.2 p.2.2.1, isTangent_neg p.2.1 p.2.2.2⟩

/-- Reversing tangent vectors is continuous. -/
theorem continuous_reverse : Continuous (reverse : τ.tangentVectors → τ.tangentVectors) := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p => ?_) _
  let T := trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2) : S → Type _) p.1.proj
  have hproj : Continuous fun q : τ.tangentVectors => q.1.proj :=
    (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2))
      (TangentSpace (𝓡 2) : S → Type _)).comp continuous_subtype_val
  have hsrc : ∀ᶠ q : τ.tangentVectors in 𝓝 p, q.1.proj ∈ T.baseSet :=
    hproj.continuousAt.eventually (T.open_baseSet.mem_nhds (mem_chart_source _ p.1.proj))
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hproj.continuousAt, ?_⟩
  have hT : ContinuousAt (fun q : τ.tangentVectors => -(T q.1).2) p :=
    (continuous_snd.continuousAt.comp ((T.continuousAt
      (T.mem_source.2 (mem_chart_source _ p.1.proj))).comp
        continuous_subtype_val.continuousAt)).neg
  refine hT.congr ?_
  filter_upwards [hsrc] with q hq
  exact ((tangentCoordChange (𝓡 2) q.1.proj p.1.proj q.1.proj).map_neg q.1.2).symm

/-- The covering involution `σ : (x, o) ↦ (x, -o)`, a homeomorphism of the orientation cover that
exchanges the two local orientations over each point of the track and so reverses the canonical
orientation of the cover.

See more: bonahon-wong-representations-II p.20 -/
noncomputable def involution : τ.OrientationCover ≃ₜ τ.OrientationCover where
  toFun := Quot.map reverse fun _ _ h => ⟨h.1, sameRay_neg_iff.2 h.2⟩
  invFun := Quot.map reverse fun _ _ h => ⟨h.1, sameRay_neg_iff.2 h.2⟩
  left_inv ξ := by
    induction ξ using Quot.ind with
    | mk p => exact Quot.sound ⟨rfl, (neg_neg (p.1.2 : EuclideanSpace ℝ (Fin 2))).symm ▸ SameRay.refl _⟩
  right_inv ξ := by
    induction ξ using Quot.ind with
    | mk p => exact Quot.sound ⟨rfl, (neg_neg (p.1.2 : EuclideanSpace ℝ (Fin 2))).symm ▸ SameRay.refl _⟩
  continuous_toFun :=
    isQuotientMap_quot_mk.continuous_iff.2 (continuous_quot_mk.comp continuous_reverse)
  continuous_invFun :=
    isQuotientMap_quot_mk.continuous_iff.2 (continuous_quot_mk.comp continuous_reverse)

/-- The involution keeps the point of the track. -/
theorem proj_involution (ξ : τ.OrientationCover) : proj (involution ξ) = proj ξ := by
  induction ξ using Quot.ind
  rfl

/-- The involution applied twice does nothing. -/
theorem involution_involution (ξ : τ.OrientationCover) : involution (involution ξ) = ξ :=
  involution.symm_apply_apply ξ

end OrientationCover

namespace Thickening

variable {τ : TrainTrack S} (U : τ.Thickening)

/-- The end of a deformation of the thickening, a retraction onto the track. -/
noncomputable def retraction : C(U.carrier, τ.carrier) where
  toFun u := ⟨(U.exists_deformation.choose (1, u) : S), U.exists_deformation.choose_spec.2.1 u⟩
  continuous_toFun := by fun_prop

/-- The double cover `Û` of a thickening: the points `(u, ξ)` with `ξ` an orientation of the track
at the point to which the retraction sends `u`. -/
abbrev DoubleCover : Type u :=
  {p : U.carrier × τ.OrientationCover // OrientationCover.proj p.2 = U.retraction p.1}

namespace DoubleCover

variable {U}

/-- The 2-fold covering `Û → U` that extends the orientation cover of the track to a thickening,
as a continuous map: the pull-back of that cover by a retraction of the thickening onto the track.

Convention: the retraction ends some deformation retraction; every double covering of the thickening that extends the orientation cover is isomorphic to this one, so the choice does not matter.

See more: bonahon-wong-representations-II p.20 -/
def proj : C(U.DoubleCover, U.carrier) where
  toFun p := p.1.1
  continuous_toFun := continuous_fst.comp continuous_subtype_val

/-- The covering involution of `Û → U`, a homeomorphism which extends that of the orientation
cover: it keeps the point of the thickening and exchanges the two orientations.

Convention: `Û` is formed with some retraction of the thickening; an isomorphism of two coverings that extend the orientation cover carries the one involution to the other, so the choice does not matter.

See more: bonahon-wong-representations-II p.20 -/
noncomputable def involution : U.DoubleCover ≃ₜ U.DoubleCover where
  toFun p := ⟨(p.1.1, OrientationCover.involution p.1.2),
    (OrientationCover.proj_involution _).trans p.2⟩
  invFun p := ⟨(p.1.1, OrientationCover.involution p.1.2),
    (OrientationCover.proj_involution _).trans p.2⟩
  left_inv p := Subtype.ext (Prod.ext rfl (OrientationCover.involution_involution _))
  right_inv p := Subtype.ext (Prod.ext rfl (OrientationCover.involution_involution _))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end DoubleCover

end Thickening

end Surface.TrainTrack
