import Canon.Lemmas.Surface.OrientationLift
import Canon.Lemmas.Surface.ThickeningDoubleCover
import Canon.Surface.TrainTrack.DoubleCover
import Canon.Topology.Covering.Basic
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The orientation double cover with its orientation and its extension

The orientation double cover of a train track is a covering by two sheets which carries a
canonical orientation, reversed by the swap of the sheets.  It extends, in one way only, to a
covering by two sheets of a thickening of the track, and so does the swap.

## Main definitions

* `Surface.TrainTrack.OrientationDoubleCover U`: what an orientation double cover of a track with
  an extension to the thickening `U` consists of, with the properties that determine it.
* `Surface.TrainTrack.orientationDoubleCover U`: the orientation double cover of the track and its
  extension to `U`, constructed.
-/

open Set Topology
open scoped Manifold

universe u

namespace Surface.TrainTrack

variable {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] {τ : TrainTrack S}

/-- What an orientation double cover of a train track `τ` with an extension to a thickening `U`
consists of: a covering `τ̂ → τ` with two sheets, oriented continuously, with the involution that
swaps the sheets and reverses the orientation, and a covering `Û → U` with two sheets that
restricts to it over the track, with an involution that extends that of `τ̂`, and through which
every covering of `U` that restricts to `τ̂` factors by an isomorphism.

See more: bonahon-wong-representations-II p.20
See more: bonahon-wong-representations-II p.20
Convention: given by its characterisation; every thickening has one, constructed as `orientationDoubleCover U` (the pull-back of τ̂ by a retraction), and the field exists_homeomorph makes any two isomorphic over U and τ̂. -/
structure OrientationDoubleCover (U : τ.Thickening) where
  /-- The projection `(x, o) ↦ x`. -/
  proj : C(τ.OrientationCover, τ.carrier)
  /-- The canonical orientation of `τ̂`. -/
  orientation : τ.OrientationCover → Module.Ray ℝ (EuclideanSpace ℝ (Fin 2))
  proj_orientation_mk : ∀ p : τ.tangentVectors, (proj (Quot.mk _ p) : S) = p.1.proj ∧
    orientation (Quot.mk _ p) = rayOfNeZero ℝ (p.1.2 : EuclideanSpace ℝ (Fin 2)) p.2.2.1
  isDoubleCover_proj : IsDoubleCover proj
  /-- Near each point a continuous field of tangent vectors of the track gives the orientation. -/
  orientation_continuous : ∀ ξ, ∃ V ∈ 𝓝 ξ, ∃ v : C(V, τ.tangentVectors), ∀ η : V,
    (v η).1.proj = proj η.1 ∧
      rayOfNeZero ℝ ((v η).1.2 : EuclideanSpace ℝ (Fin 2)) (v η).2.2.1 = orientation η.1
  /-- The covering involution `(x, o) ↦ (x, -o)`. -/
  involution : τ.OrientationCover ≃ₜ τ.OrientationCover
  involution_spec : ∀ ξ,
    proj (involution ξ) = proj ξ ∧ orientation (involution ξ) = -orientation ξ
  /-- The space `Û`. -/
  Cover : TopCat.{u}
  /-- The projection `Û → U`. -/
  coverProj : C(Cover, U.carrier)
  isDoubleCover_coverProj : IsDoubleCover coverProj
  /-- The inclusion of `τ̂` in `Û`, over that of `τ` in `U`. -/
  incl : C(τ.OrientationCover, Cover)
  incl_spec : IsEmbedding incl ∧ (∀ ξ, (coverProj (incl ξ) : S) = proj ξ) ∧
    range incl = {e | (coverProj e : S) ∈ τ.carrier}
  /-- The covering involution of `Û`. -/
  coverInvolution : Cover ≃ₜ Cover
  coverInvolution_spec : (∀ e, coverProj (coverInvolution e) = coverProj e ∧ coverInvolution e ≠ e) ∧
    ∀ ξ, coverInvolution (incl ξ) = incl (involution ξ)
  /-- Every covering of `U` that extends `τ̂ → τ` is isomorphic to this one over `U` and `τ̂`. -/
  exists_homeomorph : ∀ (E : Type u) [TopologicalSpace E] (q : C(E, U.carrier))
    (i : C(τ.OrientationCover, E)), IsCoveringMap q → Function.Injective i →
      (∀ ξ, (q (i ξ) : S) = proj ξ) → range i = {e | (q e : S) ∈ τ.carrier} →
        ∃ Φ : E ≃ₜ Cover, (∀ e, coverProj (Φ e) = q e) ∧ ∀ ξ, Φ (i ξ) = incl ξ

/-- The **orientation double cover** of the train track `τ`, extended to the thickening `U`.  The
space `τ̂` is that of the pairs `(x, o)` of a point of the track and a local orientation there, a
ray in the tangent line; `(x, o) ↦ x` is a covering with two sheets, the point `(x, o)` is oriented
by `o`, and the involution `(x, o) ↦ (x, -o)` swaps the sheets and reverses this orientation.  The
space `Û` is the pull-back of `τ̂` by a retraction of `U` onto the track, with the involution
induced by that of `τ̂`: a covering of `U` with two sheets that restricts to `τ̂` over the track,
and every covering of `U` that does so is isomorphic to it over `U` and `τ̂`.

See more: bonahon-wong-representations-II p.20
See more: bonahon-wong-representations-II p.20
Convention: a local orientation is a ray in the tangent line, so it runs through the switches; Û is built from some retraction of U onto τ, and the uniqueness that is proved shows the choice is harmless. -/
noncomputable def orientationDoubleCover (U : τ.Thickening) : OrientationDoubleCover U where
  proj := OrientationCover.proj
  orientation := Quot.lift
    (fun p => rayOfNeZero ℝ (p.1.2 : EuclideanSpace ℝ (Fin 2)) p.2.2.1)
    fun p q h => (ray_eq_iff p.2.2.1 q.2.2.1).2 h.2
  proj_orientation_mk _ := ⟨rfl, rfl⟩
  isDoubleCover_proj := ⟨OrientationCover.isCoveringMap_proj, OrientationCover.natCard_fibre⟩
  orientation_continuous ξ := by
    obtain ⟨V, hV, v, hv⟩ := OrientationCover.exists_continuous_lift ξ
    refine ⟨V, hV, v, fun η => ⟨?_, ?_⟩⟩
    · rw [← hv η]
      rfl
    · rw [← hv η]
      rfl
  involution := OrientationCover.involution
  involution_spec ξ := ⟨OrientationCover.proj_involution ξ, by
    induction ξ using Quot.ind with
    | mk p => exact (neg_rayOfNeZero (R := ℝ) (p.1.2 : EuclideanSpace ℝ (Fin 2)) p.2.2.1).symm⟩
  Cover := TopCat.of U.DoubleCover
  coverProj := Thickening.DoubleCover.proj
  isDoubleCover_coverProj := ⟨Thickening.DoubleCover.isCoveringMap_proj, fun x =>
    Nat.card_preimage_eq_two Thickening.DoubleCover.proj_surjective
      Thickening.DoubleCover.proj_involution Thickening.DoubleCover.involution_ne
      (fun _ _ => Thickening.DoubleCover.eq_or_eq_involution) x⟩
  incl := ⟨Thickening.DoubleCover.ofTrack, Thickening.DoubleCover.ofTrack_spec.1.continuous⟩
  incl_spec := ⟨Thickening.DoubleCover.ofTrack_spec.1, Thickening.DoubleCover.ofTrack_spec.2.1,
    Thickening.DoubleCover.ofTrack_spec.2.2.2⟩
  coverInvolution := Thickening.DoubleCover.involution
  coverInvolution_spec := ⟨fun e => ⟨Thickening.DoubleCover.proj_involution e,
    Thickening.DoubleCover.involution_ne e⟩, Thickening.DoubleCover.ofTrack_spec.2.2.1⟩
  exists_homeomorph E _ q i hq hi hqi hrange := by
    obtain ⟨Φ, h1, h2, -⟩ := Thickening.DoubleCover.exists_homeomorph_of_extends hq i.continuous
      hi hqi hrange
    exact ⟨Φ, h1, h2⟩

end Surface.TrainTrack
