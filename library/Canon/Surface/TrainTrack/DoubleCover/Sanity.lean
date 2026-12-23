import Canon.Surface.TrainTrack.DoubleCover
import Canon.Lemmas.Surface.CircleThickening
import Canon.Lemmas.Surface.TeardropOrientation
import Canon.Lemmas.Surface.ThickeningDoubleCover

/-!
# Tests of the orientation double cover

Both covers are coverings with two sheets, exchanged by the involution; the orientation cover is
the space of directions of the tangent lines, and the cover of a thickening is, up to a unique
kind of isomorphism, the only one that extends it.  Over a closed branch the cover is trivial; over
a track with a loop that comes back to its switch from behind it is not.
-/

namespace Surface.TrainTrack.DoubleCoverSanity

open Filter Set Topology
open scoped Manifold

universe u v

variable {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] {τ : TrainTrack S}

/-- Property: the projection is a covering map. -/
theorem isCoveringMap_proj :
    IsCoveringMap (OrientationCover.proj : τ.OrientationCover → τ.carrier) :=
  OrientationCover.isCoveringMap_proj

/-- Property: every point of the track has an orientation. -/
theorem proj_surjective :
    Function.Surjective (OrientationCover.proj : τ.OrientationCover → τ.carrier) :=
  OrientationCover.proj_surjective

/-- Property: the involution is a continuous deck map of order two without fixed points. -/
theorem involution_spec (ξ : τ.OrientationCover) :
    OrientationCover.involution (OrientationCover.involution ξ) = ξ ∧
      OrientationCover.involution ξ ≠ ξ ∧
      OrientationCover.proj (OrientationCover.involution ξ) = OrientationCover.proj ξ :=
  ⟨OrientationCover.involution_involution ξ, OrientationCover.involution_ne ξ,
    OrientationCover.proj_involution ξ⟩

/-- Property: the involution is continuous. -/
theorem continuous_involution :
    Continuous (OrientationCover.involution : τ.OrientationCover → τ.OrientationCover) :=
  OrientationCover.involution.continuous

/-- Property: there are exactly two orientations at a point. -/
theorem eq_or_eq_involution {ξ η : τ.OrientationCover}
    (h : OrientationCover.proj ξ = OrientationCover.proj η) :
    η = ξ ∨ η = OrientationCover.involution ξ :=
  OrientationCover.eq_or_eq_involution h

/-- Property: the cover is the space of rays of non-zero tangent vectors of the track, and the
involution reverses them. -/
theorem exists_isQuotientMap : ∃ f : τ.tangentVectors → τ.OrientationCover,
    IsQuotientMap f ∧ (∀ p, (OrientationCover.proj (f p) : S) = p.1.proj) ∧
      (∀ p q, f p = f q ↔
        p.1.proj = q.1.proj ∧ SameRay ℝ (p.1.2 : EuclideanSpace ℝ (Fin 2)) q.1.2) ∧
      ∀ p q : τ.tangentVectors, q.1.proj = p.1.proj →
        (q.1.2 : EuclideanSpace ℝ (Fin 2)) = -p.1.2 →
          OrientationCover.involution (f p) = f q := by
  refine ⟨Quot.mk _, isQuotientMap_quot_mk, fun p => rfl,
    fun p q => OrientationCover.mk_eq_mk_iff, fun p q h1 h2 => ?_⟩
  refine OrientationCover.mk_eq_mk_iff.2 ⟨h1.symm, ?_⟩
  show SameRay ℝ (-(p.1.2 : EuclideanSpace ℝ (Fin 2))) q.1.2
  rw [h2]

/-- Property: the cover is oriented at the point `(x, o)` by `o` itself.  Near each point a
continuous field of tangent vectors gives this orientation, and the involution reverses it. -/
theorem exists_canonical_orientation :
    ∃ o : τ.OrientationCover → Module.Ray ℝ (EuclideanSpace ℝ (Fin 2)),
      (∀ p : τ.tangentVectors, o (Quot.mk _ p) =
        rayOfNeZero ℝ (p.1.2 : EuclideanSpace ℝ (Fin 2)) p.2.2.1) ∧
      (∀ ξ, ∃ V ∈ 𝓝 ξ, ∃ v : C(V, τ.tangentVectors), ∀ η : V,
        (v η).1.proj = OrientationCover.proj η.1 ∧
          rayOfNeZero ℝ ((v η).1.2 : EuclideanSpace ℝ (Fin 2)) (v η).2.2.1 = o η.1) ∧
      ∀ ξ, o (OrientationCover.involution ξ) = -o ξ := by
  refine ⟨Quot.lift (fun p => rayOfNeZero ℝ (p.1.2 : EuclideanSpace ℝ (Fin 2)) p.2.2.1)
    fun p q h => (ray_eq_iff p.2.2.1 q.2.2.1).2 h.2, fun _ => rfl, fun ξ => ?_, fun ξ => ?_⟩
  · obtain ⟨V, hV, v, hv⟩ := OrientationCover.exists_continuous_lift ξ
    refine ⟨V, hV, v, fun η => ?_⟩
    rw [← hv η]
    exact ⟨rfl, rfl⟩
  · induction ξ using Quot.ind with
    | mk p => exact (neg_rayOfNeZero (R := ℝ) (p.1.2 : EuclideanSpace ℝ (Fin 2)) p.2.2.1).symm

variable (U : τ.Thickening)

/-- Property: the cover of a thickening is a covering map onto it. -/
theorem isCoveringMap_proj_thickening :
    IsCoveringMap (Thickening.DoubleCover.proj : U.DoubleCover → U.carrier) ∧
      Function.Surjective (Thickening.DoubleCover.proj : U.DoubleCover → U.carrier) :=
  ⟨Thickening.DoubleCover.isCoveringMap_proj, Thickening.DoubleCover.proj_surjective⟩

/-- Property: its involution is a deck map of order two without fixed points, and it exchanges
the two points over each point of the thickening. -/
theorem involution_spec_thickening (p : U.DoubleCover) :
    Thickening.DoubleCover.involution (Thickening.DoubleCover.involution p) = p ∧
      Thickening.DoubleCover.involution p ≠ p ∧
      Thickening.DoubleCover.proj (Thickening.DoubleCover.involution p) =
        Thickening.DoubleCover.proj p ∧
      ∀ q : U.DoubleCover, Thickening.DoubleCover.proj p = Thickening.DoubleCover.proj q →
        q = p ∨ q = Thickening.DoubleCover.involution p :=
  ⟨Thickening.DoubleCover.involution_involution p, Thickening.DoubleCover.involution_ne p,
    Thickening.DoubleCover.proj_involution p,
    fun _ h => Thickening.DoubleCover.eq_or_eq_involution h⟩

/-- Property: its involution is continuous. -/
theorem continuous_involution_thickening :
    Continuous (Thickening.DoubleCover.involution : U.DoubleCover → U.DoubleCover) :=
  Thickening.DoubleCover.involution.continuous

/-- Property: over the track it is the orientation cover, involution included. -/
theorem exists_extension : ∃ i : τ.OrientationCover → U.DoubleCover, IsEmbedding i ∧
    (∀ ξ, (Thickening.DoubleCover.proj (i ξ) : S) = OrientationCover.proj ξ) ∧
    (∀ ξ, Thickening.DoubleCover.involution (i ξ) = i (OrientationCover.involution ξ)) ∧
    range i = {p | (Thickening.DoubleCover.proj p : S) ∈ τ.carrier} :=
  ⟨_, Thickening.DoubleCover.ofTrack_spec⟩

/-- Property: it is the only covering of the thickening that extends the orientation cover. -/
theorem exists_homeomorph_of_extends {E : Type v} [TopologicalSpace E] {p : E → U.carrier}
    (hp : IsCoveringMap p) {i : τ.OrientationCover → E} (hi : Continuous i)
    (hinj : Function.Injective i) (hpi : ∀ ξ, (p (i ξ) : S) = OrientationCover.proj ξ)
    (hrange : range i = {e | (p e : S) ∈ τ.carrier}) :
    ∃ Φ : E ≃ₜ U.DoubleCover, (∀ e, Thickening.DoubleCover.proj (Φ e) = p e) ∧
      ∀ s : E → E, Continuous s → (∀ e, p (s e) = p e) →
        (∀ ξ, s (i ξ) = i (OrientationCover.involution ξ)) →
          ∀ e, Φ (s e) = Thickening.DoubleCover.involution (Φ e) := by
  obtain ⟨Φ, h1, -, h3⟩ :=
    Thickening.DoubleCover.exists_homeomorph_of_extends hp hi hinj hpi hrange
  exact ⟨Φ, h1, h3⟩

section Circle

open AxisTrack CircleTrack

/-- Example: the circle, with its annulus, has a double cover with two points over every point. -/
theorem exists_double_annulus : ∃ (τ : TrainTrack space) (U : τ.Thickening),
    τ.carrier = CircleTrack.carrier ∧ U.carrier = annulus ∧ Nonempty U.DoubleCover ∧
      ¬ Function.Injective (Thickening.DoubleCover.proj : U.DoubleCover → U.carrier) := by
  obtain ⟨τ, hτ, -⟩ := CircleTrack.exists_trainTrack
  obtain ⟨U, hU⟩ := CircleTrack.exists_thickening τ hτ
  obtain ⟨a, ha⟩ := exists_mem_annulus_inter (σ := 1) (Or.inl rfl)
  obtain ⟨p, -⟩ := Thickening.DoubleCover.proj_surjective
    (U := U) ⟨a, by rw [hU]; exact ha.1⟩
  exact ⟨τ, U, hτ, hU, ⟨p⟩, fun h =>
    Thickening.DoubleCover.involution_ne p (h (Thickening.DoubleCover.proj_involution p))⟩

/-- Value: a closed branch can be oriented, so its cover has a continuous section. -/
theorem exists_section_circle (τ : TrainTrack space) (h : τ.carrier = CircleTrack.carrier) :
    ∃ s : τ.carrier → τ.OrientationCover, Continuous s ∧ ∀ x, OrientationCover.proj (s x) = x := by
  have hne : ∀ x : τ.carrier, turnLeft ((x : space) : Plane) ≠ 0 := fun x =>
    turnLeft_ne_zero (h.le x.2)
  have htan : ∀ x : τ.carrier, τ.IsTangent (x : space) (turnLeft ((x : space) : Plane)) :=
    fun ⟨x, hx⟩ => by
    show turnLeft (x : Plane) ∈ posTangentConeAt
      (chartAt Plane x '' (τ.carrier ∩ (chartAt Plane x).source)) (chartAt Plane x x)
    rw [h]
    exact turnLeft_mem_posTangentConeAt (h.le hx)
  exact ⟨fun x => Quot.mk _ ⟨⟨(x : space), turnLeft ((x : space) : Plane)⟩, x.2, hne x, htan x⟩,
    continuous_quot_mk.comp ((continuous_tangentVector continuous_subtype_val
      (Surface.TrackDouble.continuous_vec₂ (EuclideanSpace.proj (1 : Fin 2)).continuous.neg
        (EuclideanSpace.proj (0 : Fin 2)).continuous |>.comp
          (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _), fun x => rfl⟩

end Circle

/-- Value: the loop `y ^ 2 = x ^ 4 (4 - x)` leaves the origin to the right and comes back to it from
the right, where a branch continues it to the left.  A track that contains it cannot be oriented:
its cover has no continuous section, and so is not the product of the track with two points. -/
theorem exists_track_without_section : ∃ τ : TrainTrack BranchTrack.space,
    τ.carrier = TeardropTrack.carrier ∧ ¬∃ s : τ.carrier → τ.OrientationCover,
      Continuous s ∧ ∀ x, OrientationCover.proj (s x) = x := by
  obtain ⟨τ, h, -⟩ := TeardropTrack.exists_trainTrack
  exact ⟨τ, h, TeardropTrack.not_exists_section h⟩

end Surface.TrainTrack.DoubleCoverSanity
