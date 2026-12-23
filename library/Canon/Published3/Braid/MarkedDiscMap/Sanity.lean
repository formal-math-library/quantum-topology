import Canon.Lemmas.Topology.DiscTwist
import Canon.Published3.Braid.MarkedDiscMap

/-!
# Tests for the maps of marked discs

* For one set of marked points they form the group from which the braid group is made; in general
  they can be composed and inverted, and the two sets have the same number of points.
* A quarter turn that dies out before the boundary carries the point `1 / 4` to `i / 4`. It does
  not carry `i / 4` to `1 / 4`, and the rigid quarter turn of the disc moves the boundary.
-/

namespace Published3.MarkedDiscMapSanity

open Braid Metric

section

variable {P Q S : Finset (ball (0 : ℂ) 1)} {h k : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}

/-- Property. For `Q = P` the maps of marked discs are the members of the group whose isotopy
classes are the braids. -/
theorem isMarkedDiscMap_self_iff : IsMarkedDiscMap P P h ↔ h ∈ discHomeoGroup P :=
  Iff.rfl

/-- Property. The image of the set of marked points is the other set of marked points. -/
theorem image_eq (hh : IsMarkedDiscMap P Q h) :
    (fun z => (h z : ℂ)) '' {z | (z : ℂ) ∈ punctures P} = punctures Q := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (hh.2 z).2 hz
  · rintro ⟨q, hq, rfl⟩
    refine ⟨h.symm ⟨q, ball_subset_closedBall q.2⟩, ?_, by simp⟩
    rw [Set.mem_ofPred_eq, ← hh.2, h.apply_symm_apply]
    exact ⟨q, hq, rfl⟩

/-- Property. Maps of marked discs can be composed. -/
theorem trans (hh : IsMarkedDiscMap P Q h) (hk : IsMarkedDiscMap Q S k) :
    IsMarkedDiscMap P S (h.trans k) :=
  ⟨fun z hz => (congrArg k (hh.1 z hz)).trans (hk.1 z hz), fun z => (hk.2 _).trans (hh.2 z)⟩

/-- Property. The inverse of a map of marked discs is one. -/
theorem symm (hh : IsMarkedDiscMap P Q h) : IsMarkedDiscMap Q P h.symm :=
  ⟨fun z hz => h.symm_apply_eq.2 (hh.1 z hz).symm,
    fun z => by rw [← hh.2, h.apply_symm_apply]⟩

/-- Property. There are as many marked points in the target as in the source. -/
theorem card_eq (hh : IsMarkedDiscMap P Q h) : P.card = Q.card := by
  have hcard : ∀ T : Finset (ball (0 : ℂ) 1), (punctures T).ncard = T.card := fun T => by
    rw [punctures, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  have h1 : Subtype.val '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ punctures P} = punctures P := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, ball_subset_closedBall p.2⟩, ⟨p, hp, rfl⟩, rfl⟩
  calc P.card = (punctures P).ncard := (hcard P).symm
    _ = {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ punctures P}.ncard := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, h1]
    _ = (punctures Q).ncard := by
      rw [← image_eq hh]
      exact (Set.ncard_image_of_injective _ (Subtype.val_injective.comp h.injective)).symm
    _ = Q.card := hcard Q

end

/-- The point `1 / 4` of the unit disc. -/
noncomputable def east : ball (0 : ℂ) 1 :=
  ⟨1 / 4, by norm_num [mem_ball_zero_iff]⟩

/-- The point `i / 4` of the unit disc. -/
noncomputable def north : ball (0 : ℂ) 1 :=
  ⟨Complex.I / 4, by norm_num [mem_ball_zero_iff]⟩

theorem mem_punctures_singleton {p : ball (0 : ℂ) 1} {z : ℂ} : z ∈ punctures {p} ↔ z = p := by
  simp [punctures]

/-- The homeomorphism of the disc that turns the points at distance at most `1 / 2` from the centre
by a right angle counterclockwise, and the other points by an angle that decreases to `0`. -/
noncomputable def quarterTwist : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  DiscTwist.homeo 0 1 one_pos (by simp) (Real.pi / 2)

theorem quarterTwist_of_norm_le (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ ≤ 1 / 2) :
    (quarterTwist z : ℂ) = Complex.I * z := by
  have h := DiscTwist.rotate_of_le_half (c := 0) one_pos (Real.pi / 2) (z := z) (by simpa using hz)
  have h2 : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  rw [quarterTwist, DiscTwist.homeo_apply, h, h2]
  ring

theorem norm_quarterTwist (z : closedBall (0 : ℂ) 1) : ‖(quarterTwist z : ℂ)‖ = ‖(z : ℂ)‖ := by
  rw [quarterTwist, DiscTwist.homeo_apply]
  simpa using DiscTwist.norm_rotate_sub 0 1 (Real.pi / 2) (z : ℂ)

/-- Example. The twist carries the disc with the marked point `1 / 4` to the disc with the marked
point `i / 4`. -/
theorem isMarkedDiscMap_quarterTwist : IsMarkedDiscMap {east} {north} quarterTwist := by
  refine ⟨fun z hz => Subtype.ext ?_, fun z => ?_⟩
  · exact DiscTwist.rotate_of_norm_eq_one one_pos (by simp) _ hz
  · rw [mem_punctures_singleton, mem_punctures_singleton]
    constructor
    · intro h
      have h1 : ‖(z : ℂ)‖ ≤ 1 / 2 := by
        rw [← norm_quarterTwist, h]
        norm_num [north]
      rw [quarterTwist_of_norm_le z h1] at h
      have h2 : Complex.I * (z - 1 / 4) = 0 := by
        rw [mul_sub, h, north]
        ring
      simpa [east, sub_eq_zero] using h2
    · intro h
      rw [quarterTwist_of_norm_le z (by rw [h]; norm_num [east]), h, east, north]
      ring

/-- Non-example. The twist does not carry `i / 4` back to `1 / 4`, but to `-1 / 4`. -/
theorem not_isMarkedDiscMap_quarterTwist : ¬ IsMarkedDiscMap {north} {east} quarterTwist := by
  intro h
  have h1 : ‖(north : ℂ)‖ ≤ 1 / 2 := by norm_num [north]
  have h2 := (h.2 ⟨north, ball_subset_closedBall north.2⟩).2 (mem_punctures_singleton.2 rfl)
  rw [mem_punctures_singleton, quarterTwist_of_norm_le _ h1] at h2
  have h3 := congrArg Complex.re h2
  norm_num [north, east] at h3

/-- The rigid rotation of the disc by a right angle. -/
noncomputable def quarterTurn : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero).subtype fun z => by simp

/-- Non-example. The rigid rotation by a right angle carries `1 / 4` to `i / 4`, but it moves the
points of the boundary. -/
theorem not_isMarkedDiscMap_quarterTurn :
    (∀ z, (quarterTurn z : ℂ) ∈ punctures {north} ↔ (z : ℂ) ∈ punctures {east}) ∧
      ¬ IsMarkedDiscMap {east} {north} quarterTurn := by
  have h1 : ∀ z, (quarterTurn z : ℂ) = Complex.I * z := fun z => rfl
  refine ⟨fun z => ?_, fun h => ?_⟩
  · have h2 : (north : ℂ) = Complex.I * east := by
      rw [north, east]
      ring
    rw [mem_punctures_singleton, mem_punctures_singleton, h1, h2]
    exact mul_right_inj' Complex.I_ne_zero
  · have h2 := congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ).re)
      (h.1 ⟨1, by simp⟩ (by simp))
    norm_num [h1] at h2

end Published3.MarkedDiscMapSanity
