/-
Tests for half twists.
-/
import Canon.Published2.MarkedMod.HalfTwist
import Canon.Lemmas.Links2.MarkedMod.PlaneTurn
import Canon.Surface.DehnTwist
import Canon.Surface.MarkedMappingClassGroup.Sanity
import Canon.Lemmas.BordismPresentation.GenusZero.RoundBand
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Published2.PlaneTwist.Basic.Sanity

/-!
# Tests for `Published2.MarkedMod.IsHalfTwist`

* Example, the braid group of the disc: in the plane marked at the standard punctures there is a
  half twist along the segment between two neighbouring punctures, and its inverse is isotopic to
  the half twist `Braid.halfTwist` of the punctured disc (`exists_isotopic_halfTwist`).
* Existence on every surface: along the image of the segment in an embedded disc whose only marked
  points are the two ends (`exists_isHalfTwist`).  The angle function is immaterial
  (`isHalfTwist_of_turn`).
* Every diffeomorphism in the class exchanges the two ends of the arc, which are marked points, and
  fixes the other marked points (`exchange`).  So the trivial class is not a half twist
  (`not_isHalfTwist_one`).
* The square is a Dehn twist about the boundary of a disc around the arc, the inverse of the
  right-handed one of `Surface.IsDehnTwist` (`exists_isDehnTwist_sq`).
* Naturality (`isHalfTwist_conj`) and handedness (`isHalfTwist_inv_of_neg`).
-/

namespace Published2.MarkedMod.HalfTwistTests

open scoped Manifold ContDiff
open Set Topology Function Surface

/-- The norm of the two marked points of the unit disc. -/
theorem norm_end {z : ℂ} (hz : z = -1 / 2 ∨ z = 1 / 2) : ‖z‖ = 1 / 2 := by
  rcases hz with rfl | rfl <;> simp

/-- The points of the segment have norm at most `1 / 2`. -/
theorem norm_le_of_mem_segment {z : ℂ} (hz : z ∈ segment ℝ (-1 / 2 : ℂ) (1 / 2)) : ‖z‖ ≤ 1 / 2 :=
  mem_closedBall_zero_iff.1 ((convex_closedBall (0 : ℂ) (1 / 2)).segment_subset
    (mem_closedBall_zero_iff.2 (norm_end (Or.inl rfl)).le)
    (mem_closedBall_zero_iff.2 (norm_end (Or.inr rfl)).le) hz)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {P a : Set S} {A : ℂ → S}

omit [TopologicalSpace S] in
/-- The marked points of the unit disc are the two ends of the segment. -/
theorem mem_iff (hA : Injective A)
    (hP : A '' Metric.closedBall 0 1 ∩ P = {A (-1 / 2), A (1 / 2)}) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    A z ∈ P ↔ z = -1 / 2 ∨ z = 1 / 2 := by
  have h1 : A z ∈ P ↔ A z ∈ A '' Metric.closedBall 0 1 ∩ P :=
    ⟨fun h => ⟨⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩, h⟩, fun h => h.2⟩
  rw [h1, hP, mem_insert_iff, mem_singleton_iff, hA.eq_iff, hA.eq_iff]

omit [TopologicalSpace S] in
/-- A turn by half a turn at the radius `1 / 2` and by whole turns from the radius `1` on preserves
the marked points. -/
theorem turn_mem_iff (hA : Injective A)
    (hP : A '' Metric.closedBall 0 1 ∩ P = {A (-1 / 2), A (1 / 2)}) {α : C(ℝ, ℝ)}
    (h2 : Circle.exp (α (1 / 2)) = -1) (h1 : ∀ r, 1 ≤ r → Circle.exp (α r) = 1) (z : ℂ) :
    A (Circle.exp (α ‖z‖) * z) ∈ P ↔ A z ∈ P := by
  rcases le_total ‖z‖ 1 with hz | hz
  · have hz' : ‖(Circle.exp (α ‖z‖) : ℂ) * z‖ ≤ 1 := by rwa [norm_mul, Circle.norm_coe, one_mul]
    rw [mem_iff hA hP hz, mem_iff hA hP hz']
    constructor
    · intro h
      have h3 := norm_end h
      rw [norm_mul, Circle.norm_coe, one_mul] at h3
      rw [h3, h2, Circle.coe_neg, Circle.coe_one, neg_one_mul, neg_eq_iff_eq_neg,
        neg_eq_iff_eq_neg] at h
      rcases h with h | h
      · right
        rw [h]
        ring
      · left
        rw [h]
        ring
    · intro h
      rw [norm_end h, h2, Circle.coe_neg, Circle.coe_one, neg_one_mul]
      rcases h with rfl | rfl
      · right
        ring
      · left
        ring
  · rw [h1 _ hz, Circle.coe_one, one_mul]

variable [T2Space S]

/-- Example.  Along the image of the segment in every embedded disc with the two ends as its only
marked points there is a half twist. -/
theorem exists_isHalfTwist (hA : IsEmbedding A) (hsm : ContMDiff 𝓘(ℝ, ℂ) I ∞ A)
    (hor : PlanarDomain.planeOrientation.Preserves o A)
    (hP : A '' Metric.closedBall 0 1 ∩ P = {A (-1 / 2), A (1 / 2)}) :
    ∃ φ : MarkedMod o P, IsHalfTwist o P (A '' segment ℝ (-1 / 2) (1 / 2)) φ := by
  obtain ⟨T, hT, hTo⟩ := exists_turn o (P := P) hA.injective hsm
    (AnnulusExtension.bijective_mfderiv_of_preserves hor) contDiff_angle (r₀ := 1 / 3) (R := 1)
    (by norm_num) (fun r hr => by rw [angle_of_le hr, angle_of_le (by norm_num)])
    (fun r hr => by rw [angle_of_ge (by linarith), Circle.exp_two_pi])
    (turn_mem_iff hA.injective hP (by rw [angle_half, exp_pi])
      fun r hr => by rw [angle_of_ge (by linarith), Circle.exp_two_pi])
  exact ⟨_, A, T, hA, hsm, hor, rfl, hP, hT, hTo, rfl⟩

/-- Property: the angle function is immaterial.  A diffeomorphism which turns the circles of an
embedded disc by the angles of any smooth function, constant near the centre, equal to half a turn
at the two marked points and to one turn near the boundary, is in the class of the half twist. -/
theorem isHalfTwist_of_turn (hA : IsEmbedding A) (hsm : ContMDiff 𝓘(ℝ, ℂ) I ∞ A)
    (hor : PlanarDomain.planeOrientation.Preserves o A)
    (hP : A '' Metric.closedBall 0 1 ∩ P = {A (-1 / 2), A (1 / 2)}) {α : C(ℝ, ℝ)}
    (hα : ContDiff ℝ ∞ α) {r₀ : ℝ} (hr₀ : 0 < r₀) (h0 : ∀ r ≤ r₀, α r = α 0)
    (h2 : α (1 / 2) = Real.pi) (h1 : ∀ r, 1 ≤ r → α r = 2 * Real.pi) {T : markedDiffeoGroup o P}
    (hT : ∀ z, (T : S ≃ₜ S) (A z) = A (Circle.exp (α ‖z‖) * z))
    (hTo : ∀ x, x ∉ range A → (T : S ≃ₜ S) x = x) :
    IsHalfTwist o P (A '' segment ℝ (-1 / 2) (1 / 2)) (QuotientGroup.mk T) := by
  have hbij := AnnulusExtension.bijective_mfderiv_of_preserves hor
  obtain ⟨T', hT', hTo'⟩ := exists_turn o (P := P) hA.injective hsm hbij contDiff_angle
    (r₀ := 1 / 3) (R := 1) (by norm_num)
    (fun r hr => by rw [angle_of_le hr, angle_of_le (by norm_num)])
    (fun r hr => by rw [angle_of_ge (by linarith), Circle.exp_two_pi])
    (turn_mem_iff hA.injective hP (by rw [angle_half, exp_pi])
      fun r hr => by rw [angle_of_ge (by linarith), Circle.exp_two_pi])
  refine ⟨A, T', hA, hsm, hor, rfl, hP, hT', hTo', ?_⟩
  refine mk_eq_mk_of_turn o hA.injective hsm hbij contDiff_angle hα (r₀ := min (1 / 3) r₀) (R := 1)
    (lt_min (by norm_num) hr₀) (fun r hr => ?_) (fun r hr => h0 r (hr.trans (min_le_right _ _)))
    (fun r hr => by rw [angle_of_ge (by linarith), h1 r hr])
    (fun r hr => by rw [angle_of_ge (by linarith), Circle.exp_two_pi]) (fun z hz => ?_)
    hT' hTo' hT hTo
  · rw [angle_of_le (hr.trans (min_le_left _ _)), angle_of_le (by norm_num)]
  · rcases le_total ‖z‖ 1 with h | h
    · rw [norm_end ((mem_iff hA.injective hP h).1 hz), angle_half, h2]
    · rw [angle_of_ge (by linarith), h1 _ h]

/-- Property.  Every diffeomorphism in the class of a half twist along an arc exchanges the two ends
of the arc, which are marked points, and fixes the other marked points. -/
theorem exchange (hP : IsDiscrete P) {φ : MarkedMod o P} (h : IsHalfTwist o P a φ) :
    ∃ p q, p ≠ q ∧ a ∩ P = {p, q} ∧ ∀ T : markedDiffeoGroup o P, QuotientGroup.mk T = φ →
      (T : S ≃ₜ S) p = q ∧ (T : S ≃ₜ S) q = p ∧ ∀ x ∈ P, x ∉ a → (T : S ≃ₜ S) x = x := by
  obtain ⟨A, T, hA, -, -, rfl, hAP, hT, hTo, rfl⟩ := h
  have hseg {z : ℂ} (hz : z ∈ segment ℝ (-1 / 2 : ℂ) (1 / 2)) : ‖z‖ ≤ 1 :=
    (norm_le_of_mem_segment hz).trans (by norm_num)
  have hl := left_mem_segment ℝ (-1 / 2 : ℂ) (1 / 2)
  have hr := right_mem_segment ℝ (-1 / 2 : ℂ) (1 / 2)
  have hpl := (mem_iff hA.injective hAP (hseg hl)).2 (Or.inl rfl)
  have hpr := (mem_iff hA.injective hAP (hseg hr)).2 (Or.inr rfl)
  obtain ⟨ψ, hψ⟩ := MarkedMappingClassGroupSanity.exists_monoidHom_perm_marked o P hP
  have key {T' : markedDiffeoGroup o P}
      (h : (QuotientGroup.mk T' : MarkedMod o P) = QuotientGroup.mk T) {x : S} (hx : x ∈ P) :
      (T' : S ≃ₜ S) x = (T : S ≃ₜ S) x := by
    rw [← hψ T' ⟨x, hx⟩, h, hψ]
  refine ⟨A (-1 / 2), A (1 / 2), fun h => ?_, ?_, fun T' h => ⟨?_, ?_, fun x hx hxa => ?_⟩⟩
  · have h1 : (-1 / 2 : ℂ) = 1 / 2 := hA.injective h
    norm_num at h1
  · rw [← hAP]
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩
      exact ⟨⟨z, mem_closedBall_zero_iff.2 (hseg hz), rfl⟩, hx⟩
    · intro hx
      have hx' := hx
      rw [hAP] at hx'
      rcases hx' with rfl | rfl
      · exact ⟨⟨_, hl, rfl⟩, hx.2⟩
      · exact ⟨⟨_, hr, rfl⟩, hx.2⟩
  · rw [key h hpl, hT, norm_end (Or.inl rfl)]
    change A (Circle.exp (angle (1 / 2)) * _) = _
    rw [angle_half, exp_pi, Circle.coe_neg, Circle.coe_one]
    congr 1
    ring
  · rw [key h hpr, hT, norm_end (Or.inr rfl)]
    change A (Circle.exp (angle (1 / 2)) * _) = _
    rw [angle_half, exp_pi, Circle.coe_neg, Circle.coe_one]
    congr 1
    ring
  · rw [key h hx]
    by_cases hxA : x ∈ range A
    · obtain ⟨z, rfl⟩ := hxA
      rw [hT]
      change A (Circle.exp (angle ‖z‖) * z) = A z
      rcases le_total ‖z‖ 1 with h1 | h1
      · rcases (mem_iff hA.injective hAP h1).1 hx with rfl | rfl
        · exact (hxa ⟨_, hl, rfl⟩).elim
        · exact (hxa ⟨_, hr, rfl⟩).elim
      · rw [angle_of_ge (by linarith), Circle.exp_two_pi, Circle.coe_one, one_mul]
    · exact hTo x hxA

/-- Non-example.  The trivial mapping class is not a half twist. -/
theorem not_isHalfTwist_one (hP : IsDiscrete P) : ¬ IsHalfTwist o P a 1 := by
  intro h
  obtain ⟨p, q, hpq, -, h⟩ := exchange hP h
  exact hpq (h 1 rfl).1

/-- Property: naturality.  A diffeomorphism `g` of the marked surface carries a half twist along `a`
to a half twist along `g '' a`, by conjugation. -/
theorem isHalfTwist_conj {φ : MarkedMod o P} (h : IsHalfTwist o P a φ) (g : markedDiffeoGroup o P) :
    IsHalfTwist o P ((g : S ≃ₜ S) '' a)
      ((QuotientGroup.mk g : MarkedMod o P) * φ * (QuotientGroup.mk g : MarkedMod o P)⁻¹) := by
  obtain ⟨A, T, hA, hsm, hor, rfl, hAP, hT, hTo, rfl⟩ := h
  have hgP : (g : S ≃ₜ S) '' P = P := g.2.2
  refine ⟨(g : S ≃ₜ S) ∘ A, g * T * g⁻¹, (g : S ≃ₜ S).isEmbedding.comp hA,
    (contMDiff_of_mem_markedDiffeoGroup g.2).comp hsm, ?_, image_comp _ _ _, ?_, ?_, ?_, rfl⟩
  · intro z
    exact Manifold.Orientation.PreservesAt.comp (g.2.1.2.2 (A z)) (hor z)
      ((contMDiff_of_mem_markedDiffeoGroup g.2).mdifferentiableAt (by simp))
      (hsm.mdifferentiableAt (by simp))
  · have h1 := image_inter (s := A '' Metric.closedBall 0 1) (t := P) (g : S ≃ₜ S).injective
    rw [hgP, hAP, image_pair, ← image_comp] at h1
    exact h1.symm
  · intro z
    change (g : S ≃ₜ S) ((T : S ≃ₜ S) ((g : S ≃ₜ S).symm ((g : S ≃ₜ S) (A z)))) = _
    rw [Homeomorph.symm_apply_apply, hT]
    rfl
  · intro x hx
    change (g : S ≃ₜ S) ((T : S ≃ₜ S) ((g : S ≃ₜ S).symm x)) = x
    have hx' : (g : S ≃ₜ S).symm x ∉ range A := by
      rintro ⟨z, hz⟩
      exact hx ⟨z, by simp [hz]⟩
    rw [hTo _ hx', Homeomorph.apply_symm_apply]

open BordismPresentation.Twist in
/-- Property: the square of a half twist is a Dehn twist.  The inverse of the square is a
right-handed Dehn twist about the boundary of a disc around the arc, which contains no other marked
points. -/
theorem exists_isDehnTwist_sq {φ : MarkedMod o P} (h : IsHalfTwist o P a φ) :
    ∃ (D : ℂ → S) (f : diffeoGroup o P), IsEmbedding D ∧ a ⊆ D '' Metric.ball 0 1 ∧
      D '' Metric.closedBall 0 1 ∩ P ⊆ a ∧
      IsDehnTwist o P (D '' Metric.sphere 0 1) (QuotientGroup.mk f) ∧
      (QuotientGroup.mk
        ⟨f, MarkedMappingClassGroupSanity.diffeoGroup_le_markedDiffeoGroup o P f.2⟩ :
          MarkedMod o P) = (φ ^ 2)⁻¹ := by
  obtain ⟨A, T, hA, hsm, hor, rfl, hAP, hT, hTo, rfl⟩ := h
  have hbij := AnnulusExtension.bijective_mfderiv_of_preserves hor
  -- the band between the radii `3 / 4` and `1`
  have hn (p : Circle × Icc (0 : ℝ) 1) : ‖band 0 (3 / 4) 1 p‖ = 1 - 1 / 4 * (p.2 : ℝ) := by
    rw [band, zero_add, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg]
    · norm_num
    · nlinarith [p.2.2.1, p.2.2.2]
  have hinj : Injective (band 0 (3 / 4) 1) := fun p q h => by
    have h1 : (p.2 : ℝ) = q.2 := by
      have h' := congrArg norm h
      rw [hn, hn] at h'
      linarith
    have hne : (1 : ℝ) - (1 - 3 / 4) * (q.2 : ℝ) ≠ 0 := by nlinarith [q.2.2.1, q.2.2.2]
    have h2 : (0 : ℂ) + ((1 : ℝ) - (1 - 3 / 4) * (p.2 : ℝ)) • (p.1 : ℂ) =
        0 + ((1 : ℝ) - (1 - 3 / 4) * (q.2 : ℝ)) • (q.1 : ℂ) := h
    rw [h1] at h2
    exact Prod.ext (Subtype.ext (smul_right_injective ℂ hne (add_left_cancel h2)))
      (Subtype.ext h1)
  have hrange {z : ℂ} (h1 : 3 / 4 ≤ ‖z‖) (h2 : ‖z‖ ≤ 1) : z ∈ range (band 0 (3 / 4) 1) := by
    have h0 : ‖z‖ ≠ 0 := by positivity
    refine ⟨(⟨(‖z‖⁻¹ : ℝ) • z, mem_sphere_zero_iff_norm.2 ?_⟩,
      ⟨4 * (1 - ‖z‖), by linarith, by linarith⟩), ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
    · change (0 : ℂ) + ((1 : ℝ) - (1 - 3 / 4) * (4 * (1 - ‖z‖))) • ((‖z‖⁻¹ : ℝ) • z) = z
      rw [zero_add, smul_smul, show (1 : ℝ) - (1 - 3 / 4) * (4 * (1 - ‖z‖)) = ‖z‖ by ring,
        mul_inv_cancel₀ h0, one_smul]
  have hbsm := hsm.comp (contMDiff_band 0 (3 / 4) 1)
  have hbor : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o
      (A ∘ band 0 (3 / 4) 1) := fun p =>
    Manifold.Orientation.PreservesAt.comp (hor _)
      (preserves_band 0 (by norm_num) (by norm_num) p) (hsm.mdifferentiableAt (by simp))
      ((contMDiff_band 0 (3 / 4) 1).mdifferentiableAt (by simp))
  have hbP : Disjoint (range (A ∘ band 0 (3 / 4) 1)) P := by
    rw [disjoint_left]
    rintro _ ⟨p, rfl⟩ hp
    have h1 : ‖band 0 (3 / 4) 1 p‖ ≤ 1 := by rw [hn]; linarith [p.2.2.1]
    have h2 := norm_end ((mem_iff hA.injective hAP h1).1 hp)
    rw [hn] at h2
    linarith [p.2.2.2]
  obtain ⟨f, hf, hfo⟩ := AnnulusExtension.exists_twist o (hA.injective.comp hinj) hbsm
    (AnnulusExtension.bijective_mfderiv_of_preserves hbor) hbP
  let β : C(ℝ, ℝ) := ⟨fun r => 2 * Real.pi * AnnulusTwist.profile (4 * (1 - r)),
    continuous_const.mul (AnnulusTwist.contDiff_profile.continuous.comp (by fun_prop))⟩
  have hβ0 {r : ℝ} (hr : r ≤ 3 / 4) : β r = 2 * Real.pi := by
    change 2 * Real.pi * AnnulusTwist.profile (4 * (1 - r)) = _
    rw [AnnulusTwist.profile_of_ge (by linarith), mul_one]
  have hβ1 {r : ℝ} (hr : 1 ≤ r) : β r = 0 := by
    change 2 * Real.pi * AnnulusTwist.profile (4 * (1 - r)) = _
    rw [AnnulusTwist.profile_of_le (by linarith), mul_zero]
  have hfβ (z : ℂ) : (f : S ≃ₜ S) (A z) = A (Circle.exp (β ‖z‖) * z) := by
    by_cases hz : z ∈ range (band 0 (3 / 4) 1)
    · obtain ⟨p, rfl⟩ := hz
      refine (hf p).trans (congrArg A ?_)
      have h1 : β ‖band 0 (3 / 4) 1 p‖ = 2 * Real.pi * AnnulusTwist.profile p.2 := by
        change 2 * Real.pi * AnnulusTwist.profile (4 * (1 - ‖band 0 (3 / 4) 1 p‖)) = _
        rw [hn]
        congr 2
        ring
      rw [h1]
      simp only [band, AnnulusTwist.twist_apply, zero_add, mul_one, Circle.coe_mul,
        Complex.real_smul]
      ring
    · have hz' : A z ∉ range (A ∘ band 0 (3 / 4) 1) := by
        rintro ⟨p, hp⟩
        exact hz ⟨p, hA.injective hp⟩
      rw [hfo _ hz']
      rcases lt_or_ge ‖z‖ (3 / 4) with h | h
      · rw [hβ0 h.le, Circle.exp_two_pi, Circle.coe_one, one_mul]
      · have h' : 1 < ‖z‖ := not_le.1 fun h' => hz (hrange h h')
        rw [hβ1 h'.le, Circle.exp_zero, Circle.coe_one, one_mul]
  have hfo' (x : S) (hx : x ∉ range A) : (f : S ≃ₜ S) x = x :=
    hfo x fun ⟨p, hp⟩ => hx ⟨_, hp⟩
  -- the inverse of the square
  let α : C(ℝ, ℝ) := ⟨fun r => 4 * Real.pi - 2 * angle r, by fun_prop⟩
  have hTs (z : ℂ) : (T : S ≃ₜ S).symm (A z) = A (Circle.exp (-angle ‖z‖) * z) := by
    rw [Homeomorph.symm_apply_eq, hT]
    change A z = A (Circle.exp (angle ‖(Circle.exp (-angle ‖z‖) : ℂ) * z‖) * _)
    rw [norm_mul, Circle.norm_coe, one_mul, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add,
      add_neg_cancel, Circle.exp_zero, Circle.coe_one, one_mul]
  have hTα (z : ℂ) : (((T ^ 2)⁻¹ : markedDiffeoGroup o P) : S ≃ₜ S) (A z) =
      A (Circle.exp (α ‖z‖) * z) := by
    rw [pow_two, mul_inv_rev]
    change (T : S ≃ₜ S).symm ((T : S ≃ₜ S).symm (A z)) = _
    rw [hTs, hTs, norm_mul, Circle.norm_coe, one_mul, ← mul_assoc, ← Circle.coe_mul,
      ← Circle.exp_add]
    change _ = A (Circle.exp (4 * Real.pi - 2 * angle ‖z‖) * z)
    rw [show 4 * Real.pi - 2 * angle ‖z‖ = -angle ‖z‖ + -angle ‖z‖ + 2 * Real.pi + 2 * Real.pi by
      ring, Circle.exp_add_two_pi, Circle.exp_add_two_pi]
  have hTo' (x : S) (hx : x ∉ range A) : (((T ^ 2)⁻¹ : markedDiffeoGroup o P) : S ≃ₜ S) x = x := by
    rw [pow_two, mul_inv_rev]
    change (T : S ≃ₜ S).symm ((T : S ≃ₜ S).symm x) = _
    have h1 : (T : S ≃ₜ S).symm x = x := by rw [Homeomorph.symm_apply_eq, hTo x hx]
    rw [h1, h1]
  have hl := left_mem_segment ℝ (-1 / 2 : ℂ) (1 / 2)
  have hr := right_mem_segment ℝ (-1 / 2 : ℂ) (1 / 2)
  refine ⟨fun z => A ((7 / 8 : ℂ) * z), f,
    hA.comp (Homeomorph.mulLeft₀ (7 / 8 : ℂ) (by norm_num)).isEmbedding, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨(8 / 7 : ℂ) * z, ?_, congrArg A ?_⟩
    · rw [mem_ball_zero_iff, norm_mul]
      have h1 := norm_le_of_mem_segment hz
      norm_num
      linarith
    · ring
  · rintro _ ⟨⟨z, hz, rfl⟩, hzP⟩
    rw [mem_closedBall_zero_iff] at hz
    have h1 : ‖(7 / 8 : ℂ) * z‖ ≤ 1 := by
      rw [norm_mul]
      norm_num
      linarith
    rcases (mem_iff hA.injective hAP h1).1 hzP with h | h
    · exact ⟨_, hl, congrArg A h.symm⟩
    · exact ⟨_, hr, congrArg A h.symm⟩
  · refine ⟨A ∘ band 0 (3 / 4) 1, f,
      (hbsm.continuous.isClosedEmbedding (hA.injective.comp hinj)).isEmbedding, hbsm, hbor, hbP, ?_,
      hf, hfo, rfl⟩
    rw [image_comp, ← image_image A fun z : ℂ => (7 / 8 : ℂ) * z]
    congr 1
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(8 / 7 : ℂ) * band 0 (3 / 4) 1 p, ?_, by ring⟩
      rw [mem_sphere_zero_iff_norm, norm_mul, hn, show (p.2 : ℝ) = 1 / 2 from hp]
      norm_num
    · rintro ⟨w, hw, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hw
      have h1 : ‖(7 / 8 : ℂ) * w‖ = 7 / 8 := by
        rw [norm_mul, hw]
        norm_num
      obtain ⟨p, hp⟩ := hrange (z := (7 / 8 : ℂ) * w) (by rw [h1]; norm_num) (by rw [h1]; norm_num)
      refine ⟨p, ?_, hp⟩
      rw [← hp, hn] at h1
      change (p.2 : ℝ) = 1 / 2
      linarith
  · change QuotientGroup.mk _ = (QuotientGroup.mk T ^ 2)⁻¹
    rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_inv]
    refine (mk_eq_mk_of_turn o hA.injective hsm hbij (α := α) (β := β) ?_ ?_ (r₀ := 1 / 3) (R := 1)
      (by norm_num) ?_ ?_ ?_ ?_ ?_ hTα hTo' hfβ hfo').symm
    · exact contDiff_const.sub (contDiff_const.mul contDiff_angle)
    · exact contDiff_const.mul (AnnulusTwist.contDiff_profile.comp
        (contDiff_const.mul (contDiff_const.sub contDiff_id)))
    · intro r hr
      change 4 * Real.pi - 2 * angle r = 4 * Real.pi - 2 * angle 0
      rw [angle_of_le hr, angle_of_le (by norm_num)]
    · intro r hr
      rw [hβ0 (by linarith), hβ0 (by norm_num)]
    · intro r hr
      change 4 * Real.pi - 2 * angle r = _
      rw [angle_of_ge (by linarith), hβ1 hr]
      ring
    · intro r hr
      change Circle.exp (4 * Real.pi - 2 * angle r) = 1
      rw [angle_of_ge (by linarith), show 4 * Real.pi - 2 * (2 * Real.pi) = 0 by ring,
        Circle.exp_zero]
    · intro z hz
      change 4 * Real.pi - 2 * angle ‖z‖ = _
      rcases le_total ‖z‖ 1 with h | h
      · rw [norm_end ((mem_iff hA.injective hAP h).1 hz), angle_half, hβ0 (by norm_num)]
        ring
      · rw [angle_of_ge (by linarith), hβ1 h]
        ring

/-- Property: handedness.  A half twist for the reversed orientation is the inverse of a half twist
along the same arc for the original one.  The same diffeomorphism is read in the mapping class
groups of both orientations. -/
theorem isHalfTwist_inv_of_neg {T : S ≃ₜ S} (hT : T ∈ markedDiffeoGroup o P)
    (hT' : T ∈ markedDiffeoGroup (-o) P)
    (h : IsHalfTwist (-o) P a (QuotientGroup.mk ⟨T, hT'⟩ : MarkedMod (-o) P)) :
    IsHalfTwist o P a (QuotientGroup.mk ⟨T, hT⟩ : MarkedMod o P)⁻¹ := by
  obtain ⟨A, T₁, hA, hsm, hor, rfl, hAP, hT₁, hTo, hcl⟩ := h
  have hgrp : markedDiffeoGroup (-o) P = markedDiffeoGroup o P := by
    have key {o₁ : Manifold.Orientation I S} {f : S ≃ₜ S} (hf : f ∈ markedDiffeoGroup (-o₁) P) :
        f ∈ markedDiffeoGroup o₁ P :=
      ⟨⟨hf.1.1, hf.1.2.1, Manifold.Orientation.neg_reverses_iff.1 hf.1.2.2⟩, hf.2⟩
    refine le_antisymm (fun f hf => key hf) fun f hf => key ?_
    rwa [Manifold.Orientation.neg_neg]
  have hT₁' : (T₁ : S ≃ₜ S) ∈ markedDiffeoGroup o P := hgrp ▸ T₁.2
  have hcl' : (QuotientGroup.mk ⟨T₁, hT₁'⟩ : MarkedMod o P) = QuotientGroup.mk ⟨T, hT⟩ := by
    obtain ⟨F, hF, hFs, h0, h1⟩ := MarkedMod.mk_eq_mk_iff.1 hcl
    exact MarkedMod.mk_eq_mk_iff.2 ⟨F, fun t => hgrp ▸ hF t, hFs, h0, h1⟩
  have hconj (z : ℂ) : PlanarDomain.planeOrientation.PreservesAt (-PlanarDomain.planeOrientation)
      Complex.conjCLE z :=
    Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg (o := PlanarDomain.planeOrientation)
      (o₂ := PlanarDomain.planeOrientation) rfl rfl (D := (Complex.conjCLE : ℂ →L[ℝ] ℂ))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasMFDerivAt (x := z)).mfderiv
      (by rw [show LinearMap.det ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = -1 from
        Complex.det_conjAe]; norm_num)
  have hor' : (-PlanarDomain.planeOrientation).Preserves o A :=
    Manifold.Orientation.neg_preserves_iff.2 hor
  have hcsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Complex.conjCLE := Complex.conjCLE.contDiff.contMDiff
  have hl : Complex.conjCLE (-1 / 2) = -1 / 2 := by simp [map_ofNat]
  have hr : Complex.conjCLE (1 / 2) = 1 / 2 := by simp [map_ofNat]
  have hcball : Complex.conjCLE '' Metric.closedBall (0 : ℂ) 1 = Metric.closedBall 0 1 := by
    have h1 := Complex.conjLIE.image_closedBall 0 1
    rwa [map_zero] at h1
  refine ⟨A ∘ Complex.conjCLE, ⟨T₁, hT₁'⟩⁻¹,
    hA.comp Complex.conjCLE.toHomeomorph.isEmbedding, hsm.comp hcsm, fun z =>
      Manifold.Orientation.PreservesAt.comp (hor' _) (hconj z) (hsm.mdifferentiableAt (by simp))
        (hcsm.mdifferentiableAt (by simp)), ?_, ?_, fun z => ?_, fun x hx => ?_,
    congrArg (fun c : MarkedMod o P => c⁻¹) hcl'⟩
  · rw [image_comp]
    congr 1
    have h1 := image_segment ℝ (Complex.conjCLE : ℂ →ₗ[ℝ] ℂ).toAffineMap (-1 / 2) (1 / 2)
    exact h1.trans (congrArg₂ (segment ℝ) hl hr)
  · rw [image_comp, hcball, hAP, comp_apply, comp_apply, hl, hr]
  · change (T₁ : S ≃ₜ S).symm (A (Complex.conjCLE z)) = A (Complex.conjCLE (_ * z))
    rw [Homeomorph.symm_apply_eq, hT₁]
    congr 1
    rw [Complex.conjCLE_apply, Complex.conjCLE_apply, Complex.norm_conj,
      map_mul (starRingEnd ℂ) _ z, norm_mul, Circle.norm_coe, one_mul, ← mul_assoc,
      ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
  · change (T₁ : S ≃ₜ S).symm x = x
    rw [Homeomorph.symm_apply_eq, hTo]
    rintro ⟨z, rfl⟩
    exact hx ⟨Complex.conjCLE z, congrArg A (by simp)⟩

end General

section Plane

open Braid

attribute [local instance] Complex.finrank_real_complex_fact

/-- Example.  In the plane marked at `-1 / 2` and `1 / 2` there is a half twist along the segment
between them. -/
theorem exists_isHalfTwist_pair :
    ∃ φ : MarkedMod PlanarDomain.planeOrientation ({-1 / 2, 1 / 2} : Set ℂ),
      IsHalfTwist PlanarDomain.planeOrientation {-1 / 2, 1 / 2} (segment ℝ (-1 / 2) (1 / 2)) φ := by
  obtain ⟨φ, hφ⟩ := exists_isHalfTwist (o := PlanarDomain.planeOrientation) (P := {-1 / 2, 1 / 2})
    (A := id) IsEmbedding.id contMDiff_id (fun x => Manifold.Orientation.preservesAt_id _ x) (by
      rw [image_id]
      exact inter_eq_right.2 fun z hz =>
        mem_closedBall_zero_iff.2 ((norm_end hz).trans_le (by norm_num)))
  exact ⟨φ, by rwa [image_id] at hφ⟩

/-- Non-example.  In the plane marked at `-1 / 2` and `1 / 2` the trivial mapping class is not a
half twist along the segment between them. -/
theorem not_isHalfTwist_pair_one :
    ¬ IsHalfTwist PlanarDomain.planeOrientation ({-1 / 2, 1 / 2} : Set ℂ)
      (segment ℝ (-1 / 2) (1 / 2)) 1 :=
  not_isHalfTwist_one (Set.toFinite _).isDiscrete

/-- Value.  In the plane marked at `-1 / 2` and `1 / 2` a half twist along the segment between them
maps `1 / 2` to `-1 / 2`. -/
theorem apply_of_isHalfTwist_pair
    (T : markedDiffeoGroup PlanarDomain.planeOrientation ({-1 / 2, 1 / 2} : Set ℂ))
    (hT : IsHalfTwist PlanarDomain.planeOrientation _ (segment ℝ (-1 / 2) (1 / 2))
      (QuotientGroup.mk T)) : (T : ℂ ≃ₜ ℂ) (1 / 2) = -1 / 2 := by
  obtain ⟨p, q, hpq, hP, h⟩ := exchange (Set.toFinite _).isDiscrete hT
  have h1 : (1 / 2 : ℂ) ∈ ({p, q} : Set ℂ) := hP ▸ ⟨right_mem_segment ℝ _ _, Or.inr rfl⟩
  have h2 : (-1 / 2 : ℂ) ∈ ({p, q} : Set ℂ) := hP ▸ ⟨left_mem_segment ℝ _ _, Or.inl rfl⟩
  have hne : (-1 / 2 : ℂ) ≠ 1 / 2 := by norm_num
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
  · exact (hne h2).elim
  · exact (h T rfl).1.trans (mem_singleton_iff.1 h2).symm
  · exact (h T rfl).2.1.trans h2.symm
  · exact (hne h2).elim

/-- Value.  In the plane marked at the four points `±1 / 2` and `±i / 2` a half twist along the
segment from `-1 / 2` to `1 / 2` fixes the two other marked points. -/
theorem apply_of_isHalfTwist_square
    (T : markedDiffeoGroup PlanarDomain.planeOrientation
      ({-1 / 2, 1 / 2, -Complex.I / 2, Complex.I / 2} : Set ℂ))
    (hT : IsHalfTwist PlanarDomain.planeOrientation _ (segment ℝ (-1 / 2) (1 / 2))
      (QuotientGroup.mk T)) : (T : ℂ ≃ₜ ℂ) (Complex.I / 2) = Complex.I / 2 := by
  obtain ⟨p, q, -, -, h⟩ := exchange (Set.toFinite _).isDiscrete hT
  refine (h T rfl).2.2 _ (by simp) fun hI => ?_
  obtain ⟨s, t, -, -, -, h1⟩ := hI
  have h2 := congrArg Complex.im h1
  norm_num at h2

/-- Example, the braid group of the disc.  In the plane marked at the standard punctures, the
inverse of the half twist along the segment between two neighbouring punctures is the half twist
`σ_i` of the official library, up to isotopy through homeomorphisms that preserve the punctures. -/
theorem exists_isotopic_halfTwist (n : ℕ) (i : Fin (n - 1)) :
    ∃ (T : markedDiffeoGroup PlanarDomain.planeOrientation (punctures (standardPunctures n)))
      (g : ℂ ≃ₜ ℂ),
      IsHalfTwist PlanarDomain.planeOrientation (punctures (standardPunctures n))
        (segment ℝ (standardCoord n i : ℂ) (standardCoord n (i + 1))) (QuotientGroup.mk T) ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1, ((halfTwist n i).1 z : ℂ) = g z) ∧
      Homeomorph.IsotopicThrough (Homeomorph.preserving (punctures (standardPunctures n)))
        (T : ℂ ≃ₜ ℂ)⁻¹ g := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hρ : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  set ρ : ℝ := 2 / ((n : ℝ) + 1) with hρdef
  set m : ℝ := standardMid n i with hm
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  -- the disc around the two punctures
  let A : ℂ ≃ₜ ℂ := Plane.affine (ρ : ℂ) m hρ0
  have hAz (z : ℂ) : A z = ρ * z + m := rfl
  have hl : A (-1 / 2) = standardCoord n i := by
    rw [hAz, hm, hρdef, standardMid, standardCoord]
    push_cast
    field_simp
    ring
  have hr : A (1 / 2) = standardCoord n (i + 1) := by
    rw [hAz, hm, hρdef, standardMid, standardCoord]
    push_cast
    field_simp
    ring
  have hsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ A := (Plane.contDiff_affine _ _ hρ0).contMDiff
  have hor : PlanarDomain.planeOrientation.Preserves PlanarDomain.planeOrientation A :=
    (Plane.preserves_iff _ ((Plane.contDiff_affine _ _ hρ0).differentiable (by simp))).2
      (Plane.det_fderiv_affine_pos _ _ hρ0)
  -- the distances of the punctures to the midpoint
  have hdist {w : ℂ} (hw : w ∈ punctures (standardPunctures n)) :
      (w = A (-1 / 2) ∨ w = A (1 / 2)) ∧ ‖w - m‖ = 1 / (n + 1) ∨ ρ ≤ ‖w - m‖ ∧ 1 < ‖w - m‖ / ρ := by
    obtain ⟨j, rfl⟩ := mem_punctures_standardPunctures.1 hw
    rw [hm, norm_standardCoord_sub_standardMid, hl, hr]
    by_cases hj : (j : ℕ) = i
    · refine Or.inl ⟨Or.inl (by rw [hj]), ?_⟩
      rw [hj, sub_self, mul_zero, zero_sub, abs_neg, abs_one]
    by_cases hj' : (j : ℕ) = i + 1
    · refine Or.inl ⟨Or.inr (by rw [hj']), ?_⟩
      rw [hj']
      push_cast
      rw [add_sub_cancel_left, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, abs_one]
    right
    have h3 : (3 : ℝ) ≤ |2 * ((j : ℝ) - (i : ℕ)) - 1| := by
      rcases Nat.lt_or_ge j i with h | h
      · have h' : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have h2 : (i : ℕ) + 2 ≤ j := by omega
        have h' : ((i : ℕ) : ℝ) + 2 ≤ (j : ℕ) := by exact_mod_cast h2
        rw [abs_of_nonneg (by linarith)]
        linarith
    have h4 : ρ < |2 * ((j : ℝ) - (i : ℕ)) - 1| / ((n : ℝ) + 1) :=
      div_lt_div_of_pos_right (by linarith) hn
    exact ⟨h4.le, (one_lt_div hρ).2 h4⟩
  have hmem {z : ℂ} (hz : z = -1 / 2 ∨ z = 1 / 2) : A z ∈ punctures (standardPunctures n) := by
    have hi := i.isLt
    rcases hz with rfl | rfl
    · exact mem_punctures_standardPunctures.2 ⟨⟨i, by omega⟩, hl.symm⟩
    · exact mem_punctures_standardPunctures.2 ⟨⟨i + 1, by omega⟩, hr.symm⟩
  have hnorm (z : ℂ) : ‖A z - m‖ = ρ * ‖z‖ := by
    rw [hAz, add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hAP : A '' Metric.closedBall 0 1 ∩ punctures (standardPunctures n) =
      {A (-1 / 2), A (1 / 2)} := by
    ext w
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hw⟩
      rcases hdist hw with h | h
      · exact h.1
      · have h' := h.2
        rw [hnorm, mul_div_cancel_left₀ _ hρ.ne'] at h'
        exact absurd (mem_closedBall_zero_iff.1 hz) (not_le.2 h')
    · rintro (rfl | rfl)
      · exact ⟨⟨_, mem_closedBall_zero_iff.2 ((norm_end (Or.inl rfl)).trans_le (by norm_num)), rfl⟩,
          hmem (Or.inl rfl)⟩
      · exact ⟨⟨_, mem_closedBall_zero_iff.2 ((norm_end (Or.inr rfl)).trans_le (by norm_num)), rfl⟩,
          hmem (Or.inr rfl)⟩
  have hseg : A '' segment ℝ (-1 / 2) (1 / 2) =
      segment ℝ (standardCoord n i : ℂ) (standardCoord n (i + 1)) := by
    rw [← hl, ← hr]
    exact image_segment ℝ ((LinearMap.mulLeft ℝ (ρ : ℂ)).toAffineMap +
      AffineMap.const ℝ ℂ (m : ℂ)) (-1 / 2) (1 / 2)
  obtain ⟨T, hT, -⟩ := exists_turn PlanarDomain.planeOrientation
    (P := punctures (standardPunctures n)) A.injective hsm
    (AnnulusExtension.bijective_mfderiv_of_preserves hor) contDiff_angle (r₀ := 1 / 3) (R := 1)
    (by norm_num) (fun r hr => by rw [angle_of_le hr, angle_of_le (by norm_num)])
    (fun r hr => by rw [angle_of_ge (by linarith), Circle.exp_two_pi])
    (turn_mem_iff A.injective hAP (by rw [angle_half, exp_pi])
      fun r hr => by rw [angle_of_ge (by linarith), Circle.exp_two_pi])
  obtain ⟨φ, hφ0, hφ1, hφ⟩ := PlaneTwist.Tests.coe_halfTwist n i
  refine ⟨T, PlaneTwist.twist Complex.orientation m φ, ⟨A, T, A.isEmbedding, hsm, hor, hseg, hAP,
    hT, fun x hx => (hx (A.surjective x)).elim, rfl⟩, hφ, ?_⟩
  -- the isotopy changes the angle function linearly
  let Θ (t : ℝ) : C(ℝ, ℝ) :=
    ⟨fun u => (1 - t) * (2 * Real.pi - angle (u / ρ)) + t * φ u, by fun_prop⟩
  have hΘ (t u : ℝ) : Θ t u = (1 - t) * (2 * Real.pi - angle (u / ρ)) + t * φ u := rfl
  have hA (t : ℝ) (z : ℂ) : PlaneTwist.twist Complex.orientation m (Θ t) (A z) =
      A (Circle.exp (Θ t (ρ * ‖z‖)) * z) := by
    rw [PlaneTwist.Tests.twist_complex, hnorm, hAz, hAz, add_sub_cancel_right, Circle.coe_exp]
    ring
  refine Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun p => PlaneTwist.twist Complex.orientation m (Θ p.1) p.2, ?_⟩, fun x => ?_, fun x => ?_,
      fun t => ⟨PlaneTwist.twist Complex.orientation m (Θ t), ?_, fun _ => rfl⟩⟩
  · simp only [PlaneTwist.Tests.twist_complex, hΘ]
    fun_prop
  · obtain ⟨z, rfl⟩ := A.surjective x
    change PlaneTwist.twist Complex.orientation m (Θ 0) (A z) = (T : ℂ ≃ₜ ℂ).symm (A z)
    rw [eq_comm, Homeomorph.symm_apply_eq, hA, hT]
    rw [norm_mul, Circle.norm_coe, one_mul, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, hΘ,
      mul_div_cancel_left₀ _ hρ.ne']
    have h1 : angle ‖z‖ + ((1 - 0) * (2 * Real.pi - angle ‖z‖) + 0 * φ (ρ * ‖z‖)) =
        2 * Real.pi := by
      ring
    rw [h1, Circle.exp_two_pi, Circle.coe_one, one_mul]
  · change PlaneTwist.twist Complex.orientation m (Θ 1) x = _
    congr 2
    ext u
    rw [hΘ]
    ring
  · have hend {z : ℂ} (hz : z = -1 / 2 ∨ z = 1 / 2) :
        PlaneTwist.twist Complex.orientation m (Θ t) (A z) = A (-z) := by
      have h1 : Θ t (ρ * (1 / 2)) = Real.pi := by
        rw [hΘ, mul_div_cancel_left₀ _ hρ.ne', angle_half, hφ0 _ (le_of_eq (by rw [hρdef]; ring))]
        ring
      rw [hA, norm_end hz, h1, exp_pi, Circle.coe_neg, Circle.coe_one, neg_one_mul]
    have hfix {w : ℂ} (hw : ρ ≤ ‖w - m‖) : PlaneTwist.twist Complex.orientation m (Θ t) w = w := by
      have h1 : Θ t ‖w - m‖ = 0 := by
        have h2 : 1 ≤ ‖w - m‖ / ρ := (one_le_div hρ).2 hw
        rw [hΘ, angle_of_ge (by linarith), hφ1 _ hw]
        ring
      rw [PlaneTwist.Tests.twist_complex, h1, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        one_mul, add_sub_cancel]
    have h1 : (-(-1 / 2) : ℂ) = 1 / 2 := by ring
    have h2 : (-(1 / 2) : ℂ) = -1 / 2 := by ring
    change PlaneTwist.twist Complex.orientation m (Θ t) '' _ = _
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases hdist hp with ⟨rfl | rfl, -⟩ | h
      · rw [hend (Or.inl rfl), h1]
        exact hmem (Or.inr rfl)
      · rw [hend (Or.inr rfl), h2]
        exact hmem (Or.inl rfl)
      · rwa [hfix h.1]
    · intro hw
      rcases hdist hw with ⟨rfl | rfl, -⟩ | h
      · exact ⟨_, hmem (Or.inr rfl), by rw [hend (Or.inr rfl), h2]⟩
      · exact ⟨_, hmem (Or.inl rfl), by rw [hend (Or.inl rfl), h1]⟩
      · exact ⟨w, hw, hfix h.1⟩

end Plane

end Published2.MarkedMod.HalfTwistTests
