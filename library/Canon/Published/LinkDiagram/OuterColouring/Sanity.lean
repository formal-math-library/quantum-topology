import Canon.Published.LinkDiagram.OuterColouring
import Canon.Lemmas.Diagram.PlaneCircles
import Canon.Lemmas.Diagram.PlaneNested
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Tests for the checkerboard colouring with a white outer region

* For a diagram whose curves are circles the black points are those that lie in an odd number of
  the discs. So the inner disc of two concentric circles is white, and so is the lens between two
  overlapping circles.
* The open unit disc is the only set of black points for the round circle. In particular the
  colouring with a black outer region does not count.
-/

namespace Published.LinkDiagram

namespace OuterColouringSanity

open Diagram Filter Topology Set Metric

/-- If a continuous function misses a value on a preconnected set, then it stays below or above that
value. -/
theorem lt_iff_of_isPreconnected {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsPreconnected S)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) {r : ℝ} (hr : ∀ x ∈ S, f x ≠ r)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ S) (hq : q ∈ S) : f p < r ↔ f q < r := by
  have key : ∀ {x y}, x ∈ S → y ∈ S → f x < r → f y < r := by
    intro x y hx hy h
    by_contra h'
    obtain ⟨z, hz, hzr⟩ := hS.intermediate_value hx hy hf.continuousOn ⟨h.le, not_lt.1 h'⟩
    exact hr z hz hzr
  exact ⟨key hp hq, key hq hp⟩

/-- The points at distance `1` from the origin are the points of the round curve. -/
theorem exists_roundCurve_eq {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ = 1) :
    ∃ t, roundCurve t = p := by
  have h : ‖(⟨p 0, p 1⟩ : ℂ)‖ = 1 := by
    have h1 := EuclideanSpace.real_norm_sq_eq p
    rw [hp, Fin.sum_univ_two] at h1
    rw [Complex.norm_eq_sqrt_sq_add_sq, ← h1]
    simp
  refine ⟨(⟨p 0, p 1⟩ : ℂ).arg, ?_⟩
  ext i
  fin_cases i
  · have := Complex.norm_mul_cos_arg (⟨p 0, p 1⟩ : ℂ)
    rw [h, one_mul] at this
    exact this
  · have := Complex.norm_mul_sin_arg (⟨p 0, p 1⟩ : ℂ)
    rw [h, one_mul] at this
    exact this

section Circles

variable {n : ℕ} {D : PlaneDiagram n} {c : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}

/-- The normal of a circle that is run through counterclockwise points to its centre. -/
theorem normal_circle (hD : ∀ i t, D i t = c i + r i • roundCurve t) (i : Fin n) (t : ℝ) :
    (!₂[-deriv (D i) t 1, deriv (D i) t 0] : EuclideanSpace ℝ (Fin 2)) =
      -(r i • roundCurve t) := by
  have h : deriv (D i) t = r i • !₂[-Real.sin t, Real.cos t] := by
    rw [show D i = fun t => c i + r i • roundCurve t from funext (hD i)]
    exact (((hasDerivAt_roundCurve t).const_smul (r i)).const_add (c i)).deriv
  rw [h]
  ext j
  fin_cases j <;> simp [roundCurve]

/-- The points at a small distance from a circle, inside and outside. -/
theorem circle_sides (hD : ∀ i t, D i t = c i + r i • roundCurve t) (i : Fin n) (t s : ℝ) :
    D i t + s • !₂[-deriv (D i) t 1, deriv (D i) t 0] - c i = ((1 - s) * r i) • roundCurve t ∧
      D i t - s • !₂[-deriv (D i) t 1, deriv (D i) t 0] - c i = ((1 + s) * r i) • roundCurve t := by
  rw [normal_circle hD, hD]
  constructor <;> module

/-- **Property.** Let the curves of a diagram be circles. In the checkerboard colouring with a white
outer region the black points are the points off the circles that lie in an odd number of discs. -/
theorem isOuterColouring_circles (hD : ∀ i t, D i t = c i + r i • roundCurve t)
    (hr : ∀ i, 0 < r i) :
    IsOuterColouring D {p | (∀ i, ‖p - c i‖ ≠ r i) ∧
      Odd (Finset.univ.filter fun i => ‖p - c i‖ < r i).card} := by
  have hrange : ∀ i p, ‖p - c i‖ = r i → ∃ t, D i t = p := by
    intro i p hp
    obtain ⟨t, ht⟩ := exists_roundCurve_eq (p := (r i)⁻¹ • (p - c i)) (by
      rw [norm_smul, hp, norm_inv, Real.norm_of_nonneg (hr i).le, inv_mul_cancel₀ (hr i).ne'])
    refine ⟨t, ?_⟩
    rw [hD, ht, smul_smul, mul_inv_cancel₀ (hr i).ne', one_smul, add_sub_cancel]
  have hnorm : ∀ i t, ‖D i t - c i‖ = r i := by
    intro i t
    rw [hD, add_sub_cancel_left, norm_smul, norm_roundCurve, mul_one, Real.norm_of_nonneg (hr i).le]
  refine ⟨fun i t h => h.1 i (hnorm i t), fun p q hq => ?_, fun i t hc => ?_, ?_⟩
  · have hp : p ∈ (⋃ i, range (D i))ᶜ := by
      by_contra hp
      rw [connectedComponentIn_eq_empty hp] at hq
      exact hq
    have hS := connectedComponentIn_subset (⋃ i, range (D i))ᶜ p
    have hoff : ∀ i, ∀ x ∈ connectedComponentIn (⋃ i, range (D i))ᶜ p, ‖x - c i‖ ≠ r i := by
      intro i x hx hxi
      obtain ⟨t, ht⟩ := hrange i x hxi
      exact hS hx (mem_iUnion.2 ⟨i, t, ht⟩)
    have hiff : ∀ i, ‖q - c i‖ < r i ↔ ‖p - c i‖ < r i := fun i =>
      lt_iff_of_isPreconnected isPreconnected_connectedComponentIn (by fun_prop) (hoff i) hq
        (mem_connectedComponentIn hp)
    simp only [mem_ofPred_eq, hiff, fun i => iff_of_true (hoff i q hq)
      (hoff i p (mem_connectedComponentIn hp))]
  · have hne : ∀ j, j ≠ i → ‖D i t - c j‖ ≠ r j := by
      intro j hj h
      obtain ⟨u, hu⟩ := hrange j _ h
      exact hc ⟨i, j, t, u, rfl, hu, fun h' => hj h'.1.symm⟩
    have hnear : ∀ (ν : EuclideanSpace ℝ (Fin 2)) (j : Fin n), j ≠ i → ∀ᶠ s in 𝓝[>] (0 : ℝ),
        ‖D i t + s • ν - c j‖ ≠ r j ∧ (‖D i t + s • ν - c j‖ < r j ↔ ‖D i t - c j‖ < r j) := by
      intro ν j hj
      have hcont : Tendsto (fun s : ℝ => ‖D i t + s • ν - c j‖) (𝓝[>] 0) (𝓝 ‖D i t - c j‖) := by
        have : Continuous fun s : ℝ => ‖D i t + s • ν - c j‖ := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      rcases lt_or_gt_of_ne (hne j hj) with h | h
      · filter_upwards [hcont.eventually_lt_const h] with s hs
        exact ⟨hs.ne, iff_of_true hs h⟩
      · filter_upwards [hcont.eventually_const_lt h] with s hs
        exact ⟨hs.ne', iff_of_false hs.not_gt h.not_gt⟩
    set ν : EuclideanSpace ℝ (Fin 2) := !₂[-deriv (D i) t 1, deriv (D i) t 0] with hν
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j, j ≠ i →
        ‖D i t + s • ν - c j‖ ≠ r j ∧ (‖D i t + s • ν - c j‖ < r j ↔ ‖D i t - c j‖ < r j) :=
      eventually_all.2 fun j => by
        by_cases hj : j = i
        · exact Eventually.of_forall fun _ h => absurd hj h
        · exact (hnear ν j hj).mono fun _ h _ => h
    have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j, j ≠ i →
        ‖D i t - s • ν - c j‖ ≠ r j ∧ (‖D i t - s • ν - c j‖ < r j ↔ ‖D i t - c j‖ < r j) :=
      eventually_all.2 fun j => by
        by_cases hj : j = i
        · exact Eventually.of_forall fun _ h => absurd hj h
        · exact (hnear (-ν) j hj).mono fun s h _ => by simpa [sub_eq_add_neg] using h
    filter_upwards [h1, h2, Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with s hs1 hs2 hs
    obtain ⟨hp, hm⟩ := circle_sides hD i t s
    rw [← hν] at hp hm
    have hp' : ‖D i t + s • ν - c i‖ = (1 - s) * r i := by
      rw [hp, norm_smul, norm_roundCurve, mul_one,
        Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 hs.2.le) (hr i).le)]
    have hm' : ‖D i t - s • ν - c i‖ = (1 + s) * r i := by
      rw [hm, norm_smul, norm_roundCurve, mul_one,
        Real.norm_of_nonneg (mul_nonneg (by linarith [hs.1]) (hr i).le)]
    have hpi : ‖D i t + s • ν - c i‖ < r i := by
      rw [hp']
      nlinarith [hr i, hs.1]
    have hmi : r i < ‖D i t - s • ν - c i‖ := by
      rw [hm']
      nlinarith [hr i, hs.1]
    have hcard : (Finset.univ.filter fun j => ‖D i t + s • ν - c j‖ < r j) =
        insert i (Finset.univ.filter fun j => ‖D i t - s • ν - c j‖ < r j) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [hpi]
      · simp [hj, (hs1 j hj).2, (hs2 j hj).2]
    have hnot : i ∉ Finset.univ.filter fun j => ‖D i t - s • ν - c j‖ < r j := by
      simp [hmi.le]
    have hp1 : ∀ j, ‖D i t + s • ν - c j‖ ≠ r j := fun j => by
      by_cases hj : j = i
      · subst hj
        exact hpi.ne
      · exact (hs1 j hj).1
    have hm1 : ∀ j, ‖D i t - s • ν - c j‖ ≠ r j := fun j => by
      by_cases hj : j = i
      · subst hj
        exact hmi.ne'
      · exact (hs2 j hj).1
    simp only [hp1, hm1, ne_eq, not_false_eq_true, implies_true, true_and, hcard,
      Finset.card_insert_of_notMem hnot, Nat.odd_add_one]
  · refine ((Bornology.isBounded_iUnion (s := fun i => ball (c i) (r i))).2
      fun i => isBounded_ball).subset ?_
    rintro p ⟨-, hp⟩
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hp.pos
    exact mem_iUnion.2 ⟨i, mem_ball_iff_norm.2 (Finset.mem_filter.1 hi).2⟩

end Circles

/-- A set of two indices has an odd number of elements if exactly one of them is in it. -/
theorem odd_card_filter_two (P : Fin 2 → Prop) [DecidablePred P] :
    Odd (Finset.univ.filter P).card ↔ P 0 ∧ ¬ P 1 ∨ ¬ P 0 ∧ P 1 := by
  rw [Finset.card_filter, Fin.sum_univ_two]
  by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> simp [h0, h1]

/-- **Example.** Two overlapping unit circles: the two outer lunes are black, and the lens between
the circles is white. -/
theorem isOuterColouring_stackedCircles :
    IsOuterColouring PlaneExample.stackedCircles
      {p | ‖p‖ < 1 ∧ 1 < ‖p - !₂[1, 0]‖ ∨ 1 < ‖p‖ ∧ ‖p - !₂[1, 0]‖ < 1} := by
  have h := isOuterColouring_circles (D := PlaneExample.stackedCircles)
    (c := ![0, !₂[1, 0]]) (r := fun _ => 1) (fun i t => by
      rw [PlaneExample.stackedCircles_apply]
      ext j
      fin_cases i <;> fin_cases j <;> simp [roundCurve]) fun _ => one_pos
  convert h using 1
  ext p
  simp only [mem_ofPred_eq, odd_card_filter_two, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_zero]
  grind

/-- **Example.** Two concentric circles: the annulus between them is black, and the disc inside both
of them is white. -/
theorem isOuterColouring_nestedPlane :
    IsOuterColouring Example.nestedPlane {p | 1 < ‖p‖ ∧ ‖p‖ < 2} := by
  have h := isOuterColouring_circles (D := Example.nestedPlane) (c := fun _ => 0)
    (r := fun i => (i : ℝ) + 1) (fun i t => by rw [zero_add]; rfl) fun i => by positivity
  convert h using 1
  ext p
  simp only [mem_ofPred_eq, odd_card_filter_two, Fin.forall_fin_two, sub_zero, Fin.val_zero,
    Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_add, one_add_one_eq_two]
  grind

/-- **Characterisation.** The open unit disc is the only set of black points for the round
circle. -/
theorem isOuterColouring_roundPlane_iff (B : Set (EuclideanSpace ℝ (Fin 2))) :
    IsOuterColouring Example.roundPlane B ↔ B = ball 0 1 := by
  constructor
  · intro h
    have hrange : ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ≠ 1 →
        p ∈ (⋃ i, range (Example.roundPlane i))ᶜ := by
      intro p hp hp'
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp'
      exact hp (norm_roundCurve t)
    have hout : ∀ p : EuclideanSpace ℝ (Fin 2), 1 < ‖p‖ → p ∉ B := by
      intro p hp hpB
      obtain ⟨R, hR⟩ := h.outer.exists_norm_le
      have hseg : ∀ a : ℝ, 1 ≤ a → a • p ∈ B := by
        intro a ha
        have hsub : (fun b : ℝ => b • p) '' Icc 1 a ⊆ (⋃ i, range (Example.roundPlane i))ᶜ := by
          rintro _ ⟨b, hb, rfl⟩
          refine hrange _ (ne_of_gt ?_)
          rw [norm_smul, Real.norm_of_nonneg (by linarith [hb.1])]
          nlinarith [hb.1]
        refine (h.region p (a • p) ?_).2 hpB
        exact (isPreconnected_Icc.image (fun b : ℝ => b • p)
          (by fun_prop)).subset_connectedComponentIn
          ⟨1, ⟨le_rfl, ha⟩, one_smul _ _⟩ hsub ⟨a, ⟨ha, le_rfl⟩, rfl⟩
      have := hR _ (hseg (max 1 (R + 1)) (le_max_left _ _))
      rw [norm_smul, Real.norm_of_nonneg (by positivity)] at this
      nlinarith [le_max_left 1 (R + 1), le_max_right 1 (R + 1)]
    have hin : ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ < 1 → p ∈ B := by
      intro p hp
      have hcross : Example.roundPlane 0 0 ∉ Example.roundPlane.crossings := by
        simp [Example.roundPlane_crossings]
      obtain ⟨s, hs, hs1⟩ := ((h.sides 0 0 hcross).and (Ioo_mem_nhdsGT one_pos)).exists
      obtain ⟨hp1, hm1⟩ := circle_sides (D := Example.roundPlane) (c := fun _ => 0)
        (r := fun _ => 1) (fun i t => by simp [Example.roundPlane_apply]) 0 0 s
      rw [sub_zero] at hp1 hm1
      rw [hp1, hm1] at hs
      have hsB := hs.2 (hout _ (by
        rw [norm_smul, norm_roundCurve, Real.norm_of_nonneg (by linarith [hs1.1])]
        linarith [hs1.1]))
      refine (h.region _ p ?_).2 hsB
      refine (convex_ball
        (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected.subset_connectedComponentIn
        ?_ (fun q hq => hrange q (mem_ball_zero_iff.1 hq).ne) (mem_ball_zero_iff.2 hp)
      rw [mem_ball_zero_iff, norm_smul, norm_roundCurve,
        Real.norm_of_nonneg (by linarith [hs1.2])]
      linarith [hs1.1]
    ext p
    rw [mem_ball_zero_iff]
    rcases lt_trichotomy ‖p‖ 1 with hp | hp | hp
    · exact iff_of_true (hin p hp) hp
    · obtain ⟨t, rfl⟩ := exists_roundCurve_eq hp
      exact iff_of_false (h.disjoint 0 t) hp.not_lt
    · exact iff_of_false (hout p hp) hp.not_gt
  · rintro rfl
    have h := isOuterColouring_circles (D := Example.roundPlane) (c := fun _ => 0)
      (r := fun _ => 1) (fun i t => by simp [Example.roundPlane_apply]) fun _ => one_pos
    convert h using 1
    ext p
    simp only [mem_ball_zero_iff, sub_zero, mem_ofPred_eq, forall_const]
    by_cases hp : ‖p‖ < 1
    · simp [hp, hp.ne]
    · simp [hp]

end OuterColouringSanity

end Published.LinkDiagram
