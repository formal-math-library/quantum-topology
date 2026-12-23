import Canon.Other.Proofs.Lemmas.Topology.DegreeObstruction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Tietze
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Invariance of domain

A continuous injective map on an open subset of a finite-dimensional real vector space, with
values in the same space, is open. The proof is Kulpa's, from the Brouwer fixed point theorem for
balls, which follows from the degree obstruction.

## See more

* W. Kulpa, *Poincaré and domain invariance theorem*, 1998.
-/

noncomputable section

open Metric Set Filter MeasureTheory Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Brouwer fixed point theorem** for the closed unit ball. -/
theorem exists_fixedPoint_closedBall {F : E → E} (hF : ContinuousOn F (closedBall 0 1))
    (hmaps : MapsTo F (closedBall 0 1) (closedBall 0 1)) :
    ∃ x ∈ closedBall (0 : E) 1, F x = x := by
  let r : E → E := fun x ↦ (max 1 ‖x‖)⁻¹ • x
  let s : E → ℝ := fun x ↦ max 0 (min 1 (2 - ‖x‖))
  have hm : ∀ x : E, (0 : ℝ) < max 1 ‖x‖ := fun x ↦ lt_max_of_lt_left one_pos
  have hr : ∀ x, r x ∈ closedBall (0 : E) 1 := fun x ↦ by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hm x),
      inv_mul_le_one₀ (hm x)]
    exact le_max_right _ _
  have hrc : Continuous r :=
    ((continuous_const.max continuous_norm).inv₀ fun x ↦ (hm x).ne').smul continuous_id
  have hG : Continuous fun x ↦ x - s x • F (r x) :=
    continuous_id.sub (Continuous.smul (by fun_prop) (hF.comp_continuous hrc hr))
  obtain ⟨x, hx⟩ := exists_eq_zero_of_eventually_eq_id hG (by
    filter_upwards [(isCompact_closedBall (0 : E) 2).compl_mem_cocompact] with x hx
    have : s x = 0 := by
      simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    simp [this])
  rw [sub_eq_zero] at hx
  have hs : |s x| ≤ 1 := by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have hx1 : ‖x‖ ≤ 1 := by
    calc ‖x‖ = ‖s x • F (r x)‖ := congrArg _ hx
      _ = |s x| * ‖F (r x)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * 1 := mul_le_mul hs (mem_closedBall_zero_iff.1 (hmaps (hr x))) (norm_nonneg _)
          zero_le_one
      _ = 1 := mul_one 1
  refine ⟨x, mem_closedBall_zero_iff.2 hx1, ?_⟩
  have h1 : r x = x := by simp [r, max_eq_left hx1]
  have h2 : s x = 1 := by
    simp [s, min_eq_left (show (1 : ℝ) ≤ 2 - ‖x‖ by linarith)]
  rw [h1, h2, one_smul] at hx
  exact hx.symm

/-- The image of the unit ball under an injective continuous map surrounds the image of the
centre. -/
theorem apply_zero_mem_interior_image {f : E → E} (hf : ContinuousOn f (closedBall 0 1))
    (hinj : InjOn f (closedBall 0 1)) : f 0 ∈ interior (f '' closedBall 0 1) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [show f '' closedBall 0 1 = univ from eq_univ_of_forall fun y ↦
      ⟨0, mem_closedBall_self zero_le_one, Subsingleton.elim _ _⟩, interior_univ]
    exact mem_univ _
  by_contra hnot
  let B : Set E := closedBall 0 1
  have hB : IsCompact B := isCompact_closedBall 0 1
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB
  let n := Module.finrank ℝ E
  let L : E ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  have : TietzeExtension E := TietzeExtension.of_homeo L.toHomeomorph
  have he : IsClosedEmbedding fun x : B ↦ f x :=
    hf.domRestrict.isClosedEmbedding fun p q h ↦ Subtype.ext (hinj p.2 q.2 h)
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension' he
    (⟨Subtype.val, continuous_subtype_val⟩ : C(B, E))
  have hG : ∀ x ∈ B, G (f x) = x := fun x hx ↦ congrFun hG ⟨x, hx⟩
  have h0 : G (f 0) = 0 := hG 0 (mem_closedBall_self zero_le_one)
  -- close to the centre the inverse is small
  obtain ⟨ε, hε, hsmall⟩ : ∃ ε > 0, ∀ y, dist y (f 0) ≤ 2 * ε → ‖G y‖ ≤ 1 / 10 := by
    obtain ⟨d, hd, hd'⟩ := Metric.continuousAt_iff.1 (G.continuous.continuousAt (x := f 0)) (1 / 10)
      (by norm_num)
    refine ⟨d / 4, by positivity, fun y hy ↦ ?_⟩
    have := hd' (show dist y (f 0) < d by linarith)
    rw [h0, dist_zero_right] at this
    exact this.le
  obtain ⟨c, hca, hc⟩ : ∃ c ∈ ball (f 0) ε, c ∉ f '' B := by
    by_contra! h
    exact hnot (mem_interior.2 ⟨_, h, isOpen_ball, mem_ball_self hε⟩)
  let S : Set E := f '' B \ ball c ε
  have hS : IsCompact S := (hB.image_of_continuousOn hf).diff isOpen_ball
  have hGS : ∀ y ∈ S, 0 < ‖G y‖ := by
    rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    refine norm_pos_iff.2 fun h ↦ hy ?_
    rw [hG x hx] at h
    rw [h, mem_ball, dist_comm]
    exact hca
  obtain ⟨m, hm, hmS⟩ : ∃ m > 0, ∀ y ∈ S, m ≤ ‖G y‖ :=
    hS.exists_forall_le' G.continuous.norm.continuousOn hGS
  -- an approximation of the inverse with no zero on the small sphere
  let δ : ℝ := min (1 / 10) m
  have hδ : 0 < δ := lt_min (by norm_num) hm
  obtain ⟨P₀, hP₀, happ, -⟩ := G.continuous.exists_contDiff_approx 1 continuous_const
    (ε := fun _ ↦ δ / 2) fun _ ↦ half_pos hδ
  obtain ⟨q, hq, hqs⟩ : ∃ q, ‖q‖ < δ / 2 ∧ q ∉ P₀ '' sphere c ε := by
    letI : MeasurableSpace E := borel E
    haveI : BorelSpace E := ⟨rfl⟩
    by_contra! h
    have hsub : ball (0 : E) (δ / 2) ⊆ P₀ '' sphere c ε := fun q hq ↦ h q (mem_ball_zero_iff.1 hq)
    have hnull : (Measure.addHaar : Measure E) (P₀ '' sphere c ε) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
        (hP₀.differentiable (by simp)).differentiableOn (Measure.addHaar_sphere _ c ε)
    exact (measure_ball_pos (Measure.addHaar : Measure E) (0 : E) (half_pos hδ)).ne'
      (measure_mono_null hsub hnull)
  let P : E → E := fun y ↦ P₀ y - q
  have hP : ∀ y, ‖P y - G y‖ < δ := fun y ↦ by
    have h := happ y
    rw [dist_eq_norm] at h
    calc ‖P y - G y‖ = ‖(P₀ y - G y) - q‖ := by simp only [P]; congr 1; abel
      _ ≤ ‖P₀ y - G y‖ + ‖q‖ := norm_sub_le _ _
      _ < δ := by linarith
  -- the ball, pushed off `c`
  let Φ : E → E := fun y ↦ c + max (ε / ‖y - c‖) 1 • (y - c)
  have hfc : ∀ x ∈ B, f x - c ≠ 0 := fun x hx h ↦ hc ⟨x, hx, sub_eq_zero.1 h⟩
  have hΦ : ContinuousOn (fun x ↦ Φ (f x)) B :=
    continuousOn_const.add (((continuous_max.comp_continuousOn
      ((continuousOn_const.div (hf.sub continuousOn_const).norm
        fun x hx ↦ norm_ne_zero_iff.2 (hfc x hx)).prodMk continuousOn_const))).smul
      (hf.sub continuousOn_const))
  have key : ∀ x ∈ B, ‖x - P (Φ (f x))‖ ≤ 1 ∧ P (Φ (f x)) ≠ 0 := by
    intro x hx
    have hn : 0 < ‖f x - c‖ := norm_pos_iff.2 (hfc x hx)
    have hGx : G (f x) = x := hG x hx
    rcases le_or_gt ε ‖f x - c‖ with h | h
    · have hid : Φ (f x) = f x := by
        simp [Φ, max_eq_right ((div_le_one hn).2 h)]
      have hmem : f x ∈ S := ⟨mem_image_of_mem f hx, by simpa [dist_eq_norm] using h⟩
      rw [hid]
      have hclose := hP (f x)
      rw [hGx] at hclose
      refine ⟨?_, fun h0' ↦ ?_⟩
      · rw [norm_sub_rev]
        linarith [min_le_left (1 / 10 : ℝ) m]
      · rw [h0', zero_sub, norm_neg] at hclose
        have := hmS _ hmem
        rw [hGx] at this
        linarith [min_le_right (1 / 10 : ℝ) m]
    · have hid : Φ (f x) = c + (ε / ‖f x - c‖) • (f x - c) := by
        simp [Φ, max_eq_left ((one_le_div hn).2 h.le)]
      have hsph : Φ (f x) ∈ sphere c ε := by
        rw [hid, mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_div, norm_norm,
          Real.norm_eq_abs, abs_of_pos hε, div_mul_cancel₀ _ hn.ne']
      refine ⟨?_, fun h0' ↦ hqs ⟨_, hsph, sub_eq_zero.1 h0'⟩⟩
      have hcd : dist c (f 0) < ε := hca
      have h1 : ‖x‖ ≤ 1 / 10 := by
        rw [← hGx]
        refine hsmall _ ((dist_triangle _ c _).trans ?_)
        rw [dist_eq_norm]
        linarith
      have h2 : ‖G (Φ (f x))‖ ≤ 1 / 10 :=
        hsmall _ ((dist_triangle _ c _).trans (by linarith [mem_sphere.1 hsph]))
      have h3 := norm_sub_le x (P (Φ (f x)))
      have h4 := norm_le_insert' (P (Φ (f x))) (G (Φ (f x)))
      linarith [hP (Φ (f x)), min_le_left (1 / 10 : ℝ) m]
  obtain ⟨x, hx, hfix⟩ := exists_fixedPoint_closedBall (F := fun x ↦ x - P (Φ (f x)))
    (continuousOn_id.sub ((hP₀.continuous.sub continuous_const).comp_continuousOn hΦ))
    fun x hx ↦ mem_closedBall_zero_iff.2 (key x hx).1
  exact (key x hx).2 (by simpa using hfix)

/-- **Invariance of domain**: an injective continuous map from an open subset of a
finite-dimensional space to the same space has open image. -/
theorem isOpen_image_of_continuousOn_injOn {U : Set E} (hU : IsOpen U) {f : E → E}
    (hf : ContinuousOn f U) (hinj : InjOn f U) : IsOpen (f '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  have hmaps : MapsTo (fun v : E ↦ x + r • v) (closedBall 0 1) U := fun v hv ↦ hsub (by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hv))
  have h := apply_zero_mem_interior_image (f := fun v ↦ f (x + r • v))
    (hf.comp (by fun_prop) hmaps)
    fun v hv w hw e ↦ smul_right_injective E hr.ne' (add_left_cancel (hinj (hmaps hv) (hmaps hw) e))
  simp only [smul_zero, add_zero] at h
  refine mem_of_superset (isOpen_interior.mem_nhds h) (interior_subset.trans ?_)
  rintro _ ⟨v, hv, rfl⟩
  exact mem_image_of_mem f (hmaps hv)

end Canon
