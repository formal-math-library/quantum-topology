import Canon.Other.Proofs.Lemmas.Analysis.VerticalRegion
import Canon.Other.Proofs.Lemmas.Manifold.SliceMotion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsDomain

/-!
# The upper slice of the round pants

The part of the plane `y = 0` above height zero inside the round pants is the region between two
graphs. From each point of its frontier at positive height a vertical ray leaves it.

## Main definitions

* `Canon.RoundPants.slice`, `Canon.RoundPants.outward`, `Canon.RoundPants.sphereCentre`.

## Main results

* `Canon.RoundPants.mem_slice`, `Canon.RoundPants.ne_outward_ray`,
  `Canon.RoundPants.exists_frontier_sphere`.
-/

noncomputable section

open Set Metric Complex

namespace Canon.RoundPants

/-- The lower bound of the slice over an abscissa. -/
def sliceFloor (x : ℝ) : ℝ := √(1 - (x + 2) ^ 2) + √(1 - (x - 2) ^ 2)

/-- The upper bound of the slice over an abscissa. -/
def sliceCeil (x : ℝ) : ℝ := √(16 - x ^ 2)

/-- The points `x + iz` with `z > 0` of the plane `y = 0` inside the round pants. -/
abbrev slice : Set ℂ := verticalRegion (-4) 4 sliceFloor sliceCeil

theorem continuous_sliceFloor : Continuous sliceFloor := by unfold sliceFloor; fun_prop

theorem continuous_sliceCeil : Continuous sliceCeil := by unfold sliceCeil; fun_prop

theorem sliceFloor_lt_iff {x z : ℝ} :
    sliceFloor x < z ↔ 0 < z ∧ 1 < (x + 2) ^ 2 + z ^ 2 ∧ 1 < (x - 2) ^ 2 + z ^ 2 := by
  have key : ∀ a b : ℝ, b ≤ 0 → (√a + √b < z ↔ 0 < z ∧ a < z ^ 2) := fun a b hb ↦ by
    rw [Real.sqrt_eq_zero_of_nonpos hb, add_zero]
    refine ⟨fun h ↦ ?_, fun h ↦ (Real.sqrt_lt' h.1).2 h.2⟩
    have hz := (Real.sqrt_nonneg a).trans_lt h
    exact ⟨hz, (Real.sqrt_lt' hz).1 h⟩
  unfold sliceFloor
  rcases le_total x 0 with hx | hx
  · have h2 : 1 - (x - 2) ^ 2 ≤ 0 := by nlinarith
    rw [key _ _ h2]
    refine and_congr_right fun hz ↦ ⟨fun h ↦ ⟨by linarith, by nlinarith⟩, fun h ↦ by linarith⟩
  · have h2 : 1 - (x + 2) ^ 2 ≤ 0 := by nlinarith
    rw [add_comm, key _ _ h2]
    refine and_congr_right fun hz ↦ ⟨fun h ↦ ⟨by nlinarith, by linarith⟩, fun h ↦ by linarith⟩

theorem lt_sliceCeil_iff {x z : ℝ} (hz : 0 < z) : z < sliceCeil x ↔ x ^ 2 + z ^ 2 < 16 := by
  rw [sliceCeil, Real.lt_sqrt hz.le]
  constructor <;> intro h <;> linarith

theorem sliceFloor_lt_sliceCeil : ∀ x ∈ Ioo (-4 : ℝ) 4, sliceFloor x < sliceCeil x := by
  intro x hx
  have h16 : 0 < 16 - x ^ 2 := by nlinarith [hx.1, hx.2]
  refine sliceFloor_lt_iff.2 ⟨Real.sqrt_pos.2 h16, ?_, ?_⟩ <;>
    rw [sliceCeil, Real.sq_sqrt h16.le] <;> nlinarith [hx.1, hx.2]

theorem mem_slice {q : ℂ} :
    q ∈ slice ↔ 0 < q.im ∧ ‖q‖ < 4 ∧ 1 < ‖q + 2‖ ∧ 1 < ‖q - 2‖ := by
  have hn : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h1 : ∀ w : ℂ, 1 < ‖w‖ ↔ 1 < w.re ^ 2 + w.im ^ 2 := fun w ↦ by
    rw [← hn, ← sq_lt_sq₀ zero_le_one (norm_nonneg w), one_pow]
  have h4 : ‖q‖ < 4 ↔ q.re ^ 2 + q.im ^ 2 < 16 := by
    rw [← hn, ← sq_lt_sq₀ (norm_nonneg q) (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  simp only [slice, verticalRegion, mem_ofPred_eq, mem_Ioo, sliceFloor_lt_iff, h1, h4, add_re,
    add_im, sub_re, sub_im, re_ofNat, im_ofNat, add_zero, sub_zero]
  refine ⟨fun ⟨_, ⟨hz, ha, hb⟩, hc⟩ ↦ ⟨hz, (lt_sliceCeil_iff hz).1 hc, ha, hb⟩,
    fun ⟨hz, hc, ha, hb⟩ ↦ ⟨⟨?_, ?_⟩, ⟨hz, ha, hb⟩, (lt_sliceCeil_iff hz).2 hc⟩⟩ <;> nlinarith

theorem slicePoint_ofReal (c : ℝ) :
    slicePoint (c : ℂ) = !₂[c, 0, 0] := by
  ext i
  fin_cases i <;> simp

theorem norm_slicePoint_sub (q : ℂ) :
    ‖slicePoint q - leftCentre‖ = ‖q + 2‖ ∧ ‖slicePoint q - rightCentre‖ = ‖q - 2‖ := by
  refine ⟨?_, ?_⟩
  · rw [show leftCentre = slicePoint ((-2 : ℝ) : ℂ) from (slicePoint_ofReal _).symm, ← map_sub,
      norm_slicePoint]
    push_cast
    rw [sub_neg_eq_add]
  · rw [show rightCentre = slicePoint ((2 : ℝ) : ℂ) from (slicePoint_ofReal _).symm, ← map_sub,
      norm_slicePoint]
    norm_num

theorem slicePoint_mem_region {q : ℂ} :
    slicePoint q ∈ region ↔ ‖q‖ ≤ 4 ∧ 1 ≤ ‖q + 2‖ ∧ 1 ≤ ‖q - 2‖ := by
  rw [mem_region, norm_slicePoint, (norm_slicePoint_sub q).1, (norm_slicePoint_sub q).2]

theorem slicePoint_mem_interior {q : ℂ} (hq : q ∈ slice) :
    slicePoint q ∈ interior region ∧ 0 < q.im := by
  obtain ⟨hz, h0, h1, h2⟩ := mem_slice.1 hq
  refine ⟨mem_interior.2 ⟨{v | ‖v‖ < 4 ∧ 1 < ‖v - leftCentre‖ ∧ 1 < ‖v - rightCentre‖},
    fun v hv ↦ mem_region.2 ⟨hv.1.le, hv.2.1.le, hv.2.2.le⟩, ?_, ?_⟩, hz⟩
  · exact (isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
        (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm))
  · simp only [mem_ofPred_eq, norm_slicePoint, (norm_slicePoint_sub q).1,
      (norm_slicePoint_sub q).2]
    exact ⟨h0, h1, h2⟩

theorem isClosed_region : IsClosed region :=
  isClosed_closedBall.sdiff (isOpen_ball.union isOpen_ball)

/-- A point of the plane at positive height in the round pants is in the slice or on a sphere. -/
theorem mem_slice_or {q : ℂ} (hz : 0 < q.im) (hq : slicePoint q ∈ region) :
    q ∈ slice ∨ ‖q‖ = 4 ∨ ‖q + 2‖ = 1 ∨ ‖q - 2‖ = 1 := by
  obtain ⟨h0, h1, h2⟩ := slicePoint_mem_region.1 hq
  rcases h0.lt_or_eq with h0 | h0
  · rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · exact Or.inl (mem_slice.2 ⟨hz, h0, h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inr h2.symm))
    · exact Or.inr (Or.inr (Or.inl h1.symm))
  · exact Or.inr (Or.inl h0)

theorem isPreconnected_slice : IsPreconnected slice := by
  set F : ℝ × ℝ → ℂ := fun p ↦ ⟨p.1, sliceFloor p.1 + p.2 * (sliceCeil p.1 - sliceFloor p.1)⟩
  have hF : Continuous F := Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_fst.prodMk ((continuous_sliceFloor.comp continuous_fst).add
      (continuous_snd.mul ((continuous_sliceCeil.comp continuous_fst).sub
        (continuous_sliceFloor.comp continuous_fst)))))
  have e : slice = F '' (Ioo (-4 : ℝ) 4 ×ˢ Ioo (0 : ℝ) 1) := by
    ext q
    constructor
    · intro hq
      obtain ⟨hx, hl, hu⟩ := hq
      have hlu := sub_pos.2 (sliceFloor_lt_sliceCeil _ hx)
      refine ⟨(q.re, (q.im - sliceFloor q.re) / (sliceCeil q.re - sliceFloor q.re)),
        ⟨hx, div_pos (sub_pos.2 hl) hlu, (div_lt_one hlu).2 (by linarith)⟩,
        Complex.ext rfl ?_⟩
      simp only [F]
      rw [div_mul_cancel₀ _ hlu.ne']
      ring
    · rintro ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
      have hlu := sub_pos.2 (sliceFloor_lt_sliceCeil _ hx)
      have := mul_pos hs.1 hlu
      have := mul_lt_mul_of_pos_right hs.2 hlu
      exact ⟨hx, by simp only [F]; linarith, by simp only [F]; linarith⟩
  rw [e]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image F hF.continuousOn

/-- The vertical direction out of the slice at a point of its frontier. -/
def outward (q : ℂ) : ℂ := if ‖q‖ = 4 then I else -I

theorem outward_ne_zero (q : ℂ) : outward q ≠ 0 := by
  unfold outward; split_ifs <;> simp

/-- The vertical ray out of the slice from a frontier point meets the upper plane in the pants
there only. -/
theorem ne_outward_ray {p q : ℂ} (hp : 0 < p.im) (hpD : slicePoint p ∈ region) (hps : p ∉ slice)
    (hq : 0 < q.im) (hqD : slicePoint q ∈ region) (hne : q ≠ p) {s : ℝ} (hs : 0 ≤ s) :
    q ≠ p + s • outward p := by
  rintro rfl
  have hs' : 0 < s := hs.lt_of_ne fun h ↦ hne (by rw [← h, zero_smul, add_zero])
  obtain ⟨h0, h1, h2⟩ := slicePoint_mem_region.1 hqD
  have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  by_cases h4 : ‖p‖ = 4
  · have := hsq p
    have := hsq (p + s • outward p)
    simp only [outward, if_pos h4, add_re, add_im, smul_re, smul_im, I_re, I_im, smul_eq_mul,
      mul_zero, mul_one, add_zero] at *
    nlinarith [norm_nonneg (p + s • I), norm_nonneg p, mul_pos hs' hp]
  · simp only [outward, if_neg h4, add_im, smul_im, neg_im, I_im, smul_eq_mul] at h1 h2 hq
    have e : ∀ c : ℂ, c.im = 0 → ‖p + c‖ = 1 → 1 ≤ ‖p + s • -I + c‖ → False := fun c hc h h' ↦ by
      have := hsq (p + c)
      have := hsq (p + s • -I + c)
      simp only [add_re, add_im, smul_re, smul_im, neg_re, neg_im, I_re, I_im, smul_eq_mul, hc,
        neg_zero, mul_zero, add_zero, h, one_pow] at *
      nlinarith [norm_nonneg (p + s • -I + c), mul_pos hs' hq]
    rcases (mem_slice_or hp hpD).resolve_left hps with h | h | h
    · exact h4 h
    · exact e 2 (by simp) h h1
    · exact e (-2) (by simp) (by rwa [← sub_eq_add_neg]) (by rwa [← sub_eq_add_neg])

/-- The abscissa of the centre of the sphere through a frontier point of the slice. -/
def sphereCentre (q : ℂ) : ℝ := if ‖q‖ = 4 then 0 else if q.re < 0 then -2 else 2

/-- A frontier point of the slice is at the radius of its sphere. -/
theorem norm_sub_sphereCentre {p : ℂ} (hp : 0 < p.im) (hpD : slicePoint p ∈ region)
    (hps : p ∉ slice) : sphereCentre p = 0 ∧ ‖p‖ = 4 ∨
      sphereCentre p = -2 ∧ ‖p + 2‖ = 1 ∨ sphereCentre p = 2 ∧ ‖p - 2‖ = 1 := by
  have ht : ∀ c : ℂ, ‖c‖ = 2 → ‖p + c‖ = 1 → ‖p‖ ≠ 4 := fun c hc h h4 ↦ by
    have := norm_sub_le (p + c) c
    simp only [add_sub_cancel_right] at this
    linarith
  have hre : ∀ c : ℂ, ‖p + c‖ = 1 → |p.re + c.re| ≤ 1 := fun c h ↦ by
    rw [← add_re, ← h]; exact abs_re_le_norm _
  rcases (mem_slice_or hp hpD).resolve_left hps with h | h | h
  · exact Or.inl ⟨if_pos h, h⟩
  · have := (abs_le.1 (hre 2 h)).2
    simp only [re_ofNat] at this
    refine Or.inr (Or.inl ⟨?_, h⟩)
    rw [sphereCentre, if_neg (ht 2 (by simp) h), if_pos (by linarith)]
  · have := (abs_le.1 (hre (-2) (by rwa [← sub_eq_add_neg]))).1
    simp only [neg_re, re_ofNat] at this
    refine Or.inr (Or.inr ⟨?_, h⟩)
    rw [sphereCentre, if_neg (ht (-2) (by simp) (by rwa [← sub_eq_add_neg])),
      if_neg (by linarith)]

/-- Near a frontier point at positive height the frontier of the round pants is one sphere. -/
theorem exists_frontier_sphere {p : ℂ} (hp : 0 < p.im) (hpD : slicePoint p ∈ region)
    (hps : p ∉ slice) :
    ∃ ρ > 0, frontier region ∩ ball (slicePoint p) ρ ⊆
      sphere (slicePoint (sphereCentre p : ℂ)) ‖p - sphereCentre p‖ := by
  have hfr : ∀ v ∈ frontier region,
      ‖v‖ = 4 ∨ ‖v - leftCentre‖ = 1 ∨ ‖v - rightCentre‖ = 1 := fun v hv ↦ by
    obtain ⟨h0, h1, h2⟩ := mem_region.1 (isClosed_region.frontier_subset hv)
    by_contra hne
    simp only [not_or] at hne
    refine hv.2 (mem_interior.2 ⟨{v | ‖v‖ < 4 ∧ 1 < ‖v - leftCentre‖ ∧ 1 < ‖v - rightCentre‖},
      fun w hw ↦ mem_region.2 ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩, ?_, ?_⟩)
    · exact (isOpen_lt continuous_norm continuous_const).inter
        ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
          (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm))
    · exact ⟨h0.lt_of_ne hne.1, h1.lt_of_ne (Ne.symm hne.2.1), h2.lt_of_ne (Ne.symm hne.2.2)⟩
  have hnear : ∀ v ∈ ball (slicePoint p) (1 / 4), |‖v‖ - ‖p‖| < 1 / 4 ∧
      |‖v - leftCentre‖ - ‖p + 2‖| < 1 / 4 ∧ |‖v - rightCentre‖ - ‖p - 2‖| < 1 / 4 := by
    intro v hv
    have h : ∀ c, |‖v - c‖ - ‖slicePoint p - c‖| < 1 / 4 := fun c ↦
      (abs_norm_sub_norm_le _ _).trans_lt (by
        rw [sub_sub_sub_cancel_right]; exact mem_ball_iff_norm.1 hv)
    have h0 := h 0
    simp only [sub_zero, norm_slicePoint] at h0
    refine ⟨h0, ?_, ?_⟩
    · rw [← (norm_slicePoint_sub p).1]; exact h _
    · rw [← (norm_slicePoint_sub p).2]; exact h _
  have t1 : ‖p‖ ≤ ‖p + 2‖ + 2 := by simpa using norm_sub_le (p + 2) 2
  have t2 : ‖p‖ ≤ ‖p - 2‖ + 2 := by simpa using norm_add_le (p - 2) 2
  have t3 : 4 ≤ ‖p + 2‖ + ‖p - 2‖ := by
    have := norm_sub_le (p + 2) (p - 2)
    rw [show p + 2 - (p - 2) = (4 : ℂ) by ring, Complex.norm_ofNat] at this
    linarith
  refine ⟨1 / 4, by norm_num, fun v ⟨hv, hvb⟩ ↦ ?_⟩
  obtain ⟨n0, n1, n2⟩ := hnear v hvb
  simp only [abs_lt] at n0 n1 n2
  rcases norm_sub_sphereCentre hp hpD hps with ⟨hc, h⟩ | ⟨hc, h⟩ | ⟨hc, h⟩ <;>
    rw [hc, mem_sphere_iff_norm, slicePoint_ofReal] <;> rcases hfr v hv with e | e | e
  all_goals first
    | linarith
    | (rw [show (!₂[(0 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) = 0 by
          ext i; fin_cases i <;> simp]
       simp [e, h])
    | (push_cast; simp [e, h])

theorem interior_region {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ interior region ↔ ‖v‖ < 4 ∧ 1 < ‖v - leftCentre‖ ∧ 1 < ‖v - rightCentre‖ := by
  rw [show region = closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4 ∩
      (ball leftCentre 1 ∪ ball rightCentre 1)ᶜ from rfl, interior_inter,
    interior_closedBall _ (by norm_num : (4 : ℝ) ≠ 0), interior_compl, closure_union,
    closure_ball _ one_ne_zero, closure_ball _ one_ne_zero]
  simp [dist_eq_norm]

theorem slice_eq : slice = {q | slicePoint q ∈ interior region ∧ 0 < q.im} := by
  ext q
  simp only [mem_slice, mem_ofPred_eq, interior_region, norm_slicePoint,
    (norm_slicePoint_sub q).1, (norm_slicePoint_sub q).2]
  tauto

/-- The circle of the plane through a frontier point about the centre of its sphere lies on the
frontier. -/
theorem circle_mem_frontier {p w : ℂ} (hp : 0 < p.im) (hpD : slicePoint p ∈ region)
    (hps : p ∉ slice) (hw : ‖w‖ = 1) :
    slicePoint (sphereCentre p + (p - sphereCentre p) * w) ∈ frontier region := by
  set q : ℂ := sphereCentre p + (p - sphereCentre p) * w
  have hn : ‖q - sphereCentre p‖ = ‖p - sphereCentre p‖ := by
    rw [add_sub_cancel_left, norm_mul, hw, mul_one]
  rw [isClosed_region.frontier_eq]
  have t1 : ‖q‖ ≤ ‖q + 2‖ + 2 := by simpa using norm_sub_le (q + 2) 2
  have t2 : ‖q‖ ≤ ‖q - 2‖ + 2 := by simpa using norm_add_le (q - 2) 2
  have t3 : ‖q + 2‖ ≤ ‖q‖ + 2 := by simpa using norm_add_le q 2
  have t4 : ‖q - 2‖ ≤ ‖q‖ + 2 := by simpa using norm_sub_le q 2
  have t5 : 4 ≤ ‖q + 2‖ + ‖q - 2‖ := by
    have := norm_sub_le (q + 2) (q - 2)
    rw [show q + 2 - (q - 2) = (4 : ℂ) by ring, Complex.norm_ofNat] at this
    linarith
  refine ⟨slicePoint_mem_region.2 ?_, fun hi ↦ ?_⟩
  all_goals try rw [interior_region, norm_slicePoint, (norm_slicePoint_sub q).1,
    (norm_slicePoint_sub q).2] at hi
  all_goals rcases norm_sub_sphereCentre hp hpD hps with ⟨hc, h⟩ | ⟨hc, h⟩ | ⟨hc, h⟩ <;>
    rw [hc] at hn <;> push_cast [sub_neg_eq_add, sub_zero, h] at hn
  all_goals first
    | exact ⟨by linarith, by linarith, by linarith⟩
    | (obtain ⟨_, _, _⟩ := hi; linarith)

end Canon.RoundPants

end
