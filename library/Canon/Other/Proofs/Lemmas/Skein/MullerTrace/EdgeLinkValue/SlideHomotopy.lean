import Canon.Other.Proofs.Lemmas.Manifold.ArcHomotopy
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.EdgeLinkValue.Landing

/-!
# A slid arc with its tails is homotopic to the arc

Joining a slid arc to its marked points along the boundary gives a path that is arc homotopic to
the arc: in each box the points move vertically.

## Main definitions

* `Canon.MarkedSurface.ShiftBoxes.tailedSlide`: a slid arc with the two tails.

## Main results

* `Canon.MarkedSurface.ShiftBoxes.isArcHomotopic_tailedSlide`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.MarkedSurface.ShiftBoxes

open Skein Skein.Shift

variable {S : MarkedSurface} (B : ShiftBoxes S) (D : CurveDiagram S) {i : Fin D.numCurves}

/-- The slid arc, continued at both ends along the boundary to the marked points. -/
def tailedSlide (hi : D.isArc i = true) (u : ℝ) : S.carrier :=
  if u ≤ 1 / 3 then B.tailPath ⟨_, D.isTransverse.end_mem_marked hi false⟩
    (3 * u * B.endCoord ⟨_, D.isTransverse.end_mem_marked hi false⟩
      (endVelocity S (D.curve i) false))
  else if u < 2 / 3 then B.slideCurve D i (3 * u - 1)
  else B.tailPath ⟨_, D.isTransverse.end_mem_marked hi true⟩
    (3 * (1 - u) * B.endCoord ⟨_, D.isTransverse.end_mem_marked hi true⟩
      (endVelocity S (D.curve i) true))

variable {D}

/-- An arc is arc homotopic to its slid arc with the two tails. -/
theorem isArcHomotopic_tailedSlide (hi : D.isArc i = true) :
    IsArcHomotopic (D.curve i) (B.tailedSlide D hi) := by
  classical
  set γ := D.curve i
  set γ₀ := B.slideCurve D i
  have hdom : paramDomain (D.isArc i) = Icc 0 1 := by rw [hi]; rfl
  have hinn : ∀ v ∈ Ioo (0 : ℝ) 1, v ∈ innerDomain (D.isArc i) := fun v hv => by rw [hi]; exact hv
  have hγc : ContinuousOn γ (Icc 0 1) := hdom ▸ (D.isTransverse.contMDiffOn i).continuousOn
  have hγ₀c : ContinuousOn γ₀ (Icc 0 1) := hdom ▸ (B.contMDiffOn_slideCurve D i).continuousOn
  let q : Bool → S.marked := fun c => ⟨_, D.isTransverse.end_mem_marked hi c⟩
  let a : Bool → ℝ := fun c => B.endCoord (q c) (endVelocity S γ c)
  have ha : ∀ c, a c ∈ Ioc (0 : ℝ) 2 := fun c =>
    ⟨(shiftAngle_mem _).1, (shiftAngle_mem _).2.le.trans (by norm_num)⟩
  have hγ₀e : ∀ c, γ₀ (endParam c) = B.tailPath (q c) (a c) := fun c => B.slideCurve_end D hi c
  have hbox : ∀ (p : S.marked), ∀ v ∈ Icc (0 : ℝ) 1, γ v ∈ (B.box p).nbhd →
      γ₀ v ∈ (B.box p).nbhd ∧ ∀ l ∈ Icc (0 : ℝ) 1,
        (1 - l) • (B.box p).coord (γ v) + l • (B.box p).coord (γ₀ v) ∈
          (B.box p).coord '' (B.box p).nbhd := by
    intro p v hv hp
    have hsq : ∀ {x y : EuclideanSpace ℝ (Fin 2)}, 0 ≤ x 0 → (∀ j, |x j| ≤ 2) → 0 ≤ y 0 →
        (∀ j, |y j| ≤ 2) → ∀ l ∈ Icc (0 : ℝ) 1,
          (1 - l) • x + l • y ∈ (B.box p).coord '' (B.box p).nbhd := by
      intro x y hx0 hx hy0 hy l hl
      refine (B.box p).mem_image _ ?_ fun j => ?_
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg (sub_nonneg.2 hl.2) hx0) (mul_nonneg hl.1 hy0)
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact abs_le.2 (convex_Icc (-2 : ℝ) 2 (abs_le.1 (hx j)) (abs_le.1 (hy j))
          (sub_nonneg.2 hl.2) hl.1 (sub_add_cancel 1 l))
    have hend : ∀ c, γ (endParam c) ∈ (B.box p).nbhd →
        γ₀ (endParam c) ∈ (B.box p).nbhd ∧ ∀ l ∈ Icc (0 : ℝ) 1,
          (1 - l) • (B.box p).coord (γ (endParam c)) + l • (B.box p).coord (γ₀ (endParam c)) ∈
            (B.box p).coord '' (B.box p).nbhd := by
      intro c hc
      obtain rfl : q c = p :=
        Subtype.ext (B.eq_of_mem p _ (D.isTransverse.end_mem_marked hi c) hc)
      have hcc : (B.box (q c)).coord (γ (endParam c)) = 0 := (B.box (q c)).coord_self
      obtain ⟨h₁, h₂⟩ := B.tailPath_mem (q c) (Ioc_subset_Icc_self (ha c))
      rw [hγ₀e]
      refine ⟨h₁, fun l hl => ?_⟩
      rw [hcc, h₂]
      refine hsq (le_of_eq (by simp)) (fun j => by simp) (by simp) (fun j => ?_) l hl
      fin_cases j
      · simp
      · simpa [abs_of_pos (ha c).1] using (ha c).2
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hv with rfl | rfl | hv'
    · exact hend false hp
    · exact hend true hp
    · have hb := notMem_boundary_inner D (hinn v hv')
      obtain ⟨hs, hc⟩ := B.slide_mem hp hb
      rw [← B.slideCurve_inner D (hinn v hv')] at hs hc
      refine ⟨hs, fun l hl => ?_⟩
      rw [hc]
      by_cases h : ∃ j, 2 ≤ |(B.box p).coord (γ v) j|
      · rw [shiftPlane_eq_self h, ← add_smul, sub_add_cancel, one_smul]
        exact mem_image_of_mem _ hp
      · push Not at h
        exact hsq (B.coord_pos hp hb).le (fun j => (h j).le)
          (by rw [shiftPlane_zero]; exact (B.coord_pos hp hb).le)
          (fun j => (shiftPlane_mem_square (B.coord_pos hp hb) h j).le) l hl
  let M : ℝ × ℝ → S.carrier := fun w =>
    if h : ∃ p, γ w.2 ∈ (B.box p).nbhd then (B.box h.choose).point
      ((1 - w.1) • (B.box h.choose).coord (γ w.2) + w.1 • (B.box h.choose).coord (γ₀ w.2))
    else γ w.2
  have hM : ∀ {p : S.marked} {w : ℝ × ℝ}, γ w.2 ∈ (B.box p).nbhd → M w = (B.box p).point
      ((1 - w.1) • (B.box p).coord (γ w.2) + w.1 • (B.box p).coord (γ₀ w.2)) := by
    intro p w hp
    have h : ∃ p, γ w.2 ∈ (B.box p).nbhd := ⟨p, hp⟩
    simp only [M, dif_pos h]
    rw [B.eq_of_mem_nbhd h.choose_spec hp]
  have hM0 : ∀ v, M (0, v) = γ v := fun v => by
    by_cases h : ∃ p, γ v ∈ (B.box p).nbhd
    · obtain ⟨p, hp⟩ := h
      rw [hM (w := (0, v)) hp]
      simp [(B.box p).point_coord _ hp]
    · simp only [M, dif_neg h]
  have hM1 : ∀ v ∈ Icc (0 : ℝ) 1, M (1, v) = γ₀ v := fun v hv => by
    by_cases h : ∃ p, γ v ∈ (B.box p).nbhd
    · obtain ⟨p, hp⟩ := h
      rw [hM (w := (1, v)) hp]
      simp [(B.box p).point_coord _ (hbox p v hv hp).1]
    · simp only [M, dif_neg h]
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hv with rfl | rfl | hv'
      · exact absurd ⟨q false, (B.box (q false)).mem_nbhd⟩ h
      · exact absurd ⟨q true, (B.box (q true)).mem_nbhd⟩ h
      · show γ v = B.slideCurve D i v
        rw [B.slideCurve_inner D (hinn v hv'), B.slide_eq_self fun p hp => absurd ⟨p, hp⟩ h]
  have hMend : ∀ c, ∀ l : ℝ, M (l, endParam c) = B.tailPath (q c) (l * a c) := fun c l => by
    rw [hM (p := q c) (w := (l, endParam c)) (B.box (q c)).mem_nbhd]
    show (B.box (q c)).point _ = (B.box (q c)).point _
    rw [show (B.box (q c)).coord (γ (endParam c)) = 0 from (B.box (q c)).coord_self, hγ₀e,
      (B.tailPath_mem (q c) (Ioc_subset_Icc_self (ha c))).2]
    congr 1
    ext j
    fin_cases j <;> simp
  have hMc : ContinuousOn M (Icc 0 1 ×ˢ Icc 0 1) := by
    rintro ⟨l, v⟩ ⟨hl, hv⟩
    have hsnd : ∀ {f : ℝ → S.carrier}, ContinuousOn f (Icc 0 1) → ContinuousWithinAt
        (fun w : ℝ × ℝ => f w.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (l, v) := fun hf =>
      (hf v hv).comp (x := (l, v)) continuous_snd.continuousWithinAt
        fun w (hw : w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) => hw.2
    by_cases hbx : ∃ p, γ v ∈ (B.box p).nbhd
    · obtain ⟨p, hp⟩ := hbx
      have hnear : ∀ᶠ w in 𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] (l, v), γ w.2 ∈ (B.box p).nbhd :=
        (hsnd hγc).eventually ((B.box p).isOpen_nbhd.mem_nhds hp)
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ (hnear.mono fun w hw => hM hw) (hM hp)
      obtain ⟨h₀, himg⟩ := hbox p v hv hp
      have hc : ∀ {x : S.carrier}, x ∈ (B.box p).nbhd → ContinuousAt (B.box p).coord x := fun hx =>
        (B.box p).contMDiffOn_coord.continuousOn.continuousAt ((B.box p).isOpen_nbhd.mem_nhds hx)
      have hcomb : ContinuousWithinAt (fun w : ℝ × ℝ =>
          (1 - w.1) • (B.box p).coord (γ w.2) + w.1 • (B.box p).coord (γ₀ w.2))
          (Icc 0 1 ×ˢ Icc 0 1) (l, v) :=
        ((continuousWithinAt_const.sub continuous_fst.continuousWithinAt).smul
          ((hc hp).comp_continuousWithinAt (f := fun w : ℝ × ℝ => γ w.2) (x := (l, v))
            (hsnd hγc))).add
          (continuous_fst.continuousWithinAt.smul
            ((hc h₀).comp_continuousWithinAt (f := fun w : ℝ × ℝ => γ₀ w.2) (x := (l, v))
              (hsnd hγ₀c)))
      refine (((B.box p).contMDiffOn_point.continuousOn _ (himg l hl)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hcomb, ?_⟩) :)
      filter_upwards [hnear, self_mem_nhdsWithin] with w hw hwI
      exact (hbox p _ hwI.2 hw).2 _ hwI.1
    · -- away from the boxes nothing moves
      have hev := (B.exists_box_or_eventually_eq (γ v)).resolve_left hbx
      have hv' : v ∈ Ioo (0 : ℝ) 1 := by
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hv with rfl | rfl | hv'
        · exact absurd ⟨q false, (B.box (q false)).mem_nbhd⟩ hbx
        · exact absurd ⟨q true, (B.box (q true)).mem_nbhd⟩ hbx
        · exact hv'
      refine (hsnd hγc).congr_of_eventuallyEq_of_mem ?_ (mk_mem_prod hl hv)
      filter_upwards [(hsnd hγc).eventually hev,
        (continuous_snd.continuousWithinAt (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
          (x := (l, v))).eventually (isOpen_Ioo.mem_nhds hv'), self_mem_nhdsWithin]
        with w hw hw' hwI
      by_cases h : ∃ p, γ w.2 ∈ (B.box p).nbhd
      · obtain ⟨p, hp⟩ := h
        have e₀ : γ₀ w.2 = γ w.2 := by
          show B.slideCurve D i w.2 = γ w.2
          rw [B.slideCurve_inner D (hinn _ hw')]
          exact hw
        rw [hM hp, e₀, ← add_smul, sub_add_cancel, one_smul, (B.box p).point_coord _ hp]
      · simp only [M, dif_neg h]
  let P : ℝ × ℝ → S.carrier := fun w => B.tailPath (q false) (3 * w.2 * a false)
  let Q : ℝ × ℝ → S.carrier := fun w => B.tailPath (q true) (3 * (1 - w.2) * a true)
  let H : ℝ × ℝ → S.carrier := fun w =>
    if w.2 ≤ w.1 / 3 then P w
    else if w.2 < 1 - w.1 / 3 then M (w.1, (w.2 - w.1 / 3) / (1 - 2 * w.1 / 3))
    else Q w
  have hmid : ∀ {w : ℝ × ℝ}, w.1 ∈ Icc (0 : ℝ) 1 → w.1 / 3 ≤ w.2 → w.2 ≤ 1 - w.1 / 3 →
      (w.2 - w.1 / 3) / (1 - 2 * w.1 / 3) ∈ Icc (0 : ℝ) 1 := fun {w} hl h h' =>
    ⟨div_nonneg (by linarith) (by linarith [hl.2]),
      (div_le_one (by linarith [hl.2])).2 (by linarith)⟩
  have htail : ∀ c, ∀ x ∈ Icc (0 : ℝ) 1, x * a c ∈ Icc (0 : ℝ) 2 := fun c x hx =>
    ⟨mul_nonneg hx.1 (ha c).1.le, (mul_le_of_le_one_left (ha c).1.le hx.2).trans (ha c).2⟩
  refine ⟨H, ?_, fun u hu => ?_, fun u hu => ?_, fun l hl => ⟨?_, ?_⟩, fun l hl u hu => ?_⟩
  · set W := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    have hW : IsClosed W := isClosed_Icc.prod isClosed_Icc
    set W₁ := W ∩ {w | w.2 ≤ w.1 / 3}
    set W₂ := W ∩ {w | w.1 / 3 ≤ w.2 ∧ w.2 ≤ 1 - w.1 / 3}
    set W₃ := W ∩ {w | 1 - w.1 / 3 ≤ w.2}
    have hW₁ : IsClosed W₁ := hW.inter (isClosed_le (by fun_prop) (by fun_prop))
    have hW₂ : IsClosed W₂ := hW.inter
      ((isClosed_le (f := fun w : ℝ × ℝ => w.1 / 3) (g := fun w => w.2) (by fun_prop)
        (by fun_prop)).and (isClosed_le (f := fun w : ℝ × ℝ => w.2) (g := fun w => 1 - w.1 / 3)
          (by fun_prop) (by fun_prop)))
    have hW₃ : IsClosed W₃ := hW.inter (isClosed_le (by fun_prop) (by fun_prop))
    have hcover : W ⊆ W₁ ∪ W₂ ∪ W₃ := fun w hw => by
      rcases le_total w.2 (w.1 / 3) with h | h
      · exact .inl (.inl ⟨hw, h⟩)
      rcases le_total w.2 (1 - w.1 / 3) with h' | h'
      · exact .inl (.inr ⟨hw, h, h'⟩)
      · exact .inr ⟨hw, h'⟩
    refine (((ContinuousOn.union_of_isClosed ?_ ?_ hW₁ hW₂).union_of_isClosed ?_
      (hW₁.union hW₂) hW₃)).mono hcover
    · refine ((B.continuousOn_tailPath (q false)).comp (f := fun w : ℝ × ℝ => 3 * w.2 * a false)
        (by fun_prop) fun w hw => ?_).congr fun w hw => if_pos hw.2
      exact htail false _ ⟨by linarith [hw.1.2.1], by
        have := hw.2
        simp only [mem_ofPred_eq] at this
        linarith [hw.1.1.2]⟩
    · have hdiv : ContinuousOn (fun w : ℝ × ℝ =>
          (w.1, (w.2 - w.1 / 3) / (1 - 2 * w.1 / 3))) W₂ :=
        continuousOn_fst.prodMk (ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => by
          have := hw.1.1.2
          linarith)
      refine (hMc.comp hdiv fun w hw => ⟨hw.1.1, hmid hw.1.1 hw.2.1 hw.2.2⟩).congr fun w hw => ?_
      have hd : (0 : ℝ) < 1 - 2 * w.1 / 3 := by linarith [hw.1.1.2]
      show H w = M (w.1, (w.2 - w.1 / 3) / (1 - 2 * w.1 / 3))
      simp only [H]
      split_ifs with h h'
      · have e : w.2 = w.1 / 3 := le_antisymm h hw.2.1
        rw [show (w.2 - w.1 / 3) / (1 - 2 * w.1 / 3) = endParam false by simp [e, endParam],
          hMend]
        show B.tailPath _ _ = _
        congr 1
        rw [e]
        ring
      · rfl
      · have e : w.2 = 1 - w.1 / 3 := le_antisymm hw.2.2 (not_lt.1 h')
        rw [show (w.2 - w.1 / 3) / (1 - 2 * w.1 / 3) = endParam true by
          rw [e, show 1 - w.1 / 3 - w.1 / 3 = 1 - 2 * w.1 / 3 by ring, div_self hd.ne']
          rfl, hMend]
        show B.tailPath _ _ = _
        congr 1
        rw [e]
        ring
    · refine ((B.continuousOn_tailPath (q true)).comp
        (f := fun w : ℝ × ℝ => 3 * (1 - w.2) * a true) (by fun_prop) fun w hw => ?_).congr
        fun w hw => ?_
      · exact htail true _ ⟨by linarith [hw.1.2.2], by
          have := hw.2
          simp only [mem_ofPred_eq] at this
          linarith [hw.1.1.2]⟩
      · have h₁ : ¬w.2 ≤ w.1 / 3 := fun h => by
          have := hw.2
          simp only [mem_ofPred_eq] at this
          linarith [hw.1.1.2]
        show H w = Q w
        simp only [H, if_neg h₁]
        rw [if_neg (not_lt.2 hw.2)]
  · show H (0, u) = γ u
    simp only [H, zero_div, sub_zero, mul_zero, div_one]
    rcases hu.1.eq_or_lt with rfl | h0
    · simp [P, q, B.tailPath_zero]
      rfl
    rcases hu.2.eq_or_lt with rfl | h1
    · simp [Q, q, B.tailPath_zero, not_le.2 h0]
      rfl
    · simp [not_le.2 h0, h1, hM0]
  · show H (1, u) = B.tailedSlide D hi u
    simp only [H, tailedSlide]
    split_ifs with h h' h'' <;> try rfl
    · rw [show (u - 1 / 3) / (1 - 2 * 1 / 3) = 3 * u - 1 by ring]
      exact hM1 _ ⟨by linarith [not_le.1 h], by linarith⟩
    all_goals linarith
  · show H (l, 0) = γ 0
    simp [H, P, q, B.tailPath_zero, div_nonneg hl.1 (by norm_num : (0 : ℝ) ≤ 3)]
    rfl
  · show H (l, 1) = γ 1
    have h₁ : ¬(1 : ℝ) ≤ l / 3 := by linarith [hl.2]
    have h₂ : ¬(1 : ℝ) < 1 - l / 3 := by linarith [hl.1]
    simp only [H, if_neg h₁, if_neg h₂]
    simp [Q, q, B.tailPath_zero]
    rfl
  · show H (l, u) ∉ S.marked
    simp only [H]
    split_ifs with h h'
    · exact B.tailPath_notMem_marked _
        ⟨mul_pos (by linarith [hu.1]) (ha false).1,
          (htail false _ ⟨by linarith [hu.1], by linarith [hl.2]⟩).2⟩
    · set v := (u - l / 3) / (1 - 2 * l / 3)
      have hd : (0 : ℝ) < 1 - 2 * l / 3 := by linarith [hl.2]
      have hv : v ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by linarith [not_le.1 h]) hd, (div_lt_one hd).2 (by linarith)⟩
      have hb := notMem_boundary_inner D (hinn v hv)
      by_cases hp : ∃ p, γ v ∈ (B.box p).nbhd
      · obtain ⟨p, hp⟩ := hp
        obtain ⟨hs, himg⟩ := hbox p v (Ioo_subset_Icc_self hv) hp
        rw [hM (w := (l, v)) hp]
        obtain ⟨hn, hc⟩ := (B.box p).point_mem (himg l hl)
        intro hm
        have h0 := ((B.box p).coord_zero_iff _ hn).2 (B.mem_boundary hm)
        rw [hc] at h0
        have e : (B.box p).coord (γ₀ v) 0 = (B.box p).coord (γ v) 0 := by
          show (B.box p).coord (B.slideCurve D i v) 0 = _
          rw [B.slideCurve_inner D (hinn v hv), (B.slide_mem hp hb).2, shiftPlane_zero]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e] at h0
        have := B.coord_pos hp hb
        linarith
      · simp only [M, dif_neg hp]
        exact fun hm => hb (B.mem_boundary hm)
    · exact B.tailPath_notMem_marked _
        ⟨mul_pos (by linarith [hu.2]) (ha true).1,
          (htail true _ ⟨by linarith [hu.2], by linarith [hl.2, not_lt.1 h']⟩).2⟩

end Canon.MarkedSurface.ShiftBoxes

end
