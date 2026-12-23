import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.CrossingCalculusExists
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Spanning
import Canon.Other.Proofs.Lemmas.Skein.Positivity.DiscRuns
import Canon.Other.Proofs.Lemmas.Skein.Positivity.DiscStates

/-!
# The runs of the resolutions of a crossing in a disc

In a small window at a crossing the four ends of the axes are germs. Outside the window the runs of
a diagram in an open set pair the germs and the boundary points, and the crossing and its two
smoothings pair the germs. So the runs of the diagram and of its two resolutions pair the boundary
points by the joined pairings, and their loops in the set are the loops away from the window and
the joined loops.

## Main statements

* `Canon.MarkedSurface.CurveDiagram.exists_resolution_step`
-/

noncomputable section

open Set Filter Metric Function
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

open PlanarMatching (joinedPairing joinedLoops nearPairings nearPairings_spec eq_or_of_distinct
  germs_cases eq_inr_of_eq)

variable {S : MarkedSurface}

/-- Two different pairings of the germs agree nowhere and together make one cycle. -/
lemma nearPairings_ne {f σ : Fin 4 → Fin 4} (hf : f ∈ nearPairings) (hσ : σ ∈ nearPairings)
    (hne : f ≠ σ) : (∀ g, f g ≠ σ g) ∧ f (σ (f (σ 0))) = 0 ∧
      ∀ g, g = 0 ∨ g = σ 0 ∨ g = f 0 ∨ g = σ (f 0) := by
  simp only [nearPairings, Finset.mem_insert, Finset.mem_singleton] at hf hσ
  rcases hf with rfl | rfl | rfl <;> rcases hσ with rfl | rfl | rfl <;>
    first | exact absurd rfl hne | decide

/-- The closed square spanned by the paths of a shape. -/
def closedSmallSquare : Set (EuclideanSpace ℝ (Fin 2)) := {z | ∀ i, |z i| ≤ 19 / 20}

/-- The end of an axis at which a path of a shape starts or stops. -/
def germPoint (ψ : EuclideanSpace ℝ (Fin 2) → S.carrier) (g : Fin 4) : S.carrier :=
  ψ ((19 / 20 : ℝ) • axisDirection g)

lemma isCompact_closedSmallSquare : IsCompact closedSmallSquare := by
  refine isCompact_of_isClosed_isBounded ?_ ((isBounded_closedBall (x := 0) (r := 2)).subset
    fun z hz => CurveDiagram.modelSquare_subset_closedBall fun i => (hz i).trans_lt (by norm_num))
  rw [closedSmallSquare, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

lemma axisDirection_mem_closedSmallSquare (g : Fin 4) :
    (19 / 20 : ℝ) • axisDirection g ∈ closedSmallSquare := fun i => by
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 19 / 20)]
  exact mul_le_of_le_one_right (by norm_num) (abs_axisDirection_apply_le g i)

lemma smul_axisDirection_injective {c : ℝ} (hc : c ≠ 0) {g h : Fin 4}
    (e : c • axisDirection g = c • axisDirection h) : g = h := by
  have := smul_right_injective _ hc e
  have h0 := congrArg (fun v => v 0) this
  have h1 := congrArg (fun v => v 1) this
  fin_cases g <;> fin_cases h <;> simp [axisDirection] at h0 h1 ⊢ <;> linarith

/-- A point of the crossing on the edge of the closed square is the end of an axis. -/
lemma exists_eq_axisDirection {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ crossingShape)
    (hle : ∀ i, |z i| ≤ 19 / 20) (hne : ¬∀ i, |z i| < 19 / 20) :
    ∃ g, z = (19 / 20 : ℝ) • axisDirection g := by
  obtain ⟨i, hi⟩ := not_forall.1 hne
  have he : |z i| = 19 / 20 := le_antisymm (hle i) (not_lt.1 hi)
  rcases mul_eq_zero.1 hz with h0 | h1
  · have hi1 : i = 1 := by
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with r | r
      · rw [r, h0, abs_zero] at he; norm_num at he
      · exact r
    subst hi1
    rcases (abs_eq (by norm_num)).1 he with e | e
    · exact ⟨1, by ext k; fin_cases k <;> simp [axisDirection, h0, e]⟩
    · exact ⟨3, by ext k; fin_cases k <;> simp [axisDirection, h0, e]⟩
  · have hi0 : i = 0 := by
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with r | r
      · exact r
      · rw [r, h1, abs_zero] at he; norm_num at he
    subst hi0
    rcases (abs_eq (by norm_num)).1 he with e | e
    · exact ⟨0, by ext k; fin_cases k <;> simp [axisDirection, h1, e]⟩
    · exact ⟨2, by ext k; fin_cases k <;> simp [axisDirection, h1, e]⟩

namespace CurveDiagram

variable {D E : CurveDiagram S}

/-- A one-sided point is one-sided for a set that agrees with the first nearby. -/
lemma IsSided.congr_near {V V' : Set S.carrier} {p : S.carrier} (h : D.IsSided V p)
    (hV : ∀ᶠ y in 𝓝 p, y ∈ V' ↔ y ∈ V) : D.IsSided V' p := by
  obtain ⟨hp, i, s, hs, rfl, ε, hε, hside⟩ := h
  have hc : ContinuousAt (D.curve i) s := (D.isTransverse.continuousOn i).continuousAt
    (mem_of_superset ((isOpen_innerDomain _).mem_nhds hs) (innerDomain_subset _))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hc.eventually hV)
  set η := min 1 (δ / |ε|) with hη
  have hη0 : 0 < η := lt_min one_pos (div_pos hδ (abs_pos.2 hε))
  refine ⟨hp, i, s, hs, rfl, η * ε, mul_ne_zero hη0.ne' hε, fun x hx => ?_⟩
  have hxη : x * η ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hx.1 hη0,
    lt_of_lt_of_le ((mul_lt_iff_lt_one_left hη0).2 hx.2) (min_le_left _ _)⟩
  obtain ⟨h1, h2⟩ := hside _ hxη
  have hd : |x * η * ε| < δ := by
    rw [abs_mul, abs_of_pos hxη.1]
    calc x * η * |ε| < 1 * η * |ε| :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hx.2 hη0) (abs_pos.2 hε)
      _ ≤ δ := by
          rw [one_mul]
          exact (le_div_iff₀ (abs_pos.2 hε)).1 (min_le_right _ _)
  rw [← mul_assoc]
  exact ⟨(hball (by simpa [Real.dist_eq] using hd)).2 h1,
    fun h => h2 ((hball (by simpa [Real.dist_eq] using hd)).1 h)⟩

/-- A loop inside a set is determined by its points. -/
lemma injOn_component_loops (X : CurveDiagram S) (V : Set S.carrier) :
    InjOn X.component {i | X.isArc i = false ∧ ∀ u, X.curve i u ∈ V} := by
  rintro i ⟨hi, -⟩ k ⟨hk, -⟩ e
  obtain ⟨b, w, hw, hmw, hl, -⟩ := exists_lift_Icc (D := X.single k) (E := X) (i := i)
    zero_lt_one (by simp [hi, innerDomain]) fun r _ => by
      rw [image_single, ← e]; exact ⟨r, by simp [hi, paramDomain], rfl⟩
  have hγ : IsRegularPath S fun x => X.curve i (0 + (1 - 0) * x) :=
    (X.isRegularPath_affine zero_lt_one (by simp [hi, paramDomain])).1
  exact (lift_unique (D := X) (i := i) (j := k) hγ continuousOn_id hw
    (fun t _ => ⟨by simp [hi, innerDomain], by simp⟩)
    (fun t ht => ⟨by simp [hk, innerDomain], by simpa [single] using (hl t ht).2⟩)).1

/-- A loop inside a set in which the points of one diagram are points of a second one is a loop of
the second. -/
lemma component_loops_subset {X Y : CurveDiagram S} {V : Set S.carrier}
    (hXY : ∀ x ∈ X.image, x ∈ V → x ∈ Y.image) :
    X.component '' {i | X.isArc i = false ∧ ∀ u, X.curve i u ∈ V} ⊆
      Y.component '' {i | Y.isArc i = false ∧ ∀ u, Y.curve i u ∈ V} := by
  rintro _ ⟨i, ⟨hi, hin⟩, rfl⟩
  have hXI : ∀ r, X.curve i r ∈ Y.image := fun r =>
    hXY _ (apply_mem_image i (by simp [hi, paramDomain])) (hin r)
  obtain ⟨k, w, hw, hmw, hl, -⟩ := exists_lift_Icc (D := Y) (E := X) (i := i)
    (show (0 : ℝ) < 2 by norm_num) (by simp [hi, innerDomain]) fun r _ => hXI r
  have h01 : Icc (0 : ℝ) 1 ⊆ Icc 0 2 := Icc_subset_Icc le_rfl one_le_two
  have h12 : MapsTo (fun r : ℝ => r + 1) (Icc 0 1) (Icc 0 2) := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hγ : IsRegularPath S fun x => X.curve i (0 + (1 - 0) * x) :=
    (X.isRegularPath_affine zero_lt_one (by simp [hi, paramDomain])).1
  obtain ⟨-, z, hz, hwz⟩ := lift_unique (D := Y) (i := k) (j := k) hγ (hw.mono h01)
    (hw.comp (by fun_prop) h12)
    (fun t ht => ⟨(hl t (h01 ht)).1, by simpa using (hl t (h01 ht)).2⟩)
    (fun t ht => ⟨(hl _ (h12 ht)).1, by
      simpa [X.isTransverse.1 i hi t] using (hl _ (h12 ht)).2⟩)
  have hz0 : z ≠ 0 := fun h => by
    have := hwz 0 (left_mem_Icc.2 zero_le_one)
    rw [h] at this
    simp only [comp_apply, zero_add, Int.cast_zero, add_zero] at this
    exact one_ne_zero ((hmw.elim StrictMonoOn.injOn StrictAntiOn.injOn)
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 2 from ⟨zero_le_one, one_le_two⟩) (by simp) this)
  have hk : Y.isArc k = false := by
    cases hA : Y.isArc k
    · rfl
    · exact absurd (hz hA) hz0
  -- every point of the new loop is one of the old
  have hcov : ∀ r, ∃ x, Y.curve k r = X.curve i x := fun r => by
    have h1 := hwz 0 (left_mem_Icc.2 zero_le_one)
    simp only [comp_apply, zero_add] at h1
    set l := min (w 0) (w 1)
    have hlen : l + 1 ≤ max (w 0) (w 1) := by
      simp only [l, h1]
      rcases lt_or_gt_of_ne hz0 with h | h
      · have h2 : (z : ℝ) ≤ ((-1 : ℤ) : ℝ) := Int.cast_le.2 (by omega)
        push_cast at h2
        rw [min_eq_right (show w 0 + (z : ℝ) ≤ w 0 by linarith),
          max_eq_left (show w 0 + (z : ℝ) ≤ w 0 by linarith)]
        linarith
      · have h2 : ((1 : ℤ) : ℝ) ≤ (z : ℝ) := Int.cast_le.2 (by omega)
        push_cast at h2
        rw [min_eq_left (show w 0 ≤ w 0 + (z : ℝ) by linarith),
          max_eq_right (show w 0 ≤ w 0 + (z : ℝ) by linarith)]
        linarith
    obtain ⟨x, hx, hxr⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1)
      (by rw [uIcc_of_le zero_le_one]; exact hw.mono h01)
      (show l + Int.fract (r - l) ∈ uIcc (w 0) (w 1) from
        ⟨by linarith [Int.fract_nonneg (r - l)], by linarith [Int.fract_lt_one (r - l)]⟩)
    rw [uIcc_of_le zero_le_one] at hx
    refine ⟨x, ?_⟩
    rw [← (hl x (h01 hx)).2, hxr, ← Y.isTransverse.apply_add_int (i := k) (z := ⌊r - l⌋)
      (by simp [hk]) (l + _)]
    congr 1
    linarith [Int.fract_add_floor (r - l)]
  refine ⟨k, ⟨hk, fun r => ?_⟩, ?_⟩
  · obtain ⟨x, hx⟩ := hcov r
    exact hx ▸ hin x
  · ext p
    constructor
    · rintro ⟨r, -, rfl⟩
      obtain ⟨x, hx⟩ := hcov r
      exact ⟨x, by simp [hi, paramDomain], hx.symm⟩
    · rintro ⟨x, -, rfl⟩
      refine ⟨w (Int.fract x), by simp [hk, paramDomain], ?_⟩
      rw [(hl _ ⟨Int.fract_nonneg x, by linarith [Int.fract_lt_one x]⟩).2,
        ← X.isTransverse.apply_add_int (i := i) (z := ⌊x⌋) (by simp [hi]) (Int.fract x),
        Int.fract_add_floor]

variable {ψ : EuclideanSpace ℝ (Fin 2) → S.carrier} {U : Set S.carrier} {l : ℕ}
  {P : Fin l → S.carrier} (hψ : IsPlanarWindow S ψ)

include hψ

/-- In a crossing window a germ is one-sided for what lies outside the closed square. -/
lemma isSided_germPoint (hU : ψ '' modelSquare ⊆ U) (hE : HasShape ψ crossingPairShape E)
    {g : Fin 4}
    (hg : germPoint ψ g ∉ E.crossingPoints) :
    E.IsSided (U \ ψ '' closedSmallSquare) (germPoint ψ g) := by
  have hmem : germPoint ψ g ∈ E.image := hE.mem_image
    (crossingPairShape.axis_mem g (by norm_num) (by norm_num))
  obtain ⟨i, s, hsp, hs⟩ : ∃ i, ∃ s ∈ paramDomain (E.isArc i), E.curve i s = germPoint ψ g := by
    simpa [CurveDiagram.image, component] using hmem
  have hs' : s ∈ innerDomain (E.isArc i) := by
    rcases mem_innerDomain_or_eq_endParam hsp with h | ⟨hA, b, rfl⟩
    · exact h
    · exact absurd (hs ▸ (E.isTransverse.2.2.2.1 i hA b).1) (hψ.2.2 _).2.1
  set z : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => invFun ψ (E.curve i u) with hz
  set k : Fin 2 := axisIndex g
  have hzs : z s = (19 / 20 : ℝ) • axisDirection g := by
    rw [hz]; simp only; rw [hs, germPoint, leftInverse_invFun hψ.2.1]
  have hcont : ∀ᶠ u in 𝓝 s, E.curve i u ∈ ψ '' modelSquare ∧ ContinuousAt z u ∧
      u ∈ innerDomain (E.isArc i) := by
    have hopen : IsOpen (ψ '' modelSquare) := hψ.isOpenMap _ isOpen_modelSquare
    have hcs : ContinuousAt (E.curve i) s := (E.isTransverse.continuousOn i).continuousAt
      (mem_of_superset ((isOpen_innerDomain _).mem_nhds hs') (innerDomain_subset _))
    filter_upwards [hcs.eventually_mem (hopen.mem_nhds (hs ▸ mem_image_of_mem ψ fun j =>
      (axisDirection_mem_closedSmallSquare g j).trans_lt (by norm_num))),
      (isOpen_innerDomain _).mem_nhds hs'] with u hu hu'
    exact ⟨hu, (contDiffAt_coord hψ hu' (image_subset_range _ _ hu)).continuousAt, hu'⟩
  obtain ⟨N, hN, hinj⟩ := exists_injOn_nhds i hs'
  have hk : |z s k| = 19 / 20 := by
    rw [hzs, smul_axisDirection, axisPoint_apply_self, abs_signOf_mul]
    norm_num
  have hcz : ContinuousAt (fun u => z u k) s :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt).comp hcont.self_of_nhds.2.1
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.and ((hcz.abs.eventually
    (lt_mem_nhds (show (0 : ℝ) < |z s k| by rw [hk]; norm_num))).and hN))
  have hI : ∀ u ∈ Icc (s - δ / 2) (s + δ / 2), (E.curve i u ∈ ψ '' modelSquare ∧
      ContinuousAt z u ∧ u ∈ innerDomain (E.isArc i)) ∧ z u k ≠ 0 ∧ u ∈ N := fun u hu => by
    obtain ⟨a, b, c⟩ := hball (y := u) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
    exact ⟨a, abs_pos.1 b, c⟩
  -- on the interval the points lie on the axis of the germ
  have hax : ∀ u ∈ Icc (s - δ / 2) (s + δ / 2), ψ (z u) = E.curve i u ∧ z u ∈ modelSquare ∧
      ∀ j, j ≠ k → z u j = 0 := fun u hu => by
    obtain ⟨⟨⟨w, hw, hwu⟩, -, hin⟩, hne, -⟩ := hI u hu
    have hzu : z u = w := by rw [hz]; simp only; rw [← hwu, leftInverse_invFun hψ.2.1]
    obtain ⟨v, hv, hvu⟩ := hE.le ⟨apply_mem_image i (innerDomain_subset _ hin),
      ⟨w, hw, hwu⟩⟩
    obtain rfl : v = w := hψ.2.1 (hvu.trans hwu.symm)
    rw [hzu] at hne ⊢
    refine ⟨hwu, hw, fun j hj => ?_⟩
    rcases mul_eq_zero.1 hv.1 with e | e
    · revert hne hj; generalize k = k; intro hne hj
      fin_cases k <;> fin_cases j <;> first | exact e | exact absurd rfl hj | exact absurd e hne
    · revert hne hj; generalize k = k; intro hne hj
      fin_cases k <;> fin_cases j <;> first | exact e | exact absurd rfl hj | exact absurd e hne
  have hinj' : InjOn (fun u => z u k) (Icc (s - δ / 2) (s + δ / 2)) := fun u hu v hv e => by
    refine hinj (hI u hu).2.2 (hI v hv).2.2 ?_
    rw [← (hax u hu).1, ← (hax v hv).1]
    congr 1
    ext j
    by_cases hj : j = k
    · exact hj ▸ e
    · rw [(hax u hu).2.2 j hj, (hax v hv).2.2 j hj]
  have hconI : ContinuousOn (fun u => z u k) (Icc (s - δ / 2) (s + δ / 2)) := fun u hu =>
    (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt).comp
      (hI u hu).1.2.1).continuousWithinAt
  have hsI : s ∈ Icc (s - δ / 2) (s + δ / 2) := ⟨by linarith, by linarith⟩
  -- the sign of the coordinate is constant
  have hsign : ∀ u ∈ Icc (s - δ / 2) (s + δ / 2), 0 < z u k * z s k := fun u hu => by
    by_contra hneg
    have hzero : (0 : ℝ) ∈ uIcc (z u k) (z s k) := by
      rcases mul_nonpos_iff.1 (not_lt.1 hneg) with ⟨a, b⟩ | ⟨a, b⟩
      · exact mem_uIcc.2 (.inr ⟨b, a⟩)
      · exact mem_uIcc.2 (.inl ⟨a, b⟩)
    obtain ⟨v, hv, hv0⟩ := intermediate_value_uIcc
      (hconI.mono (uIcc_subset_Icc hu hsI)) hzero
    exact (hI v (uIcc_subset_Icc hu hsI hv)).2.1 hv0
  obtain ⟨d, hd, hmono⟩ : ∃ d : ℝ, d ≠ 0 ∧ ∀ u ∈ Icc (s - δ / 2) (s + δ / 2), u ≠ s →
      0 < (-|z u k| - -|z s k|) * (u - s) * d := by
    have hsm := hconI.strictMonoOn_of_injOn_Icc' (by linarith) hinj'
    have habs : ∀ u ∈ Icc (s - δ / 2) (s + δ / 2),
        -|z u k| - -|z s k| = (z s k - z u k) * (z s k / |z s k|) := fun u hu => by
      rcases lt_trichotomy (z s k) 0 with h | h | h
      · have := hsign u hu
        have hu0 : z u k < 0 := by nlinarith
        rw [abs_of_neg h, abs_of_neg hu0, div_neg, div_self h.ne]
        ring
      · rw [h, abs_zero] at hk; norm_num at hk
      · have := hsign u hu
        have hu0 : 0 < z u k := by nlinarith
        rw [abs_of_pos h, abs_of_pos hu0, div_self h.ne']
        ring
    have hs0 : z s k ≠ 0 := (hI s hsI).2.1
    rcases hsm with hm | hm
    · refine ⟨-(z s k / |z s k|), neg_ne_zero.2 (div_ne_zero hs0 (abs_ne_zero.2 hs0)),
        fun u hu hne => ?_⟩
      rw [habs u hu]
      have hsq := mul_self_pos.2 (div_ne_zero hs0 (abs_ne_zero.2 hs0))
      rcases hne.lt_or_gt with h | h
      · nlinarith [mul_pos (mul_pos (sub_pos.2 (hm hu hsI h)) (sub_pos.2 h)) hsq]
      · nlinarith [mul_pos (mul_pos (sub_pos.2 (hm hsI hu h)) (sub_pos.2 h)) hsq]
    · refine ⟨z s k / |z s k|, div_ne_zero hs0 (abs_ne_zero.2 hs0), fun u hu hne => ?_⟩
      rw [habs u hu]
      have hsq := mul_self_pos.2 (div_ne_zero hs0 (abs_ne_zero.2 hs0))
      rcases hne.lt_or_gt with h | h
      · nlinarith [mul_pos (mul_pos (sub_pos.2 (hm hu hsI h)) (sub_pos.2 h)) hsq]
      · nlinarith [mul_pos (mul_pos (sub_pos.2 (hm hsI hu h)) (sub_pos.2 h)) hsq]
  have hIn : Icc (s - δ / 2) (s + δ / 2) ∈ 𝓝[≠] s :=
    nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith))
  rw [← hs]
  refine isSided_of_sign (g := fun u => -|z u k|) hd hs' (hs.symm ▸ hg) ?_ ?_
  · filter_upwards [hIn, self_mem_nhdsWithin] with u hu hne using hmono u hu hne
  · filter_upwards [hIn] with u hu
    obtain ⟨hzu, hsq, hoff⟩ := hax u hu
    rw [hk, ← hzu, Set.mem_sdiff, hψ.2.1.mem_set_image, neg_lt_neg_iff]
    refine ⟨fun h => not_le.1 fun hle => h.2 fun j => ?_,
      fun h => ⟨hU (mem_image_of_mem ψ hsq), fun hc => (hc k).not_gt h⟩⟩
    by_cases hj : j = k
    · rwa [hj]
    · rw [hoff j hj, abs_zero]; norm_num

/-- Outside the closed square of a crossing window the boundary points and the germs are a
boundary. -/
lemma isBoundary_germPoints (hB : E.IsBoundary U P) (hU : range ψ ⊆ U)
    (hE : HasShape ψ crossingPairShape E) (hg : ∀ g, germPoint ψ g ∉ E.crossingPoints) :
    E.IsBoundary (U \ ψ '' closedSmallSquare) (Sum.elim P (germPoint ψ)) := by
  have hK : IsClosed (ψ '' closedSmallSquare) :=
    (isCompact_closedSmallSquare.image hψ.1.continuous).isClosed
  refine ⟨?_, hB.isOpen.sdiff hK, (closure_mono sdiff_subset).trans hB.closure_subset, ?_, ?_, ?_⟩
  · rintro (a | g) (b | h) e
    · exact congrArg _ (hB.injective e)
    · exact absurd (show P a ∈ U from (show P a = germPoint ψ h from e) ▸ hU (mem_range_self _))
        (hB.notMem a)
    · exact absurd (show P b ∈ U from (show germPoint ψ g = P b from e) ▸ hU (mem_range_self _))
        (hB.notMem b)
    · exact congrArg _ (smul_axisDirection_injective (by norm_num) (hψ.2.1 e))
  · rintro (a | g) h
    · exact hB.notMem a h.1
    · exact h.2 (mem_image_of_mem ψ (axisDirection_mem_closedSmallSquare g))
  · intro y hy hcl
    rcases hB.exit_mem y hy (closure_mono sdiff_subset hcl) with h | ⟨a, ha⟩
    · by_cases hy' : y ∈ ψ '' closedSmallSquare
      · obtain ⟨z, hz, rfl⟩ := hy'
        have hsq : z ∈ modelSquare := fun i => (hz i).trans_lt (by norm_num)
        obtain ⟨w, hw, hwz⟩ := hE.le ⟨hy, z, hsq, rfl⟩
        obtain rfl : w = z := hψ.2.1 hwz
        obtain ⟨g, rfl⟩ := exists_eq_axisDirection hw.1 hz fun hlt => by
          obtain ⟨y, hy1, hy2⟩ :=
            mem_closure_iff.1 hcl _ (isOpen_smallWindow hψ) ⟨w, hlt, rfl⟩
          obtain ⟨p, hp, rfl⟩ := hy1
          exact hy2.2 ⟨p, fun i => (hp i).le, rfl⟩
        exact .inr ⟨.inr g, rfl⟩
      · exact .inl ⟨h, hy'⟩
    · exact .inr ⟨.inl a, ha⟩
  · rintro (a | g)
    · have ha : P a ∉ ψ '' closedSmallSquare := fun ⟨z, _, hz⟩ =>
        hB.notMem a (hz ▸ hU (mem_range_self z))
      refine (hB.isSided a).congr_near ?_
      filter_upwards [hK.isOpen_compl.mem_nhds ha] with y hy
      exact ⟨fun h => h.1, fun h => ⟨h, hy⟩⟩
    · exact isSided_germPoint hψ ((image_subset_range _ _).trans hU) hE (hg g)

/-- **Joining.** With a shape in the window that pairs the germs by `σ`, the runs in `U` pair the
boundary points by the joined pairing, and the loops in `U` are those away from the window and
the joined loops. -/
theorem runs_joined (hB : E.IsBoundary U P) (hU : range ψ ⊆ U) {Q T : PairShape}
    (hEQ : HasShape ψ Q E) {σ : Fin 4 → Fin 4} (hσ : σ ∈ nearPairings)
    (hσT : ∀ m, σ (T.start m) = T.stop m) (hDT : HasShape ψ T D)
    (hdiff : D.image \ ψ '' modelSquare = E.image \ ψ '' modelSquare)
    (hgD : ∀ g, germPoint ψ g ∉ D.crossingPoints) {τ : Fin l ⊕ Fin 4 → Fin l ⊕ Fin 4}
    (hτ : Involutive τ) (hne : ∀ x, τ x ≠ x)
    (hrun : ∀ x, E.Runs (U \ ψ '' closedSmallSquare) (U \ ψ '' closedSmallSquare)
      (U \ ψ '' closedSmallSquare) (Sum.elim P (germPoint ψ) x)
      (Sum.elim P (germPoint ψ) (τ x))) :
    (∀ a, D.Runs U U U (P a) (P (joinedPairing τ σ a))) ∧
      D.loopsIn U = E.loopsIn (U \ ψ '' closedSmallSquare) + joinedLoops τ σ := by
  classical
  set V := U \ ψ '' closedSmallSquare
  set W := smallWindow ψ with hW
  set y := germPoint ψ
  have hVU : V ⊆ U := sdiff_subset
  have hWU : W ⊆ U := (image_subset_range _ _).trans hU
  have hyU : ∀ g, y g ∈ U := fun g => hU (mem_range_self _)
  have hWK : W ⊆ ψ '' closedSmallSquare :=
    image_mono fun p (hp : ∀ i, |p i| < 19 / 20) i => (hp i).le
  have hVW : Disjoint V W := disjoint_left.2 fun x hx hw => hx.2 (hWK hw)
  have hyV : ∀ g, y g ∉ V := fun g h =>
    h.2 (mem_image_of_mem ψ (axisDirection_mem_closedSmallSquare g))
  have hyW : ∀ g, y g ∉ W := fun g ⟨z, hz, e⟩ => by
    obtain rfl := hψ.2.1 e
    obtain ⟨i, hi⟩ := exists_abs_axisDirection_eq_one g
    have := hz i
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, hi] at this
    norm_num at this
  have hoff : ∀ {X Y : CurveDiagram S} {R R' : PairShape}, HasShape ψ R X → HasShape ψ R' Y →
      X.image \ ψ '' modelSquare = Y.image \ ψ '' modelSquare →
      ∀ x ∈ X.image, x ∉ W → x ∈ Y.image := fun {X Y R R'} hX hY he x hx hxW =>
    mem_image_of_notMem (ι := Unit) (Φ := fun _ => ψ) (T := fun _ => R) (T' := fun _ => R')
      (fun _ => hX) (fun _ => hY) (by simpa only [iUnion_const] using he) hx fun _ => hxW
  -- the segments outside the window and the paths in it
  have hseg : ∀ x, D.Runs V V V (Sum.elim P y x) (Sum.elim P y (τ x)) := fun x => by
    have hnW : ∀ x, Sum.elim P y x ∉ W := by
      rintro (a | g)
      exacts [fun h => hB.notMem a (hWU h), hyW g]
    refine (hrun x).transfer fun z hz hmem => hoff hEQ hDT hdiff.symm z hz ?_
    rcases hmem with rfl | rfl | h
    exacts [hnW _, hnW _, fun hw => hVW.le_bot ⟨h, hw⟩]
  have hend : ∀ m, piecePath ψ T m 0 = y (T.start m) ∧ piecePath ψ T m 1 = y (T.stop m) := fun m =>
    ⟨congrArg ψ (show T.piece m (pieceParam 0) = (19 / 20 : ℝ) • axisDirection (T.start m) by
        rw [T.piece_start m _ (by norm_num [pieceParam])]; norm_num [pieceParam]),
      congrArg ψ (show T.piece m (pieceParam 1) = (19 / 20 : ℝ) • axisDirection (T.stop m) by
        rw [T.piece_stop m _ (by norm_num [pieceParam])]; norm_num [pieceParam])⟩
  choose j v hv hmono hvl using exists_lift_piece (E := D) hψ hDT
  have hpass : ∀ g, D.Runs W W W (y g) (y (σ g)) := by
    have hm : ∀ m, D.Runs W W W (y (T.start m)) (y (T.stop m)) := fun m => by
      have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
      have hmaps : MapsTo (piecePath ψ T m) (uIoo 0 1) W := fun u hu => by
        rw [uIoo_of_lt zero_lt_one] at hu
        exact piecePath_mem_smallWindow ψ T m hu
      have hs := isSpan_of_lift (D := D) (i := j m) zero_ne_one (hI ▸ hv m) (hI ▸ hmono m)
        (hI ▸ hvl m) hmaps (eventually_mem_nhdsWithin.mono hmaps)
        (eventually_mem_nhdsWithin.mono hmaps)
      exact ⟨j m, v m 0, v m 1, hs, ((hvl m 0 (by simp)).2).trans (hend m).1,
        ((hvl m 1 (by simp)).2).trans (hend m).2⟩
    intro g
    obtain ⟨m, rfl | rfl⟩ := T.surjective g
    · rw [hσT]; exact hm m
    · rw [show σ (T.stop m) = T.start m by rw [← hσT, (nearPairings_spec σ hσ _).1]]
      exact (hm m).symm
  have hσne : ∀ g, σ g ≠ g := fun g => (nearPairings_spec σ hσ g).2
  have hσσ : ∀ g, σ (σ g) = g := fun g => (nearPairings_spec σ hσ g).1
  have segg : ∀ {g h}, τ (.inr g) = .inr h → D.Runs V V V (y g) (y h) := fun {g h} e => by
    simpa [e] using hseg (.inr g)
  -- the pairing
  refine ⟨fun a => ?_, ?_⟩
  · rcases e₁ : τ (.inl a) with b | g
    · simpa [joinedPairing, e₁] using (hseg (.inl a)).mono hVU hVU hVU |> fun h => by
        simpa [e₁] using h
    have h1 : D.Runs U U W (P a) (y (σ g)) :=
      (((hseg (.inl a)).mono hVU hVU subset_rfl) |> fun h => by simpa [e₁] using h : D.Runs U U V
        (P a) (y g)).trans ((hpass g).mono hWU subset_rfl subset_rfl) hVW (hgD g) (hyU g)
    rcases e₂ : τ (.inr (σ g)) with b | h
    · have h2 : D.Runs U V U (y (σ g)) (P b) := by
        simpa [e₂] using (hseg (.inr (σ g))).mono hVU subset_rfl hVU
      simpa [joinedPairing, e₁, e₂] using h1.trans h2 hVW.symm (hgD _) (hyU _)
    have h2 : D.Runs U U V (P a) (y h) := h1.trans ((segg e₂).mono hVU subset_rfl subset_rfl)
      hVW.symm (hgD _) (hyU _)
    have h3 : D.Runs U U W (P a) (y (σ h)) :=
      h2.trans ((hpass h).mono hWU subset_rfl subset_rfl) hVW (hgD _) (hyU _)
    rcases e₃ : τ (.inr (σ h)) with b | k
    · have h4 : D.Runs U V U (y (σ h)) (P b) := by
        simpa [e₃] using (hseg (.inr (σ h))).mono hVU subset_rfl hVU
      simpa [joinedPairing, e₁, e₂, e₃] using h3.trans h4 hVW.symm (hgD _) (hyU _)
    · exfalso
      have i1 : τ (.inr g) = .inl a := by rw [← e₁, hτ]
      have n1 : h ≠ g := fun e => by
        rw [e] at e₂; rw [eq_inr_of_eq hτ e₂] at i1; exact Sum.inr_ne_inl i1
      have n2 : h ≠ σ g := fun e => hne (.inr (σ g)) (by rw [e₂, e])
      have n3 : k ≠ g := fun e => by
        rw [e] at e₃; rw [eq_inr_of_eq hτ e₃] at i1; exact Sum.inr_ne_inl i1
      have n4 : k ≠ σ g := fun e => hσne h
        (Sum.inr_injective ((eq_inr_of_eq hτ (e ▸ e₃)).symm.trans e₂))
      have n5 : k ≠ σ h := fun e => hne (.inr (σ h)) (by rw [e₃, e])
      have n6 : k ≠ h := fun e => by
        have := (eq_inr_of_eq hτ (e ▸ e₃)).symm.trans (eq_inr_of_eq hτ e₂)
        exact n1 (by rw [← hσσ h, Sum.inr_injective this, hσσ])
      have m1 : σ h ≠ g := fun e => n2 (by rw [← e, hσσ])
      have m2 : σ h ≠ σ g := fun e => n1 (by rw [← hσσ h, e, hσσ])
      rcases eq_or_of_distinct (hσne g).symm (hσne h).symm n1 n2 m1 m2 k with r | r | r | r
      exacts [n3 r, n4 r, n6 r, n5 r]
  -- the curve through a germ
  have hplace : ∀ g, ∃ i, ∃ s ∈ innerDomain (D.isArc i), D.curve i s = y g := fun g => by
    obtain ⟨i, s, t, hs, e, -⟩ := hpass g
    exact ⟨i, s, hs.2.1 left_mem_uIcc, e⟩
  choose c s₀ hs₀ hc using hplace
  have hon : ∀ {X A B : Set S.carrier} {g : Fin 4} {q : S.carrier}, D.Runs X A B (y g) q →
      ∃ t ∈ innerDomain (D.isArc (c g)), D.curve (c g) t = q := fun {X A B g q} h => by
    obtain ⟨t, ht, e⟩ := h.exists_span (hgD g) (hs₀ g) (hc g)
    exact ⟨t, ht.2.1 right_mem_uIcc, e⟩
  have hsame : ∀ {X A B : Set S.carrier} {g h : Fin 4}, D.Runs X A B (y g) (y h) → c g = c h :=
    fun {X A B g h} hh => by
      obtain ⟨t, ht, e⟩ := hon hh
      exact (place_unique (hs₀ h) ht ((hc h).symm ▸ hgD h) ((hc h).trans e.symm)).1.symm
  have hout : ∀ {g a}, τ (.inr g) = .inl a → ¬∀ u, D.curve (c g) u ∈ U := fun {g a} e hin => by
    obtain ⟨t, -, ht⟩ := hon (show D.Runs V V V (y g) (P a) by simpa [e] using hseg (.inr g))
    exact hB.notMem a (ht ▸ hin t)
  have hloop : ∀ {X A B : Set S.carrier} {g : Fin 4}, D.Runs X A B (y g) (y g) →
      D.isArc (c g) = false ∧ ∀ u, D.curve (c g) u ∈ insert (y g) X := fun {X A B g} h => by
    obtain ⟨i, hA, ⟨r, hr⟩, hall⟩ := h.closed (hgD g)
    obtain ⟨rfl, -⟩ := place_unique (hs₀ g) (show r ∈ innerDomain (D.isArc i) by simp [hA,
      innerDomain]) ((hc g).symm ▸ hgD g) ((hc g).trans hr.symm)
    exact ⟨hA, hall⟩
  -- the loops away from the window
  have hfar : {i | D.isArc i = false ∧ ∀ u, D.curve i u ∈ V}.ncard = E.loopsIn V := by
    rw [loopsIn, ← (injOn_component_loops D V).ncard_image,
      ← (injOn_component_loops E V).ncard_image]
    exact congrArg Set.ncard (Subset.antisymm
      (component_loops_subset fun x hx hxV => hoff hDT hEQ hdiff x hx fun h => hVW.le_bot ⟨hxV, h⟩)
      (component_loops_subset fun x hx hxV =>
        hoff hEQ hDT hdiff.symm x hx fun h => hVW.le_bot ⟨hxV, h⟩))
  -- a loop in `U` lies away from the window or passes a germ
  have hmeet : ∀ i, D.isArc i = false → (∀ u, D.curve i u ∈ U) →
      (∀ u, D.curve i u ∈ V) ∨ ∃ g, c g = i := fun i hi hin => by
    refine or_iff_not_imp_left.2 fun hnV => ?_
    obtain ⟨u, hu⟩ := not_forall.1 hnV
    have hK : D.curve i u ∈ ψ '' closedSmallSquare := by
      by_contra h
      exact hu ⟨hin u, h⟩
    have hu' : u ∈ innerDomain (D.isArc i) := by simp [hi, innerDomain]
    obtain ⟨z, hz, hzu⟩ := hK
    by_cases hlt : ∀ k, |z k| < 19 / 20
    · obtain ⟨m, hm, -⟩ := exists_eq_lift hψ hDT hv hvl hu' ⟨z, hlt, hzu⟩
      refine ⟨T.start m, ?_⟩
      rw [← hm]
      exact (place_unique (hs₀ _) (hvl m 0 (by simp)).1 ((hc _).symm ▸ hgD _)
        ((hc _).trans (((hvl m 0 (by simp)).2).trans (hend m).1).symm)).1
    · obtain ⟨e, he⟩ : ∃ e, z = (19 / 20 : ℝ) • axisDirection e := by
        obtain ⟨w, hw, hwz⟩ := hDT.le ⟨apply_mem_image i (innerDomain_subset _ hu'),
          z, fun k => (hz k).trans_lt (by norm_num), hzu⟩
        obtain rfl : w = z := hψ.2.1 (hwz.trans hzu.symm)
        obtain ⟨m, ξ, -, hξ⟩ := T.exists_piece w hw
        obtain ⟨k, hk⟩ := not_forall.1 hlt
        obtain ⟨e, he, -, hξ'⟩ := T.exists_axisDirection (m := m) (σ := ξ) (i := k) (by
          rw [hξ]; linarith [not_lt.1 hk])
        refine ⟨e, ?_⟩
        rw [hξ] at he
        obtain ⟨q, hq⟩ := exists_abs_axisDirection_eq_one e
        have h1 := hz q
        rw [he, PiLp.smul_apply, smul_eq_mul, abs_mul, hq, abs_abs, mul_one] at h1
        have h2 := not_lt.1 hk
        rw [he, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_abs] at h2
        have h3 := mul_le_of_le_one_right (abs_nonneg ξ) (abs_axisDirection_apply_le e k)
        rw [he, show |ξ| = 19 / 20 by linarith]
      refine ⟨e, ?_⟩
      exact (place_unique (hs₀ e) hu' ((hc e).symm ▸ hgD e)
        ((hc e).trans (by rw [← hzu, he]; rfl))).1
  set G : Finset (Fin D.numCurves) :=
    (Finset.univ.image c).filter fun i => D.isArc i = false ∧ ∀ u, D.curve i u ∈ U
  have hcount : D.loopsIn U = E.loopsIn V + G.card := by
    rw [← hfar, ← ncard_coe_finset, loopsIn, ← ncard_union_eq]
    · congr 1
      ext i
      simp only [mem_ofPred_eq, mem_union, Finset.coe_filter, Finset.mem_image, Finset.mem_univ,
        true_and, G]
      constructor
      · rintro ⟨h1, h2⟩
        exact (hmeet i h1 h2).imp (fun h => ⟨h1, h⟩) fun h => ⟨h, h1, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨-, h⟩)
        exacts [⟨h1, fun u => (h2 u).1⟩, h]
    · refine disjoint_left.2 fun i hi hi' => ?_
      simp only [Finset.coe_filter, Finset.mem_image, Finset.mem_univ, true_and, G,
        mem_ofPred_eq] at hi hi'
      obtain ⟨⟨g, rfl⟩, -⟩ := hi'
      exact hyV g (hc g ▸ hi.2 _)
  rw [hcount]
  congr 1
  -- the loops through the germs
  have hσc : ∀ g, c g = c (σ g) := fun g => hsame (hpass g)
  have hpair : ∀ {g}, τ (.inr g) = .inr (σ g) →
      D.isArc (c g) = false ∧ (∀ u, D.curve (c g) u ∈ U) ∧
        ∀ h, h ≠ g → h ≠ σ g → c h ≠ c g := fun {g} e => by
    have h1 : D.Runs (insert (y (σ g)) (V ∪ W)) W V (y g) (y g) :=
      ((hpass g).mono (subset_union_right.trans (subset_insert _ _)) subset_rfl subset_rfl).trans
        ((segg e).symm.mono (subset_union_left.trans (subset_insert _ _)) subset_rfl subset_rfl)
        hVW.symm (hgD _) (mem_insert _ _)
    obtain ⟨hA, hall⟩ := hloop h1
    refine ⟨hA, fun u => ?_, fun h hg hsg hh => ?_⟩
    · rcases hall u with r | r | r | r
      exacts [r ▸ hyU g, r ▸ hyU _, hVU r, hWU r]
    · have hin : ∀ u, D.curve (c h) u ∈ insert (y g) (insert (y (σ g)) (V ∪ W)) := hh ▸ hall
      have := hc h ▸ hin (s₀ h)
      rcases this with r | r | r | r
      · exact hg (smul_axisDirection_injective (by norm_num) (hψ.2.1 r))
      · exact hsg (smul_axisDirection_injective (by norm_num) (hψ.2.1 r))
      · exact hyV h r
      · exact hyW h r
  rcases germs_cases hτ hne with h | h | ⟨g₀, h₀, p, q, hgh, ⟨a, hp⟩, ⟨b, hq⟩, n₁, n₂, n₃, n₄,
    n₅, n₆⟩
  · choose e he using h
    have hG : G = ∅ := Finset.filter_eq_empty_iff.2 fun i hi => by
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hi
      exact fun h => hout (he g) h.2
    simp [hG, joinedLoops, he]
  · choose f hf using h
    have hff : ∀ g, f (f g) = g := fun g =>
      Sum.inr_injective ((hf _).symm.trans (eq_inr_of_eq hτ (hf g)))
    have hfne : ∀ g, f g ≠ g := fun g e => hne (.inr g) (by rw [hf, e])
    by_cases hfσ : ∀ g, f g = σ g
    · have hGc : G = Finset.univ.image c := Finset.filter_eq_self.2 fun i hi => by
        obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hi
        exact ⟨(hpair (by rw [hf, hfσ])).1, (hpair (by rw [hf, hfσ])).2.1⟩
      obtain ⟨h, h0, h1⟩ : ∃ h, h ≠ 0 ∧ h ≠ σ 0 := by
        generalize σ 0 = x; revert x; decide
      have hne' : c h ≠ c 0 := (hpair (by rw [hf, hfσ])).2.2 h h0 h1
      have himg : Finset.univ.image c = {c 0, c h} := by
        ext i
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun ⟨g, e⟩ => ?_, ?_⟩
        · subst e
          rcases eq_or_of_distinct (hσne 0).symm (hσne h).symm h0 h1
            (fun e => h1 (by rw [← e, hσσ])) (fun e => h0 (by rw [← hσσ h, e, hσσ])) g
            with r | r | r | r <;> subst r
          exacts [.inl rfl, .inl (hσc 0).symm, .inr rfl, .inr (hσc h).symm]
        · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
      rw [hGc, himg, Finset.card_pair hne'.symm, joinedLoops, if_neg fun h => (h 0).2 (by
        rw [hf, hfσ]), Finset.filter_true_of_mem fun g _ => by rw [hf, hfσ]]
      simp
    · obtain ⟨hall, hcyc, huniv⟩ := nearPairings_ne
        (PlanarMatching.mem_nearPairings fun g => ⟨hff g, hfne g⟩) hσ fun e => hfσ (congrFun e)
      have hfc : ∀ g, c g = c (f g) := fun g => hsame (segg (hf g))
      have hconst : ∀ g, c g = c 0 := fun g => by
        rcases huniv g with r | r | r | r <;> subst r
        exacts [rfl, (hσc 0).symm, (hfc 0).symm, (hσc _).symm.trans (hfc 0).symm]
      have hin : D.isArc (c 0) = false ∧ ∀ u, D.curve (c 0) u ∈ U := by
        have p1 : D.Runs U W V (y 0) (y (f (σ 0))) :=
          ((hpass 0).mono hWU subset_rfl subset_rfl).trans
            ((segg (hf (σ 0))).mono hVU subset_rfl subset_rfl) hVW.symm (hgD _) (hyU _)
        have p2 : D.Runs U W V (y 0) (y 0) := by
          have := (p1.trans ((hpass _).mono hWU subset_rfl subset_rfl) hVW (hgD _) (hyU _)).trans
            ((segg (hf (σ (f (σ 0))))).mono hVU subset_rfl subset_rfl) hVW.symm (hgD _) (hyU _)
          rwa [hcyc] at this
        obtain ⟨hA, hin⟩ := hloop p2
        exact ⟨hA, fun u => (hin u).elim (fun r => r ▸ hyU 0) id⟩
      have hG : G = {c 0} := by
        ext i
        simp only [G, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        exact ⟨fun ⟨⟨g, e⟩, _⟩ => e ▸ hconst g, fun e => e ▸ ⟨⟨0, rfl⟩, hin⟩⟩
      rw [hG, Finset.card_singleton, joinedLoops, if_pos fun g => ⟨by simp [hf], by
        simpa [hf] using hall g⟩, Finset.filter_false_of_mem fun g _ => by simpa [hf] using hall g]
      simp
  · have hgh' := eq_inr_of_eq hτ hgh
    have hif : ¬∀ g, (τ (.inr g)).isRight ∧ τ (.inr g) ≠ .inr (σ g) := fun h => by
      simpa [hp] using (h p).1
    rw [joinedLoops, if_neg hif, add_zero]
    have hno : ∀ g, g = p ∨ g = q ∨ σ g = p ∨ σ g = q → ¬∀ u, D.curve (c g) u ∈ U := by
      rintro g (rfl | rfl | r | r)
      · exact hout hp
      · exact hout hq
      · rw [hσc g, r]; exact hout hp
      · rw [hσc g, r]; exact hout hq
    by_cases hσg : σ g₀ = h₀
    · have hσh : σ h₀ = g₀ := by rw [← hσg, hσσ]
      obtain ⟨hA, hin, -⟩ := hpair (g := g₀) (by rw [hgh, hσg])
      have hG : G = {c g₀} := by
        ext i
        simp only [G, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        refine ⟨fun ⟨⟨g, e⟩, hi⟩ => ?_, fun e => e ▸ ⟨⟨g₀, rfl⟩, hA, hin⟩⟩
        subst e
        rcases eq_or_of_distinct n₁ n₂ n₃ n₄ n₅ n₆ g with r | r | r | r
        · rw [r]
        · rw [r, ← hσg, ← hσc]
        · exact absurd hi.2 (hno g (.inl r))
        · exact absurd hi.2 (hno g (.inr (.inl r)))
      rw [hG, Finset.card_singleton, show (Finset.univ.filter fun g => τ (.inr g) = .inr (σ g)) =
        {g₀, h₀} from ?_, Finset.card_pair n₁]
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hx => ?_, ?_⟩
      · rcases eq_or_of_distinct n₁ n₂ n₃ n₄ n₅ n₆ x with r | r | r | r
        exacts [.inl r, .inr r, by simp [r, hp] at hx, by simp [r, hq] at hx]
      · rintro (rfl | rfl)
        · rw [hgh, hσg]
        · rw [hgh', hσh]
    · have hG : G = ∅ := Finset.filter_eq_empty_iff.2 fun i hi h => by
        obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hi
        refine hno g ?_ h.2
        rcases eq_or_of_distinct n₁ n₂ n₃ n₄ n₅ n₆ g with r | r | r | r
        · rcases eq_or_of_distinct n₁ n₂ n₃ n₄ n₅ n₆ (σ g) with r' | r' | r' | r'
          exacts [absurd (r'.trans r.symm) (hσne g), absurd (r ▸ r') hσg, .inr (.inr (.inl r')),
            .inr (.inr (.inr r'))]
        · rcases eq_or_of_distinct n₁ n₂ n₃ n₄ n₅ n₆ (σ g) with r' | r' | r' | r'
          exacts [absurd (by rw [← r', hσσ, r]) hσg, absurd (r'.trans r.symm) (hσne g),
            .inr (.inr (.inl r')), .inr (.inr (.inr r'))]
        exacts [.inl r, .inr (.inl r)]
      rw [hG, Finset.card_empty, show (Finset.univ.filter fun g => τ (.inr g) = .inr (σ g)) = ∅
        from Finset.filter_eq_empty_iff.2 fun x _ hx => ?_, Finset.card_empty]
      rcases eq_or_of_distinct n₁ n₂ n₃ n₄ n₅ n₆ x with r | r | r | r <;> rw [r] at hx
      · exact hσg (Sum.inr_injective (hgh.symm.trans hx)).symm
      · exact hσg (by rw [Sum.inr_injective (hgh'.symm.trans hx), hσσ])
      · simp [hp] at hx
      · simp [hq] at hx

omit hψ in
/-- **Resolution step.** At a crossing in `U` a diagram is the sum of two diagrams with the same
points off a neighbourhood, and the runs and loops of the three come from one far pairing by
joining. -/
theorem exists_resolution_step (hB : E.IsBoundary U P) {x : S.carrier}
    (hx : x ∈ E.crossingPoints) {N : Set S.carrier} (hN : N ∈ 𝓝 x) (hNU : N ⊆ U) :
    ∃ (F : (Fin 4 → Fin 4) → CurveDiagram S) (τ : Fin l ⊕ Fin 4 → Fin l ⊕ Fin 4) (L₀ : ℕ),
      Involutive τ ∧ (∀ y, τ y ≠ y) ∧ F ![2, 3, 0, 1] = E ∧
      ClassicalSkeinAlgebra.mk E = ClassicalSkeinAlgebra.mk (F ![1, 0, 3, 2]) +
        ClassicalSkeinAlgebra.mk (F ![3, 2, 1, 0]) ∧
      (∀ σ ∈ nearPairings, σ ≠ ![2, 3, 0, 1] →
        (F σ).crossingPoints = E.crossingPoints \ {x}) ∧
      ∀ σ ∈ nearPairings, (F σ).IsBoundary U P ∧ (F σ).image \ N = E.image \ N ∧
        (∀ a, (F σ).Runs U U U (P a) (P (joinedPairing τ σ a))) ∧
        (F σ).loopsIn U = L₀ + joinedLoops τ σ := by
  classical
  have hS : CrossingCalculus S := crossingCalculus S
  have hfree : (E.crossingPoints \ {x})ᶜ ∈ 𝓝 x :=
    ((finite_crossingPoints E).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨ψ, DA, DB, hres, hψx, hψN⟩ := hS.exists_resolution_at hx (inter_mem hN hfree)
  have hψ : IsPlanarWindow S ψ := hres.1
  have hrange : range ψ ⊆ N := hψN.trans inter_subset_left
  have hU : range ψ ⊆ U := hrange.trans hNU
  have hgne : ∀ g, germPoint ψ g ∉ E.crossingPoints := fun g h => by
    refine (hψN (mem_range_self ((19 / 20 : ℝ) • axisDirection g))).2 ⟨h, fun e => ?_⟩
    have h0 := hψ.2.1 (show ψ _ = ψ 0 from (e : _ = x).trans hψx.symm)
    obtain ⟨i, hi⟩ := exists_abs_axisDirection_eq_one g
    have := congrArg (fun v => |v i|) h0
    simp [abs_mul, hi] at this
  have hX : HasShape ψ crossingPairShape E := hres.2.1
  have hA : HasShape ψ smoothingPairShapeA DA := by
    rw [HasShape, shape_smoothingPairShapeA]; exact hres.2.2.1
  have hB' : HasShape ψ smoothingPairShapeB DB := by
    rw [HasShape, shape_smoothingPairShapeB]; exact hres.2.2.2.1
  obtain ⟨hcA, hcB⟩ := hS.crossingPoints_resolution hres (hψx.symm ▸ hx)
  rw [hψx] at hcA hcB
  obtain ⟨τ, hτ, hne, hrun⟩ :=
    (isBoundary_germPoints hψ hB hU hX hgne).exists_pairing
  -- each of the three diagrams
  have key : ∀ (D : CurveDiagram S) (T : PairShape) (σ : Fin 4 → Fin 4), σ ∈ nearPairings →
      (∀ m, σ (T.start m) = T.stop m) → HasShape ψ T D →
      D.image \ ψ '' modelSquare = E.image \ ψ '' modelSquare →
      D.crossingPoints ⊆ E.crossingPoints →
      D.IsBoundary U P ∧ D.image \ N = E.image \ N ∧
        (∀ a, D.Runs U U U (P a) (P (joinedPairing τ σ a))) ∧
        D.loopsIn U = E.loopsIn (U \ ψ '' closedSmallSquare) + joinedLoops τ σ := by
    intro D T σ hσ hσT hT hdiff hcr
    obtain ⟨hr, hl⟩ := runs_joined hψ hB hU hX hσ hσT hT hdiff (fun g h => hgne g (hcr h)) hτ hne
      hrun
    have hsq : ψ '' modelSquare ⊆ N := (image_subset_range _ _).trans hrange
    have himg : ∀ y, y ∉ N → (y ∈ D.image ↔ y ∈ E.image) := fun y hy =>
      ⟨fun h => (hdiff.le ⟨h, fun h' => hy (hsq h')⟩).1,
        fun h => (hdiff.ge ⟨h, fun h' => hy (hsq h')⟩).1⟩
    have hPN : ∀ a, P a ∉ range ψ := fun a h => hB.notMem a (hU h)
    refine ⟨⟨hB.injective, hB.isOpen, hB.closure_subset, hB.notMem, fun y hy hcl => ?_,
      fun a => ?_⟩, ?_, hr, hl⟩
    · by_cases hyU : y ∈ U
      · exact .inl hyU
      · exact hB.exit_mem y ((himg y fun h => hyU (hNU h)).1 hy) hcl
    · have hK : IsClosed (ψ '' closedSmallSquare) :=
        (isCompact_closedSmallSquare.image hψ.1.continuous).isClosed
      refine (hB.isSided a).transfer (fun h => (hB.isSided a).1 (hcr h))
        (hK.isOpen_compl.mem_nhds fun ⟨z, _, hz⟩ => hPN a ⟨z, hz⟩) fun y hy hyK => ?_
      refine mem_image_of_notMem (ι := Unit) (Φ := fun _ => ψ) (T := fun _ => crossingPairShape)
        (T' := fun _ => T) (fun _ => hX) (fun _ => hT)
        (by simpa only [iUnion_const] using hdiff.symm) hy fun _ h => hyK ?_
      obtain ⟨p, hp, rfl⟩ := h
      exact ⟨p, fun i => (hp i).le, rfl⟩
    · ext y
      exact ⟨fun h => ⟨(himg y h.2).1 h.1, h.2⟩, fun h => ⟨(himg y h.2).2 h.1, h.2⟩⟩
  have e1 : (![1, 0, 3, 2] : Fin 4 → Fin 4) ≠ ![2, 3, 0, 1] := by decide
  have e2 : (![3, 2, 1, 0] : Fin 4 → Fin 4) ≠ ![2, 3, 0, 1] := by decide
  have e3 : (![3, 2, 1, 0] : Fin 4 → Fin 4) ≠ ![1, 0, 3, 2] := by decide
  let F : (Fin 4 → Fin 4) → CurveDiagram S := fun σ =>
    if σ = ![2, 3, 0, 1] then E else if σ = ![1, 0, 3, 2] then DB else DA
  refine ⟨F, τ, E.loopsIn (U \ ψ '' closedSmallSquare), hτ, hne, if_pos rfl, ?_, ?_, ?_⟩
  · simp only [F, if_neg e1, if_neg e2, if_neg e3, if_pos]
    rw [ClassicalSkeinAlgebra.mk_eq_of_isResolution hres, add_comm]
  · intro σ hσ hσX
    simp only [F, if_neg hσX]
    split
    exacts [hcB, hcA]
  · intro σ hσ
    simp only [nearPairings, Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl
    · rw [show F ![2, 3, 0, 1] = E from if_pos rfl]
      exact key E crossingPairShape ![2, 3, 0, 1] (by decide) (by
        intro m; fin_cases m <;> rfl) hX rfl subset_rfl
    · simp only [F, if_neg e1, if_true]
      exact key DB smoothingPairShapeB ![1, 0, 3, 2] (by decide)
        (by intro m; fin_cases m <;> rfl) hB'
        hres.2.2.2.2.2 (hcB.le.trans sdiff_subset)
    · simp only [F, if_neg e2, if_neg e3]
      exact key DA smoothingPairShapeA ![3, 2, 1, 0] (by decide)
        (by intro m; fin_cases m <;> rfl) hA
        hres.2.2.2.2.1 (hcA.le.trans sdiff_subset)

end CurveDiagram

end Canon.MarkedSurface
