/-
Near the end of the squeeze there are no other crossings.
-/
import Canon.Trisection.Proofs.Evaluation.DotCrossings

/-!
# All crossings near the end of the squeeze

Coincidences of shadows depend continuously on the rest of the squeeze.  At its end they are
pairs of points on the arcs, so near it each lies on the branch of such a pair, up to whole
periods.

## Main results

* `HandleCalculus.IsArcPoints.eventually_complete_pair`: for two strands.
* `HandleCalculus.IsArcPoints.eventually_complete_dot`: for a strand and a circle.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology Real

namespace HandleCalculus

namespace IsPlumbed

variable {n : ℕ} {P : PlumbingCharts n} {M : Canon.Link} (h : IsPlumbed P M)
include h

/-- A point below with second coordinate zero is on the arc of the first colour. -/
theorem mem_alphaArc {j : Fin M.numComponents} {t : ℝ} {i : Fin n}
    (hi : M.curve j t ∈ P.over i 2) (hl : M.curve j t 2 < P.level i)
    (h0 : (P.coord i (M.curve j t)).2 = 0) : M.curve j t ∈ P.alphaArc i := by
  have hx := h.below_strip i j t hi hl (by rw [h0, abs_zero]; norm_num)
  exact ⟨⟨_, PlumbingCharts.mem_closedSquare_iff.2 ⟨hx.le, by rw [h0, abs_zero]; norm_num⟩,
    (P.coord_mem (by norm_num) hi).2⟩, h0, hl⟩

/-- A point above with first coordinate zero is on the arc of the second colour. -/
theorem mem_betaArc {j : Fin M.numComponents} {t : ℝ} {i : Fin n}
    (hi : M.curve j t ∈ P.over i 2) (hl : P.level i < M.curve j t 2)
    (h0 : (P.coord i (M.curve j t)).1 = 0) : M.curve j t ∈ P.betaArc i := by
  have hx := h.above_strip i j t hi hl (by rw [h0, abs_zero]; norm_num)
  exact ⟨⟨_, PlumbingCharts.mem_closedSquare_iff.2 ⟨by rw [h0, abs_zero]; norm_num, hx.le⟩,
    (P.coord_mem (by norm_num) hi).2⟩, h0, hl⟩

end IsPlumbed

namespace IsArcPoints

variable {n : ℕ} {P : PlumbingCharts n} {M : Canon.Link} {A B : Type*}
  {pa : A → Fin M.numComponents × ℝ} {ha : A → Fin n}
  {pb : B → Fin M.numComponents × ℝ} {hb : B → Fin n}
  (h : IsArcPoints P M pa ha pb hb)
include h

/-- The handle of a point below is that of every arc it lies on. -/
theorem belowHandle_eq {a : A} {i : Fin n}
    (hi : M.curve (pa a).1 (pa a).2 ∈ P.over i 2) : ha a = i := by
  by_contra hc
  exact disjoint_left.1 (P.disjoint hc) (h.below_spec a).1 hi

/-- The handle of a point above is that of every arc it lies on. -/
theorem aboveHandle_eq {b : B} {i : Fin n}
    (hi : M.curve (pb b).1 (pb b).2 ∈ P.over i 2) : hb b = i := by
  by_contra hc
  exact disjoint_left.1 (P.disjoint hc) (h.above_spec b).1 hi

/-- Near the end of the squeeze two strands of one handle, one on either side of the level, meet
only on the branches of their pairs. -/
theorem eventually_complete_pair (φ : A → B → ℝ → ℝ × ℝ)
    (hφ : ∀ a b, ha a = hb b → ∀ᶠ w in 𝓝 ((0 : ℝ), (pa a).2, (pb b).2),
      pairEquation P M pa ha pb hb a b w = 0 → φ a b w.1 = w.2)
    (i : Fin n) (j j' : Fin M.numComponents) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ t s : ℝ, M.curve j t ∈ P.over i 2 → M.curve j' s ∈ P.over i 2 →
      M.curve j t 2 < P.level i → P.level i < M.curve j' s 2 →
      shadowPoint (P.squeeze (1 - e) (M.curve j t)) =
        shadowPoint (P.squeeze (1 - e) (M.curve j' s)) →
      ∃ a b, ha a = i ∧ hb b = i ∧ (pa a).1 = j ∧ (pb b).1 = j' ∧
        ∃ z z' : ℤ, t = (φ a b e).1 + z ∧ s = (φ a b e).2 + z' := by
  let Good : ℝ → ℝ × ℝ → Prop := fun e w =>
    M.curve j w.1 ∈ P.over i 2 → M.curve j' w.2 ∈ P.over i 2 →
      M.curve j w.1 2 < P.level i → P.level i < M.curve j' w.2 2 →
      |(P.coord i (M.curve j w.1)).2| ≤ 1 → |(P.coord i (M.curve j' w.2)).1| ≤ 1 →
      (P.coord i (M.curve j w.1)).2 = e * (P.coord i (M.curve j' w.2)).2 →
      (P.coord i (M.curve j' w.2)).1 = e * (P.coord i (M.curve j w.1)).1 →
      ∃ a b, ha a = i ∧ hb b = i ∧ (pa a).1 = j ∧ (pb b).1 = j' ∧
        ∃ z z' : ℤ, w.1 = (φ a b e).1 + z ∧ w.2 = (φ a b e).2 + z'
  have hcurve : ∀ j, Continuous fun t => (M.shadow j t, M.curve j t 2) := fun j =>
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp (M.smooth j).continuous).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp (M.smooth j).continuous)).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (M.smooth j).continuous)
  have hloc : ∀ p : ℝ × ℝ, ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 (0, p), Good w.1 w.2 := by
    intro p
    have hcont1 : Continuous fun w : ℝ × ℝ × ℝ => (M.shadow j w.2.1, M.curve j w.2.1 2) :=
      (hcurve j).comp (continuous_fst.comp continuous_snd)
    have hcont2 : Continuous fun w : ℝ × ℝ × ℝ => (M.shadow j' w.2.2, M.curve j' w.2.2 2) :=
      (hcurve j').comp (continuous_snd.comp continuous_snd)
    by_cases h1 : M.curve j p.1 ∈ P.over i 2
    swap
    · filter_upwards [(hcont1.fst.continuousAt (x := ((0 : ℝ), p))).eventually
        ((P.isCompact_image i 2).isClosed.isOpen_compl.mem_nhds h1)] with w hw h' using
        absurd h' hw
    by_cases h2 : M.curve j' p.2 ∈ P.over i 2
    swap
    · filter_upwards [(hcont2.fst.continuousAt (x := ((0 : ℝ), p))).eventually
        ((P.isCompact_image i 2).isClosed.isOpen_compl.mem_nhds h2)] with w hw _ h' using
        absurd h' hw
    rcases (h.isPlumbed.level_ne i j p.1 h1).lt_or_gt with l1 | l1
    swap
    · filter_upwards [(hcont1.snd.continuousAt (x := ((0 : ℝ), p))).eventually
        (eventually_gt_nhds l1)] with w hw _ _ h' using absurd h' (not_lt.2 hw.le)
    rcases (h.isPlumbed.level_ne i j' p.2 h2).lt_or_gt with l2 | l2
    · filter_upwards [(hcont2.snd.continuousAt (x := ((0 : ℝ), p))).eventually
        (eventually_lt_nhds l2)] with w hw _ _ _ h' using absurd h' (not_lt.2 hw.le)
    have cA : ContinuousAt (fun w : ℝ × ℝ × ℝ => P.coord i (M.curve j w.2.1)) (0, p) :=
      ContinuousAt.comp (g := fun t => P.coord i (M.curve j t)) (x := ((0 : ℝ), p))
        (IsPlumbed.contDiffAt_coord h1).continuousAt
        (continuous_fst.comp continuous_snd).continuousAt
    have cB : ContinuousAt (fun w : ℝ × ℝ × ℝ => P.coord i (M.curve j' w.2.2)) (0, p) :=
      ContinuousAt.comp (g := fun t => P.coord i (M.curve j' t)) (x := ((0 : ℝ), p))
        (IsPlumbed.contDiffAt_coord h2).continuousAt
        (continuous_snd.comp continuous_snd).continuousAt
    by_cases h0 : (P.coord i (M.curve j p.1)).2 = 0 ∧ (P.coord i (M.curve j' p.2)).1 = 0
    swap
    · have hE : ContinuousAt (fun w : ℝ × ℝ × ℝ =>
          ((P.coord i (M.curve j w.2.1)).2 - w.1 * (P.coord i (M.curve j' w.2.2)).2,
            (P.coord i (M.curve j' w.2.2)).1 - w.1 * (P.coord i (M.curve j w.2.1)).1)) (0, p) :=
        (cA.snd.sub (continuousAt_fst.mul cB.snd)).prodMk
          (cB.fst.sub (continuousAt_fst.mul cA.fst))
      filter_upwards [hE.eventually_ne (y := 0) (by simpa [Prod.ext_iff] using h0)] with w hw
      intro _ _ _ _ _ _ e1 e2
      exact absurd (Prod.ext (sub_eq_zero.2 e1) (sub_eq_zero.2 e2)) hw
    obtain ⟨a, haj, z, hz⟩ := h.exists_below j p.1 i (h.isPlumbed.mem_alphaArc h1 l1 h0.1)
    obtain ⟨b, hbj, z', hz'⟩ := h.exists_above j' p.2 i (h.isPlumbed.mem_betaArc h2 l2 h0.2)
    have hshift : ∀ j (x : ℝ) (z : ℤ), M.curve j (x + z) = M.curve j x := fun j x z => by
      simpa using (M.periodic j).int_mul z x
    have hai : ha a = i := h.belowHandle_eq (by rw [haj, ← hshift j _ z, ← hz]; exact h1)
    have hbi : hb b = i := h.aboveHandle_eq (by rw [hbj, ← hshift j' _ z', ← hz']; exact h2)
    have hsub : Tendsto (fun w : ℝ × ℝ × ℝ => (w.1, w.2.1 - z, w.2.2 - z'))
        (𝓝 (0, p)) (𝓝 (0, (pa a).2, (pb b).2)) := by
      refine (continuous_fst.prodMk (((continuous_fst.comp continuous_snd).sub
        continuous_const).prodMk ((continuous_snd.comp continuous_snd).sub
          continuous_const))).tendsto' _ _ ?_
      simp [hz, hz']
    filter_upwards [hsub.eventually (hφ a b (hai.trans hbi.symm))] with w hw
    intro _ _ _ _ _ _ e1 e2
    refine ⟨a, b, hai, hbi, haj, hbj, z, z', ?_⟩
    have hA : belowCoord P M pa ha a (w.2.1 - z) = P.coord i (M.curve j w.2.1) := by
      rw [belowCoord, hai, haj, ← hshift j (w.2.1 - z) z, sub_add_cancel]
    have hB : aboveCoord P M pb hb b (w.2.2 - z') = P.coord i (M.curve j' w.2.2) := by
      rw [aboveCoord, hbi, hbj, ← hshift j' (w.2.2 - z') z', sub_add_cancel]
    rw [hw (by simp [pairEquation, hA, hB, ← e1, ← e2])]
    simp
  have hK := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    |>.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (P := Good) fun p _ => hloc p
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hK, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds one_pos)]
    with e he (he0 : 0 < e) he1 t s ht hs hlt hls heq
  have hu : 1 - e ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨hv, hw, e1, e2⟩ := (h.isPlumbed.shadow_squeeze_eq_iff hu ht hs hlt hls).1 heq
  rw [sub_sub_cancel] at e1 e2
  have hfr : ∀ (j : Fin M.numComponents) (x : ℝ), M.curve j (Int.fract x) = M.curve j x :=
    fun j x => by
      rw [Int.fract]
      simpa using (M.periodic j).sub_int_mul_eq (n := ⌊x⌋) (x := x)
  obtain ⟨a, b, r1, r2, r3, r4, z, z', r5, r6⟩ := he (Int.fract t, Int.fract s)
    ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    (by rwa [hfr]) (by rwa [hfr]) (by rwa [hfr]) (by rwa [hfr]) (by rwa [hfr]) (by rwa [hfr])
    (by rwa [hfr, hfr]) (by rwa [hfr, hfr])
  refine ⟨a, b, r1, r2, r3, r4, z + ⌊t⌋, z' + ⌊s⌋, ?_, ?_⟩
  · push_cast
    linarith [Int.fract_add_floor t, show Int.fract t = _ from r5]
  · push_cast
    linarith [Int.fract_add_floor s, show Int.fract s = _ from r6]

/-- Near the end of the squeeze a strand below meets the circle of a dot only on the branches of
the points below and the places of the circle at their offsets. -/
theorem eventually_complete_dot (θ₀ : A → Bool → ℝ) (φ : A → Bool → ℝ → ℝ × ℝ)
    (hφ : ∀ a o, ∀ᶠ w in 𝓝 ((0 : ℝ), (pa a).2, θ₀ a o),
      dotEquation P M pa ha a w = 0 → φ a o w.1 = w.2)
    (hθ : ∀ a θ, dotOffset (2 * π * θ) = (belowCoord P M pa ha a (pa a).2).1 →
      ∃ o, ∃ z : ℤ, θ = θ₀ a o + z)
    (i : Fin n) (j : Fin M.numComponents) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ t θ : ℝ, M.curve j t ∈ P.over i 2 →
      M.curve j t 2 < P.level i →
      shadowPoint (P.squeeze (1 - e) (M.curve j t)) = shadowPoint (P.dot (1 - e) i θ) →
      ∃ a o, ha a = i ∧ (pa a).1 = j ∧
        ∃ z z' : ℤ, t = (φ a o e).1 + z ∧ θ = (φ a o e).2 + z' := by
  let Good : ℝ → ℝ × ℝ → Prop := fun e w =>
    M.curve j w.1 ∈ P.over i 2 → M.curve j w.1 2 < P.level i →
      |(P.coord i (M.curve j w.1)).2| ≤ 1 →
      (P.coord i (M.curve j w.1)).2 = (dotShape (1 - e) w.2).2 →
      (P.coord i (M.curve j w.1)).1 = dotOffset (2 * π * w.2) →
      ∃ a o, ha a = i ∧ (pa a).1 = j ∧
        ∃ z z' : ℤ, w.1 = (φ a o e).1 + z ∧ w.2 = (φ a o e).2 + z'
  have hcurve : Continuous fun t => (M.shadow j t, M.curve j t 2) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp (M.smooth j).continuous).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp (M.smooth j).continuous)).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (M.smooth j).continuous)
  have hper : ∀ (x : ℝ) (z : ℤ), dotShape (1 - x) = fun θ => dotShape (1 - x) (θ + z) := by
    intro x z
    funext θ
    simp [dotShape, dotOffset, mul_add, mul_comm (2 * π) (z : ℝ),
      Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  have hoffper : ∀ (θ : ℝ) (z : ℤ), dotOffset (2 * π * (θ + z)) = dotOffset (2 * π * θ) :=
    fun θ z => by
      simp [dotOffset, mul_add, mul_comm (2 * π) (z : ℝ), Real.sin_add_int_mul_two_pi,
        Real.cos_add_int_mul_two_pi]
  have hloc : ∀ p : ℝ × ℝ, ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 (0, p), Good w.1 w.2 := by
    intro p
    have hcont1 : Continuous fun w : ℝ × ℝ × ℝ => (M.shadow j w.2.1, M.curve j w.2.1 2) :=
      hcurve.comp (continuous_fst.comp continuous_snd)
    by_cases h1 : M.curve j p.1 ∈ P.over i 2
    swap
    · filter_upwards [(hcont1.fst.continuousAt (x := ((0 : ℝ), p))).eventually
        ((P.isCompact_image i 2).isClosed.isOpen_compl.mem_nhds h1)] with w hw h' using
        absurd h' hw
    rcases (h.isPlumbed.level_ne i j p.1 h1).lt_or_gt with l1 | l1
    swap
    · filter_upwards [(hcont1.snd.continuousAt (x := ((0 : ℝ), p))).eventually
        (eventually_gt_nhds l1)] with w hw _ h' using absurd h' (not_lt.2 hw.le)
    have cA : ContinuousAt (fun w : ℝ × ℝ × ℝ => P.coord i (M.curve j w.2.1)) (0, p) :=
      ContinuousAt.comp (g := fun t => P.coord i (M.curve j t)) (x := ((0 : ℝ), p))
        (IsPlumbed.contDiffAt_coord h1).continuousAt
        (continuous_fst.comp continuous_snd).continuousAt
    have cD : Continuous fun w : ℝ × ℝ × ℝ =>
        ((dotShape (1 - w.1) w.2.2).2, dotOffset (2 * π * w.2.2)) :=
      ((contDiff_dotShape.continuous.comp ((continuous_const.sub continuous_fst).prodMk
        (continuous_snd.comp continuous_snd))).snd).prodMk (by unfold dotOffset; fun_prop)
    by_cases h0 : (P.coord i (M.curve j p.1)).2 = 0 ∧
        (P.coord i (M.curve j p.1)).1 = dotOffset (2 * π * p.2)
    swap
    · have hE : ContinuousAt (fun w : ℝ × ℝ × ℝ =>
          ((P.coord i (M.curve j w.2.1)).2 - (dotShape (1 - w.1) w.2.2).2,
            (P.coord i (M.curve j w.2.1)).1 - dotOffset (2 * π * w.2.2))) (0, p) :=
        (cA.snd.sub cD.fst.continuousAt).prodMk (cA.fst.sub cD.snd.continuousAt)
      filter_upwards [hE.eventually_ne (y := 0)
        (by simpa [Prod.ext_iff, dotShape, sub_eq_zero] using h0)] with w hw
      intro _ _ _ e1 e2
      exact absurd (Prod.ext (sub_eq_zero.2 e1) (sub_eq_zero.2 e2)) hw
    obtain ⟨a, haj, z, hz⟩ := h.exists_below j p.1 i (h.isPlumbed.mem_alphaArc h1 l1 h0.1)
    have hshift : ∀ (x : ℝ) (z : ℤ), M.curve j (x + z) = M.curve j x := fun x z => by
      simpa using (M.periodic j).int_mul z x
    have hai : ha a = i := h.belowHandle_eq (by rw [haj, ← hshift _ z, ← hz]; exact h1)
    obtain ⟨o, z', hz'⟩ := hθ a p.2 (by
      rw [belowCoord, hai, haj, ← hshift _ z, ← hz]; exact h0.2.symm)
    have hsub : Tendsto (fun w : ℝ × ℝ × ℝ => (w.1, w.2.1 - z, w.2.2 - z'))
        (𝓝 (0, p)) (𝓝 (0, (pa a).2, θ₀ a o)) := by
      refine (continuous_fst.prodMk (((continuous_fst.comp continuous_snd).sub
        continuous_const).prodMk ((continuous_snd.comp continuous_snd).sub
          continuous_const))).tendsto' _ _ ?_
      simp [hz, hz']
    filter_upwards [hsub.eventually (hφ a o)] with w hw
    intro _ _ _ e1 e2
    refine ⟨a, o, hai, haj, z, z', ?_⟩
    have hA : belowCoord P M pa ha a (w.2.1 - z) = P.coord i (M.curve j w.2.1) := by
      rw [belowCoord, hai, haj, ← hshift (w.2.1 - z) z, sub_add_cancel]
    rw [hw (by
      rw [dotEquation, hA, e1, e2, ← hoffper (w.2.2 - z') z', congrFun (hper w.1 z') (w.2.2 - z'),
        sub_add_cancel]
      simp)]
    simp
  have hK := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    |>.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (P := Good) fun p _ => hloc p
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hK, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds one_pos)]
    with e he (he0 : 0 < e) he1 t θ ht hlt heq
  have hu : 1 - e ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨hv, e1, e2⟩ := (h.isPlumbed.shadow_squeeze_eq_dot_iff hu ht hlt).1 heq
  have hfr : M.curve j (Int.fract t) = M.curve j t := by
    rw [Int.fract]
    simpa using (M.periodic j).sub_int_mul_eq (n := ⌊t⌋) (x := t)
  obtain ⟨a, o, r1, r2, z, z', r3, r4⟩ := he (Int.fract t, Int.fract θ)
    ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, Int.fract_nonneg θ, (Int.fract_lt_one θ).le⟩
    (by rwa [hfr]) (by rwa [hfr]) (by rwa [hfr])
    (by
      rw [hfr, e1, congrFun (hper e ⌊θ⌋) (Int.fract θ), Int.fract_add_floor])
    (by
      rw [hfr, e2, ← hoffper (Int.fract θ) ⌊θ⌋, Int.fract_add_floor])
  refine ⟨a, o, r1, r2, z + ⌊t⌋, z' + ⌊θ⌋, ?_, ?_⟩
  · push_cast
    linarith [Int.fract_add_floor t, show Int.fract t = _ from r3]
  · push_cast
    linarith [Int.fract_add_floor θ, show Int.fract θ = _ from r4]

end IsArcPoints

end HandleCalculus
