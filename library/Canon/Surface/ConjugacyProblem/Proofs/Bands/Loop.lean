/-
Simple closed curves along band sums, with the deck transformations of their lifts.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Bands.Section
import Canon.Surface.ConjugacyProblem.Proofs.Segment.Pair
import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# Band sums

A path of a simply connected covering whose projection has no double points within a period
gives a simple closed curve with a lift moved by the deck transformation between its ends, or by
the inverse.  An arc of a curve between two crossings with one curve gives such paths with either
arc of that curve.  An arc between crossings with two disjoint curves gives one along both curves
and two parallels of the arc, for a product of the transformations of their lifts up to sign.

## Main definitions

* `NormalSurfaces.Conjugacy.HasCurve`.

## Main results

* `NormalSurfaces.Conjugacy.hasCurve_of_path`, `NormalSurfaces.Conjugacy.hasCurve_arc`.
* `NormalSurfaces.Conjugacy.exists_hasCurve_bandSum`: the band sum of two curves.
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Topology Interval

namespace NormalSurfaces.Conjugacy

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {E : Type}
  [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → F}

/-- A simple closed curve has a lift moved a period by the transformation or its inverse. -/
def HasCurve (p : E → F) (k : deckTransformations p) : Prop :=
  ∃ (s : SimpleClosedCurve (𝓡 2) F) (L : C(ℝ, E)) (g : deckTransformations p),
    (g = k ∨ g = k⁻¹) ∧ (∀ t, p (L t) = s t) ∧ ∀ t, L (t + 1) = g • L t

/-- **The curve of a path.** -/
theorem hasCurve_of_path (hp : IsCoveringMap p) {P : C(ℝ, E)} {k : deckTransformations p}
    (hk : P 1 = k • P 0) (hinj : InjOn (fun s => p (P s)) (Ico 0 1)) : HasCurve p k := by
  set f : ℝ → F := fun s => p (P s) with hf
  have hend : f 0 = f 1 := by
    simp only [hf, hk]
    exact (k.2 _).symm
  have hψ : Continuous (f ∘ Int.fract) :=
    (hp.continuous.comp P.continuous).continuousOn.comp_fract'' hend
  obtain ⟨δ, g, hδ0, hδ, hδg⟩ := exists_periodic_lift hp hψ (periodic_comp_fract f)
    (e₀ := P 0) (by simp [hf])
  have hδP : ∀ t ∈ Icc (0 : ℝ) 1, δ t = P t := fun t ht =>
    lift_eq_of_eq hp δ.continuous P.continuous (fun s hs => by
      rw [hδ, comp_apply]
      rcases hs.2.lt_or_eq with h | rfl
      · rw [Int.fract_eq_self.2 ⟨hs.1, h⟩]
      · rw [Int.fract_one, hend]) (left_mem_Icc.2 zero_le_one) hδ0 ht
  have hgk : g = k := eq_of_smul_eq_smul hp (e := P 0) (by
    rw [← hk, ← hδP 1 (right_mem_Icc.2 zero_le_one), ← hδ0, ← hδg, zero_add])
  subst hgk
  obtain ⟨s, ε, hε, hs, -, -⟩ := exists_smooth_of_injective_mod hψ (periodic_comp_fract f)
    (injective_mod_comp_fract hinj) isClosed_empty fun _ h => h
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨L, hL, hLg⟩ := exists_lift_of_loopHomotopic hp hδ hδg (γ := s.toFun) (ε := ε)
    (by simpa only [← mul_assoc, hεε, one_mul] using (hs.comp_mul hε).symm)
  refine ⟨s, ⟨fun t => L (ε * t), by fun_prop⟩, if ε = 1 then g else g⁻¹, ?_, fun t => ?_,
    fun t => ?_⟩
  · split_ifs
    exacts [.inl rfl, .inr rfl]
  · show p (L (ε * t)) = s t
    rw [hL, ← mul_assoc, hεε, one_mul]
  · show L (ε * (t + 1)) = _ • L (ε * t)
    rcases hε with rfl | rfl
    · rw [if_pos rfl, one_mul, one_mul, hLg]
    · rw [if_neg (by norm_num), eq_inv_smul_iff, ← hLg]
      exact congrArg L (by ring)

/-- The point at proportion `s` of the way from `u` to `v`. -/
def segPt (u v s : ℝ) : ℝ :=
  u + s * (v - u)

omit [T2Space F] [CompactSpace F] [IsManifold (𝓡 2) ∞ F] in
/-- On a segment shorter than a period a curve takes the value at an end only there. -/
theorem curve_segPt_ne (c : SimpleClosedCurve (𝓡 2) F) {u v s : ℝ} (huv : u ≠ v)
    (hlen : |v - u| < 1) (hs : 0 < s) (hs' : s < 1) :
    c (segPt u v s) ≠ c u ∧ c (segPt u v s) ≠ c v := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := eq_of_abs_sub_lt c.injective_mod e.symm (by
      rw [segPt, add_sub_cancel_left, abs_mul, abs_of_pos hs]
      nlinarith [abs_nonneg (v - u)])
    exact mul_ne_zero hs.ne' (sub_ne_zero.2 huv.symm) (by
      simp only [segPt] at this
      linarith)
  · have := eq_of_abs_sub_lt c.injective_mod e (by
      rw [segPt, show v - (u + s * (v - u)) = (1 - s) * (v - u) by ring, abs_mul,
        abs_of_pos (sub_pos.2 hs')]
      nlinarith [abs_nonneg (v - u)])
    exact mul_ne_zero (sub_ne_zero.2 hs'.ne') (sub_ne_zero.2 huv.symm) (by
      simp only [segPt] at this
      linarith)

omit [T2Space F] [CompactSpace F] [IsManifold (𝓡 2) ∞ F] in
/-- A curve runs injectively over a segment shorter than a period. -/
theorem injOn_curve_segPt (c : SimpleClosedCurve (𝓡 2) F) {u v : ℝ} (huv : u ≠ v)
    (hlen : |v - u| < 1) {S : Set ℝ} {P : ℝ → ℝ} (hP : InjOn P S)
    (hS : ∀ t ∈ S, P t ∈ Icc (0 : ℝ) 1) : InjOn (fun t => c (segPt u v (P t))) S := by
  intro t ht t' ht' e
  refine hP ht ht' (mul_right_cancel₀ (sub_ne_zero.2 huv.symm) (add_left_cancel (a := u)
    (eq_of_abs_sub_lt c.injective_mod e ?_)))
  rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (abs_sub_le_iff.2 ⟨?_, ?_⟩)) hlen
  · linarith [(hS t ht).1, (hS t' ht').2]
  · linarith [(hS t ht).2, (hS t' ht').1]

omit [T2Space F] in
/-- A point of a segment is between its ends. -/
theorem segPt_mem_uIcc {u v s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : segPt u v s ∈ [[u, v]] := by
  rw [← segment_eq_uIcc]
  exact ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, by simp [segPt]; ring⟩

/-- **An arc and an arc.**  An arc between two crossings with a curve, closed by an arc of that
curve. -/
theorem hasCurve_arc (hp : IsCoveringMap p) {c η : SimpleClosedCurve (𝓡 2) F} {Y L : C(ℝ, E)}
    (hY : ∀ t, p (Y t) = η t) (hL : ∀ t, p (L t) = c t) {a b x x' : ℝ} (hab : a < b)
    (hba : b < a + 1) (hfree : ∀ t ∈ Ioo a b, η t ∉ c.range) (hb : Y b = L x)
    (hne : x ≠ x') (hlen : |x' - x| < 1) {k : deckTransformations p} (hk : k • Y a = L x') :
    HasCurve p k := by
  let P : C(ℝ, E) := ⟨fun s => if s ≤ 1 / 2 then Y (segPt a b (2 * s))
      else L (segPt x x' (2 * s - 1)),
    Continuous.if_le (by unfold segPt; fun_prop) (by unfold segPt; fun_prop) continuous_id
      continuous_const fun s hs => by
        subst hs
        simp [segPt, hb]⟩
  refine hasCurve_of_path hp (P := P) ?_ ?_
  · show (if (1 : ℝ) ≤ 1 / 2 then _ else _) = k • (if (0 : ℝ) ≤ 1 / 2 then _ else _)
    norm_num [segPt, hk]
  have hηa : η a = c x' := by rw [← hY, ← hL, ← hk]; exact (k.2 _).symm
  have hηb : η b = c x := by rw [← hY, ← hL, hb]
  have hlen' : |b - a| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  refine injOn_of_params (S := Iic (1 / 2)) (c := fun s => η (segPt a b s))
    (d := fun s => c (segPt x x' s)) (P := fun s => 2 * s) (Q := fun s => 2 * s - 1)
    (fun t ht => by
      show p (if t ≤ 1 / 2 then _ else _) = η _
      rw [if_pos (show t ≤ 1 / 2 from ht.2), hY])
    (fun t ht => by
      show p (if t ≤ 1 / 2 then _ else _) = c _
      rw [if_neg (show ¬ t ≤ 1 / 2 from ht.2), hL])
    (fun t _ t' _ e => by simpa using e) (fun t _ t' _ e => by simpa using e) ?_ ?_ ?_
  · refine injOn_curve_segPt η hab.ne hlen' (P := id) (injOn_id _) ?_
    rintro _ ⟨t, ⟨h, h'⟩, rfl⟩
    simp only [mem_Icc, id_eq]
    exact ⟨by linarith [h.1], by linarith [(show t ≤ 1 / 2 from h')]⟩
  · refine injOn_curve_segPt c hne hlen (P := id) (injOn_id _) ?_
    rintro _ ⟨t, ⟨h, h'⟩, rfl⟩
    simp only [mem_Icc, id_eq]
    exact ⟨by linarith [(not_le.1 h' : 1 / 2 < t)], by linarith [h.2]⟩
  · intro t ht t' ht' e
    have hc := curve_segPt_ne c hne hlen (s := 2 * t' - 1)
      (by linarith [(not_le.1 ht'.2 : 1 / 2 < t')]) (by linarith [ht'.1.2])
    rcases eq_or_lt_of_le (show 0 ≤ 2 * t by linarith [ht.1.1]) with h0 | h0
    · refine hc.2 (e.symm.trans ?_)
      simp [← h0, segPt, hηa]
    rcases eq_or_lt_of_le (show 2 * t ≤ 1 by linarith [(show t ≤ 1 / 2 from ht.2)]) with h1 | h1
    · refine hc.1 (e.symm.trans ?_)
      simp [h1, segPt, hηb]
    refine hfree (segPt a b (2 * t)) ⟨?_, ?_⟩ ⟨_, e.symm⟩ <;> simp only [segPt] <;> nlinarith

omit [CompactSpace F] [IsManifold (𝓡 2) ∞ F] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] in
/-- An end of a strip about an arc: the crossing with each near parallel, and no crossing with
the other curve. -/
theorem exists_stripEnd (hp : IsCoveringMap p) {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    {B : C(ℝ × ℝ, E)} (hB : ∀ q, p (B q) = e q) {g h : SimpleClosedCurve (𝓡 2) F}
    (ht : (he.parallel 0).IsTransverse g) (hgh : Disjoint g.range h.range) {L : C(ℝ, E)}
    (hL : ∀ v, p (L v) = g v) {x₀ u : ℝ} (hx : L x₀ = B (u, 0)) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ρ₀ ∧ ∀ᶠ r in 𝓝 (0 : ℝ), ∃ v T, |v - x₀| < ρ₀ ∧ |T - u| < η ∧
      bandHeight e (g v) = r ∧ L v = B (T, r) ∧ ∀ t, |t - u| ≤ η →
        e (t, r) ∉ h.range ∧ (e (t, r) ∈ g.range → t = T) := by
  have hoff : ∀ᶠ q in 𝓝 (u, (0 : ℝ)), e q ∉ h.range :=
    he.contMDiff.continuous.continuousAt.eventually_mem (h.isCompact_range.isClosed.isOpen_compl
      |>.mem_nhds (disjoint_left.1 hgh ⟨x₀, by rw [← hB, ← hx, hL]⟩))
  obtain ⟨α, hα, hαs⟩ := Metric.eventually_nhds_iff.1 hoff
  obtain ⟨η, hη, hη₀, hev⟩ := exists_sectionPoint hp he hB ht hL hx
    (ρ₀ := min (min ρ₀ (α / 2)) (1 / 4)) (lt_min (lt_min hρ₀ (half_pos hα)) (by norm_num))
  refine ⟨η, hη, hη₀.trans ((min_le_left _ _).trans (min_le_left _ _)), ?_⟩
  filter_upwards [hev, eventually_abs_sub_lt (0 : ℝ) hα] with r ⟨v, T, hv, hT, hvr, hLv, huniq⟩ hr
  refine ⟨v, T, hv.trans_le ((min_le_left _ _).trans (min_le_left _ _)), hT, hvr, hLv,
    fun t ht' => ⟨hαs ?_, fun hmem => ?_⟩⟩
  · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_lt (lt_of_le_of_lt (ht'.trans (hη₀.trans
      ((min_le_left _ _).trans (min_le_right _ _)))) (half_lt_self hα)) (by simpa using hr)
  · obtain ⟨m, rfl⟩ := huniq t ht' hmem
    have h4 : η ≤ 1 / 4 := hη₀.trans (min_le_right _ _)
    have hm : |(m : ℝ)| < 1 := abs_lt.2
      ⟨by linarith [(abs_le.1 ht').1, (abs_lt.1 hT).2], by
        linarith [(abs_le.1 ht').2, (abs_lt.1 hT).1]⟩
    rw [Int.abs_lt_one_iff.1 (by exact_mod_cast hm : |m| < 1), Int.cast_zero, add_zero]

/-- A segment leaves its first end. -/
theorem segPt_ne_left {u v s : ℝ} (huv : u ≠ v) (hs : 0 < s) : segPt u v s ≠ u := fun h =>
  mul_ne_zero hs.ne' (sub_ne_zero.2 huv.symm) (by simp only [segPt] at h; linarith)

/-- A segment reaches its second end last. -/
theorem segPt_ne_right {u v s : ℝ} (huv : u ≠ v) (hs : s < 1) : segPt u v s ≠ v := fun h =>
  mul_ne_zero (sub_ne_zero.2 hs.ne') (sub_ne_zero.2 huv.symm)
    (by simp only [segPt] at h; linarith)

/-- Four paths that meet at the quarters make one. -/
theorem continuous_quarters {X : Type*} [TopologicalSpace X] {f₁ f₂ f₃ f₄ : ℝ → X}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) (h₄ : Continuous f₄)
    (e₁ : f₁ (1 / 4) = f₂ (1 / 4)) (e₂ : f₂ (1 / 2) = f₃ (1 / 2))
    (e₃ : f₃ (3 / 4) = f₄ (3 / 4)) :
    Continuous fun s : ℝ => if s ≤ 1 / 2 then (if s ≤ 1 / 4 then f₁ s else f₂ s)
      else if s ≤ 3 / 4 then f₃ s else f₄ s :=
  Continuous.if_le (h₁.if_le h₂ continuous_id continuous_const fun _ hs => by subst hs; exact e₁)
    (h₃.if_le h₄ continuous_id continuous_const fun _ hs => by subst hs; exact e₃) continuous_id
    continuous_const fun _ hs => by subst hs; norm_num [e₂]

/-- Of two parameters less than one apart the long way round leads from one to the other. -/
theorem exists_longWay_of_abs_sub_lt {u v : ℝ} (h : |v - u| < 1) (hne : u ≠ v) :
    ∃ κ : ℤ, (κ = 1 ∨ κ = -1) ∧ u ≠ v + κ ∧ |v + κ - u| < 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rcases hne.lt_or_gt with h | h
  · exact ⟨-1, .inr rfl, by push_cast; intro; linarith,
      abs_lt.2 ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  · exact ⟨1, .inl rfl, by push_cast; intro; linarith,
      abs_lt.2 ⟨by push_cast; linarith, by push_cast; linarith⟩⟩

/-- The long way round between two near parameters of a curve. -/
theorem exists_longWay {u v x₀ : ℝ} (hu : |u - x₀| < 1 / 8) (hv : |v - x₀| < 1 / 8) (hne : u ≠ v) :
    ∃ κ : ℤ, (κ = 1 ∨ κ = -1) ∧ u ≠ v + κ ∧ |v + κ - u| < 1 :=
  exists_longWay_of_abs_sub_lt (abs_lt.2 ⟨by linarith [(abs_lt.1 hu).2, (abs_lt.1 hv).1],
    by linarith [(abs_lt.1 hu).1, (abs_lt.1 hv).2]⟩) hne

omit [CompactSpace F] [IsManifold (𝓡 2) ∞ F] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] in
/-- Near the core each parallel of a strip about the arc crosses the two curves once, near the
ends. -/
theorem eventually_strip (hp : IsCoveringMap p) {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    {c d η : SimpleClosedCurve (𝓡 2) F} (hcore' : he.parallel 0 = η) (htc : η.IsTransverse c)
    (htd : η.IsTransverse d) (hcd : Disjoint c.range d.range) {B : C(ℝ × ℝ, E)}
    (hBp : ∀ q, p (B q) = e q) {L₁ L₂ : C(ℝ, E)} (hL₁ : ∀ t, p (L₁ t) = c t)
    (hL₂ : ∀ t, p (L₂ t) = d t) {a b x₁ x₂ : ℝ} (hab : a < b) (hba : b < a + 1)
    (ha : L₁ x₁ = B (a, 0)) (hb : L₂ x₂ = B (b, 0))
    (hfree : ∀ t ∈ Ioo a b, η t ∉ c.range ∧ η t ∉ d.range) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∃ v₁ T₁ v₂ T₂, |v₁ - x₁| < 1 / 8 ∧ |v₂ - x₂| < 1 / 8 ∧
      T₁ < T₂ ∧ T₂ < T₁ + 1 ∧ L₁ v₁ = B (T₁, r) ∧ L₂ v₂ = B (T₂, r) ∧
      bandHeight e (c v₁) = r ∧ bandHeight e (d v₂) = r ∧ ∀ t ∈ [[T₁, T₂]],
        (e (t, r) ∈ c.range → t = T₁) ∧ (e (t, r) ∈ d.range → t = T₂) := by
  have hη : ∀ t, e (t, 0) = η t := fun t => congrFun (congrArg SimpleClosedCurve.toFun hcore') t
  set ρ₀ := min (1 / 8) (min ((b - a) / 4) ((1 - (b - a)) / 4))
  have hρ₀ : 0 < ρ₀ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hρ₀8 : ρ₀ ≤ 1 / 8 := min_le_left _ _
  have hρ₀ab : ρ₀ ≤ (b - a) / 4 ∧ ρ₀ ≤ (1 - (b - a)) / 4 :=
    ⟨(min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨η₁, hη₁, hη₁ρ, hev₁⟩ := exists_stripEnd hp he hBp (hcore'.symm ▸ htc) hcd hL₁
    (x₀ := x₁) (u := a) ha hρ₀
  obtain ⟨η₂, hη₂, hη₂ρ, hev₂⟩ := exists_stripEnd hp he hBp (hcore'.symm ▸ htd) hcd.symm hL₂
    (x₀ := x₂) (u := b) hb hρ₀
  have hev₃ : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ Icc (a + η₁) (b - η₂),
      e (t, r) ∉ c.range ∧ e (t, r) ∉ d.range := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hmem : t ∈ Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hopen : IsOpen ((c.range ∪ d.range)ᶜ) :=
      (c.isCompact_range.union d.isCompact_range).isClosed.isOpen_compl
    have hcont : Continuous fun z : ℝ × ℝ => e (z.2, z.1) :=
      he.contMDiff.continuous.comp (by fun_prop)
    filter_upwards [hcont.continuousAt.eventually_mem (hopen.mem_nhds
      (show e (t, 0) ∈ (c.range ∪ d.range)ᶜ by
        rw [hη]; exact fun h => h.elim (hfree t hmem).1 (hfree t hmem).2))] with z hz
    exact ⟨fun h => hz (.inl h), fun h => hz (.inr h)⟩
  -- the crossings with the parallel at one height
  filter_upwards [hev₁, hev₂, hev₃] with r ⟨v₁, T₁, hv₁, hT₁, hr₁, hL₁', hu₁⟩
    ⟨v₂, T₂, hv₂, hT₂, hr₂, hL₂', hu₂⟩ hmid
  obtain ⟨ha1, ha2⟩ := abs_lt.1 hT₁
  obtain ⟨hb1, hb2⟩ := abs_lt.1 hT₂
  refine ⟨v₁, T₁, v₂, T₂, hv₁.trans_le hρ₀8, hv₂.trans_le hρ₀8,
    by linarith [hρ₀ab.1], by linarith [hρ₀ab.2], hL₁', hL₂', hr₁, hr₂, fun t ht => ?_⟩
  rw [uIcc_of_le (by linarith [hρ₀ab.1])] at ht
  by_cases h1 : t ≤ a + η₁
  · obtain ⟨hd', hc'⟩ := hu₁ t (abs_le.2 ⟨by linarith [ht.1], by linarith⟩)
    exact ⟨hc', fun h => absurd h hd'⟩
  by_cases h2 : b - η₂ ≤ t
  · obtain ⟨hc', hd'⟩ := hu₂ t (abs_le.2 ⟨by linarith, by linarith [ht.2]⟩)
    exact ⟨fun h => absurd h hc', hd'⟩
  obtain ⟨hc', hd'⟩ := hmid t ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩
  exact ⟨fun h => absurd h hc', fun h => absurd h hd'⟩

omit [T2Space F] [CompactSpace F] [IsManifold (𝓡 2) ∞ F] in
/-- A piece of one curve joined at a quarter to a piece of another has no double point when the
two pieces meet only there. -/
theorem injOn_quarters (c d : SimpleClosedCurve (𝓡 2) F) {u v w z : ℝ} (hne : u ≠ v)
    (hlen : |v - u| < 1) (hne' : w ≠ z) (hlen' : |z - w| < 1) (i : ℝ)
    (hapart : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Ioc (0 : ℝ) 1, c (segPt u v s) ≠ d (segPt w z s')) :
    InjOn (fun t => if t ≤ (i + 1) / 4 then c (segPt u v (4 * t - i))
      else d (segPt w z (4 * t - i - 1))) (Icc (i / 4) ((i + 2) / 4)) := by
  have h₁ : ∀ t ∈ Icc (i / 4) ((i + 2) / 4) ∩ Iic ((i + 1) / 4), 4 * t - i ∈ Icc (0 : ℝ) 1 :=
    fun t ⟨h, h'⟩ => ⟨by linarith [h.1], by linarith [(show t ≤ _ from h')]⟩
  have h₂ : ∀ t ∈ Icc (i / 4) ((i + 2) / 4) \ Iic ((i + 1) / 4),
      4 * t - i - 1 ∈ Ioc (0 : ℝ) 1 :=
    fun t ⟨h, h'⟩ => ⟨by linarith [(not_le.1 h' : (i + 1) / 4 < t)], by linarith [h.2]⟩
  refine injOn_of_params (S := Iic ((i + 1) / 4)) (c := fun s => c (segPt u v s))
    (d := fun s => d (segPt w z s)) (P := fun t => 4 * t - i) (Q := fun t => 4 * t - i - 1)
    (fun t ht => if_pos (show t ≤ _ from ht.2)) (fun t ht => if_neg (show ¬ t ≤ _ from ht.2))
    (fun t _ t' _ h => by simpa using h) (fun t _ t' _ h => by simpa using h) ?_ ?_
    fun t ht t' ht' => hapart _ (h₁ t ht) _ (h₂ t' ht')
  · exact injOn_curve_segPt c hne hlen (P := id) (injOn_id _) (by
      rintro _ ⟨t, ht, rfl⟩
      exact h₁ t ht)
  · exact injOn_curve_segPt d hne' hlen' (P := id) (injOn_id _) (by
      rintro _ ⟨t, ht, rfl⟩
      exact Ioc_subset_Icc_self (h₂ t ht))

/-- **The path of a band sum.**  Two curves and two parallels between their crossings, with the
long ways round the curves. -/
theorem hasCurve_strips (hp : IsCoveringMap p) {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    {c d : SimpleClosedCurve (𝓡 2) F} (hcd : Disjoint c.range d.range) {B : C(ℝ × ℝ, E)}
    (hBp : ∀ q, p (B q) = e q) {L₁ L₂ : C(ℝ, E)} (hL₁ : ∀ t, p (L₁ t) = c t)
    (hL₂ : ∀ t, p (L₂ t) = d t) {h₁ h₂ : deckTransformations p}
    (hh₁ : ∀ t, L₁ (t + 1) = h₁ • L₁ t) (hh₂ : ∀ t, L₂ (t + 1) = h₂ • L₂ t) {r : ℝ}
    (hr0 : r ≠ -r) {v₁ w₁ v₂ w₂ T₁ T₂ S₁ S₂ : ℝ} {κ₁ κ₂ : ℤ} (hT : T₁ < T₂) (hT' : T₂ < T₁ + 1)
    (hS : S₁ < S₂) (hS' : S₂ < S₁ + 1) (hB₁ : L₁ v₁ = B (T₁, r)) (hB₂ : L₂ v₂ = B (T₂, r))
    (hC₁ : L₁ w₁ = B (S₁, -r)) (hC₂ : L₂ w₂ = B (S₂, -r))
    (huni : ∀ t ∈ [[T₁, T₂]], (e (t, r) ∈ c.range → t = T₁) ∧ (e (t, r) ∈ d.range → t = T₂))
    (huni' : ∀ t ∈ [[S₁, S₂]], (e (t, -r) ∈ c.range → t = S₁) ∧ (e (t, -r) ∈ d.range → t = S₂))
    (hne₁ : v₁ ≠ w₁ + κ₁) (hlen₁ : |w₁ + κ₁ - v₁| < 1) (hne₂ : w₂ ≠ v₂ + κ₂)
    (hlen₂ : |v₂ + κ₂ - w₂| < 1) : HasCurve p (h₁ ^ κ₁ * h₂ ^ κ₂) := by
  have hcw : L₁ (w₁ + κ₁) = h₁ ^ κ₁ • B (S₁, -r) := by
    rw [deckTransformations_apply_add_int h₁ hh₁, hC₁]
  have hdv : L₂ (v₂ + κ₂) = h₂ ^ κ₂ • B (T₂, r) := by
    rw [deckTransformations_apply_add_int h₂ hh₂, hB₂]
  let f₁ : ℝ → E := fun s => L₁ (segPt v₁ (w₁ + κ₁) (4 * s))
  let f₂ : ℝ → E := fun s => h₁ ^ κ₁ • B (segPt S₁ S₂ (4 * s - 1), -r)
  let f₃ : ℝ → E := fun s => h₁ ^ κ₁ • L₂ (segPt w₂ (v₂ + κ₂) (4 * s - 2))
  let f₄ : ℝ → E := fun s => (h₁ ^ κ₁ * h₂ ^ κ₂) • B (segPt T₂ T₁ (4 * s - 3), r)
  have hf : Continuous fun s : ℝ => if s ≤ 1 / 2 then (if s ≤ 1 / 4 then f₁ s else f₂ s)
      else if s ≤ 3 / 4 then f₃ s else f₄ s := by
    have hseg : ∀ u v a, Continuous fun s : ℝ => segPt u v (4 * s - a) := fun u v a => by
      unfold segPt; fun_prop
    refine continuous_quarters (L₁.continuous.comp (by simpa using hseg v₁ (w₁ + κ₁) 0))
      ((h₁ ^ κ₁).1.continuous.comp (B.continuous.comp ((hseg _ _ 1).prodMk continuous_const)))
      ((h₁ ^ κ₁).1.continuous.comp (L₂.continuous.comp (hseg _ _ 2)))
      ((h₁ ^ κ₁ * h₂ ^ κ₂).1.continuous.comp (B.continuous.comp
        ((hseg _ _ 3).prodMk continuous_const))) ?_ ?_ ?_
    · simp [f₁, f₂, segPt, hcw]
    · norm_num [f₂, f₃, segPt, hC₂]
    · norm_num [f₃, f₄, segPt, hdv, mul_smul]
  refine hasCurve_of_path hp (P := ⟨_, hf⟩) ?_ ?_
  · show (if (1 : ℝ) ≤ 1 / 2 then _ else _) = _ • (if (0 : ℝ) ≤ 1 / 2 then _ else _)
    norm_num [f₁, f₄, segPt, hB₁]
  -- no double points
  have hpc : ∀ (g : deckTransformations p) y, p (g • y) = p y := fun g y => g.2 y
  let P₁ : ℝ → F := fun s => if s ≤ 1 / 4 then c (segPt v₁ (w₁ + κ₁) (4 * s))
    else he.parallel (-r) (segPt S₁ S₂ (4 * s - 1))
  let P₂ : ℝ → F := fun s => if s ≤ 3 / 4 then d (segPt w₂ (v₂ + κ₂) (4 * s - 2))
    else he.parallel r (segPt T₂ T₁ (4 * s - 3))
  have hcper : ∀ (g : SimpleClosedCurve (𝓡 2) F) (u : ℝ) (n : ℤ), g (u + n) = g u := fun g u n => by
    simpa using g.periodic.int_mul n u
  have hc₁ : c v₁ = he.parallel r T₁ := by rw [← hL₁, hB₁, hBp]; rfl
  have hc₂ : c (w₁ + κ₁) = he.parallel (-r) S₁ := by rw [hcper, ← hL₁, hC₁, hBp]; rfl
  have hd₁ : d w₂ = he.parallel (-r) S₂ := by rw [← hL₂, hC₂, hBp]; rfl
  have hd₂ : d (v₂ + κ₂) = he.parallel r T₂ := by rw [hcper, ← hL₂, hB₂, hBp]; rfl
  -- the four pieces meet at their ends only
  have hcA : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ [[S₁, S₂]],
      c (segPt v₁ (w₁ + κ₁) s) ≠ he.parallel (-r) t := fun s hs t ht h => by
    refine (curve_segPt_ne c hne₁ hlen₁ hs.1 hs.2).2 (h.trans ?_)
    rw [hc₂, (huni' t ht).1 ⟨_, h⟩]
  have hdA : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ [[S₁, S₂]],
      d (segPt w₂ (v₂ + κ₂) s) ≠ he.parallel (-r) t := fun s hs t ht h => by
    refine (curve_segPt_ne d hne₂ hlen₂ hs.1 hs.2).1 (h.trans ?_)
    rw [hd₁, (huni' t ht).2 ⟨_, h⟩]
  have hpar : ∀ {s t : ℝ}, he.parallel (-r) s ≠ he.parallel r t := fun {s t} h =>
    disjoint_left.1 (he.disjoint_parallel hr0.symm) ⟨s, rfl⟩ ⟨t, h.symm⟩
  have hcd' : ∀ {s t : ℝ}, c s ≠ d t := fun {s t} h =>
    disjoint_left.1 hcd ⟨s, rfl⟩ ⟨t, h.symm⟩
  have hlenS : |S₂ - S₁| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hlenT : |T₁ - T₂| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  refine injOn_of_params (S := Iic (1 / 2)) (c := P₁) (d := P₂) (P := id) (Q := id)
    (fun t ht => ?_) (fun t ht => ?_) (injOn_id _) (injOn_id _) ?_ ?_ ?_
  · show p (if t ≤ 1 / 2 then _ else _) = P₁ t
    rw [if_pos (show t ≤ 1 / 2 from ht.2), apply_ite p]
    exact ite_congr rfl (fun _ => hL₁ _) fun _ => (hpc _ _).trans (hBp _)
  · show p (if t ≤ 1 / 2 then _ else _) = P₂ t
    rw [if_neg (show ¬ t ≤ 1 / 2 from ht.2), apply_ite p]
    exact ite_congr rfl (fun _ => (hpc _ _).trans (hL₂ _)) fun _ => (hpc _ _).trans (hBp _)
  · rw [image_id]
    have h : InjOn P₁ (Icc (0 / 4) ((0 + 2) / 4)) := by
      refine (injOn_quarters c (he.parallel (-r)) hne₁ hlen₁ hS.ne hlenS 0
        fun s hs s' hs' he' => ?_).congr fun t _ => by simp [P₁]
      have hm := segPt_mem_uIcc (u := S₁) (v := S₂) (Ioc_subset_Icc_self hs')
      rcases eq_or_lt_of_le hs.1 with h0 | h0
      · exact hpar (t := T₁) (he'.symm.trans (by simp [← h0, segPt, hc₁]))
      rcases eq_or_lt_of_le hs.2 with h1 | h1
      · exact segPt_ne_left hS.ne hs'.1 ((huni' _ hm).1 ⟨_, he'⟩)
      exact hcA _ ⟨h0, h1⟩ _ hm he'
    refine h.mono ?_
    rintro t ⟨h, h'⟩
    exact ⟨by linarith [h.1], by linarith [(show t ≤ 1 / 2 from h')]⟩
  · rw [image_id]
    have h : InjOn P₂ (Icc (2 / 4) ((2 + 2) / 4)) := by
      refine (injOn_quarters d (he.parallel r) hne₂ hlen₂ hT.ne' hlenT 2
        fun s _ s' hs' he' => ?_).congr fun t _ => by norm_num [P₂, sub_sub]
      refine segPt_ne_left hT.ne' hs'.1 ((huni _ ?_).2 ⟨_, he'⟩)
      rw [uIcc_comm]
      exact segPt_mem_uIcc (Ioc_subset_Icc_self hs')
    refine h.mono ?_
    rintro t ⟨h, h'⟩
    exact ⟨by linarith [(not_le.1 h' : 1 / 2 < t)], by linarith [h.2]⟩
  · rintro t ⟨ht, ht2⟩ t' ⟨ht', ht2'⟩ he'
    have h2 : 1 / 2 < t' := not_le.1 ht2'
    simp only [P₁, P₂, id_eq] at he'
    split_ifs at he' with h h' h'
    · exact hcd' he'
    · -- the first curve and the upper parallel
      have hm : segPt T₂ T₁ (4 * t' - 3) ∈ [[T₁, T₂]] := by
        rw [uIcc_comm]
        exact segPt_mem_uIcc ⟨by linarith [not_le.1 h'], by linarith [ht'.2]⟩
      exact segPt_ne_right hT.ne' (by linarith [ht'.2]) ((huni _ hm).1 ⟨_, he'⟩)
    · have hm := segPt_mem_uIcc (u := S₁) (v := S₂) (s := 4 * t - 1)
        ⟨by linarith [not_le.1 h], by linarith [(show t ≤ 1 / 2 from ht2)]⟩
      rcases eq_or_lt_of_le (show 4 * t' - 2 ≤ 1 by linarith) with h1 | h1
      · exact hpar (t := T₂) (he'.trans (by simp [h1, segPt, hd₂]))
      exact hdA _ ⟨by linarith, h1⟩ _ hm he'.symm
    · exact hpar he'

/-- **The band sum.**  Two disjoint curves and an arc between them give a curve for a product of
the transformations of their lifts through the ends of the lifted arc, up to signs. -/
theorem exists_hasCurve_bandSum (o : ManifoldOrientation (𝓡 2) F) (hp : IsCoveringMap p)
    {c d η : SimpleClosedCurve (𝓡 2) F} (htc : η.IsTransverse c) (htd : η.IsTransverse d)
    (hcd : Disjoint c.range d.range) {Y L₁ L₂ : C(ℝ, E)} (hY : ∀ t, p (Y t) = η t)
    (hL₁ : ∀ t, p (L₁ t) = c t) (hL₂ : ∀ t, p (L₂ t) = d t) {h₁ h₂ : deckTransformations p}
    (hh₁ : ∀ t, L₁ (t + 1) = h₁ • L₁ t) (hh₂ : ∀ t, L₂ (t + 1) = h₂ • L₂ t) {a b x₁ x₂ : ℝ}
    (hab : a < b) (hba : b < a + 1) (ha : Y a = L₁ x₁) (hb : Y b = L₂ x₂)
    (hfree : ∀ t ∈ Ioo a b, η t ∉ c.range ∧ η t ∉ d.range) :
    ∃ κ₁ κ₂ : ℤ, (κ₁ = 1 ∨ κ₁ = -1) ∧ (κ₂ = 1 ∨ κ₂ = -1) ∧
      HasCurve p (h₁ ^ κ₁ * h₂ ^ κ₂) := by
  obtain ⟨e, he, hcore, -⟩ := exists_annularBand_subset o isOpen_univ (subset_univ η.range)
  have hη : ∀ t, e (t, 0) = η t := fun t => congrFun (congrArg SimpleClosedCurve.toFun hcore) t
  obtain ⟨B, ⟨hB0, hB⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨e, he.contMDiff.continuous⟩ (a, (0 : ℝ)) (Y a) (by
      rw [hY]; exact (hη a).symm)
  have hBp : ∀ q, p (B q) = e q := congrFun hB
  have hBY : ∀ t, B (t, 0) = Y t := congrFun (hp.eq_of_comp_eq
    (g₁ := fun t : ℝ => B (t, (0 : ℝ))) (g₂ := Y) (by fun_prop) Y.continuous
    (funext fun t => by
      show p (B (t, 0)) = p (Y t)
      rw [hBp, hY, hη]) a hB0)
  have hcore' : he.parallel 0 = η := hcore
  have hstrip := eventually_strip hp he hcore' htc htd hcd hBp hL₁ hL₂ hab hba
    (x₁ := x₁) (x₂ := x₂) (by rw [hBY]; exact ha.symm) (by rw [hBY]; exact hb.symm) hfree
  have hneg : Tendsto (fun r : ℝ => -r) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  obtain ⟨r, ⟨⟨v₁, T₁, v₂, T₂, hv₁, hv₂, hT, hT', hB₁, hB₂, hy₁, hy₂, huni⟩,
      ⟨w₁, S₁, w₂, S₂, hw₁, hw₂, hS, hS', hC₁, hC₂, hz₁, hz₂, huni'⟩⟩, hr⟩ :=
    (((hstrip.and (hneg.eventually hstrip)).filter_mono (nhdsWithin_le_nhds
      (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
  have hr0 : (r : ℝ) ≠ -r := fun h => by linarith [(show (0 : ℝ) < r from hr)]
  obtain ⟨κ₁, hκ₁, hne₁, hlen₁⟩ := exists_longWay hv₁ hw₁
    fun h => hr0 (hy₁.symm.trans ((congrArg (fun v => bandHeight e (c v)) h).trans hz₁))
  obtain ⟨κ₂, hκ₂, hne₂, hlen₂⟩ := exists_longWay hw₂ hv₂
    fun h => hr0 (hy₂.symm.trans ((congrArg (fun v => bandHeight e (d v)) h.symm).trans hz₂))
  exact ⟨κ₁, κ₂, hκ₁, hκ₂, hasCurve_strips hp he hcd hBp hL₁ hL₂ hh₁ hh₂ hr0 hT hT' hS hS' hB₁
    hB₂ hC₁ hC₂ huni huni' hne₁ hlen₁ hne₂ hlen₂⟩

end NormalSurfaces.Conjugacy

end
