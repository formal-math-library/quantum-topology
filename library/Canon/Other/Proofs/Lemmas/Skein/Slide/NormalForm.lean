import Canon.Other.Proofs.Lemmas.Knot.Framing.Reparam
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.FreeSegment
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.Framing.ParallelWidth
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.StraightWindow
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlideChart
import Canon.Other.Proofs.Lemmas.Skein.Slide.SlideData

/-!
# The normal form of two components at a band

Any two components of a framed link become, after an isotopy of the link, the sides of a band in
a positive chart that misses the other components: a free segment between them is straightened at
both ends, and a small chart round it is the band.

## Main results

* `Canon.Skein.Slide.exists_slideData`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Canon.Skein.Slide

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The components other than two given ones. -/
def spectators (L : SpatialFramedLink) (i j : Fin L.numComponents) : Set E3 :=
  ⋃ k : {k // k ≠ i ∧ k ≠ j}, range (L.curve k)

/-- A parameter of a periodic curve is near `s` or in the rest of the period. -/
lemma exists_mem_window {f : ℝ → E3} (hf : Periodic f 1) {w : ℝ} (s x : ℝ) :
    (∃ a, |a| ≤ w ∧ f x = f (s + a)) ∨ ∃ a ∈ Icc w (1 - w), f x = f (s + a) := by
  have hval : ∀ n : ℤ, f x = f (s + (x - s - n)) := fun n => by
    rw [show s + (x - s - (n : ℝ)) = x - (n : ℝ) * 1 by ring, hf.sub_int_mul_eq]
  have h0 := Int.floor_le (x - s)
  have h1 := Int.lt_floor_add_one (x - s)
  rcases le_or_gt (x - s - ⌊x - s⌋) w with hl | hl
  · exact .inl ⟨_, abs_le.2 ⟨by linarith, hl⟩, hval _⟩
  rcases le_or_gt (x - s - ⌊x - s⌋) (1 - w) with hr | hr
  · exact .inr ⟨_, ⟨hl.le, hr⟩, hval _⟩
  · refine .inl ⟨_, ?_, hval (⌊x - s⌋ + 1)⟩
    push_cast
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A straight component at each end of a free segment gives the normal form after a change of
parameters. -/
theorem exists_slideData_of_straight (C : SpatialFramedLink) {i j : Fin C.numComponents}
    (hij : i ≠ j) (P : BandAxes) {s t w : ℝ} (hw : 0 < w) (hw' : w < 1 / 2)
    (hi : ∀ a, |a| ≤ w → C.curve i (s + a) = P.start + a • P.first ∧
      C.framing i (s + a) = crossLeft P.axis P.first)
    (hj : ∀ a, |a| ≤ w → C.curve j (t + a) = P.start + P.axis + a • P.second ∧
      C.framing j (t + a) = crossLeft P.axis (-P.second))
    (hfree : ∀ c ∈ Ioo (0 : ℝ) 1, ∀ k x, P.start + c • P.axis ≠ C.curve k x) :
    ∃ (L₁ : SpatialFramedLink) (e : Fin C.numComponents ≃ Fin L₁.numComponents)
      (D : SlideData (spectators L₁ (e i) (e j))), C.IsIsotopicVia L₁ e ∧
      D.a = L₁.curve (e i) ∧ D.va = L₁.framing (e i) ∧
      D.b = L₁.curve (e j) ∧ D.vb = L₁.framing (e j) := by
  classical
  have hwi : C.curve i s = P.start := by simpa using (hi 0 (by simpa using hw.le)).1
  have hwj : C.curve j t = P.start + P.axis := by simpa using (hj 0 (by simpa using hw.le)).1
  -- what has to stay away from the band
  set seg : Set E3 := (fun c : ℝ => P.start + c • P.axis) '' Icc 0 1
  have hseg : IsCompact seg := isCompact_Icc.image (by fun_prop)
  set K : Set E3 := spectators C i j ∪ ((fun a => C.curve i (s + a)) '' Icc w (1 - w) ∪
    (fun a => C.curve j (t + a)) '' Icc w (1 - w))
  have hspec : IsCompact (spectators C i j) :=
    isCompact_iUnion fun k => C.toLink.isCompact_range_curve k.1
  have hK : IsCompact K := hspec.union
    ((isCompact_Icc.image ((C.smooth i).continuous.comp (by fun_prop))).union
      (isCompact_Icc.image ((C.smooth j).continuous.comp (by fun_prop))))
  have hdis : Disjoint seg K := by
    refine disjoint_left.2 ?_
    rintro _ ⟨c, hc, rfl⟩ hK'
    obtain ⟨k, x, e, hki, hkj⟩ : ∃ k x, C.curve k x = P.start + c • P.axis ∧
        (k = i → ∃ a ∈ Icc w (1 - w), x = s + a) ∧
        (k = j → ∃ a ∈ Icc w (1 - w), x = t + a) := by
      rcases hK' with h | ⟨a, ha, e⟩ | ⟨a, ha, e⟩
      · obtain ⟨⟨k, hk⟩, x, e⟩ := mem_iUnion.1 h
        exact ⟨k, x, e, fun h => absurd h hk.1, fun h => absurd h hk.2⟩
      · exact ⟨i, s + a, e, fun _ => ⟨a, ha, rfl⟩, fun h => absurd h hij⟩
      · exact ⟨j, t + a, e, fun h => absurd h hij.symm, fun _ => ⟨a, ha, rfl⟩⟩
    have hno : ∀ (a : ℝ) (m : ℤ), a ∈ Icc w (1 - w) → (m : ℝ) ≠ a := fun a m ha h => by
      have h1 : (0 : ℝ) < m := by linarith [ha.1]
      have h2 : (m : ℝ) < 1 := by linarith [ha.2]
      have := (Int.cast_pos.1 h1 : 0 < m)
      have := (by exact_mod_cast h2 : m < 1)
      omega
    rcases hc.1.eq_or_lt with rfl | hc0
    · obtain ⟨rfl, m, hm⟩ := C.eq_imp i k s x (by rw [hwi, e]; simp)
      obtain ⟨a, ha, rfl⟩ := hki rfl
      exact hno a m ha (by linarith)
    rcases hc.2.eq_or_lt with rfl | hc1
    · obtain ⟨rfl, m, hm⟩ := C.eq_imp j k t x (by rw [hwj, e]; simp)
      obtain ⟨a, ha, rfl⟩ := hkj rfl
      exact hno a m ha (by linarith)
    · exact hfree c ⟨hc0, hc1⟩ k x e.symm
  obtain ⟨δ, hδ, hclear⟩ := hdis.exists_cthickenings hseg hK.isClosed
  obtain ⟨M, hM⟩ := P.exists_dist_chart_le
  -- the size of the band
  obtain ⟨κ, hκ, hκw, hκ16, hκM⟩ : ∃ κ : ℝ, 0 < κ ∧ 2 * κ ≤ w ∧ 16 * κ ≤ 1 ∧ M * κ ≤ δ := by
    have : ∀ᶠ κ in 𝓝 (0 : ℝ), 2 * κ < w ∧ 16 * κ < 1 ∧ M * κ < δ :=
      (((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).eventually_lt_const hw).and
        ((((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).eventually_lt_const
          one_pos).and
          (((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).eventually_lt_const hδ))
    obtain ⟨κ, h0, h⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually this).exists
    exact ⟨κ, h0, h.1.le, h.2.1.le, h.2.2.le⟩
  have hκ' : κ ≤ 1 / 2 := by linarith
  set φ := P.chart κ
  have hnear : ∀ q ∈ bandCube, φ q ∈ Metric.cthickening δ seg := fun q hq => by
    obtain ⟨c, hc, hd⟩ := hM κ hκ hκ' q hq
    exact Metric.mem_cthickening_of_dist_le _ _ _ _ ⟨c, hc, rfl⟩ (hd.trans hκM)
  have hcube : ∀ q ∈ bandCube, φ q ∉ K := fun q hq h =>
    disjoint_left.1 hclear (hnear q hq) (Metric.self_subset_cthickening _ h)
  -- the new parameters
  obtain ⟨hs, hhs⟩ := CircleReparam.exists_quarter s hκ hκ16
  obtain ⟨ht, hht⟩ := CircleReparam.exists_quarter t hκ hκ16
  set h : Fin C.numComponents → CircleReparam :=
    fun k => if k = i then hs else if k = j then ht else .id
  set L₁ := C.reparameterised h (fun _ => κ / 5) fun _ => by positivity
  have hhi : h i = hs := if_pos rfl
  have hhj : h j = ht := by simp [h, hij.symm]
  have hS : spectators L₁ i j = spectators C i j :=
    iUnion_congr fun k => (h k.1).surjective.range_comp _
  have habs : ∀ τ ∈ Icc (0 : ℝ) (1 / 4), |16 * κ * τ - 2 * κ| ≤ w := fun τ hτ => by
    rw [abs_le]; constructor <;> nlinarith [hτ.1, hτ.2]
  have vertical : ∀ q, chartVertical φ q = (κ / 5) • P.up (q 0) := P.fderiv_chart_vertical
  -- small shifts of the second component
  have hann : ∀ᶠ r in 𝓝 (0 : ℝ),
      (∀ x, LinearIndependent ℝ ![deriv (C.pushOff j r) x, C.framing j x]) ∧
      (∀ x, ∀ k, k ≠ j → ∀ y, C.pushOff j r x ≠ C.curve k y) ∧
      ∀ a ∈ Icc w (1 - w), C.pushOff j r (t + a) ∉ Metric.cthickening δ seg := by
    refine (C.eventually_linearIndependent_pushOff j).and (Eventually.and ?_ ?_)
    · have hcl : IsClosed (⋃ k : {k // k ≠ j}, range (C.curve k)) :=
        (isCompact_iUnion fun k : {k // k ≠ j} => C.toLink.isCompact_range_curve k).isClosed
      filter_upwards [eventually_shift_notMem (C.smooth j).continuous (C.periodic j)
        (C.isFraming j).smooth.continuous (C.isFraming j).periodic hcl fun x hx => by
          obtain ⟨⟨k, hk⟩, y, e⟩ := mem_iUnion.1 hx
          exact hk (C.eq_imp k j y x e).1] with r hr x k hk y e
      exact hr x (mem_iUnion.2 ⟨⟨k, hk⟩, y, e.symm⟩)
    · refine isCompact_Icc.eventually_forall_of_forall_eventually fun a ha => ?_
      have hc : Continuous fun z : ℝ × ℝ => C.pushOff j z.1 (t + z.2) :=
        (C.contDiff_uncurry_pushOff j).continuous.comp (by fun_prop :
          Continuous fun z : ℝ × ℝ => (z.1, t + z.2))
      refine hc.continuousAt.eventually_mem
        (Metric.isClosed_cthickening.isOpen_compl.mem_nhds fun hmem => ?_)
      refine disjoint_left.1 hclear hmem
        (Metric.self_subset_cthickening _ (.inr (.inr ⟨a, ha, ?_⟩)))
      simp [SpatialFramedLink.pushOff]
  obtain ⟨ρ, hρ, hann⟩ := Metric.eventually_nhds_iff.1 hann
  obtain ⟨ρ', hρ', hinj⟩ := Metric.eventually_nhds_iff.1 (C.eventually_pushOff_injective j)
  set width := min ρ ρ' / 2
  have hwidth : 0 < width := half_pos (lt_min hρ hρ')
  have hsmall : ∀ x ∈ Icc 0 width, |-(x * (κ / 5))| < ρ ∧ |-(x * (κ / 5))| < ρ' := fun x hx => by
    rw [abs_neg, abs_of_nonneg (mul_nonneg hx.1 (by positivity))]
    have h1 : x * (κ / 5) ≤ width := (mul_le_of_le_one_right hx.1 (by linarith)).trans hx.2
    have h2 : min ρ ρ' / 2 < min ρ ρ' := half_lt_self (lt_min hρ hρ')
    exact ⟨(h1.trans_lt h2).trans_le (min_le_left _ _),
      (h1.trans_lt h2).trans_le (min_le_right _ _)⟩
  have hgood := fun x hx => (hann (y := -(x * (κ / 5)))
    (by rw [Real.dist_eq, sub_zero]; exact (hsmall x hx).1))
  have shift : ∀ x τ, L₁.curve j τ - x • L₁.framing j τ =
      C.pushOff j (-(x * (κ / 5))) ((h j).toFun τ) := fun x τ => by
    show C.curve j _ - x • (κ / 5) • C.framing j _ = _
    rw [SpatialFramedLink.pushOff, smul_smul, neg_smul, sub_eq_add_neg]
  exact ⟨L₁, Equiv.refl _,
    { φ := φ
      a := L₁.curve i
      b := L₁.curve j
      va := L₁.framing i
      vb := L₁.framing j
      width := width
      width_pos := hwidth
      smooth_chart := P.contDiff_chart
      injective_chart := (P.isBandChart hκ hκ').injective
      pos_chart := P.det_fderiv_chart_pos hκ hκ'
      smooth_a := L₁.smooth i
      smooth_b := L₁.smooth j
      smooth_va := (L₁.isFraming i).smooth
      smooth_vb := (L₁.isFraming j).smooth
      periodic_a := L₁.periodic i
      periodic_b := L₁.periodic j
      periodic_va := (L₁.isFraming i).periodic
      periodic_vb := (L₁.isFraming j).periodic
      side_a := fun τ hτ => by
        obtain ⟨e1, e2⟩ := hi _ (habs τ hτ)
        show C.curve i ((h i).toFun τ) = _ ∧ (κ / 5) • C.framing i ((h i).toFun τ) = _
        rw [hhi, hhs τ hτ, e1, e2, vertical]
        constructor
        · refine (((P.chart_eq_left_iff hκ hκ' (a := 16 * κ * τ - 2 * κ) (b := 0)).2
            ⟨?_, ?_, ?_⟩).trans (by simp)).symm <;> simp
          ring
        · simp [BandAxes.up, P.side_of_le (show (-1 : ℝ) ≤ -(1 / 2) by norm_num)]
      side_b := fun τ hτ => by
        obtain ⟨e1, e2⟩ := hj _ (habs τ hτ)
        show C.curve j ((h j).toFun τ) = _ ∧ (κ / 5) • C.framing j ((h j).toFun τ) = _
        rw [hhj, hht τ hτ, e1, e2, vertical]
        constructor
        · refine (((P.chart_eq_right_iff hκ hκ' (a := 16 * κ * τ - 2 * κ) (b := 0)).2
            ⟨?_, ?_, ?_⟩).trans (by simp)).symm <;> simp
          ring
        · simp [BandAxes.up, P.side_of_ge (show (1 / 2 : ℝ) ≤ 1 by norm_num)]
      cube_a := fun τ q hq e => by
        rcases exists_mem_window (C.periodic i) (w := w) s ((h i).toFun τ) with ⟨a, ha, ea⟩ |
          ⟨a, ha, ea⟩
        · have e' : φ q = P.start + a • P.first + (0 : ℝ) • crossLeft P.axis P.first := by
            rw [zero_smul, add_zero, ← (hi a ha).1, ← ea]; exact e
          obtain ⟨h0, -, h2⟩ := (P.chart_eq_left_iff hκ hκ').1 e'
          exact ⟨h0, hq 1, (mul_eq_zero.1 h2).resolve_left (by positivity)⟩
        · exact absurd (show φ q ∈ K from e ▸ .inr (.inl ⟨a, ha, ea.symm⟩)) (hcube q hq)
      cube_b := fun τ q hq e => by
        rcases exists_mem_window (C.periodic j) (w := w) t ((h j).toFun τ) with ⟨a, ha, ea⟩ |
          ⟨a, ha, ea⟩
        · have e' : φ q = P.start + P.axis + a • P.second +
              (0 : ℝ) • crossLeft P.axis (-P.second) := by
            rw [zero_smul, add_zero, ← (hj a ha).1, ← ea]; exact e
          obtain ⟨h0, -, h2⟩ := (P.chart_eq_right_iff hκ hκ').1 e'
          exact ⟨h0, hq 1, (mul_eq_zero.1 h2).resolve_left (by positivity)⟩
        · exact absurd (show φ q ∈ K from e ▸ .inr (.inr ⟨a, ha, ea.symm⟩)) (hcube q hq)
      injective_a := fun x y e => (L₁.eq_imp i i x y e).2
      independent_a := fun x => L₁.linearIndependent_deriv_framing i x
      independent_b := fun x hx τ => by
        rw [funext (shift x)]
        have hd : HasDerivAt (fun τ => C.pushOff j (-(x * (κ / 5))) ((h j).toFun τ))
            (deriv (h j).toFun τ • deriv (C.pushOff j (-(x * (κ / 5)))) ((h j).toFun τ)) τ :=
          ((((C.contDiff_uncurry_pushOff j).comp (contDiff_const.prodMk contDiff_id)).differentiable
            (by simp) _).hasDerivAt.scomp τ ((h j).differentiable τ).hasDerivAt :)
        rw [hd.deriv]
        have h2 := LinearIndependent.pair_iff.1 ((hgood x hx).1 ((h j).toFun τ))
        refine LinearIndependent.pair_iff.2 fun a b e => ?_
        have := h2 (a * deriv (h j).toFun τ) (b * (κ / 5)) (by
          rw [mul_smul, mul_smul]; exact e)
        exact ⟨(mul_eq_zero.1 this.1).resolve_right ((h j).deriv_pos τ).ne',
          (mul_eq_zero.1 this.2).resolve_right (by positivity)⟩
      injective_annulus := fun x hx y hy τ τ' e => by
        rw [shift, shift] at e
        obtain ⟨e1, m, hm⟩ := hinj (y := (-(x * (κ / 5)), -(y * (κ / 5))))
          (by
            rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
            exact max_lt (hsmall x hx).2 (hsmall y hy).2) _ _ e
        refine ⟨mul_right_cancel₀ (b := κ / 5) (by positivity) (neg_injective e1), m,
          (h j).strictMono.injective ?_⟩
        rw [hm, (h j).map_add_int]
      annulus_ne_a := fun x hx τ τ' e => by
        rw [shift] at e
        exact (hgood x hx).2.1 _ i hij _ e
      annulus_ne_band := fun x hx τ q hq hq2 e => by
        rw [shift] at e
        rcases exists_mem_window (C.periodic_pushOff j (-(x * (κ / 5)))) (w := w) t
          ((h j).toFun τ) with ⟨a, ha, ea⟩ | ⟨a, ha, ea⟩
        · obtain ⟨-, -, h2⟩ := (P.chart_eq_right_iff hκ hκ' (q := q) (a := a)
            (b := -(x * (κ / 5)))).1 (by
              rw [show P.chart κ q = φ q from rfl, e, ea, SpatialFramedLink.pushOff, (hj a ha).1,
                (hj a ha).2])
          rw [hq2, mul_zero] at h2
          exact absurd h2 (by have := mul_pos hx.1 (show (0 : ℝ) < κ / 5 by positivity); linarith)
        · exact (hgood x (Ioc_subset_Icc_self hx)).2.2 a ha (ea ▸ e ▸ hnear q hq)
      isClosed_spectators := hS ▸ hspec.isClosed
      spectators_a := fun τ hτ => by
        obtain ⟨⟨k, hk⟩, x, e⟩ := mem_iUnion.1 hτ
        exact hk.1 (L₁.eq_imp k i x τ e).1
      spectators_annulus := fun x hx τ hτ => by
        change _ ∈ spectators L₁ i j at hτ
        rw [shift, hS] at hτ
        obtain ⟨⟨k, hk⟩, y, e⟩ := mem_iUnion.1 hτ
        exact (hgood x hx).2.1 _ k hk.2 y e.symm
      spectators_cube := disjoint_left.2 fun y ⟨q, hq, e⟩ hy => by
        subst e
        exact hcube q hq (.inl (hS ▸ hy)) },
    C.isIsotopicVia_reparameterised _ _ _, rfl, rfl, rfl, rfl⟩

/-- Any two components of a framed link are, after an isotopy, at the sides of a band that misses
the others. -/
theorem exists_slideData (L : SpatialFramedLink) {i j : Fin L.numComponents} (hij : i ≠ j) :
    ∃ (L₁ : SpatialFramedLink) (e : Fin L.numComponents ≃ Fin L₁.numComponents)
      (D : SlideData (spectators L₁ (e i) (e j))), L.IsIsotopicVia L₁ e ∧
      D.a = L₁.curve (e i) ∧ D.va = L₁.framing (e i) ∧
      D.b = L₁.curve (e j) ∧ D.vb = L₁.framing (e j) := by
  obtain ⟨A, e₀, s, t, hA, hfree⟩ := L.exists_isIsotopicVia_isFreeSegment hij
  set u := A.curve (e₀ j) t - A.curve (e₀ i) s
  have hu : u ≠ 0 := sub_ne_zero.2 fun h =>
    e₀.injective.ne hij.symm (A.eq_imp _ _ _ _ h).1
  let P : BandAxes := ⟨A.curve (e₀ i) s, u, _, _, hfree.normal_left, hfree.normal_right,
    hfree.independent, hu⟩
  have hZ : ∀ v : E3, v ≠ 0 → ⟪v, u⟫ = 0 → LinearIndependent ℝ ![v, crossLeft u v] :=
    fun v hv hvu => LinearIndependent.pair_iff.2 fun a b h =>
      eq_zero_of_smul_add_crossLeft hu hv hvu h
  obtain ⟨B, e₁, w₁, hw₁, hB, hBi, hBk, hBoff⟩ :=
    A.exists_isIsotopicVia_straight (e₀ i) s (hZ P.first (P.independent.ne_zero 0) P.normal_first)
  have hne : e₁ (e₀ j) ≠ e₁ (e₀ i) := e₁.injective.ne (e₀.injective.ne hij.symm)
  have hBj := (hBk (e₀ j) (e₀.injective.ne hij.symm)).1
  obtain ⟨C, e₂, w₂, hw₂, hC, hCj, hCk, hCoff⟩ := B.exists_isIsotopicVia_straight (e₁ (e₀ j)) t
    (Z := crossLeft u (-P.second)) (by
      rw [hBj]
      have h := LinearIndependent.pair_iff.1 (hZ (-P.second)
        (neg_ne_zero.2 (P.independent.ne_zero 1))
        (show ⟪-P.second, P.axis⟫ = 0 by rw [inner_neg_left, P.normal_second, neg_zero]))
      exact LinearIndependent.pair_iff.2 fun a b e => by
        obtain ⟨h1, h2⟩ := h (-a) b (by rw [neg_smul_neg]; exact e)
        exact ⟨neg_eq_zero.1 h1, h2⟩)
  simp only [hBj] at hCj hCoff
  have hCi := hCk (e₁ (e₀ i)) hne.symm
  obtain ⟨L₁, e₃, D, hD, h₁, h₂, h₃, h₄⟩ := exists_slideData_of_straight C
    (e₂.injective.ne hne.symm) P (s := s) (t := t) (w := min (min w₁ w₂) (1 / 4))
    (lt_min (lt_min hw₁ hw₂) (by norm_num))
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
    (fun a ha => by
      have h := hBi a (ha.trans ((min_le_left _ _).trans (min_le_left _ _)))
      rw [hCi.1, hCi.2]
      exact h)
    (fun a ha => by
      have h := hCj a (ha.trans ((min_le_left _ _).trans (min_le_right _ _)))
      refine ⟨h.1.trans ?_, h.2⟩
      simp [P, u])
    (fun c hc k x e => by
      have hA' : ∀ k' y, P.start + c • P.axis ≠ A.curve k' y := fun k' y e' =>
        hfree.free c hc k' y (by rw [AffineMap.lineMap_apply_module', add_comm]; exact e')
      have hB' : ∀ k' y, P.start + c • P.axis ≠ B.curve k' y := fun k' y e' => by
        obtain ⟨k', rfl⟩ := e₁.surjective k'
        by_cases hk : k' = e₀ i
        · subst hk
          rcases hBoff y with h | h
          · exact hA' _ _ (e'.trans h)
          · refine h ?_
            rw [← e', add_sub_cancel_left, real_inner_smul_left, real_inner_comm]
            exact mul_eq_zero_of_right _ P.normal_first
        · exact hA' _ _ (e'.trans (congrFun (hBk k' hk).1 y))
      obtain ⟨k, rfl⟩ := e₂.surjective k
      by_cases hk : k = e₁ (e₀ j)
      · subst hk
        rcases hCoff x with h | h
        · exact hA' _ _ (e.trans h)
        · refine h ?_
          rw [← e, show P.start + c • P.axis - A.curve (e₀ j) t = (c - 1) • P.axis by
            simp only [P, u]; module, real_inner_smul_left, real_inner_comm]
          exact mul_eq_zero_of_right _ P.normal_second
      · exact hB' _ _ (e.trans (congrFun (hCk k hk).1 x)))
  exact ⟨L₁, ((e₀.trans e₁).trans e₂).trans e₃, D, ((hA.trans hB).trans hC).trans hD,
    h₁, h₂, h₃, h₄⟩

end Canon.Skein.Slide

end
