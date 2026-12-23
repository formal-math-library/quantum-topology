import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.DiscBundle
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Crossings

/-!
# Straightening a graph next to a regular level in the column of a disc

A graph that crosses a level transversally inside a smaller disc becomes, by an isotopy with
compact support in the open column over the unit disc, straight over a short interval of levels
there: vertical segments at equally spaced places of the first axis, framed along it to the left.

## Main definitions

* `Canon.EmbeddedRibbonGraph.IsStraightWindow`

## Main results

* `Canon.EmbeddedRibbonGraph.exists_isStraightWindow`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

namespace EmbeddedRibbonGraph

/-- Over the levels at distance at most `δ` from `t`, in the cylinder of squared radius `b`, the
graph consists of vertical segments at the equally spaced places of the first axis, of the colours
and directions `s`, framed along the axis to the left. -/
structure IsStraightWindow
    (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (b t δ : ℝ)
    (s : List (TangleEnd κ)) : Prop where
  coupon_notMem : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, |T.coupon c p 2 - t| ≤ δ →
    ¬T.coupon c p 0 ^ 2 + T.coupon c p 1 ^ 2 ≤ b
  exists_place : ∀ a, ∀ u ∈ T.domain a, |T.curve a u 2 - t| ≤ δ →
    T.curve a u 0 ^ 2 + T.curve a u 1 ^ 2 ≤ b →
    ∃ j : Fin s.length, T.curve a u 0 = Skein.lanePlace s.length j ∧ T.curve a u 1 = 0 ∧
      T.strandColour a = (s.get j).1 ∧ ∃ v w : ℝ, v * w < 0 ∧
        0 < (bif (s.get j).2 then v else -v) ∧
        T.velocity a u = v • EuclideanSpace.single 2 1 ∧
        ((T.band a u).2 : EuclideanSpace ℝ (Fin 3)) = w • EuclideanSpace.single 0 1
  exists_param : ∀ j : Fin s.length, ∀ z ∈ Icc (t - δ) (t + δ), ∃ a, ∃ u ∈ T.domain a,
    T.curve a u = !₂[Skein.lanePlace s.length j, 0, z]

/-- A graph with a regular level `t` whose points near the level lie inside a disc of squared
radius `a < 1`, or outside the radius `b`, is straightened next to the level by an isotopy with
compact support in the open column, which keeps the points near the level inside the unit disc. -/
theorem exists_isStraightWindow
    (S : EmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))) {a b η t : ℝ}
    (ha : 1 / 2 ≤ a) (ha1 : a < 1) (hb : 1 < b) (hη : 0 < η) (ht : |t| ≤ η / 4)
    (hclear : ∀ x ∈ S.image, |x 2| ≤ η → x 0 ^ 2 + x 1 ^ 2 ≤ b → x 0 ^ 2 + x 1 ^ 2 < a)
    (hcoupon : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, S.coupon c p 2 ≠ t)
    (hreg : ∀ (e : S.Strand), ∀ x ∈ S.domain e, S.curve e x 2 = t →
      x ∈ interior (S.domain e) ∧ deriv (fun y => S.curve e y 2) x ≠ 0) :
    ∃ (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ h) (hi : Injective h)
      (hm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) h x)) (ρ δ : ℝ) (s : List (TangleEnd κ)),
      IsIsotopicToIdIn (𝓡 3) {x | x 0 ^ 2 + x 1 ^ 2 < 1} h ∧ (a ≤ ρ ∧ ρ < 1 ∧ 0 < δ ∧ δ ≤ η / 16) ∧
      (∀ x ∈ (S.map hs hi hm).image, |x 2| ≤ η → x 0 ^ 2 + x 1 ^ 2 ≤ b →
        x 0 ^ 2 + x 1 ^ 2 ≤ ρ) ∧
      (S.map hs hi hm).IsStraightWindow b t δ s := by
  classical
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  -- the coordinates of the column
  have h1a : 0 < 1 - a := by linarith
  set k : ℝ := √(4 * a / (1 - a) + 1)
  have hk : 0 < k := Real.sqrt_pos.2 (by positivity)
  have hk2 : k ^ 2 * (1 - a) = 4 * a + (1 - a) := by
    rw [Real.sq_sqrt (by positivity), add_mul, one_mul, div_mul_cancel₀ _ h1a.ne']
  obtain ⟨hemb, hld, hbij, hrange⟩ := isOpenEmbedding_discColumn hk.ne'
  obtain ⟨G, -, -, hEG⟩ := exists_discColumn_inverse hk.ne'
  set E := discColumn k
  have hEs : ContMDiff (𝓡 3) (𝓡 3) ∞ E := (contDiff_discColumn k).contMDiff
  have hEd : Differentiable ℝ E := (contDiff_discColumn k).differentiable (by simp)
  have hG : ∀ x : EuclideanSpace ℝ (Fin 3), x 0 ^ 2 + x 1 ^ 2 < a →
      E (G x) = x ∧ G x 1 ^ 2 + G x 2 ^ 2 ≤ 1 / 4 := fun x hx => by
    obtain ⟨h1, h2⟩ := hEG x (hx.trans ha1)
    refine ⟨h1, ?_⟩
    rw [h2, div_le_iff₀ (mul_pos (by positivity) (by linarith))]
    nlinarith [sq_nonneg k, mul_le_mul_of_nonneg_left hx.le (sq_nonneg k)]
  set B : Set (EuclideanSpace ℝ (Fin 3)) := {q | |q 0| ≤ η ∧ q 1 ^ 2 + q 2 ^ 2 ≤ 1 / 4}
  have hBc : IsCompact B := by
    have hc : ∀ m : Fin 3, Continuous fun q : EuclideanSpace ℝ (Fin 3) => q m := fun m =>
      (EuclideanSpace.proj (𝕜 := ℝ) m).continuous
    refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le (hc 0).abs continuous_const).inter
      (isClosed_le (((hc 1).pow 2).add ((hc 2).pow 2)) continuous_const)) ?_
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := η + 1)).subset
      fun q hq => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_iff, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : q 0 ^ 2 ≤ η ^ 2 := sq_le_sq' (abs_le.1 hq.1).1 (abs_le.1 hq.1).2
    exact ⟨by linarith, by nlinarith [hq.2]⟩
  have hmemB : ∀ y ∈ S.image, |y 2| ≤ η → y 0 ^ 2 + y 1 ^ 2 ≤ b →
      G y ∈ B ∧ E (G y) = y := fun y hy hyz hyr => by
    obtain ⟨h1, h2⟩ := hG y (hclear y hy hyz hyr)
    refine ⟨⟨?_, h2⟩, h1⟩
    rw [show G y 0 = E (G y) 2 from (discColumn_apply_two k (G y)).symm, h1]
    exact hyz
  -- the crossings
  obtain ⟨ι, hι, c, F, σ, col, δ₀, hδ₀, hδ₀η, hcs, hFs, hcinj, hcB, hLI, hσ, hcoup, hcov, hall⟩ :=
    S.exists_crossings_of_chart hEs hemb hbij hBc (t := t) (show 0 < η / 8 by positivity)
      (fun c p hp hm => by
        obtain ⟨q, ⟨-, hq⟩, he⟩ := hm
        exact hcoupon c p hp (by rw [← he, discColumn_apply_two, hq]))
      (fun e x hx hm => by
        obtain ⟨q, ⟨-, hq⟩, he⟩ := hm
        obtain ⟨hint, hd⟩ := hreg e x hx (by rw [← he, discColumn_apply_two, hq])
        refine ⟨hint, fun h0 => hd ?_⟩
        rw [← h0]
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [(S.contMDiffAt_curve hint).continuousAt.preimage_mem_nhds
          (hemb.isOpen_range.mem_nhds ⟨q, he⟩)] with u hu
        obtain ⟨p, hp⟩ := hu
        rw [← hp, leftInverse_invFun hemb.injective p, discColumn_apply_two])
  have := Fintype.ofFinite ι
  set e := Fintype.equivFin ι
  set lane : ι → ℝ := fun i => Skein.lanePlace (Fintype.card ι) (e i)
  have hlane : ∀ i, lane i ^ 2 < a := fun i => by
    have := abs_lt.1 (Skein.abs_lanePlace_lt (Fintype.card ι) (e i))
    nlinarith
  -- the places in the coordinates
  set bp : ι → Skein.Level.Plane := fun i => !₂[G !₂[lane i, 0, 0] 1, 0]
  have hlaneG : ∀ i, E (G !₂[lane i, 0, 0]) = !₂[lane i, 0, 0] ∧
      G !₂[lane i, 0, 0] 2 = 0 ∧ G !₂[lane i, 0, 0] 1 ^ 2 ≤ 1 / 4 := fun i => by
    obtain ⟨h1, h2⟩ := hG !₂[lane i, 0, 0] (by simpa using hlane i)
    have h3 : G !₂[lane i, 0, 0] 2 = 0 := by
      have h4 : E (G !₂[lane i, 0, 0]) 1 = 0 := by rw [h1]; simp
      have hpos : 0 < √(1 + k ^ 2 * (G !₂[lane i, 0, 0] 1 ^ 2 + G !₂[lane i, 0, 0] 2 ^ 2)) := by
        positivity
      simpa [E, discColumn, hk.ne', hpos.ne'] using h4
    exact ⟨h1, h3, by rw [h3] at h2; linarith⟩
  have hEb : ∀ i r, E (Skein.Level.join r (bp i)) = !₂[lane i, 0, r] := fun i r => by
    obtain ⟨h1, h3, -⟩ := hlaneG i
    have h0 : E (G !₂[lane i, 0, 0]) 0 = lane i := by rw [h1]; simp
    ext m
    fin_cases m
    · simpa [E, discColumn, bp, Skein.Level.join, h3] using h0
    · simp [E, discColumn, bp, Skein.Level.join]
    · simp [E, discColumn, bp, Skein.Level.join]
  have hbinj : Injective bp := fun i j hij => by
    have h := congrArg (fun x => E (Skein.Level.join 0 x)) hij
    simp only [hEb] at h
    have hl : lane i = lane j := by simpa using congrArg (fun x => x 0) h
    exact e.injective ((Skein.lanePlace_strictMono _).injective hl)
  have hbsq : ∀ i, bp i ∈ Skein.Level.square := fun i => by
    refine ⟨?_, by simp [bp]⟩
    have := (hlaneG i).2.2
    simp only [bp, Matrix.cons_val_zero]
    exact abs_lt_of_sq_lt_sq (by linarith) zero_le_one
  have hcsq : ∀ i, c i t ∈ Skein.Level.square := fun i => by
    obtain ⟨-, h2⟩ := hcB i
    simp [Skein.Level.join] at h2
    exact ⟨abs_lt_of_sq_lt_sq (by nlinarith) zero_le_one,
      abs_lt_of_sq_lt_sq (by nlinarith) zero_le_one⟩
  obtain ⟨g, D, δ, hδ, hδ', hD, hDsq, hgs, hgC, hg0, hgi, hgd, hglev, hgline⟩ :=
    Skein.Level.exists_framed_straightening hδ₀ hcs hcinj hcsq hbinj hbsq hFs hLI
      (σ := fun i => -σ i) (fun i => by rcases hσ i with h | h <;> simp [h])
  set C := Skein.Level.columns (t - δ₀) (t + δ₀) D
  set h₂ := extendById E (g 1)
  have hh₂ : IsIsotopicToIdIn (𝓡 3) {x | x 0 ^ 2 + x 1 ^ 2 < 1} h₂ :=
    isIsotopicToIdIn_extendById_of_supported hld hemb.injective hrange.subset
      ⟨g, C, Skein.Level.isCompact_columns _ _ hD, hgs, hgC, hg0, rfl, hgi, hgd⟩
  have hh₂E : ∀ p, h₂ (E p) = E (g 1 p) := fun p => extendById_apply hemb.injective _ p
  have hgp : ∀ p ∈ C, g 1 p ∈ C := fun p hp => by
    by_contra hn
    exact hn (by rw [hgi 1 (hgC 1 _ hn)]; exact hp)
  have hmoved : ∀ y, h₂ y ≠ y → |y 2| ≤ η ∧ y 0 ^ 2 + y 1 ^ 2 ≤ b := fun y hy => by
    by_cases hyr : y ∈ range E
    · obtain ⟨p, rfl⟩ := hyr
      by_cases hpC : p ∈ C
      · have h0 := (Skein.Level.mem_columns.1 hpC).1
        refine ⟨?_, ((discColumn_radius_lt_one k p).trans hb).le⟩
        rw [discColumn_apply_two, abs_le]
        constructor <;> linarith [h0.1, h0.2]
      · exact absurd (by rw [hh₂E, hgC 1 p hpC]) hy
    · exact absurd (extend_apply' _ _ _ hyr) hy
  set ρ := max a (k ^ 2 * 2 / (1 + k ^ 2 * 2))
  have hρ : ρ < 1 := max_lt ha1 (by rw [div_lt_one (by positivity)]; linarith)
  -- a point moved near the level comes from the box, and stays inside the disc
  have hkey : ∀ y ∈ S.image, |h₂ y 2| ≤ η → h₂ y 0 ^ 2 + h₂ y 1 ^ 2 ≤ b →
      ∃ p ∈ B, y = E p ∧ h₂ y = E (g 1 p) ∧ h₂ y 0 ^ 2 + h₂ y 1 ^ 2 ≤ ρ := fun y hy hz2 hzr => by
    obtain ⟨hy2, hyr⟩ : |y 2| ≤ η ∧ y 0 ^ 2 + y 1 ^ 2 ≤ b := by
      by_cases hfix : h₂ y = y
      · exact ⟨by rw [← hfix]; exact hz2, by rw [← hfix]; exact hzr⟩
      · exact hmoved y hfix
    obtain ⟨hpB, hpy⟩ := hmemB y hy hy2 hyr
    have hzE : h₂ y = E (g 1 (G y)) := by rw [← hh₂E, hpy]
    refine ⟨G y, hpB, hpy.symm, hzE, ?_⟩
    by_cases hpC : G y ∈ C
    · have hq := hDsq (Skein.Level.mem_columns.1 (hgp (G y) hpC)).2
      have h1 := (sq_lt_one_iff_abs_lt_one _).2 hq.1
      have h2 := (sq_lt_one_iff_abs_lt_one _).2 hq.2
      simp [Skein.Level.across_apply, -sq_lt_one_iff_abs_lt_one] at h1 h2
      rw [hzE, discColumn_radius]
      refine le_max_of_le_right ((div_le_div_iff₀ (by positivity) (by positivity)).2 ?_)
      nlinarith [mul_le_mul_of_nonneg_left
        (show g 1 (G y) 1 ^ 2 + g 1 (G y) 2 ^ 2 ≤ 2 by linarith) (sq_nonneg k)]
    · rw [hzE, hgC 1 _ hpC, hpy]
      exact le_max_of_le_left (hclear y hy hy2 hyr).le
  set sl : List (TangleEnd κ) :=
    List.ofFn fun j => (col (e.symm j), decide (σ (e.symm j) = 1))
  have hlen : sl.length = Fintype.card ι := List.length_ofFn
  have hget : ∀ j : Fin sl.length, sl.get j =
      (col (e.symm (Fin.cast hlen j)), decide (σ (e.symm (Fin.cast hlen j)) = 1)) := fun j => by
    simp [sl, List.get_eq_getElem]
    exact ⟨rfl, Iff.rfl⟩
  have hplace : ∀ j : Fin sl.length, Skein.lanePlace sl.length j =
      lane (e.symm (Fin.cast hlen j)) := fun j => by
    simp [lane, Skein.lanePlace, hlen]
  obtain ⟨φ, hφ⟩ := hh₂.exists_diffeomorph
  have hm₂ : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) h₂ x) := fun x => by
    rw [← hφ]; exact (φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  have hwin : ∀ {z : ℝ}, |z - t| ≤ δ → |z| ≤ η := fun {z} hz => by
    obtain ⟨h1, h2⟩ := abs_le.1 hz
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨h₂, hh₂.contMDiff, hh₂.bijective.injective, hm₂, ρ, δ, sl, hh₂,
    ⟨le_max_left _ _, hρ, hδ, by linarith⟩, fun x hx hxz hxr => ?_, ⟨fun c p hp hpt hpr => ?_,
    fun e' u hu hut hur => ?_, fun j z hz => ?_⟩⟩
  · rw [EmbeddedRibbonGraph.image_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact (hkey y hy hxz hxr).choose_spec.2.2.2
  · change |h₂ (S.coupon c p) 2 - t| ≤ δ at hpt
    obtain ⟨q, hq, hcq, hzq, -⟩ :=
      hkey (S.coupon c p) (.inr (mem_iUnion.2 ⟨c, p, hp, rfl⟩)) (hwin hpt) hpr
    rw [hzq, discColumn_apply_two] at hpt
    exact hcoup c p hp q hq ((hglev q hpt).trans_lt hδ') hcq
  · change S.Strand at e'
    rw [EmbeddedRibbonGraph.curve_map] at hut hur
    obtain ⟨p, hp, hpy, hzp, -⟩ :=
      hkey (S.curve e' u) (.inl (mem_iUnion.2 ⟨e', u, hu, rfl⟩)) (hwin hut) hur
    rw [hzp, discColumn_apply_two] at hut
    have hp0 := hglev p hut
    obtain ⟨i, hpi, hcol, v, hv, hvel, hband⟩ := hall e' u hu p hp (hp0.trans_lt hδ') hpy
    have hgpi : g 1 p = Skein.Level.join (p 0) (bp i) := by
      conv_lhs => rw [← hpi]
      exact (hgline i).1 (p 0) hp0
    have hr : |p 0 - t| ≤ δ := by simpa [hgpi] using hut
    have hcurve : (S.map hh₂.contMDiff hh₂.bijective.injective hm₂).curve e' u =
        !₂[lane i, 0, p 0] := by
      rw [EmbeddedRibbonGraph.curve_map, hzp, hgpi, hEb]
    obtain ⟨a', ha', ha''⟩ := (hgline i).2 (p 0) hr
    rw [hpi] at ha''
    -- the derivatives
    have hg1 : Differentiable ℝ (g 1) :=
      ((hgs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) :)
    have hline : fderiv ℝ (g 1) p (Skein.Level.join 1 (deriv (c i) (p 0))) =
        EuclideanSpace.single 0 1 := by
      have hIoo : p 0 ∈ Ioo (t - δ₀) (t + δ₀) := by
        obtain ⟨h3, h4⟩ := abs_le.1 hp0
        constructor <;> linarith
      have hj := Skein.Level.hasDerivAt_join (((hcs i).contDiffAt
        (isOpen_Ioo.mem_nhds hIoo)).differentiableAt (by simp)).hasDerivAt
      have hcon : HasDerivAt (fun r => Skein.Level.join r (bp i)) (EuclideanSpace.single 0 1)
          (p 0) := by
        have h := (hasDerivAt_id' (p 0)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
          |>.const_add (Skein.Level.join 0 (bp i))
        rw [one_smul] at h
        refine h.congr_of_eventuallyEq (.of_forall fun r => ?_)
        ext k; fin_cases k <;> simp [Skein.Level.join]
      refine ((hg1 p).hasFDerivAt.comp_hasDerivAt_of_eq (p 0) hj hpi.symm).unique
        (hcon.congr_of_eventuallyEq ?_)
      filter_upwards [Metric.closedBall_mem_nhds (p 0) hδ] with r hr'
      refine (hgline i).1 r ?_
      rw [Metric.mem_closedBall, Real.dist_eq] at hr'
      have := abs_sub_le r (p 0) t
      linarith
    have hdiff : ∀ w, mfderiv (𝓡 3) (𝓡 3) h₂ (E p) (mfderiv (𝓡 3) (𝓡 3) E p w) =
        fderiv ℝ E (Skein.Level.join (p 0) (bp i)) (fderiv ℝ (g 1) p w) := fun w => by
      have hd : Differentiable ℝ h₂ :=
        (contMDiff_iff_contDiff.1 hh₂.contMDiff).differentiable (by simp)
      have h1 := fderiv_comp p (hd (E p)) (hEd p)
      rw [show h₂ ∘ E = E ∘ g 1 from funext hh₂E, fderiv_comp p (hEd _) (hg1 p), hgpi] at h1
      rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]
      exact (DFunLike.congr_fun h1 w).symm
    obtain ⟨hE2, cc, hcc, hE0⟩ := fderiv_discColumn_axis hk (p 0) (bp i 0)
    have hq : Skein.Level.join (p 0) (bp i) = !₂[p 0, bp i 0, 0] := by
      ext m; fin_cases m <;> simp [Skein.Level.join, bp]
    rw [← hq] at hE2 hE0
    refine ⟨Fin.cast hlen.symm (e i), ?_, ?_, ?_, v, a' * cc, ?_, ?_, ?_, ?_⟩
    · rw [hcurve, hplace]; simp
    · rw [hcurve]; simp
    · rw [hget]; simp; exact hcol
    · rcases hσ i with h | h <;> rw [h] at hv ha'
      · nlinarith [mul_pos (mul_pos hv ha') hcc]
      · nlinarith [mul_pos (mul_pos hv ha') hcc]
    · rw [hget]
      rcases hσ i with h | h <;> rw [h] at hv <;> simp [h] <;> norm_num <;> linarith
    · refine (S.velocity_map _ _ _ e' hu).trans ?_
      rw [hvel, hpy]
      refine (hdiff _).trans ?_
      rw [map_smul, hline, map_smul, hE2]
    · refine (congrArg (fun z : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) =>
        (z.2 : EuclideanSpace ℝ (Fin 3))) (S.band_map _ _ _ e' u)).trans ?_
      show mfderiv (𝓡 3) (𝓡 3) h₂ (S.curve e' u) (S.band e' u).2 = _
      rw [hband, hpy]
      refine (hdiff _).trans ?_
      rw [ha'', show (!₂[0, a', 0] : EuclideanSpace ℝ (Fin 3)) = a' • EuclideanSpace.single 1 1 by
        ext m; fin_cases m <;> simp, map_smul, hE0, smul_smul]
      rfl
  · set i := e.symm (Fin.cast hlen j)
    have hr' : |z - t| ≤ δ := abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
    obtain ⟨e', u, hu, hau⟩ := hcov i z ⟨by linarith [hz.1], by linarith [hz.2]⟩
    refine ⟨e', u, hu, (S.curve_map _ _ _ e' u).trans ?_⟩
    rw [hau, hh₂E, (hgline i).1 z (by linarith), hEb, hplace]

end EmbeddedRibbonGraph

end Canon
