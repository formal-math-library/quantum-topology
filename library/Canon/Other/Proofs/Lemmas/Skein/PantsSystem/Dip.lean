import Canon.Other.Proofs.Lemmas.Skein.PantsSystem.Arcs
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Dipping graphs across the standard planar region

A multiple of the upper rim turned downwards, plus a simple pole at either end of an interval, is a
convex function on the interval. Its graph leaves the region exactly once at each end: through the
upper rim, or through a hole in which the interval is made to start.

## Main definitions

* `Canon.StandardSurface.dip`: the function.
* `Canon.StandardSurface.graphArc`: the part of a graph in the region.

## Main results

* `Canon.StandardSurface.isSectionArc_graphArc`: such a part is an arc with ends on the boundary.
* `Canon.StandardSurface.exists_left_rim`, `Canon.StandardSurface.exists_right_rim`: the crossings
  of the upper rim.

-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Canon.StandardSurface

open HandlebodyProfile

variable {g : ℕ}

/-- The part in the region of a graph over an open interval. -/
def graphArc (g : ℕ) (f : ℝ → ℝ) (lo hi : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Ioo lo hi ∧ InRegion g q ∧ q.2 = f q.1}

/-- The factor of a circle along a graph. -/
def graphFactor (g : ℕ) (f : ℝ → ℝ) (k : Option (Fin g)) (x : ℝ) : ℝ :=
  factor g k !₂[x, f x, 0]

/-- Where the factor of a circle along a graph has a simple zero, so has the profile. -/
theorem fderiv_planeProfile_graph_ne_zero {f : ℝ → ℝ} {x : ℝ} {k : Option (Fin g)}
    (hf : DifferentiableAt ℝ f x) (h0 : graphFactor g f k x = 0)
    (hne : deriv (graphFactor g f k) x ≠ 0) :
    fderiv ℝ (planeProfile g) (x, f x) (1, deriv f x) ≠ 0 := by
  obtain ⟨c, hc, hD⟩ := exists_fderiv_planeProfile (q := (x, f x)) (k := k) h0
  rw [hD]
  refine mul_ne_zero hc fun e => hne ?_
  have h2 := hf.hasDerivAt.pow 2
  cases k with
  | none =>
    have h : HasDerivAt (graphFactor g f none) _ x :=
      ((((hasDerivAt_id x).pow 2).add h2).const_sub ((3 * (g : ℝ) + 2) ^ 2)).congr_of_eventuallyEq
        (.of_forall fun y => by simp [graphFactor, factor])
    rw [h.deriv]
    simp [centre] at e ⊢
    linarith
  | some i =>
    have h : HasDerivAt (graphFactor g f (some i)) _ x :=
      (((((hasDerivAt_id x).sub_const (3 * (((i : ℕ) : ℝ) + 1))).pow 2).add h2).sub_const
        1).congr_of_eventuallyEq (.of_forall fun y => by simp [graphFactor, factor])
    rw [h.deriv]
    simp [centre] at e ⊢
    linarith

/-- The differential of the equation of a graph. -/
theorem fderiv_graph {f : ℝ → ℝ} {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q.1) (v : ℝ × ℝ) :
    fderiv ℝ (fun w : ℝ × ℝ => w.2 - f w.1) q v = v.2 - deriv f q.1 * v.1 := by
  have h : HasFDerivAt (fun w : ℝ × ℝ => w.2 - f w.1)
      (ContinuousLinearMap.snd ℝ ℝ ℝ - deriv f q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_snd.sub (hf.hasDerivAt.comp_hasFDerivAt q hasFDerivAt_fst)
  simp [h.fderiv]

/-- A graph crosses every vertical line transversely. -/
theorem graph_vertical {f : ℝ → ℝ} {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q.1) (v : ℝ × ℝ)
    (hv : fderiv ℝ (fun w : ℝ × ℝ => w.2 - f w.1) q v = 0) (h1 : v.1 = 0) : v = 0 := by
  rw [fderiv_graph hf, h1, mul_zero, sub_zero] at hv
  exact Prod.ext h1 hv

/-- The part of a graph in the region is an arc with ends on the boundary, if it is inside over
an interval, outside beyond it, and at either end of the interval crosses a circle
transversely. -/
theorem isSectionArc_graphArc {f : ℝ → ℝ} {lo hi x₀ x₁ : ℝ} {k₀ k₁ : Option (Fin g)}
    (hf : ContDiffOn ℝ ∞ f (Ioo lo hi)) (h₀ : lo < x₀) (h₀₁ : x₀ < x₁) (h₁ : x₁ < hi)
    (hout : ∀ x ∈ Ioo lo hi, x ∉ Icc x₀ x₁ → ∃ k, graphFactor g f k x < 0)
    (hin : ∀ x ∈ Ioo x₀ x₁, ∀ k, 0 < graphFactor g f k x)
    (hk₀ : graphFactor g f k₀ x₀ = 0) (hd₀ : deriv (graphFactor g f k₀) x₀ ≠ 0)
    (hk₁ : graphFactor g f k₁ x₁ = 0) (hd₁ : deriv (graphFactor g f k₁) x₁ ≠ 0) :
    IsSectionArc g (fun q => q.2 - f q.1) {q | q.1 ∈ Ioo lo hi} (graphArc g f lo hi)
        (x₀, f x₀) (x₁, f x₁) ∧
      graphArc g f lo hi = (fun x => (x, f x)) '' Icc x₀ x₁ := by
  have hsub : Icc x₀ x₁ ⊆ Ioo lo hi := fun x hx => ⟨h₀.trans_le hx.1, hx.2.trans_lt h₁⟩
  have hreg : ∀ x ∈ Icc x₀ x₁, InRegion g (x, f x) := by
    intro x hx k
    rcases eq_or_lt_of_le hx.1 with rfl | h
    · rcases eq_or_ne k k₀ with rfl | hne
      exacts [hk₀.ge, (factor_pos_of_nonpos hk₀.le hne.symm).le]
    rcases eq_or_lt_of_le hx.2 with rfl | h'
    · rcases eq_or_ne k k₁ with rfl | hne
      exacts [hk₁.ge, (factor_pos_of_nonpos hk₁.le hne.symm).le]
    exact (hin x ⟨h, h'⟩ k).le
  have hS : graphArc g f lo hi = (fun x => (x, f x)) '' Icc x₀ x₁ := by
    ext ⟨x, y⟩
    refine ⟨fun ⟨hx, hr, hy⟩ => ⟨x, by_contra fun hn => ?_, Prod.ext rfl hy.symm⟩, ?_⟩
    · obtain ⟨k, hk⟩ := hout x hx hn
      simp only at hy
      exact (hr k).not_gt (by simpa [graphFactor, hy] using hk)
    · rintro ⟨u, hu, he⟩
      cases he
      exact ⟨hsub hu, hreg x hu, rfl⟩
  have hd : ∀ x ∈ Ioo lo hi, DifferentiableAt ℝ f x := fun x hx =>
    (hf.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hx)
  have hc : ContinuousOn (fun x => (x, f x)) (Icc x₀ x₁) :=
    continuousOn_id.prodMk (hf.continuousOn.mono hsub)
  refine ⟨{
    isOpen := isOpen_Ioo.preimage continuous_fst
    contDiffOn := contDiff_snd.contDiffOn.sub (hf.comp contDiff_fst.contDiffOn fun q hq => hq)
    eq_level := ?_
    isCompact := hS ▸ isCompact_Icc.image_of_continuousOn hc
    isPreconnected := hS ▸ isPreconnected_Icc.image _ hc
    ne_ends := fun e => h₀₁.ne (congrArg Prod.fst e)
    zero_iff := ?_
    regular := ?_
    transverse := ?_ }, hS⟩
  · ext q
    simp [graphArc, sub_eq_zero]
  · intro q
    rw [hS]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, h⟩
      rcases eq_or_lt_of_le hx.1 with rfl | ha
      · exact .inl rfl
      rcases eq_or_lt_of_le hx.2 with rfl | hb
      · exact .inr rfl
      exact absurd h (profile_pos_iff.2 (hin x ⟨ha, hb⟩)).ne'
    · rintro (rfl | rfl)
      exacts [⟨⟨x₀, ⟨le_rfl, h₀₁.le⟩, rfl⟩, profile_eq_zero hk₀⟩,
        ⟨⟨x₁, ⟨h₀₁.le, le_rfl⟩, rfl⟩, profile_eq_zero hk₁⟩]
  · rintro q ⟨hq, -⟩ h
    have := fderiv_graph (hd q.1 hq) (0, 1)
    rw [h] at this
    simp at this
  · intro q hq v hv hv'
    obtain ⟨x, k, hxI, rfl, hk, hne⟩ : ∃ x k, x ∈ Ioo lo hi ∧ q = (x, f x) ∧
        graphFactor g f k x = 0 ∧ deriv (graphFactor g f k) x ≠ 0 := by
      rcases hq with rfl | rfl
      exacts [⟨_, _, hsub ⟨le_rfl, h₀₁.le⟩, rfl, hk₀, hd₀⟩,
        ⟨_, _, hsub ⟨h₀₁.le, le_rfl⟩, rfl, hk₁, hd₁⟩]
    have := fderiv_planeProfile_graph_ne_zero (hd x hxI) hk hne
    rw [fderiv_graph (hd x hxI), sub_eq_zero] at hv
    have hv1 : v = v.1 • ((1 : ℝ), deriv f x) := by
      ext <;> simp [hv, mul_comm]
    rw [hv1, map_smul, smul_eq_zero] at hv'
    rcases hv' with h | h
    · exact Prod.ext h (by simp [hv, h])
    · exact absurd h this

/-- The upper rim turned downwards with the factor `c`, plus simple poles at two abscissae. -/
def dip (g : ℕ) (c A B l r x : ℝ) : ℝ := A / (x - l) + B / (r - x) - c * rim g x

/-- The rim is even. -/
theorem rim_neg (x : ℝ) : rim g (-x) = rim g x := by simp [rim]

/-- Turning the axis round exchanges the poles. -/
theorem dip_neg (c A B l r x : ℝ) : dip g c A B l r (-x) = dip g c B A (-r) (-l) x := by
  rw [dip, dip, rim_neg, show -x - l = -l - x by ring, show r - -x = x - -r by ring]
  ring

/-- The upper rim is concave. -/
theorem concaveOn_rim : ConcaveOn ℝ (Icc (-(3 * (g : ℝ) + 2)) (3 * g + 2)) (rim g) := by
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 3 * (g : ℝ) + 2 := ⟨_, rfl⟩
  rw [← hR] at hx hy
  have hx' : 0 ≤ R ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hy' : 0 ≤ R ^ 2 - y ^ 2 := by nlinarith [hy.1, hy.2]
  simp only [rim, smul_eq_mul, ← hR]
  have hxy : 0 ≤ R ^ 2 - x * y := by nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
  have hprod : √(R ^ 2 - x ^ 2) * √(R ^ 2 - y ^ 2) ≤ R ^ 2 - x * y := by
    rw [← Real.sqrt_mul hx', Real.sqrt_le_left hxy]
    nlinarith [sq_nonneg (R * (x - y))]
  refine Real.le_sqrt_of_sq_le ?_
  have hb' : b = 1 - a := by linarith
  subst hb'
  calc (a * √(R ^ 2 - x ^ 2) + (1 - a) * √(R ^ 2 - y ^ 2)) ^ 2
      = a ^ 2 * √(R ^ 2 - x ^ 2) ^ 2 + (1 - a) ^ 2 * √(R ^ 2 - y ^ 2) ^ 2 +
          2 * (a * (1 - a) * (√(R ^ 2 - x ^ 2) * √(R ^ 2 - y ^ 2))) := by ring
    _ ≤ a ^ 2 * (R ^ 2 - x ^ 2) + (1 - a) ^ 2 * (R ^ 2 - y ^ 2) +
          2 * (a * (1 - a) * (R ^ 2 - x * y)) := by
      rw [Real.sq_sqrt hx', Real.sq_sqrt hy']; gcongr
    _ = _ := by ring

variable {c A B l r : ℝ}

/-- The dip is strictly convex between the poles. -/
theorem strictConvexOn_dip (hc : 0 ≤ c) (hA : 0 < A) (hB : 0 < B) (hl : -(3 * (g : ℝ) + 2) ≤ l)
    (hr : r ≤ 3 * g + 2) : StrictConvexOn ℝ (Ioo l r) (dip g c A B l r) := by
  have hinv : StrictConvexOn ℝ (Ioi (0 : ℝ)) fun t : ℝ => t ^ (-1 : ℤ) :=
    strictConvexOn_zpow (by norm_num) (by norm_num)
  have h1 : StrictConvexOn ℝ (Ioo l r) fun x => A / (x - l) := by
    refine ⟨convex_Ioo l r, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have h := hinv.2 (show x - l ∈ Ioi 0 from sub_pos.2 hx.1) (show y - l ∈ Ioi 0 from
      sub_pos.2 hy.1) (by simpa using hxy) ha hb hab
    have e : a • (x - l) + b • (y - l) = a • x + b • y - l := by
      simp only [smul_eq_mul]; linear_combination -l * hab
    simp only [smul_eq_mul, zpow_neg_one] at h e ⊢
    rw [e] at h
    simp only [div_eq_mul_inv]
    nlinarith [mul_lt_mul_of_pos_left h hA]
  have h2 : ConvexOn ℝ (Ioo l r) fun x => B / (r - x) := by
    refine ⟨convex_Ioo l r, fun x hx y hy a b ha hb hab => ?_⟩
    have h := hinv.convexOn.2 (show r - x ∈ Ioi 0 from sub_pos.2 hx.2) (show r - y ∈ Ioi 0 from
      sub_pos.2 hy.2) ha hb hab
    have e : a * (r - x) + b * (r - y) = r - (a * x + b * y) := by linear_combination r * hab
    simp only [smul_eq_mul, zpow_neg_one, e] at h ⊢
    simp only [div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left h hB.le]
  have h3 : ConcaveOn ℝ (Ioo l r) fun x => c * rim g x :=
    (concaveOn_rim.subset (fun x hx => ⟨hl.trans hx.1.le, hx.2.le.trans hr⟩)
      (convex_Ioo l r)).smul hc
  exact ((h1.add_convexOn h2).sub_concaveOn h3).congr fun x _ => rfl

/-- The dip is smooth between the poles. -/
theorem contDiffOn_dip (hl : -(3 * (g : ℝ) + 2) ≤ l) (hr : r ≤ 3 * g + 2) :
    ContDiffOn ℝ ∞ (dip g c A B l r) (Ioo l r) := by
  intro x hx
  have h : (3 * (g : ℝ) + 2) ^ 2 - x ^ 2 ≠ 0 := by
    have := mul_pos (show 0 < 3 * (g : ℝ) + 2 - x by linarith [hx.2])
      (show 0 < 3 * (g : ℝ) + 2 + x by linarith [hx.1])
    nlinarith
  refine ContDiffAt.contDiffWithinAt ?_
  show ContDiffAt ℝ ∞ (fun x => A / (x - l) + B / (r - x) - c * rim g x) x
  simp only [rim]
  have h1 : x - l ≠ 0 := sub_ne_zero.2 hx.1.ne'
  have h2 : r - x ≠ 0 := sub_ne_zero.2 hx.2.ne'
  fun_prop (disch := assumption)

/-- A strictly convex function that is positive at `a` and negative at `b > a` has one zero
between them, where it falls. -/
theorem exists_left_zero {F : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hF : StrictConvexOn ℝ I F)
    (hd : DifferentiableOn ℝ F I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    (hFa : 0 < F a) (hFb : F b < 0) :
    ∃ z ∈ Ioo a b, F z = 0 ∧ deriv F z < 0 ∧ (∀ x ∈ I, x < z → 0 < F x) ∧
      ∀ x ∈ Ioc z b, F x < 0 := by
  have hs : Icc a b ⊆ I := hF.1.ordConnected.out ha hb
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo' hab.le (hd.continuousOn.mono hs) ⟨hFb, hFa⟩
  have hzI : z ∈ I := hs ⟨hz.1.le, hz.2.le⟩
  refine ⟨z, hz, hz0, ?_, fun x hx hxz => ?_, fun x hx => ?_⟩
  · have h := hF.convexOn.deriv_le_slope hzI hb hz.2 (hd.differentiableAt (hI.mem_nhds hzI))
    rw [slope_def_field, hz0, sub_zero] at h
    exact h.trans_lt (div_neg_of_neg_of_pos hFb (sub_pos.2 hz.2))
  · by_contra hn
    have h := hF.lt_on_openSegment hx hb (hxz.trans hz.2).ne
      (by rw [openSegment_eq_Ioo (hxz.trans hz.2)]; exact ⟨hxz, hz.2⟩)
    rw [hz0] at h
    exact absurd h (not_lt.2 (max_le (not_lt.1 hn) hFb.le))
  · rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · exact hFb
    have h := hF.lt_on_openSegment hzI hb (hx.1.trans hxb).ne
      (by rw [openSegment_eq_Ioo (hx.1.trans hxb)]; exact ⟨hx.1, hxb⟩)
    rwa [hz0, max_eq_left hFb.le] at h

/-- The factor of the rim along the dip changes its sign with the difference from the rim. -/
theorem graphFactor_none_dip {x : ℝ} (hx : |x| ≤ 3 * (g : ℝ) + 2) :
    graphFactor g (dip g c A B l r) none x =
      -dip g (c + 1) A B l r x * (rim g x + dip g c A B l r x) := by
  have hr : rim g x ^ 2 = (3 * (g : ℝ) + 2) ^ 2 - x ^ 2 :=
    Real.sq_sqrt (sub_nonneg.2 (sq_le_sq' (neg_le_of_abs_le hx) (le_of_abs_le hx)))
  have e : dip g (c + 1) A B l r x = dip g c A B l r x - rim g x := by simp only [dip]; ring
  rw [e]
  simp [graphFactor, factor]
  linear_combination -hr

/-- The rim is positive strictly inside. -/
theorem rim_pos {x : ℝ} (h₁ : -(3 * (g : ℝ) + 2) < x) (h₂ : x < 3 * g + 2) : 0 < rim g x :=
  Real.sqrt_pos.2 (sub_pos.2 (sq_lt_sq' h₁ h₂))

/-- A dip with a factor below one stays above the lower rim. -/
theorem rim_add_dip_pos (hc : c < 1) (hA : 0 < A) (hB : 0 < B) {x : ℝ} (hx : x ∈ Ioo l r) :
    0 < rim g x + dip g c A B l r x := by
  have h1 : 0 < A / (x - l) := div_pos hA (sub_pos.2 hx.1)
  have h2 : 0 < B / (r - x) := div_pos hB (sub_pos.2 hx.2)
  simp only [dip]
  nlinarith [mul_nonneg (sub_nonneg.2 hc.le) (Real.sqrt_nonneg ((3 * (g : ℝ) + 2) ^ 2 - x ^ 2)),
    show rim g x = √((3 * (g : ℝ) + 2) ^ 2 - x ^ 2) from rfl]

/-- Left of a point below the rim the dip crosses the upper rim once, transversely. -/
theorem exists_left_rim (hc : c ∈ Ico (0 : ℝ) 1) (hA : 0 < A) (hB : 0 < B)
    (hl : -(3 * (g : ℝ) + 2) ≤ l) (hr : r ≤ 3 * g + 2) {m : ℝ} (hm : m ∈ Ioo l r)
    (hlow : dip g c A B l r m < rim g m) :
    ∃ z ∈ Ioo l m, dip g c A B l r z = rim g z ∧
      graphFactor g (dip g c A B l r) none z = 0 ∧
      deriv (graphFactor g (dip g c A B l r) none) z ≠ 0 ∧
      (∀ x ∈ Ioo l z, graphFactor g (dip g c A B l r) none x < 0) ∧
      ∀ x ∈ Ioc z m, 0 < graphFactor g (dip g c A B l r) none x := by
  let R : ℝ := 3 * (g : ℝ) + 2
  have hR : 0 < R := by positivity
  let t : ℝ := min ((m - l) / 2) (A / (3 * R))
  have ht : 0 < t := lt_min (by linarith [hm.1]) (by positivity)
  have ht' : t ≤ (m - l) / 2 := min_le_left _ _
  have hrim : rim g (l + t) ≤ R := Real.sqrt_le_iff.2 ⟨hR.le, by nlinarith [sq_nonneg (l + t)]⟩
  have hpos : 0 < dip g (c + 1) A B l r (l + t) := by
    have h1 : 3 * R ≤ A / t := by
      rw [le_div_iff₀ ht]
      calc 3 * R * t ≤ 3 * R * (A / (3 * R)) := by gcongr; exact min_le_right _ _
        _ = A := by field_simp
    have h2 : 0 < B / (r - (l + t)) := div_pos hB (by linarith [hm.2, hm.1])
    simp only [dip, add_sub_cancel_left]
    nlinarith [mul_le_mul_of_nonneg_left hrim (show (0 : ℝ) ≤ c + 1 by linarith [hc.1]), hc.2]
  have hneg : dip g (c + 1) A B l r m < 0 := by simp only [dip] at hlow ⊢; linarith
  have hmem : l + t ∈ Ioo l r := ⟨by linarith, by linarith [hm.2, hm.1]⟩
  obtain ⟨z, hz, hz0, hdz, hout, hin⟩ := exists_left_zero isOpen_Ioo
    (strictConvexOn_dip (by linarith [hc.1]) hA hB hl hr)
    ((contDiffOn_dip hl hr).differentiableOn (by simp)) hmem hm (by linarith [hm.1]) hpos hneg
  have hzI : z ∈ Ioo l r := ⟨hmem.1.trans hz.1, hz.2.trans hm.2⟩
  have habs : ∀ x ∈ Ioo l r, |x| ≤ R := fun x hx =>
    abs_le.2 ⟨hl.trans hx.1.le, hx.2.le.trans hr⟩
  have hsum : ∀ x ∈ Ioo l r, 0 < rim g x + dip g c A B l r x := fun x hx =>
    rim_add_dip_pos hc.2 hA hB hx
  refine ⟨z, ⟨hzI.1, hz.2⟩, ?_, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [dip] at hz0 ⊢; linarith
  · rw [graphFactor_none_dip (habs z hzI), hz0, neg_zero, zero_mul]
  · have hdiff : ∀ e, DifferentiableAt ℝ (dip g e A B l r) z := fun e =>
      ((contDiffOn_dip hl hr).differentiableOn (by simp)).differentiableAt
        (isOpen_Ioo.mem_nhds hzI)
    have hd := (hdiff (c + 1)).hasDerivAt.neg.mul
      (((contDiffOn_dip (c := -1) (A := 0) (B := 0) hl hr).differentiableOn
        (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hzI) |>.hasDerivAt.add
          (hdiff c).hasDerivAt)
    have he : graphFactor g (dip g c A B l r) none =ᶠ[𝓝 z]
        (-dip g (c + 1) A B l r) * (dip g (-1) 0 0 l r + dip g c A B l r) :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hzI) fun x hx => by
        rw [graphFactor_none_dip (habs x hx)]
        simp [dip]
    rw [he.deriv_eq, hd.deriv]
    simp only [Pi.neg_apply, hz0, neg_zero, zero_mul, add_zero, neg_mul, ne_eq, neg_eq_zero,
      mul_eq_zero, not_or]
    refine ⟨hdz.ne, ?_⟩
    have := hsum z hzI
    simp [dip] at this ⊢
    linarith
  · rw [graphFactor_none_dip (habs x ⟨hx.1, hx.2.trans hzI.2⟩), neg_mul, neg_lt_zero]
    exact mul_pos (hout x ⟨hx.1, hx.2.trans hzI.2⟩ hx.2) (hsum x ⟨hx.1, hx.2.trans hzI.2⟩)
  · have hxI : x ∈ Ioo l r := ⟨hzI.1.trans hx.1, hx.2.trans_lt hm.2⟩
    rw [graphFactor_none_dip (habs x hxI)]
    exact mul_pos (neg_pos.2 (hin x hx)) (hsum x hxI)

/-- The factors along a graph turned round. -/
theorem graphFactor_none_neg (x : ℝ) :
    graphFactor g (dip g c A B l r) none (-x) =
      graphFactor g (dip g c B A (-r) (-l)) none x := by
  simp [graphFactor, factor, dip_neg]

/-- Right of a point below the rim the dip crosses the upper rim once, transversely. -/
theorem exists_right_rim (hc : c ∈ Ico (0 : ℝ) 1) (hA : 0 < A) (hB : 0 < B)
    (hl : -(3 * (g : ℝ) + 2) ≤ l) (hr : r ≤ 3 * g + 2) {m : ℝ} (hm : m ∈ Ioo l r)
    (hlow : dip g c A B l r m < rim g m) :
    ∃ z ∈ Ioo m r, dip g c A B l r z = rim g z ∧
      graphFactor g (dip g c A B l r) none z = 0 ∧
      deriv (graphFactor g (dip g c A B l r) none) z ≠ 0 ∧
      (∀ x ∈ Ioo z r, graphFactor g (dip g c A B l r) none x < 0) ∧
      ∀ x ∈ Ico m z, 0 < graphFactor g (dip g c A B l r) none x := by
  have e : (fun x => graphFactor g (dip g c A B l r) none (-x)) =
      graphFactor g (dip g c B A (-r) (-l)) none := funext graphFactor_none_neg
  obtain ⟨z, hz, h0, h1, h2, h3, h4⟩ := exists_left_rim (g := g) hc hB hA
    (l := -r) (r := -l) (by linarith) (by linarith) (m := -m)
    ⟨by linarith [hm.2], by linarith [hm.1]⟩
    (by simpa [← dip_neg, rim_neg] using hlow)
  refine ⟨-z, ⟨by linarith [hz.2], by linarith [hz.1]⟩, ?_, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simpa [dip_neg, rim_neg] using h0
  · simpa [graphFactor_none_neg] using h1
  · rw [← e, deriv_comp_neg] at h2
    simpa using h2
  · simpa [← graphFactor_none_neg] using h3 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · simpa [← graphFactor_none_neg] using h4 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- A dip which starts in a circle of radius one and is below it a radius to the right leaves it
once, transversely. -/
theorem exists_left_circle (hc : 0 ≤ c) (hA : 0 < A) (hB : 0 < B)
    (hl : -(3 * (g : ℝ) + 2) ≤ l) (hr : r ≤ 3 * g + 2) {a : ℝ}
    (haI : l < a ∧ a + 1 < r)
    (hfa : dip g c A B l r a ∈ Ioo (-1 : ℝ) 0) (hfb : dip g c A B l r (a + 1) < -1) :
    ∃ z ∈ Ioo a (a + 1), (z - a) ^ 2 + dip g c A B l r z ^ 2 - 1 = 0 ∧
      deriv (fun x => (x - a) ^ 2 + dip g c A B l r x ^ 2 - 1) z ≠ 0 ∧
      (∀ x ∈ Ioo a z, (x - a) ^ 2 + dip g c A B l r x ^ 2 - 1 < 0) ∧
      (∀ x ∈ Ioc z (a + 1), 0 < (x - a) ^ 2 + dip g c A B l r x ^ 2 - 1) ∧
      ∀ x ∈ Icc a (a + 1), dip g c A B l r x < 0 := by
  let f := dip g c A B l r
  have hcv : StrictConvexOn ℝ (Ioo l r) f := strictConvexOn_dip hc hA hB hl hr
  have hdf : DifferentiableOn ℝ f (Ioo l r) := (contDiffOn_dip hl hr).differentiableOn (by simp)
  have haI' : a ∈ Ioo l r := ⟨haI.1, by linarith⟩
  have hbI : a + 1 ∈ Ioo l r := ⟨by linarith [haI.1], haI.2⟩
  have hneg : ∀ x ∈ Icc a (a + 1), f x < 0 := fun x hx =>
    (hcv.convexOn.le_on_segment haI' hbI (by rwa [segment_eq_Icc (by linarith)])).trans_lt
      (max_lt hfa.2 (by linarith))
  -- where the graph passes below the hole
  obtain ⟨w, hw, hw1, -, hwout, hwin⟩ := exists_left_zero (F := fun x => f x + 1) isOpen_Ioo
    (hcv.add_const 1) (hdf.add_const 1) haI' hbI (by linarith)
    (show 0 < f a + 1 by linarith [hfa.1]) (show f (a + 1) + 1 < 0 by linarith)
  let G : ℝ → ℝ := fun x => (x - a) ^ 2 + f x ^ 2 - 1
  have hG : ∀ x, G x = (x - a) ^ 2 + f x ^ 2 - 1 := fun x => rfl
  have hGd : ∀ x ∈ Ioo l r, HasDerivAt G (2 * (x - a) + 2 * f x * deriv f x) x := fun x hx => by
    have h := ((((hasDerivAt_id x).sub_const a).pow 2).add
      ((hdf.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt.pow 2)).sub_const 1
    exact (h.congr_of_eventuallyEq (.of_forall fun y => by simp [hG])).congr_deriv
      (by simp)
  have hsub : Icc a w ⊆ Ioo l r := fun x hx =>
    ⟨haI.1.trans_le hx.1, hx.2.trans_lt (hw.2.trans haI.2)⟩
  have hder : ∀ x ∈ Ioc a w, 0 < 2 * (x - a) + 2 * f x * deriv f x := by
    intro x hx
    have hxI := hsub ⟨hx.1.le, hx.2⟩
    have h := hcv.convexOn.deriv_le_slope hxI hbI (hx.2.trans_lt hw.2)
      (hdf.differentiableAt (isOpen_Ioo.mem_nhds hxI))
    rw [slope_def_field] at h
    have hge : -1 ≤ f x := by
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · linarith
      · linarith [hwout x hxI hlt]
    have hd : deriv f x < 0 := h.trans_lt (div_neg_of_neg_of_pos (by linarith)
      (by linarith [hw.2, hx.2]))
    nlinarith [mul_pos_of_neg_of_neg (hneg x ⟨hx.1.le, by linarith [hx.2, hw.2]⟩) hd, hx.1]
  have hcont : ContinuousOn G (Icc a w) := fun x hx =>
    (hGd x (hsub hx)).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn G (Icc a w) :=
    strictMonoOn_of_deriv_pos (convex_Icc a w) hcont fun x hx => by
      rw [interior_Icc] at hx
      rw [(hGd x (hsub ⟨hx.1.le, hx.2.le⟩)).deriv]
      exact hder x ⟨hx.1, hx.2.le⟩
  have hGa : G a < 0 := by rw [hG]; nlinarith [hfa.1, hfa.2]
  have hGw : 0 < G w := by
    rw [hG, show f w = -1 by linarith]
    nlinarith [hw.1]
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo hw.1.le hcont ⟨hGa, hGw⟩
  refine ⟨z, ⟨hz.1, hz.2.trans hw.2⟩, hz0, ?_, fun x hx => ?_, fun x hx => ?_, hneg⟩
  · rw [show (fun x => (x - a) ^ 2 + dip g c A B l r x ^ 2 - 1) = G from rfl,
      (hGd z (hsub ⟨hz.1.le, hz.2.le⟩)).deriv]
    exact (hder z ⟨hz.1, hz.2.le⟩).ne'
  · exact hz0 ▸ hmono ⟨hx.1.le, (hx.2.trans hz.2).le⟩ ⟨hz.1.le, hz.2.le⟩ hx.2
  · rcases le_or_gt x w with hxw | hxw
    · exact hz0 ▸ hmono ⟨hz.1.le, hz.2.le⟩ ⟨(hz.1.trans hx.1).le, hxw⟩ hx.1
    · have := hwin x ⟨hxw, hx.2⟩
      show 0 < G x
      rw [hG]
      nlinarith [sq_nonneg (x - a)]

/-- A dip which ends in a circle of radius one and is below it a radius to the left enters it
once, transversely. -/
theorem exists_right_circle (hc : 0 ≤ c) (hA : 0 < A) (hB : 0 < B)
    (hl : -(3 * (g : ℝ) + 2) ≤ l) (hr : r ≤ 3 * g + 2) {a : ℝ} (haI : l < a - 1 ∧ a < r)
    (hfa : dip g c A B l r a ∈ Ioo (-1 : ℝ) 0) (hfb : dip g c A B l r (a - 1) < -1) :
    ∃ z ∈ Ioo (a - 1) a, (z - a) ^ 2 + dip g c A B l r z ^ 2 - 1 = 0 ∧
      deriv (fun x => (x - a) ^ 2 + dip g c A B l r x ^ 2 - 1) z ≠ 0 ∧
      (∀ x ∈ Ioo z a, (x - a) ^ 2 + dip g c A B l r x ^ 2 - 1 < 0) ∧
      (∀ x ∈ Ico (a - 1) z, 0 < (x - a) ^ 2 + dip g c A B l r x ^ 2 - 1) ∧
      ∀ x ∈ Icc (a - 1) a, dip g c A B l r x < 0 := by
  have e : ∀ x, (-x - a) ^ 2 + dip g c A B l r (-x) ^ 2 - 1 =
      (x - -a) ^ 2 + dip g c B A (-r) (-l) x ^ 2 - 1 := fun x => by rw [dip_neg]; ring
  have hb : dip g c B A (-r) (-l) (-a + 1) < -1 := by
    rwa [← dip_neg, show -(-a + 1) = a - 1 by ring]
  obtain ⟨z, hz, h1, h2, h3, h4, h5⟩ := exists_left_circle (g := g) hc hB hA (l := -r) (r := -l)
    (by linarith) (by linarith) (a := -a) ⟨by linarith, by linarith⟩
    (by rwa [← dip_neg, neg_neg]) hb
  refine ⟨-z, ⟨by linarith [hz.2], by linarith [hz.1]⟩, ?_, ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · rw [e]; exact h1
  · rw [← funext e, deriv_comp_neg (f := fun x => (x - a) ^ 2 + dip g c A B l r x ^ 2 - 1)] at h2
    simpa using h2
  · have := h3 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rwa [← e, neg_neg] at this
  · have := h4 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rwa [← e, neg_neg] at this
  · simpa [← dip_neg] using h5 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- The factor of a hole along a graph. -/
theorem graphFactor_some (f : ℝ → ℝ) (i : Fin g) :
    graphFactor g f (some i) =
      fun x => (x - 3 * (((i : ℕ) : ℝ) + 1)) ^ 2 + f x ^ 2 - 1 := by
  ext x; simp [graphFactor, factor]

end Canon.StandardSurface

end
