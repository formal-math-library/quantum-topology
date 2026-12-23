import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.ModelFunctions
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Straighten
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Straightenings of one and of two crossings

Two sections that cross once are straightened to the graphs of the identity and of its negative,
two sections that cross twice to those of `1 - roundedAbs` and of its negative.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.GraphRegion

variable {S : MarkedSurface} {R : GraphRegion S} {g h m : ℝ → ℝ}

/-- A simple zero at which a function becomes positive has positive derivative. -/
lemma deriv_pos_of_pos_right {k : ℝ → ℝ} {c d : ℝ} (hcd : c < d) (h0 : k c = 0)
    (hd : deriv k c ≠ 0) (hpos : ∀ u ∈ Ioo c d, 0 < k u) : 0 < deriv k c := by
  refine lt_of_le_of_ne ?_ hd.symm
  have ht := (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.tendsto_slope.mono_left
    (nhdsWithin_mono c (fun x (hx : c < x) => hx.ne') : 𝓝[>] c ≤ 𝓝[≠] c)
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT hcd] with u hu
  rw [slope_def_field, h0, sub_zero]
  exact div_nonneg (hpos u hu).le (sub_pos.2 hu.1).le

/-- A simple zero at which a function becomes negative has negative derivative. -/
lemma deriv_neg_of_neg_right {k : ℝ → ℝ} {c d : ℝ} (hcd : c < d) (h0 : k c = 0)
    (hd : deriv k c ≠ 0) (hneg : ∀ u ∈ Ioo c d, k u < 0) : deriv k c < 0 := by
  have := deriv_pos_of_pos_right (k := fun u => -k u) hcd (by simp [h0])
    (by rw [deriv.fun_neg]; simpa using hd) fun u hu => neg_pos.2 (hneg u hu)
  rw [deriv.fun_neg] at this
  exact neg_pos.1 this

lemma height_lt {u v w : ℝ} (hv : v ∈ Ioo (R.lo u) (R.hi u)) (hw : w ∈ Ioo (R.lo u) (R.hi u))
    (h : v < w) : R.height u v < R.height u w := by
  have h1 := Real.log_lt_log (sub_pos.2 hv.1) (by linarith : v - R.lo u < w - R.lo u)
  have h2 := Real.log_lt_log (sub_pos.2 hw.2) (by linarith : R.hi u - w < R.hi u - v)
  rw [height, height]
  linarith

lemma height_sub_pos_iff {u v w : ℝ} (hv : v ∈ Ioo (R.lo u) (R.hi u))
    (hw : w ∈ Ioo (R.lo u) (R.hi u)) :
    (0 < R.height u v - R.height u w ↔ 0 < v - w) ∧
      (R.height u v - R.height u w < 0 ↔ v - w < 0) := by
  rcases lt_trichotomy v w with h | rfl | h
  · have := height_lt hv hw h
    constructor <;> constructor <;> intro <;> linarith
  · simp
  · have := height_lt hw hv h
    constructor <;> constructor <;> intro <;> linarith

/-- At a common point the slopes of the positions differ by a positive multiple of those of the
sections. -/
lemma exists_deriv_height_sub (hg : R.IsSection g) (hh : R.IsSection h) {u : ℝ}
    (hu : u ∈ Ioo R.a R.b) (he : g u = h u) :
    ∃ r > 0, deriv (fun u => R.height u (g u) - R.height u (h u)) u =
      r * deriv (fun u => g u - h u) u := by
  have hd : ∀ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Icc R.a R.b) → HasDerivAt f (deriv f u) u := fun f hf =>
    ((hf.contDiffAt (Icc_mem_nhds hu.1 hu.2)).differentiableAt (by simp)).hasDerivAt
  obtain ⟨h1, h2⟩ := hg.2.1 u (Ioo_subset_Ioc_self hu)
  have key : ∀ f, R.IsSection f → f u = g u → HasDerivAt (fun u => R.height u (f u))
      ((deriv f u - deriv R.lo u) / (g u - R.lo u) -
        (deriv R.hi u - deriv f u) / (R.hi u - g u)) u := by
    intro f hf hfu
    rw [← hfu]
    exact (((hd _ hf.1).sub (hd _ R.contDiffOn_lo)).log (by linarith : f u - R.lo u ≠ 0)).sub
      (((hd _ R.contDiffOn_hi).sub (hd _ hf.1)).log (by linarith : R.hi u - f u ≠ 0))
  refine ⟨1 / (g u - R.lo u) + 1 / (R.hi u - g u),
    add_pos (one_div_pos.2 (by linarith)) (one_div_pos.2 (by linarith)), ?_⟩
  rw [((key g hg rfl).fun_sub (key h hh he.symm)).deriv,
    ((hd _ hg.1).fun_sub (hd _ hh.1)).deriv]
  ring

/-- Crossings of two sections with the signs and places of the zeros of `m` give a straightening. -/
lemma exists_straightening (hg : R.IsSection g) (hh : R.IsSection h) (hm : ContDiff ℝ ∞ m)
    {A B : ℝ} (hA : 0 < A)
    (hsign : ∀ u ∈ Ioo R.a R.b, g u - h u ≠ 0 →
      0 < m (A * (Real.log (u - R.a) - Real.log (R.b - u)) + B) / (g u - h u))
    (hzero : ∀ u ∈ Ioo R.a R.b, g u - h u = 0 →
      m (A * (Real.log (u - R.a) - Real.log (R.b - u)) + B) = 0 ∧
      0 < deriv m (A * (Real.log (u - R.a) - Real.log (R.b - u)) + B) /
        deriv (fun u => g u - h u) u) :
    ∃ E : Straightening R g h m,
      E.base = fun u => A * (Real.log (u - R.a) - Real.log (R.b - u)) + B := by
  set α : ℝ → ℝ := fun u => A * (Real.log (u - R.a) - Real.log (R.b - u)) + B
  set β : ℝ → ℝ := fun x => R.a + (R.b - R.a) * Real.sigmoid ((x - B) / A)
  have hab := sub_pos.2 R.lt
  have hα : ContDiffOn ℝ ∞ α (Ioo R.a R.b) := (contDiffOn_const.mul
    (((contDiffOn_id.sub contDiffOn_const).log fun u hu => (sub_pos.2 hu.1).ne').sub
      ((contDiffOn_const.sub contDiffOn_id).log fun u hu => (sub_pos.2 hu.2).ne'))).add
        contDiffOn_const
  have hβ : ContDiff ℝ ∞ β := contDiff_const.add (contDiff_const.mul
    ((contDiff_sigmoid.of_le le_top).comp ((contDiff_id.sub contDiff_const).div_const A)))
  have hβmem : ∀ x, β x ∈ Ioo R.a R.b := fun x => by
    have h1 := mul_pos hab (Real.sigmoid_pos ((x - B) / A))
    have h2 := mul_lt_mul_of_pos_left (Real.sigmoid_lt_one ((x - B) / A)) hab
    constructor <;> simp only [β] <;> linarith
  have hαβ : ∀ x, α (β x) = x := fun x => by
    have hσ := Real.sigmoid_pos ((x - B) / A)
    have hσ1 := sub_pos.2 (Real.sigmoid_lt_one ((x - B) / A))
    simp only [α, β]
    rw [show R.b - (R.a + (R.b - R.a) * Real.sigmoid ((x - B) / A)) =
      (R.b - R.a) * (1 - Real.sigmoid ((x - B) / A)) by ring, add_sub_cancel_left,
      Real.log_mul hab.ne' hσ.ne', Real.log_mul hab.ne' hσ1.ne', add_sub_add_left_eq_sub,
      log_sigmoid_sub, mul_div_cancel₀ _ hA.ne', sub_add_cancel]
  have hβα : ∀ u ∈ Ioo R.a R.b, β (α u) = u := fun u hu => by
    have h1 : 0 < u - R.a := sub_pos.2 hu.1
    have h2 : 0 < R.b - u := sub_pos.2 hu.2
    simp only [α, β, add_sub_cancel_right, mul_div_cancel_left₀ _ hA.ne', Real.sigmoid, neg_sub,
      Real.exp_sub, Real.exp_log h1, Real.exp_log h2]
    field_simp
    ring
  set K : ℝ → ℝ := fun u => R.height u (g u) - R.height u (h u)
  have hK : ContDiffOn ℝ ∞ K (Ioo R.a R.b) :=
    (R.contDiffOn_height_section hg).sub (R.contDiffOn_height_section hh)
  have hK0 : ∀ u ∈ Ioo R.a R.b, (K u = 0 ↔ g u - h u = 0) ∧
      (K u ≠ 0 → 0 < K u * (g u - h u)) := fun u hu => by
    obtain ⟨hp, hn⟩ := height_sub_pos_iff (hg.2.1 u (Ioo_subset_Ioc_self hu))
      (hh.2.1 u (Ioo_subset_Ioc_self hu))
    rcases lt_trichotomy (g u - h u) 0 with h1 | h1 | h1
    · exact ⟨⟨fun e => absurd e (hn.2 h1).ne, fun e => absurd e h1.ne⟩,
        fun _ => mul_pos_of_neg_of_neg (hn.2 h1) h1⟩
    · have e : K u = 0 := by simp [K, sub_eq_zero.1 h1]
      exact ⟨⟨fun _ => h1, fun _ => e⟩, fun h => absurd e h⟩
    · exact ⟨⟨fun e => absurd e (hp.2 h1).ne', fun e => absurd e h1.ne'⟩,
        fun _ => mul_pos (hp.2 h1) h1⟩
  obtain ⟨ρ, hρ, hρ0, hρK⟩ := exists_pos_ratio isOpen_Ioo (hm.comp_contDiffOn hα) hK
    (fun u hu hne => by
      have h1 := hsign u hu fun e => hne ((hK0 u hu).1.2 e)
      have h2 := (hK0 u hu).2 hne
      have he : m (α u) / K u = m (α u) / (g u - h u) * ((g u - h u) ^ 2 / (K u * (g u - h u))) :=
          by
        field_simp [right_ne_zero_of_mul h2.ne']
      rw [Function.comp_apply, he]
      exact mul_pos h1 (div_pos (sq_pos_of_ne_zero (right_ne_zero_of_mul h2.ne')) h2))
    fun u hu h0 => by
      have hk0 := (hK0 u hu).1.1 h0
      obtain ⟨hm0, hmd⟩ := hzero u hu hk0
      obtain ⟨r, hr, hKd⟩ := exists_deriv_height_sub hg hh hu (sub_eq_zero.1 hk0)
      have hαd : HasDerivAt α (A * (1 / (u - R.a) - (-1) / (R.b - u))) u :=
        ((((hasDerivAt_id u).sub_const R.a).log (sub_pos.2 hu.1).ne').sub
          (((hasDerivAt_id u).const_sub R.b).log (sub_pos.2 hu.2).ne')).const_mul A |>.add_const B
      refine ⟨hm0, ?_⟩
      rw [show deriv K u = r * deriv (fun u => g u - h u) u from hKd,
        ((hm.differentiable (by simp) _).hasDerivAt.comp u hαd).deriv]
      have hpos : 0 < A * (1 / (u - R.a) - (-1) / (R.b - u)) := by
        have := one_div_pos.2 (sub_pos.2 hu.1)
        have := one_div_pos.2 (sub_pos.2 hu.2)
        refine mul_pos hA ?_
        rw [neg_div]; linarith
      rw [mul_comm (deriv m _), mul_div_mul_comm]
      exact mul_pos (div_pos hpos hr) hmd
  exact ⟨{
    base := α, point := β, scale := ρ, isSection := hg, isSection' := hh, contDiff := hm
    contDiffOn_base := hα, contDiff_point := hβ, point_mem := hβmem, point_base := hβα
    base_point := hαβ
    strictMono_point := fun x y hxy => add_lt_add_right (mul_lt_mul_of_pos_left
      (Real.sigmoid_lt (div_lt_div_of_pos_right (sub_lt_sub_right hxy B) hA)) hab) _
    contDiffOn_scale := hρ, scale_pos := hρ0, scale_mul := hρK }, rfl⟩

/-- The position on the open base, on the scale of the real line, is strictly increasing. -/
lemma strictMonoOn_log_sub (R : GraphRegion S) :
    StrictMonoOn (fun u => Real.log (u - R.a) - Real.log (R.b - u)) (Ioo R.a R.b) :=
  fun x hx y hy hxy => by
    have h1 := Real.log_lt_log (sub_pos.2 hx.1) (by linarith : x - R.a < y - R.a)
    have h2 := Real.log_lt_log (sub_pos.2 hy.2) (by linarith : R.b - y < R.b - x)
    simp only; linarith

/-- A straightening of one crossing. -/
theorem exists_straightening_one (hg : R.IsSection g) (hh : R.IsSection h) {c : ℝ}
    (hc : c ∈ Ioo R.a R.b) (h0 : g c - h c = 0) (hd : deriv (fun u => g u - h u) c ≠ 0)
    (hneg : ∀ u ∈ Ioo R.a c, g u - h u < 0) (hpos : ∀ u ∈ Ioo c R.b, 0 < g u - h u) :
    ∃ E : Straightening R g h id, E.point 0 = c := by
  set s : ℝ → ℝ := fun u => Real.log (u - R.a) - Real.log (R.b - u)
  have hmono := R.strictMonoOn_log_sub
  have hcase : ∀ u ∈ Ioo R.a R.b, (u < c ∧ g u - h u < 0 ∧ id (1 * s u + -s c) < 0) ∨ u = c ∨
      (c < u ∧ 0 < g u - h u ∧ 0 < id (1 * s u + -s c)) := fun u hu => by
    rcases lt_trichotomy u c with h | h | h
    · exact .inl ⟨h, hneg u ⟨hu.1, h⟩, by simpa using hmono hu hc h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h, hpos u ⟨h, hu.2⟩, by simpa using hmono hc hu h⟩)
  obtain ⟨E, hE⟩ := exists_straightening hg hh contDiff_id (B := -s c) one_pos
    (fun u hu hne => by
      rcases hcase u hu with ⟨-, h1, h2⟩ | rfl | ⟨-, h1, h2⟩
      · exact div_pos_of_neg_of_neg h2 h1
      · exact absurd h0 hne
      · exact div_pos h2 h1)
    fun u hu he => by
      rcases hcase u hu with ⟨-, h1, -⟩ | rfl | ⟨-, h1, -⟩
      · exact absurd he h1.ne
      · refine ⟨by simp [s], ?_⟩
        rw [deriv_id]
        exact one_div_pos.2 (deriv_pos_of_pos_right hu.2 h0 hd hpos)
      · exact absurd he h1.ne'
  refine ⟨E, ?_⟩
  rw [← E.point_base c hc, hE]
  simp [s]

/-- A straightening of two crossings. -/
theorem exists_straightening_two (hg : R.IsSection g) (hh : R.IsSection h) {c d : ℝ}
    (hc : c ∈ Ioo R.a R.b) (hd : d ∈ Ioo R.a R.b) (hcd : c < d)
    (hc0 : g c - h c = 0) (hd0 : g d - h d = 0)
    (hc' : deriv (fun u => g u - h u) c ≠ 0) (hd' : deriv (fun u => g u - h u) d ≠ 0)
    (hl : ∀ u ∈ Ioo R.a c, g u - h u < 0) (hmid : ∀ u ∈ Ioo c d, 0 < g u - h u)
    (hr : ∀ u ∈ Ioo d R.b, g u - h u < 0) :
    ∃ E : Straightening R g h (fun x => 1 - roundedAbs x), E.point (-1) = c ∧ E.point 1 = d := by
  set s : ℝ → ℝ := fun u => Real.log (u - R.a) - Real.log (R.b - u)
  have hmono := R.strictMonoOn_log_sub
  have hsd : 0 < s d - s c := sub_pos.2 (hmono hc hd hcd)
  set A := 2 / (s d - s c)
  have hA : 0 < A := by positivity
  have hAd : A * s d + (-1 - A * s c) = 1 := by
    have : A * (s d - s c) = 2 := div_mul_cancel₀ _ hsd.ne'
    linarith
  have hnear : ∀ x : ℝ, |x| = 1 → HasDerivAt (fun x => 1 - roundedAbs x) (-x) x := fun x hx => by
    rcases abs_eq (zero_le_one' ℝ) |>.1 hx with rfl | rfl
    · refine ((hasDerivAt_id (1 : ℝ)).const_sub 1).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with y hy
      rw [roundedAbs_of_half_le (mem_Ioi.1 hy).le]; rfl
    · rw [neg_neg]
      refine ((hasDerivAt_id (-1 : ℝ)).const_add 1).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (show (-1 : ℝ) < -(1 / 2) by norm_num)] with y hy
      have hy' : y < -(1 / 2) := hy
      rw [roundedAbs_of_half_le_abs (by rw [abs_of_neg (by linarith)]; linarith),
        abs_of_neg (by linarith)]
      simp
  obtain ⟨E, hE⟩ := exists_straightening hg hh (contDiff_const.sub contDiff_roundedAbs)
    (B := -1 - A * s c) hA
    (fun u hu hne => by
      show 0 < (1 - roundedAbs (A * s u + (-1 - A * s c))) / (g u - h u)
      have out : 1 < |A * s u + (-1 - A * s c)| → g u - h u < 0 →
          0 < (1 - roundedAbs (A * s u + (-1 - A * s c))) / (g u - h u) := fun h1 h2 => by
        refine div_pos_of_neg_of_neg ?_ h2
        rw [roundedAbs_of_half_le_abs (by linarith)]; linarith
      rcases lt_trichotomy u c with h | rfl | h
      · refine out ?_ (hl u ⟨hu.1, h⟩)
        have := mul_lt_mul_of_pos_left (show s u < s c from hmono hu hc h) hA
        rw [abs_of_neg (by linarith)]; linarith
      · exact absurd hc0 hne
      rcases lt_trichotomy u d with h' | rfl | h'
      · refine div_pos (sub_pos.2 (roundedAbs_lt_one_iff.2 ?_)) (hmid u ⟨h, h'⟩)
        have := mul_lt_mul_of_pos_left (show s c < s u from hmono hc hu h) hA
        have := mul_lt_mul_of_pos_left (show s u < s d from hmono hu hd h') hA
        rw [abs_lt]; constructor <;> linarith
      · exact absurd hd0 hne
      · refine out ?_ (hr u ⟨h', hu.2⟩)
        have := mul_lt_mul_of_pos_left (show s d < s u from hmono hd hu h') hA
        rw [abs_of_pos (by linarith)]; linarith)
    fun u hu he => by
      show 1 - roundedAbs (A * s u + (-1 - A * s c)) = 0 ∧
        0 < deriv (fun x => 1 - roundedAbs x) (A * s u + (-1 - A * s c)) /
          deriv (fun u => g u - h u) u
      obtain rfl | rfl : u = c ∨ u = d := by
        rcases lt_trichotomy u c with h | h | h
        · exact absurd he (hl u ⟨hu.1, h⟩).ne
        · exact .inl h
        rcases lt_trichotomy u d with h' | h' | h'
        · exact absurd he (hmid u ⟨h, h'⟩).ne'
        · exact .inr h'
        · exact absurd he (hr u ⟨h', hu.2⟩).ne
      · rw [show A * s u + (-1 - A * s u) = -1 by ring, (hnear (-1) (by simp)).deriv,
          roundedAbs_eq_one_iff.2 (by simp), neg_neg]
        exact ⟨sub_self _, one_div_pos.2 (deriv_pos_of_pos_right hcd hc0 hc' hmid)⟩
      · rw [hAd, (hnear 1 (by simp)).deriv, roundedAbs_eq_one_iff.2 (by simp)]
        exact ⟨sub_self _,
          div_pos_of_neg_of_neg (by norm_num) (deriv_neg_of_neg_right hu.2 hd0 hd' hr)⟩
  refine ⟨E, ?_, ?_⟩
  · rw [← E.point_base c hc, hE]
    simp only [s]; ring_nf
  · rw [← E.point_base d hd, hE]
    exact congrArg E.point hAd.symm

end Canon.MarkedSurface.GraphRegion

end
