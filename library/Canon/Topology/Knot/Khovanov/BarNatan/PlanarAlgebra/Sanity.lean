import Canon.Topology.Knot.Khovanov.BarNatan.PlanarAlgebra
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# Tests for planar arc diagrams

Pictures with a loop, with one chord in either direction, with two chords in either of the two
crossingless ways and with two radial segments; the boundary points are kept by an isotopy, so
that the two pairs of chords give different diagrams, while reversing a chord changes the
oriented diagram and keeps the unoriented one.
-/

noncomputable section

namespace DiscDiagramSanity

open Set Metric
open scoped ContDiff

open Real

variable {k d : ℕ} {ks : Fin d → ℕ}

open unitInterval in
theorem winding (G : I × I → ℂ) (hc : Continuous G) (h0 : ∀ p, G p ≠ 0)
    (hper : ∀ t, G (t, 0) = G (t, 1)) (v : ℂ) (hv : v ≠ 0)
    (hG0 : ∀ s : I, G (0, s) = v * Complex.exp (2 * π * Complex.I * (s : ℝ))) :
    ∃ L : I × I → ℂ, Continuous L ∧ (∀ p, Complex.exp (L p) = G p) ∧
      L (1, 1) = L (1, 0) + 2 * π * Complex.I := by
  let H : C(I × I, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨G p, h0 p⟩, hc.subtype_mk _⟩
  let f : C(I, ℂ) := ⟨fun s => Complex.log v + 2 * π * Complex.I * (s : ℝ), by fun_prop⟩
  have H_0 : ∀ s, H (0, s) = (fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) (f s) := by
    intro s; apply Subtype.ext
    simp only [H, f, ContinuousMap.coe_mk, hG0, Complex.exp_add, Complex.exp_log hv]
  let L := Complex.isCoveringMap_exp.liftHomotopy H f H_0
  have hL : ∀ p, Complex.exp (L p) = G p := fun p =>
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H f H_0) p)
  have hd : ∀ t, ∃ n : ℤ, L (t, 1) - L (t, 0) = n * (2 * π * Complex.I) := fun t =>
    Complex.exp_eq_one_iff.1 (by rw [Complex.exp_sub, hL, hL, hper, div_self (h0 _)])
  have hdim : ∀ t, ∃ n : ℤ, (L (t, 1) - L (t, 0)).im / (2 * π) = n := fun t => by
    obtain ⟨n, hn⟩ := hd t
    refine ⟨n, ?_⟩
    rw [hn]; simp [Real.pi_ne_zero]
  let q : I → ℝ := fun t => (L (t, 1) - L (t, 0)).im / (2 * π)
  have hq : Continuous q := by
    have := L.continuous
    fun_prop
  have hq0 : q 0 = 1 := by
    simp only [q, L, Complex.isCoveringMap_exp.liftHomotopy_zero, f, ContinuousMap.coe_mk]
    simp [Real.pi_ne_zero]
  have hq1 : q 1 = 1 := by
    obtain ⟨n, hn⟩ := hdim 1
    change q 1 = n at hn
    rw [hn]
    by_contra hne
    have hnotint : ∀ t, q t ≠ 1 / 2 ∧ q t ≠ 3 / 2 := fun t => by
      obtain ⟨m, hm⟩ := hdim t
      change q t = m at hm
      rw [hm]
      constructor <;> intro h <;> rcases le_or_gt m 0 with h' | h'
      · have : (m : ℝ) ≤ 0 := by exact_mod_cast h'
        linarith
      · have : (1 : ℝ) ≤ m := by exact_mod_cast h'
        linarith
      · have : (m : ℝ) ≤ 0 := by exact_mod_cast h'
        linarith
      · rcases le_or_gt m 1 with h'' | h''
        · have : (m : ℝ) ≤ 1 := by exact_mod_cast h''
          linarith
        · have : (2 : ℝ) ≤ m := by exact_mod_cast h''
          linarith
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hlt' : (n : ℝ) ≤ 0 := by
        have : n < 1 := by exact_mod_cast hlt
        exact_mod_cast (by omega : n ≤ 0)
      obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hq
        (show (1 / 2 : ℝ) ∈ Icc (q 1) (q 0) from ⟨by rw [hn]; linarith, by rw [hq0]; norm_num⟩)
      exact (hnotint t).1 ht
    · have hlt' : (2 : ℝ) ≤ n := by
        have : 1 < n := by exact_mod_cast hlt
        exact_mod_cast (by omega : 2 ≤ n)
      obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hq
        (show (3 / 2 : ℝ) ∈ Icc (q 0) (q 1) from ⟨by rw [hq0]; norm_num, by rw [hn]; linarith⟩)
      exact (hnotint t).2 ht
  refine ⟨L, L.continuous, hL, ?_⟩
  obtain ⟨n, hn⟩ := hd 1
  have : (n : ℝ) = 1 := by
    have h := hq1
    simp only [q, hn] at h
    simpa [Real.pi_ne_zero] using h
  rw [← sub_eq_iff_eq_add', hn, show (n : ℂ) = 1 by exact_mod_cast this, one_mul]

/-- A continuous lift of an injective loop of degree one is increasing. -/
theorem lift_mono (Λ : ℝ → ℝ) (hΛ : Continuous Λ) (h1 : Λ 1 = Λ 0 + 2 * π)
    (hinj : ∀ s s', 0 ≤ s → s < 1 → 0 ≤ s' → s' < 1 → (∃ n : ℤ, Λ s = Λ s' + n * (2 * π)) →
      s = s') :
    (∀ s, 0 < s → s < 1 → Λ 0 < Λ s ∧ Λ s < Λ 0 + 2 * π) ∧
      ∀ s s', 0 < s → s < s' → s' < 1 → Λ s < Λ s' := by
  have hb : ∀ s, 0 < s → s < 1 → Λ 0 < Λ s ∧ Λ s < Λ 0 + 2 * π := by
    intro s hs0 hs1
    constructor
    · by_contra h
      push Not at h
      obtain ⟨u, hu, hΛu⟩ := intermediate_value_Icc hs1.le hΛ.continuousOn
        ⟨h, by rw [h1]; linarith [Real.pi_pos]⟩
      have hu1 : u < 1 := by
        rcases hu.2.lt_or_eq with h' | h'
        · exact h'
        · subst h'; rw [h1] at hΛu; linarith [Real.pi_pos]
      have := hinj u 0 (hs0.le.trans hu.1) hu1 le_rfl one_pos ⟨0, by simp [hΛu]⟩
      linarith [hu.1]
    · by_contra h
      push Not at h
      obtain ⟨u, hu, hΛu⟩ := intermediate_value_Icc hs0.le hΛ.continuousOn
        ⟨by linarith [Real.pi_pos], h⟩
      have := hinj u 0 hu.1 (hu.2.trans_lt hs1) le_rfl one_pos ⟨1, by simp [hΛu]⟩
      subst this
      linarith [Real.pi_pos]
  refine ⟨hb, fun s s' hs hss' hs' => ?_⟩
  by_contra h
  push Not at h
  rcases h.lt_or_eq with h | h
  · obtain ⟨u, hu, hΛu⟩ := intermediate_value_Icc hs'.le hΛ.continuousOn
      ⟨h.le, by rw [h1]; exact (hb s hs (hss'.trans hs')).2.le⟩
    have hu1 : u < 1 := by
      rcases hu.2.lt_or_eq with h' | h'
      · exact h'
      · subst h'; rw [h1] at hΛu; linarith [(hb s hs (hss'.trans hs')).2]
    have := hinj u s ((hs.trans hss').le.trans hu.1) hu1 hs.le (hss'.trans hs')
      ⟨0, by simp [hΛu]⟩
    linarith [hu.1]
  · have := hinj s' s (hs.trans hss').le hs' hs.le (hss'.trans hs') ⟨0, by simp [h]⟩
    linarith

theorem markedPoint_den_ne (j : ℕ) : ((j + 1 : ℂ) + Complex.I) ≠ 0 := fun h => by
  simpa using congrArg Complex.im h

theorem norm_markedPoint (j : ℕ) : ‖DiscDiagram.markedPoint j‖ = 1 := by
  rw [DiscDiagram.markedPoint, norm_div, div_eq_one_iff_eq (by
    simpa using markedPoint_den_ne j)]
  have : ((j + 1 : ℂ) - Complex.I) = (starRingEnd ℂ) ((j + 1 : ℂ) + Complex.I) := by
    simp [map_add, Complex.conj_I]; ring
  rw [this, Complex.norm_conj]

theorem markedPoint_injective : Function.Injective DiscDiagram.markedPoint := by
  intro a b h
  simp only [DiscDiagram.markedPoint] at h
  rw [div_eq_div_iff (markedPoint_den_ne a) (markedPoint_den_ne b)] at h
  have := congrArg Complex.im h
  simp at this
  exact_mod_cast (by linarith : (a : ℝ) = b)

theorem markedPoint_re (j : ℕ) :
    (DiscDiagram.markedPoint j).re = 1 - 2 / (((j : ℝ) + 1) ^ 2 + 1) := by
  have h : ((j : ℝ) + 1) ^ 2 + 1 ≠ 0 := by positivity
  simp [DiscDiagram.markedPoint, Complex.div_re, Complex.normSq]
  field_simp
  ring

theorem markedPoint_im (j : ℕ) :
    (DiscDiagram.markedPoint j).im = -(2 * ((j : ℝ) + 1)) / (((j : ℝ) + 1) ^ 2 + 1) := by
  have h : ((j : ℝ) + 1) ^ 2 + 1 ≠ 0 := by positivity
  simp [DiscDiagram.markedPoint, Complex.div_im, Complex.normSq]
  field_simp
  ring

/-- The angle parameter in `(0, 1)` of the `j`-th boundary point. -/
def markedParam (j : ℕ) : ℝ := 1 + Complex.arg (DiscDiagram.markedPoint j) / (2 * π)

theorem markedPoint_im_neg (j : ℕ) : (DiscDiagram.markedPoint j).im < 0 := by
  rw [markedPoint_im]
  exact div_neg_of_neg_of_pos (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) (by positivity)

theorem markedParam_mem (j : ℕ) : 0 < markedParam j ∧ markedParam j < 1 := by
  have h1 := Complex.neg_pi_lt_arg (DiscDiagram.markedPoint j)
  have h2 := Complex.arg_neg_iff.2 (markedPoint_im_neg j)
  have hp := Real.pi_pos
  simp only [markedParam]
  constructor
  · have : -(1 / 2 : ℝ) < Complex.arg (DiscDiagram.markedPoint j) / (2 * π) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  · have : Complex.arg (DiscDiagram.markedPoint j) / (2 * π) < 0 :=
      div_neg_of_neg_of_pos h2 (by positivity)
    linarith

theorem exp_markedParam (j : ℕ) :
    Complex.exp (2 * π * Complex.I * (markedParam j : ℝ)) = DiscDiagram.markedPoint j := by
  have h := Complex.norm_mul_exp_arg_mul_I (DiscDiagram.markedPoint j)
  rw [norm_markedPoint, Complex.ofReal_one, one_mul] at h
  have : 2 * π * Complex.I * (markedParam j : ℝ) =
      2 * π * Complex.I + Complex.arg (DiscDiagram.markedPoint j) * Complex.I := by
    simp only [markedParam]; push_cast; field_simp
  rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, h]

theorem markedParam_strictMono : StrictMono markedParam := by
  intro a b hab
  have hre : ∀ j, (DiscDiagram.markedPoint j).re / ‖DiscDiagram.markedPoint j‖ =
      1 - 2 / (((j : ℝ) + 1) ^ 2 + 1) := fun j => by rw [norm_markedPoint, div_one, markedPoint_re]
  simp only [markedParam]
  have hp := Real.pi_pos
  gcongr
  rw [Complex.arg_of_im_neg (markedPoint_im_neg a), Complex.arg_of_im_neg (markedPoint_im_neg b),
    hre, hre, neg_lt_neg_iff]
  have hab' : ((a : ℝ) + 1) ^ 2 + 1 < ((b : ℝ) + 1) ^ 2 + 1 := by
    have : (a : ℝ) < b := by exact_mod_cast hab
    nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have hpos : 0 < ((a : ℝ) + 1) ^ 2 + 1 := by positivity
  apply Real.arccos_lt_arccos
  · have : 2 / (((a : ℝ) + 1) ^ 2 + 1) ≤ 2 := div_le_self (by norm_num) (by nlinarith)
    linarith
  · have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) hpos hab'
    linarith
  · have : 0 ≤ 2 / (((b : ℝ) + 1) ^ 2 + 1) := by positivity
    linarith

open unitInterval in
/-- An isotopy of the plane from the identity carrying the circle about `c` through `b` into the
circle about `c'` through `b' = g₁ b`, and a point inside it to `c'`, keeps the index of the
boundary points. -/
theorem orient (g : I × ℂ → ℂ) (hg : Continuous g)
    (hinj : ∀ t, Function.Injective fun z => g (t, z)) (h0 : ∀ z, g (0, z) = z)
    {c b c' b' w : ℂ} (hb : b ≠ c)
    (hsph : ∀ z, ‖z - c‖ = ‖b - c‖ → ‖g (1, z) - c'‖ = ‖b' - c'‖)
    (hw : ‖w - c‖ < ‖b - c‖) (hwc : g (1, w) = c') (hgb : g (1, b) = b') {n : ℕ}
    (perm : Fin n → Fin n) (hperm : ∀ j : Fin n, g (1, c + (b - c) * DiscDiagram.markedPoint j) =
      c' + (b' - c') * DiscDiagram.markedPoint (perm j)) : perm = id := by
  have hr : 0 < ‖b - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
  let z : I → ℂ := fun s => c + (b - c) * Complex.exp (2 * π * Complex.I * (s : ℝ))
  have hz : Continuous z := by fun_prop
  have hexpn : ∀ x : ℝ, ‖Complex.exp (2 * π * Complex.I * x)‖ = 1 := fun x => by
    rw [show 2 * π * Complex.I * x = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hzn : ∀ s, ‖z s - c‖ = ‖b - c‖ := fun s => by
    simp only [z, add_sub_cancel_left, norm_mul, hexpn, mul_one]
  let G : I × I → ℂ := fun p => g (p.1, z p.2) - g (p.1, c + ((p.1 : ℝ) : ℂ) * (w - c))
  have hG : Continuous G := by
    refine (hg.comp (continuous_fst.prodMk (hz.comp continuous_snd))).sub
      (hg.comp (continuous_fst.prodMk ?_))
    fun_prop
  have hG0 : ∀ p, G p ≠ 0 := by
    rintro ⟨t, s⟩ h
    have := hinj t (sub_eq_zero.1 h)
    have h1 := hzn s
    rw [this, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg t.2.1] at h1
    nlinarith [t.2.2, norm_nonneg (w - c)]
  have hz01 : z 0 = z 1 := by simp [z, Complex.exp_two_pi_mul_I]
  obtain ⟨L, hLc, hL, hL1⟩ := winding G hG hG0 (fun t => by simp only [G, hz01]) (b - c)
    (sub_ne_zero.2 hb) (fun s => by simp [G, z, h0])
  have hG1 : ∀ s, G (1, s) = g (1, z s) - c' := fun s => by simp [G, hwc]
  have hnorm : ∀ s, ‖G (1, s)‖ = ‖b' - c'‖ := fun s => by rw [hG1]; exact hsph _ (hzn s)
  have hre : ∀ s s', (L (1, s)).re = (L (1, s')).re := fun s s' => by
    have h1 := hnorm s; have h2 := hnorm s'
    rw [← hL, Complex.norm_exp] at h1 h2
    exact Real.exp_injective (h1.trans h2.symm)
  let P : ℝ → I := Set.projIcc 0 1 zero_le_one
  let Λ : ℝ → ℝ := fun x => (L (1, P x)).im
  have hΛc : Continuous Λ := by
    have := continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
    fun_prop
  have hP0 : P 0 = 0 := Set.projIcc_left _
  have hP1 : P 1 = 1 := Set.projIcc_right _
  have hΛ1 : Λ 1 = Λ 0 + 2 * π := by
    simp only [Λ, hP0, hP1, hL1]; simp
  have hPv : ∀ x, 0 ≤ x → x ≤ 1 → ((P x : I) : ℝ) = x := fun x h0 h1 => by
    simp [P, Set.projIcc, h0, h1]
  have hLeq : ∀ s s' : I, (∃ n : ℤ, (L (1, s)).im = (L (1, s')).im + n * (2 * π)) →
      g (1, z s) = g (1, z s') := by
    rintro s s' ⟨m, hm⟩
    have : L (1, s) = L (1, s') + m * (2 * π * Complex.I) := by
      apply Complex.ext <;> simp [hre s s', hm]
    have h := congrArg Complex.exp this
    rw [Complex.exp_add, hL, hL, show Complex.exp (m * (2 * π * Complex.I)) = 1 from
      Complex.exp_eq_one_iff.2 ⟨m, rfl⟩, mul_one, hG1, hG1] at h
    exact sub_left_injective h
  have hinjΛ : ∀ s s', 0 ≤ s → s < 1 → 0 ≤ s' → s' < 1 →
      (∃ n : ℤ, Λ s = Λ s' + n * (2 * π)) → s = s' := by
    intro s s' hs0 hs1 hs0' hs1' hn
    have h := hinj 1 (hLeq _ _ hn)
    simp only [z, add_right_inj] at h
    have h := mul_left_cancel₀ (sub_ne_zero.2 hb) h
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    rw [hPv s hs0 hs1.le, hPv s' hs0' hs1'.le] at hm
    have hm' : s = s' + m := by
      have := congrArg (fun x => x / (2 * π * Complex.I)) hm
      have hne : (2 * π * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
      rw [mul_div_cancel_left₀ _ hne, add_div, mul_div_cancel_left₀ _ hne,
        mul_div_cancel_right₀ _ hne] at this
      exact_mod_cast this
    have : m = 0 := by
      have h1 : (m : ℝ) < 1 := by linarith
      have h2 : (-1 : ℝ) < m := by linarith
      have h1' : m < 1 := by exact_mod_cast h1
      have h2' : -1 < m := by exact_mod_cast h2
      omega
    subst this; simpa using hm'
  obtain ⟨hbd, hmono⟩ := lift_mono Λ hΛc hΛ1 hinjΛ
  have hmk : ∀ j : Fin n, Λ (markedParam j) = Λ 0 + 2 * π * markedParam (perm j) := by
    intro j
    obtain ⟨hj0, hj1⟩ := markedParam_mem j
    obtain ⟨hk0, hk1⟩ := markedParam_mem (perm j)
    have hzj : z (P (markedParam j)) = c + (b - c) * DiscDiagram.markedPoint j := by
      simp only [z, hPv _ hj0.le hj1.le, exp_markedParam]
    have hz0 : z (P 0) = b := by simp [z, hP0]
    have he : Complex.exp (L (1, P (markedParam j))) =
        Complex.exp (L (1, P 0) + 2 * π * Complex.I * (markedParam (perm j) : ℝ)) := by
      rw [Complex.exp_add, hL, hL, hG1, hG1, hzj, hz0, hperm, hgb, exp_markedParam]; ring
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have him := congrArg Complex.im hm
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re,
      mul_zero, zero_mul, sub_zero, mul_one, add_zero, zero_add, Complex.re_ofNat,
      Complex.im_ofNat, hP0] at him
    have hb1 := hbd _ hj0 hj1
    have hΛj : Λ (markedParam j) = Λ 0 + 2 * π * markedParam (perm j) + m * (2 * π) := by
      simp only [Λ, hP0]; linarith
    have hp := Real.pi_pos
    have : m = 0 := by
      have e1 : 0 < 2 * π * (markedParam (perm j) + m) := by nlinarith
      have e2 : 2 * π * (markedParam (perm j) + m) < 2 * π := by nlinarith
      have h1 : (-1 : ℝ) < m := by
        by_contra hc; push Not at hc; nlinarith
      have h2 : (m : ℝ) < 1 := by
        by_contra hc; push Not at hc; nlinarith
      have h1' : -1 < m := by exact_mod_cast h1
      have h2' : m < 1 := by exact_mod_cast h2
      omega
    rw [hΛj, this]; simp
  apply StrictMono.eq_id
  intro a a' haa'
  have hlt := markedParam_strictMono (show (a : ℕ) < a' from haa')
  have h := hmono _ _ (markedParam_mem a).1 hlt (markedParam_mem a').2
  rw [hmk, hmk] at h
  have hp := Real.pi_pos
  have : markedParam (perm a) < markedParam (perm a') := by nlinarith
  exact markedParam_strictMono.lt_iff_lt.1 this


theorem markedPoint_ne_zero (j : ℕ) : DiscDiagram.markedPoint j ≠ 0 := fun h => by
  simpa [h] using norm_markedPoint j

/-- The first marked point after the base point `1`, counterclockwise, is `-i`. -/
theorem markedPoint_zero : DiscDiagram.markedPoint 0 = -Complex.I := by
  apply Complex.ext <;> simp [markedPoint_re, markedPoint_im] <;> norm_num

/-- No marked point is the base point. -/
theorem markedPoint_ne_one (j : ℕ) : DiscDiagram.markedPoint j ≠ 1 := fun h => by
  have := markedPoint_im_neg j
  simp [h] at this

/-- The hole map sends the centre of the standard disc to the centre of the input disc. -/
theorem holeMap_zero (D : DiscDiagram k ks) (i : Fin d) : D.holeMap i 0 = D.center i := by
  rw [DiscDiagram.holeMap, mul_zero, add_zero]

/-- The hole map sends the base point `1` to the base point of the input disc. -/
theorem holeMap_one (D : DiscDiagram k ks) (i : Fin d) : D.holeMap i 1 = D.base i := by
  rw [DiscDiagram.holeMap, mul_one, add_sub_cancel]

/-- The hole map is injective. -/
theorem holeMap_injective (D : DiscDiagram k ks) (i : Fin d) :
    Function.Injective (D.holeMap i) :=
  fun _ _ h => mul_left_cancel₀ (sub_ne_zero.2 (D.base_ne i)) (add_left_cancel h)

/-- The hole map carries the closed unit disc onto the input disc. -/
theorem holeMap_image_closedBall (D : DiscDiagram k ks) (i : Fin d) :
    D.holeMap i '' closedBall 0 1 = closedBall (D.center i) ‖D.base i - D.center i‖ := by
  have hne : D.base i - D.center i ≠ 0 := sub_ne_zero.2 (D.base_ne i)
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_closedBall, DiscDiagram.holeMap, dist_eq_norm, add_sub_cancel_left, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.1 hz)
  · intro hw
    refine ⟨(w - D.center i) / (D.base i - D.center i), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_div]
      exact div_le_one_of_le₀ (by rwa [mem_closedBall, dist_eq_norm] at hw) (norm_nonneg _)
    · rw [DiscDiagram.holeMap, mul_div_cancel₀ _ hne, add_sub_cancel]

/-- A marked point of an input circle lies in its disc. -/
theorem holeMap_mem (D : DiscDiagram k ks) (i : Fin d) (j : ℕ) :
    D.holeMap i (DiscDiagram.markedPoint j) ∈
      closedBall (D.center i) ‖D.base i - D.center i‖ := by
  simp [DiscDiagram.holeMap, norm_markedPoint]

/-- A point of the picture is an inner point, an output end or an end on an input circle. -/
theorem mem_support_cases (D : DiscDiagram k ks) {p : ℂ} (hp : p ∈ D.support) :
    p ∈ ball 0 1 \ ⋃ i, closedBall (D.center i) ‖D.base i - D.center i‖ ∨
      (∃ j < k, p = DiscDiagram.markedPoint j) ∨
      ∃ i, ∃ j < ks i, p = D.holeMap i (DiscDiagram.markedPoint j) := by
  obtain ⟨s, ⟨t, ht, rfl⟩⟩ := mem_iUnion.1 hp
  rcases s with a | l
  · rcases ht.1.eq_or_lt with h0 | h0
    · subst h0; right
      simpa [DiscDiagram.holeMap] using D.ends.mapsTo (mem_univ (a, false))
    rcases ht.2.eq_or_lt with h1 | h1
    · subst h1; right
      simpa [DiscDiagram.holeMap] using D.ends.mapsTo (mem_univ (a, true))
    · exact Or.inl (D.interior _ t (Or.inl ⟨h0, h1⟩))
  · exact Or.inl (D.interior _ t (Or.inr rfl))

/-- Every output marked point below `k` is on the picture. -/
theorem markedPoint_mem (D : DiscDiagram k ks) {j : ℕ} (hj : j < k) :
    DiscDiagram.markedPoint j ∈ D.support := by
  obtain ⟨⟨a, b⟩, -, h⟩ := D.ends.surjOn (Or.inl ⟨j, hj, rfl⟩ : DiscDiagram.markedPoint j ∈ _)
  exact mem_iUnion.2 ⟨.inl a, _, by cases b <;> simp, h⟩

/-- Every marked point of an input circle below `ks i` is on the picture. -/
theorem holePt_mem (D : DiscDiagram k ks) (i : Fin d) {j : ℕ} (hj : j < ks i) :
    D.holeMap i (DiscDiagram.markedPoint j) ∈ D.support := by
  obtain ⟨⟨a, b⟩, -, h⟩ := D.ends.surjOn
    (Or.inr ⟨i, j, hj, rfl⟩ : D.holeMap i (DiscDiagram.markedPoint j) ∈ _)
  exact mem_iUnion.2 ⟨.inl a, _, by cases b <;> simp, h⟩

/-- The picture meets an input disc only at the marked points of its circle. -/
theorem eq_holePt (D : DiscDiagram k ks) {p : ℂ} (hp : p ∈ D.support) {i : Fin d}
    (hi : p ∈ closedBall (D.center i) ‖D.base i - D.center i‖) :
    ∃ j < ks i, p = D.holeMap i (DiscDiagram.markedPoint j) := by
  rcases mem_support_cases D hp with h | ⟨j, -, rfl⟩ | ⟨i', j, hj, rfl⟩
  · exact (h.2 (mem_iUnion.2 ⟨i, hi⟩)).elim
  · have := mem_ball_zero_iff.1 (D.hole_sub i hi)
    simp [norm_markedPoint] at this
  · obtain rfl : i' = i := by
      by_contra hne
      exact (D.hole_disjoint hne).le_bot ⟨holeMap_mem D i' j, hi⟩
    exact ⟨j, hj, rfl⟩

/-- The picture lies in the closed unit disc. -/
theorem norm_le_one (D : DiscDiagram k ks) {p : ℂ} (hp : p ∈ D.support) : ‖p‖ ≤ 1 := by
  rcases mem_support_cases D hp with h | ⟨j, -, rfl⟩ | ⟨i, j, -, rfl⟩
  · exact (mem_ball_zero_iff.1 h.1).le
  · exact (norm_markedPoint j).le
  · exact (mem_ball_zero_iff.1 (D.hole_sub i (holeMap_mem D i j))).le

theorem curve_mem_support (D : DiscDiagram k ks) (s) (t : ℝ) : D.curve s t ∈ D.support := by
  refine mem_iUnion.2 ⟨s, ?_⟩
  rcases s with a | l
  · exact ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
      (D.clamp a t).symm⟩
  · obtain ⟨u, hu, hu'⟩ := (D.periodic l).exists_mem_Ico₀ one_pos t
    exact ⟨u, Ico_subset_Icc_self hu, hu'.symm⟩

/-- Every picture is isotopic to itself. -/
theorem isotopic_refl (D : DiscDiagram k ks) : D.Isotopic D :=
  DiscDiagram.equivalence_isotopic.refl D

/-- An isotopy of oriented pictures is one of unoriented pictures. -/
theorem unorientedIsotopic_of_isotopic {D D' : DiscDiagram k ks} (h : D.Isotopic D') :
    D.UnorientedIsotopic D' :=
  let ⟨h, σ, φ, H, _⟩ := h
  ⟨h, σ, φ, H⟩

/-- Isotopy carries the picture onto the picture and keeps every marked point, with its index,
on every circle. -/
theorem isotopic_transport {R R' : DiscDiagram k ks} (hRR : R.UnorientedIsotopic R') :
    ∃ H : ℂ ≃ₜ ℂ, H '' R.support = R'.support ∧
      (∀ j : ℕ, H (DiscDiagram.markedPoint j) = DiscDiagram.markedPoint j) ∧
      ∀ i, ∀ j < ks i, H (R.holeMap i (DiscDiagram.markedPoint j)) =
        R'.holeMap i (DiscDiagram.markedPoint j) := by
  obtain ⟨h, σ, φ, hc, h0, hfix, hhole, hσ⟩ := hRR
  have hsupp : h 1 '' R.support = R'.support := by
    apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨s, t, -, rfl⟩ := mem_iUnion.1 hp
      rw [hσ]; exact curve_mem_support _ _ _
    · intro p hp
      obtain ⟨s', t', -, rfl⟩ := mem_iUnion.1 hp
      refine ⟨R.curve (σ.symm s') ((φ (σ.symm s')).symm t'), curve_mem_support _ _ _, ?_⟩
      rw [hσ, Equiv.apply_symm_apply, Homeomorph.apply_symm_apply]
  refine ⟨h 1, hsupp, fun j => hfix 1 _ (norm_markedPoint j).ge, fun i j hj => ?_⟩
  obtain ⟨himg, hbase⟩ := hhole i
  have hr : ‖R.base i - R.center i‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (R.base_ne i))
  have hr' : ‖R'.base i - R'.center i‖ ≠ 0 :=
    norm_ne_zero_iff.2 (sub_ne_zero.2 (R'.base_ne i))
  have hsph : ∀ z, ‖z - R.center i‖ = ‖R.base i - R.center i‖ →
      ‖h 1 z - R'.center i‖ = ‖R'.base i - R'.center i‖ := by
    intro z hz
    have hz' : z ∈ frontier (closedBall (R.center i) ‖R.base i - R.center i‖) := by
      rw [frontier_closedBall _ hr]; simpa [dist_eq_norm] using hz
    have := mem_image_of_mem (h 1) hz'
    rw [(h 1).image_frontier, himg, frontier_closedBall _ hr', mem_sphere, dist_eq_norm] at this
    exact this
  obtain ⟨w, hw, hwc⟩ : R'.center i ∈ h 1 '' closedBall (R.center i) ‖R.base i - R.center i‖ := by
    rw [himg]; exact mem_closedBall_self (norm_nonneg _)
  have hw' : ‖w - R.center i‖ < ‖R.base i - R.center i‖ := by
    rw [mem_closedBall, dist_eq_norm] at hw
    refine hw.lt_of_ne fun heq => hr' ?_
    have := hsph w heq
    rw [hwc, sub_self, norm_zero] at this
    exact this.symm
  have hex : ∀ l : Fin (ks i), ∃ l' : Fin (ks i), h 1 (R.holeMap i (DiscDiagram.markedPoint l)) =
      R'.holeMap i (DiscDiagram.markedPoint l') := by
    intro l
    have hm : h 1 (R.holeMap i (DiscDiagram.markedPoint l)) ∈ R'.support :=
      hsupp ▸ mem_image_of_mem _ (holePt_mem R i l.2)
    obtain ⟨l', hl', he⟩ := eq_holePt R' hm
      (himg ▸ mem_image_of_mem (h 1) (holeMap_mem R i l))
    exact ⟨⟨l', hl'⟩, he⟩
  choose perm hperm using hex
  have hid := orient (fun p => h p.1 p.2) hc (fun t => (h t).injective) (fun z => by simp [h0])
    (R.base_ne i) hsph hw' hwc hbase perm hperm
  have := hperm ⟨j, hj⟩
  rw [hid] at this
  exact this

/-- The colourings of the output ends that extend to a locally constant colouring of the picture
whose colouring of the circle `i` lies in `x i`. -/
def Col (D : DiscDiagram k ks) (x : ∀ i, Set (Fin (ks i) → Bool)) : Set (Fin k → Bool) :=
  {f | ∃ φ : ℂ → Bool, ContinuousOn φ D.support ∧
    (∀ j : Fin k, f j = φ (DiscDiagram.markedPoint j)) ∧
    ∀ i, (fun j : Fin (ks i) => φ (D.holeMap i (DiscDiagram.markedPoint j))) ∈ x i}

/-- Colourings are an invariant of isotopy. -/
theorem col_isotopic {R R' : DiscDiagram k ks} (hRR : R.UnorientedIsotopic R')
    (x : ∀ i, Set (Fin (ks i) → Bool)) : Col R x ⊆ Col R' x := by
  obtain ⟨H, hs, ho, hh⟩ := isotopic_transport hRR
  rintro f ⟨φ, hφ, hf, hx⟩
  refine ⟨fun p => φ (H.symm p), hφ.comp H.symm.continuous.continuousOn ?_, fun j => ?_,
    fun i => ?_⟩
  · intro p hp
    rw [← hs] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    simpa using hq
  · show f j = φ (H.symm _)
    rw [(H.symm_apply_eq).2 (ho j).symm, hf j]
  · convert hx i using 2 with l
    show φ (H.symm _) = _
    rw [(H.symm_apply_eq).2 (hh i l l.2).symm]

/-- No picture without input discs has exactly one end. -/
theorem isEmpty_discDiagram_one : IsEmpty (DiscDiagram 1 (fun i : Fin 0 => i.elim0)) := by
  refine ⟨fun D => ?_⟩
  have hpt : ∀ x : Fin D.nA × Bool,
      D.curve (.inl x.1) (bif x.2 then 1 else 0) = DiscDiagram.markedPoint 0 := by
    intro x
    obtain ⟨j, hj, h⟩ | ⟨i, -⟩ := D.ends.mapsTo (mem_univ x)
    · obtain rfl : j = 0 := by omega
      exact h
    · exact i.elim0
  obtain ⟨⟨a, b⟩, -, -⟩ := D.ends.surjOn (Or.inl ⟨0, Nat.one_pos, rfl⟩ :
    DiscDiagram.markedPoint 0 ∈ ({z | ∃ j < 1, z = DiscDiagram.markedPoint j} ∪
      {z | ∃ i : Fin 0, ∃ j < (i.elim0 : ℕ), z = D.center i + (D.base i - D.center i) *
        DiscDiagram.markedPoint j} : Set ℂ))
  have := D.ends.injOn (mem_univ (a, b)) (mem_univ (a, !b))
    ((hpt (a, b)).trans (hpt (a, !b)).symm)
  cases b <;> simp at this

/-- The clamp onto `[0, 1]`. -/
def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

theorem clamp01_clamp01 (t : ℝ) : clamp01 (clamp01 t) = clamp01 t := by
  simp only [clamp01]; rcases le_total t 0 with h | h <;> rcases le_total t 1 with h' | h' <;>
    simp [h, h']

theorem clamp01_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp01 t = t := by
  simp [clamp01, ht.1, ht.2]

theorem clamp01_zero : clamp01 0 = 0 := by simp [clamp01]

theorem clamp01_one : clamp01 1 = 1 := by simp [clamp01]

/-- The straight strand from `p` to `q`. -/
def strand (p q : ℂ) (t : ℝ) : ℂ := t • (q - p) + p

theorem hasDerivAt_strand (p q : ℂ) (t : ℝ) : HasDerivAt (strand p q) (q - p) t := by
  have h : HasDerivAt (fun t : ℝ => t • (q - p)) (q - p) t :=
    hasDerivAt_iff_hasFDerivAt.2
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (q - p)).hasFDerivAt
  exact h.add_const p

theorem contDiff_strand (p q : ℂ) : ContDiff ℝ ∞ (strand p q) :=
  (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (q - p)).contDiff.add contDiff_const

theorem contDiffOn_strand (p q : ℂ) :
    ContDiffOn ℝ ∞ (fun t => strand p q (clamp01 t)) (Icc 0 1) :=
  (contDiff_strand p q).contDiffOn.congr fun t ht => by simp [clamp01_of_mem ht]

theorem derivWithin_strand (p q : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun t => strand p q (clamp01 t)) (Icc 0 1) t = q - p := by
  rw [derivWithin_congr (f := strand p q) (fun x hx => by simp [clamp01_of_mem hx])
    (by simp [clamp01_of_mem ht])]
  exact (hasDerivAt_strand p q t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)

theorem strand_inj {p q : ℂ} (hpq : p ≠ q) {t t' : ℝ} (h : strand p q t = strand p q t') :
    t = t' :=
  smul_left_injective ℝ (sub_ne_zero.2 hpq.symm) (add_right_cancel h)

theorem strand_zero (p q : ℂ) : strand p q 0 = p := by simp [strand]

theorem strand_one (p q : ℂ) : strand p q 1 = q := by simp [strand]

theorem strand_eq (p q : ℂ) (t : ℝ) : strand p q t = (1 - t) • p + t • q := by
  simp only [strand, smul_sub, sub_smul, one_smul]; abel

theorem strand_half (p : ℂ) (t : ℝ) :
    strand p (((1 / 2 : ℝ) : ℂ) * p) t = ((1 - t / 2 : ℝ) : ℂ) * p := by
  simp only [strand, Complex.real_smul]; push_cast; ring

/-- One chord joining two different output points, `p` and `q` being `ζ₀` and `ζ₁` in either
order. -/
@[reducible] def chord (p q : Fin 2) (h : p ≠ q) : DiscDiagram 2 (fun i : Fin 0 => i.elim0) where
  center i := i.elim0
  base i := i.elim0
  base_ne i := i.elim0
  hole_sub i := i.elim0
  hole_disjoint i := i.elim0
  nA := 1
  nL := 0
  curve _ t := strand (DiscDiagram.markedPoint p) (DiscDiagram.markedPoint q) (clamp01 t)
  clamp _ t := (congrArg (strand (DiscDiagram.markedPoint p) (DiscDiagram.markedPoint q))
    (clamp01_clamp01 t)).symm
  periodic l := l.elim0
  smooth _ := contDiffOn_strand _ _
  smooth_loop l := l.elim0
  regular _ t ht := by
    rw [derivWithin_strand _ _ ht]
    exact sub_ne_zero.2 fun e => h (Fin.ext (markedPoint_injective e.symm))
  inj s s' t ht t' ht' e := by
    refine ⟨by rcases s with a | l <;> rcases s' with a' | l' <;>
      first | exact l.elim0 | exact l'.elim0 | exact congrArg _ (Subsingleton.elim a a'), Or.inl ?_⟩
    have h1 := strand_inj (fun e' => h (Fin.ext (markedPoint_injective e'))) e
    rwa [clamp01_of_mem ht, clamp01_of_mem ht'] at h1
  interior s t e := by
    rcases s with a | l
    · have ht : t ∈ Ioo (0 : ℝ) 1 := by simpa using e
      rw [clamp01_of_mem (Ioo_subset_Icc_self ht), strand_eq]
      refine ⟨mem_ball_zero_iff.2 (norm_combo_lt_of_ne (norm_markedPoint _).le
        (norm_markedPoint _).le (fun e' => h (Fin.ext (markedPoint_injective e')))
        (by linarith [ht.2]) ht.1 (by ring)), ?_⟩
      simp
    · exact l.elim0
  ends := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b⟩ -
      cases b
      · exact Or.inl ⟨p, p.2, by simp [clamp01_zero, strand_zero]⟩
      · exact Or.inl ⟨q, q.2, by simp [clamp01_one, strand_one]⟩
    · rintro ⟨a, b⟩ - ⟨a', b'⟩ - e
      obtain rfl : a = a' := Subsingleton.elim a a'
      cases b <;> cases b' <;> simp [clamp01_zero, clamp01_one, strand_zero, strand_one] at e ⊢
      · exact absurd (Fin.ext (markedPoint_injective e)) h
      · exact absurd (Fin.ext (markedPoint_injective e)).symm h
    · rintro z (⟨j, hj, rfl⟩ | ⟨i, -⟩)
      · rcases (show j = p.val ∨ j = q.val by
          have : p.val ≠ q.val := fun e => h (Fin.ext e)
          omega) with rfl | rfl
        · exact ⟨(0, false), mem_univ _, by simp [clamp01_zero, strand_zero]⟩
        · exact ⟨(0, true), mem_univ _, by simp [clamp01_one, strand_one]⟩
      · exact i.elim0

/-- The chord from `ζ₀` to `ζ₁`. -/
@[reducible] def cup : DiscDiagram 2 (fun i : Fin 0 => i.elim0) := chord 0 1 (by decide)

/-- The chord from `ζ₁` to `ζ₀`. -/
@[reducible] def cupReversed : DiscDiagram 2 (fun i : Fin 0 => i.elim0) := chord 1 0 (by decide)

theorem clamp01_one_sub (t : ℝ) : clamp01 (1 - t) = 1 - clamp01 t := by
  simp only [clamp01]
  rcases le_total t 0 with h | h <;> rcases le_total t 1 with h' | h' <;>
    simp [h, h'] <;> linarith

/-- Forgetting orientations, the two directions of the chord give the same diagram. -/
theorem cup_unorientedIsotopic_cupReversed : cup.UnorientedIsotopic cupReversed := by
  refine ⟨fun _ => Homeomorph.refl ℂ, Equiv.refl _, fun _ => Homeomorph.subLeft (1 : ℝ),
    continuous_snd, rfl, fun _ _ _ => rfl, fun i => i.elim0, fun _ t => ?_⟩
  show strand _ _ (clamp01 t) = strand _ _ (clamp01 ((Homeomorph.subLeft (1 : ℝ)) t))
  rw [show (Homeomorph.subLeft (1 : ℝ)) t = 1 - t from rfl, clamp01_one_sub, strand_eq, strand_eq]
  simp [add_comm]

/-- With orientations, the two directions of the chord give different diagrams. -/
theorem cup_not_isotopic_cupReversed : ¬ cup.Isotopic cupReversed := by
  rintro ⟨h, σ, φ, ⟨-, -, hfix, -, hσ⟩, hφ⟩
  let t := min 0 ((φ (.inl 0)).symm 0)
  have ht : φ (.inl 0) t ≤ 0 := by
    calc φ (.inl 0) t ≤ φ (.inl 0) ((φ (.inl 0)).symm 0) := (hφ _).monotone (min_le_right _ _)
      _ = 0 := Homeomorph.apply_symm_apply _ _
  have e := hσ (.inl 0) t
  change h 1 (strand _ _ (clamp01 t)) = strand _ _ (clamp01 (φ (.inl 0) t)) at e
  have c : ∀ u : ℝ, u ≤ 0 → clamp01 u = 0 := fun u hu => by
    simp [clamp01, hu, hu.trans zero_le_one]
  rw [c t (min_le_left _ _), c _ ht, strand_zero, strand_zero,
    hfix 1 _ (norm_markedPoint _).ge] at e
  exact absurd (markedPoint_injective e) (by decide)

/-- So they are two different planar arc diagrams and one unoriented one. -/
theorem toClass_cup_ne : cup.toClass ≠ cupReversed.toClass ∧
    cup.toUnorientedClass = cupReversed.toUnorientedClass :=
  ⟨fun e => cup_not_isotopic_cupReversed (Quotient.exact e),
    Quotient.sound cup_unorientedIsotopic_cupReversed⟩

/-- On two ends there are two oriented planar arc diagrams that differ only in the direction of
their arc. -/
theorem exists_toClass_ne : ∃ D D' : DiscDiagram 2 (fun i : Fin 0 => i.elim0),
    D.toUnorientedClass = D'.toUnorientedClass ∧ D.toClass ≠ D'.toClass :=
  ⟨cup, cupReversed, toClass_cup_ne.2, toClass_cup_ne.1⟩

/-- The point at parameter `t` of the circle of radius `1/2` about `0`. -/
def loopPt (t : ℝ) : ℂ := Complex.exp (t * (2 * π * Complex.I)) / 2

theorem two_pi_I_ne_zero : (2 * π * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 pi_ne_zero)) Complex.I_ne_zero

theorem hasDerivAt_loopPt (t : ℝ) :
    HasDerivAt loopPt (Complex.exp (t * (2 * π * Complex.I)) * (2 * π * Complex.I) / 2) t := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ) * (2 * π * Complex.I)) (2 * π * Complex.I) t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).mul_const (2 * π * Complex.I)
  exact h.cexp.div_const 2

theorem contDiff_loopPt : ContDiff ℝ ∞ loopPt :=
  (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)).div_const 2

theorem norm_loopPt (t : ℝ) : ‖loopPt t‖ = 1 / 2 := by
  have h : (t : ℂ) * (2 * π * Complex.I) = ((t * (2 * π) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [loopPt, norm_div, h, Complex.norm_exp_ofReal_mul_I, Complex.norm_ofNat]

theorem loopPt_periodic : Function.Periodic loopPt 1 := fun t => by
  rw [loopPt, loopPt, Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul,
    Complex.exp_periodic]

theorem loopPt_eq {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : loopPt t = loopPt t') : t = t' ∨ |t - t'| = 1 := by
  rw [loopPt, loopPt, div_left_inj' two_ne_zero, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have h1 : (t : ℂ) = ((t' + n : ℝ) : ℂ) := by
    refine mul_right_cancel₀ two_pi_I_ne_zero ?_
    rw [hn]; push_cast; ring
  have h2 : t = t' + n := Complex.ofReal_injective h1
  have h3 : -1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 1 := ⟨by linarith [ht.1, ht'.2], by linarith [ht.2, ht'.1]⟩
  have h4 : -1 ≤ n ∧ n ≤ 1 := ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩
  obtain ⟨h5, h6⟩ := h4
  interval_cases n
  · right; rw [h2]; norm_num
  · left; rw [h2]; norm_num
  · right; rw [h2]; norm_num

/-- A loop: the circle of radius `1/2` in the disc without ends and without input discs. -/
@[reducible] def circleLoop : DiscDiagram 0 (fun i : Fin 0 => i.elim0) where
  center i := i.elim0
  base i := i.elim0
  base_ne i := i.elim0
  hole_sub i := i.elim0
  hole_disjoint i := i.elim0
  nA := 0
  nL := 1
  curve _ := loopPt
  clamp a := a.elim0
  periodic _ := loopPt_periodic
  smooth _ := contDiff_loopPt.contDiffOn
  smooth_loop _ := contDiff_loopPt
  regular _ t ht := by
    rw [(hasDerivAt_loopPt t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
    exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) two_pi_I_ne_zero) two_ne_zero
  inj s s' t ht t' ht' h := by
    rcases s with a | l
    · exact a.elim0
    rcases s' with a' | l'
    · exact a'.elim0
    refine ⟨congrArg _ (Subsingleton.elim l l'), ?_⟩
    rcases loopPt_eq ht ht' h with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, h1⟩
  interior _ t _ := by
    refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
    · rw [norm_loopPt]; norm_num
    · simp
  ends := ⟨fun x _ => x.1.elim0, fun x _ => x.1.elim0, by
    rintro p (⟨j, hj, -⟩ | ⟨i, -⟩)
    · exact absurd hj (Nat.not_lt_zero j)
    · exact i.elim0⟩

/-- The empty picture. -/
@[reducible] def empty : DiscDiagram 0 (fun i : Fin 0 => i.elim0) where
  center i := i.elim0
  base i := i.elim0
  base_ne i := i.elim0
  hole_sub i := i.elim0
  hole_disjoint i := i.elim0
  nA := 0
  nL := 0
  curve s := s.elim (fun a => a.elim0) fun l => l.elim0
  clamp a := a.elim0
  periodic l := l.elim0
  smooth s := s.elim (fun a => a.elim0) fun l => l.elim0
  smooth_loop l := l.elim0
  regular s := s.elim (fun a => a.elim0) fun l => l.elim0
  inj s := s.elim (fun a => a.elim0) fun l => l.elim0
  interior s := s.elim (fun a => a.elim0) fun l => l.elim0
  ends := ⟨fun x _ => x.1.elim0, fun x _ => x.1.elim0, by
    rintro p (⟨j, hj, -⟩ | ⟨i, -⟩)
    · exact absurd hj (Nat.not_lt_zero j)
    · exact i.elim0⟩

/-- The loop is not isotopic to the empty picture. -/
theorem circleLoop_not_isotopic_empty : ¬ circleLoop.UnorientedIsotopic empty := fun ⟨_, σ, _⟩ =>
  (σ (.inr 0)).elim (fun a => a.elim0) fun l => l.elim0

/-- The point `1/2` is on the loop. -/
theorem half_mem_circleLoop : (1 / 2 : ℂ) ∈ circleLoop.support :=
  mem_iUnion.2 ⟨.inr 0, 0, ⟨le_rfl, zero_le_one⟩, by simp [loopPt]⟩

/-- The bump `max 0 (1 - ‖z‖)`, which vanishes outside the open unit disc. -/
def bump (z : ℂ) : ℝ := max 0 (1 - ‖z‖)

theorem abs_bump_sub_le (z w : ℂ) : |bump z - bump w| ≤ ‖z - w‖ := by
  calc |max 0 (1 - ‖z‖) - max 0 (1 - ‖w‖)| ≤ |(1 - ‖z‖) - (1 - ‖w‖)| :=
        (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
    _ = |‖w‖ - ‖z‖| := by congr 1; ring
    _ ≤ ‖w - z‖ := abs_norm_sub_norm_le w z
    _ = ‖z - w‖ := norm_sub_rev w z

theorem approximatesLinearOn_push (t : unitInterval) :
    ApproximatesLinearOn (fun z : ℂ => z + ((t : ℝ) / 2 * bump z : ℝ))
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) univ (1 / 2) := by
  intro z _ w _
  have e : z + (((t : ℝ) / 2 * bump z : ℝ) : ℂ) - (w + (((t : ℝ) / 2 * bump w : ℝ) : ℂ)) -
      (z - w) = (((t : ℝ) / 2 * (bump z - bump w) : ℝ) : ℂ) := by push_cast; ring
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply, e,
    Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have h' : |(t : ℝ) / 2| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by linarith [t.2.1])]; linarith [t.2.2]
  push_cast
  exact mul_le_mul h' (abs_bump_sub_le z w) (abs_nonneg _) (by norm_num)

/-- The isotopy that pushes the inside of the disc to the right. -/
def push (t : unitInterval) : ℂ ≃ₜ ℂ :=
  (approximatesLinearOn_push t).toHomeomorph _ (Or.inr (by
    have : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ = 1 :=
      ContinuousLinearMap.nnnorm_id
    rw [this]; norm_num))

theorem push_apply (t : unitInterval) (z : ℂ) : push t z = z + ((t : ℝ) / 2 * bump z : ℝ) := rfl

/-- The loop about `1/4` of radius `1/2`. -/
@[reducible] def shiftedLoop : DiscDiagram 0 (fun i : Fin 0 => i.elim0) where
  center i := i.elim0
  base i := i.elim0
  base_ne i := i.elim0
  hole_sub i := i.elim0
  hole_disjoint i := i.elim0
  nA := 0
  nL := 1
  curve _ t := loopPt t + 1 / 4
  clamp a := a.elim0
  periodic _ t := by
    show loopPt (t + 1) + 1 / 4 = loopPt t + 1 / 4
    rw [loopPt_periodic t]
  smooth _ := (contDiff_loopPt.add contDiff_const).contDiffOn
  smooth_loop _ := contDiff_loopPt.add contDiff_const
  regular _ t ht := by
    rw [((hasDerivAt_loopPt t).add_const (1 / 4 : ℂ)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc_zero_one t ht)]
    exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) two_pi_I_ne_zero) two_ne_zero
  inj s s' t ht t' ht' h := by
    rcases s with a | l
    · exact a.elim0
    rcases s' with a' | l'
    · exact a'.elim0
    refine ⟨congrArg _ (Subsingleton.elim l l'), ?_⟩
    rcases loopPt_eq ht ht' (add_right_cancel h) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, h1⟩
  interior _ t _ := by
    refine ⟨mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_), ?_⟩
    · rw [norm_loopPt]; norm_num
    · simp
  ends := ⟨fun x _ => x.1.elim0, fun x _ => x.1.elim0, by
    rintro p (⟨j, hj, -⟩ | ⟨i, -⟩)
    · exact absurd hj (Nat.not_lt_zero j)
    · exact i.elim0⟩

/-- A planar isotopy moves the loop to the loop about `1/4`. -/
theorem circleLoop_isotopic_shiftedLoop : circleLoop.Isotopic shiftedLoop := by
  refine ⟨push, Equiv.refl _, fun _ => Homeomorph.refl ℝ, ⟨?_, ?_, fun t z hz => ?_,
    fun i => i.elim0, fun _ t => ?_⟩, fun _ => strictMono_id⟩
  · simp only [push_apply, bump]; fun_prop
  · ext z; simp [push_apply]
  · simp [push_apply, bump, hz]
  · show push 1 (loopPt t) = loopPt t + 1 / 4
    rw [push_apply, bump, norm_loopPt]
    norm_num

/-- The two loops are different pictures. -/
theorem shiftedLoop_support_ne : shiftedLoop.support ≠ circleLoop.support := fun h => by
  have hm : loopPt 0 + 1 / 4 ∈ circleLoop.support :=
    h ▸ curve_mem_support shiftedLoop (.inr 0) 0
  obtain ⟨s, t, -, ht⟩ := mem_iUnion.1 hm
  have := congrArg norm ht
  rw [show circleLoop.curve s t = loopPt t from rfl, norm_loopPt] at this
  simp [loopPt] at this
  norm_num at this

/-- Pictures with an arc exist. -/
theorem nonempty_discDiagram_two : Nonempty (DiscDiagram 2 (fun i : Fin 0 => i.elim0)) := ⟨cup⟩

/-- The index of an arc of a picture without loops. -/
def arcIdx {n : ℕ} : Fin n ⊕ Fin 0 → ℕ := Sum.elim (fun a => a) fun l => l.elim0

theorem norm_strand_half (j : ℕ) {t : ℝ} (ht : t ≤ 1) :
    ‖strand (DiscDiagram.markedPoint j) (((1 / 2 : ℝ) : ℂ) * DiscDiagram.markedPoint j) t‖ =
      1 - t / 2 := by
  rw [strand_half, norm_mul, norm_markedPoint, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith)]

/-- The identity picture with `n` ends: input disc of radius `1/2` about `0` and the radial
segments at the `n` marked points. -/
@[reducible] def radial (n : ℕ) : DiscDiagram n fun _ : Fin 1 => n where
  center _ := 0
  base _ := ((1 / 2 : ℝ) : ℂ)
  base_ne _ := by norm_num
  hole_sub _ := closedBall_subset_ball (by norm_num)
  hole_disjoint i j h := (h (Subsingleton.elim i j)).elim
  nA := n
  nL := 0
  curve s t := strand (DiscDiagram.markedPoint (arcIdx s))
    (((1 / 2 : ℝ) : ℂ) * DiscDiagram.markedPoint (arcIdx s)) (clamp01 t)
  clamp _ t := by
    show strand _ _ (clamp01 t) = strand _ _ (clamp01 (clamp01 t))
    rw [clamp01_clamp01]
  periodic l := l.elim0
  smooth s := contDiffOn_strand _ _
  smooth_loop l := l.elim0
  regular s t ht := by
    rw [derivWithin_strand _ _ ht]
    intro h
    apply markedPoint_ne_zero (arcIdx s)
    have h' : (((1 / 2 : ℝ) : ℂ) - 1) * DiscDiagram.markedPoint (arcIdx s) = 0 := by
      rw [sub_mul, one_mul]; exact h
    exact (mul_eq_zero.1 h').resolve_left (by norm_num)
  inj s s' t ht t' ht' h := by
    rcases s with a | l
    · rcases s' with a' | l'
      · simp only [clamp01_of_mem ht, clamp01_of_mem ht', strand_half] at h
        have hn := congrArg norm h
        simp only [norm_mul, norm_markedPoint, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (show (0 : ℝ) < 1 - t / 2 by linarith [ht.2]),
          abs_of_pos (show (0 : ℝ) < 1 - t' / 2 by linarith [ht'.2])] at hn
        have htt : t = t' := by linarith
        subst htt
        have := markedPoint_injective (mul_left_cancel₀ (by
          have : (0 : ℝ) < 1 - t / 2 := by linarith [ht.2]
          exact_mod_cast this.ne') h)
        exact ⟨congrArg _ (Fin.ext this), Or.inl rfl⟩
      · exact l'.elim0
    · exact l.elim0
  interior s t h := by
    rcases s with a | l
    · have ht : t ∈ Ioo (0 : ℝ) 1 := by simpa using h
      simp only [clamp01_of_mem (Ioo_subset_Icc_self ht), mem_sdiff, mem_ball, dist_zero_right,
        norm_strand_half _ ht.2.le, mem_iUnion, mem_closedBall, sub_zero, not_exists, not_le]
      refine ⟨by linarith [ht.1], fun _ => ?_⟩
      norm_num; linarith [ht.2]
    · exact l.elim0
  ends := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b⟩ -
      cases b
      · exact Or.inl ⟨a, a.2, by simp [clamp01_zero, strand_zero, arcIdx]⟩
      · exact Or.inr ⟨0, a, a.2, by simp [clamp01_one, strand_one, arcIdx]⟩
    · rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
      have hn := congrArg norm h
      cases b <;> cases b' <;> simp only [cond_false, cond_true, clamp01_zero, clamp01_one,
        strand_zero, strand_one] at h hn <;>
        simp only [norm_mul, norm_markedPoint, Complex.norm_real] at hn
      · exact congrArg (·, false) (Fin.ext (markedPoint_injective h))
      · norm_num at hn
      · norm_num at hn
      · exact congrArg (·, true) (Fin.ext (markedPoint_injective (mul_left_cancel₀
          (by norm_num) h)))
    · rintro p (⟨j, hj, rfl⟩ | ⟨i, j, hj, rfl⟩)
      · exact ⟨(⟨j, hj⟩, false), mem_univ _, by simp [clamp01_zero, strand_zero, arcIdx]⟩
      · exact ⟨(⟨j, hj⟩, true), mem_univ _, by simp [clamp01_one, strand_one, arcIdx]⟩

/-- The identity picture is radial. -/
theorem radial_isRadial (n : ℕ) : (radial n).IsRadial := by
  refine ⟨rfl, 1 / 2, by norm_num, rfl, ?_⟩
  ext p
  simp only [DiscDiagram.support, mem_iUnion, mem_image, Finset.mem_range]
  constructor
  · rintro ⟨s, t, ht, rfl⟩
    rcases s with a | l
    · refine ⟨a, a.2, 1 - t / 2, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      show _ = strand _ _ (clamp01 t)
      rw [clamp01_of_mem ht, strand_half]; rfl
    · exact l.elim0
  · rintro ⟨j, hj, u, hu, rfl⟩
    refine ⟨.inl ⟨j, hj⟩, 2 - 2 * u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
    show strand _ _ (clamp01 _) = _
    rw [clamp01_of_mem ⟨by linarith [hu.2], by linarith [hu.1]⟩, strand_half]
    simp only [arcIdx, Sum.elim_inl]; congr 2; ring


theorem combo_lt {a b c t : ℝ} (ha : a < c) (hb : b < c) (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * a + t * b < c := by
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left a b) (sub_nonneg.2 ht.2),
    mul_le_mul_of_nonneg_left (le_max_right a b) ht.1, max_lt ha hb]

theorem lt_combo {a b c t : ℝ} (ha : c < a) (hb : c < b) (ht : t ∈ Icc (0 : ℝ) 1) :
    c < (1 - t) * a + t * b := by
  have := combo_lt (neg_lt_neg ha) (neg_lt_neg hb) ht
  linarith

/-- The real-linear functional `z ↦ re z - w im z`. -/
def chordSep (w : ℝ) (z : ℂ) : ℝ := z.re - w * z.im

theorem chordSep_strand (w : ℝ) (p q : ℂ) (t : ℝ) :
    chordSep w (strand p q t) = (1 - t) * chordSep w p + t * chordSep w q := by
  simp [strand_eq, chordSep]; ring

theorem fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- The end `b` of chord `s`. -/
def chordPt (a : Fin 2 × Bool → ℕ) (s : Fin 2 ⊕ Fin 0) (b : Bool) : ℂ :=
  DiscDiagram.markedPoint (a (Sum.elim id Fin.elim0 s, b))

theorem chordPt_ne {a : Fin 2 × Bool → ℕ} (ha : Function.Injective a) (s : Fin 2 ⊕ Fin 0) :
    chordPt a s false ≠ chordPt a s true := fun h => by
  have := ha (markedPoint_injective h); simp at this

theorem chordSep_lt {a : Fin 2 × Bool → ℕ} {w c : ℝ}
    (h0 : ∀ b, chordSep w (DiscDiagram.markedPoint (a (0, b))) < c) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    chordSep w (strand (chordPt a (.inl 0) false) (chordPt a (.inl 0) true) t) < c := by
  rw [chordSep_strand]; exact combo_lt (h0 false) (h0 true) ht

theorem lt_chordSep {a : Fin 2 × Bool → ℕ} {w c : ℝ}
    (h1 : ∀ b, c < chordSep w (DiscDiagram.markedPoint (a (1, b)))) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    c < chordSep w (strand (chordPt a (.inl 1) false) (chordPt a (.inl 1) true) t) := by
  rw [chordSep_strand]; exact lt_combo (h1 false) (h1 true) ht

/-- Two straight chords, chord `x` from the output point `a (x, false)` to `a (x, true)`, the
first below and the second above level `c` of `chordSep w`. -/
@[reducible] def chords (a : Fin 2 × Bool → ℕ) (ha : Function.Injective a) (h4 : ∀ x, a x < 4)
    (hs : ∀ j < 4, ∃ x, a x = j) (w c : ℝ)
    (h0 : ∀ b, chordSep w (DiscDiagram.markedPoint (a (0, b))) < c)
    (h1 : ∀ b, c < chordSep w (DiscDiagram.markedPoint (a (1, b)))) :
    DiscDiagram 4 (fun i : Fin 0 => i.elim0) where
  center i := i.elim0
  base i := i.elim0
  base_ne i := i.elim0
  hole_sub i := i.elim0
  hole_disjoint i := i.elim0
  nA := 2
  nL := 0
  curve s t := strand (chordPt a s false) (chordPt a s true) (clamp01 t)
  clamp _ t := by
    show strand _ _ (clamp01 t) = strand _ _ (clamp01 (clamp01 t))
    rw [clamp01_clamp01]
  periodic l := l.elim0
  smooth s := contDiffOn_strand _ _
  smooth_loop l := l.elim0
  regular s t ht := by
    rw [derivWithin_strand _ _ ht]; exact sub_ne_zero.2 (chordPt_ne ha s).symm
  inj s s' t ht t' ht' h := by
    rcases s with x | l
    swap; · exact l.elim0
    rcases s' with x' | l'
    swap; · exact l'.elim0
    simp only [clamp01_of_mem ht, clamp01_of_mem ht'] at h
    by_cases e : x = x'
    · subst e
      exact ⟨rfl, Or.inl (strand_inj (chordPt_ne ha _) h)⟩
    · exfalso
      have hv := congrArg (chordSep w) h
      rcases fin_two_cases x with rfl | rfl <;> rcases fin_two_cases x' with rfl | rfl
      · exact e rfl
      · linarith [chordSep_lt h0 ht, lt_chordSep h1 ht']
      · linarith [chordSep_lt h0 ht', lt_chordSep h1 ht]
      · exact e rfl
  interior s t h := by
    rcases s with x | l
    · have ht : t ∈ Ioo (0 : ℝ) 1 := by simpa using h
      rw [clamp01_of_mem (Ioo_subset_Icc_self ht), strand_eq]
      refine ⟨mem_ball_zero_iff.2 (norm_combo_lt_of_ne (norm_markedPoint _).le
        (norm_markedPoint _).le (chordPt_ne ha _) (by linarith [ht.2]) ht.1 (by ring)), ?_⟩
      simp
    · exact l.elim0
  ends := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, b⟩ -
      refine Or.inl ⟨a (x, b), h4 _, ?_⟩
      cases b <;> simp [clamp01_zero, clamp01_one, strand_zero, strand_one, chordPt]
    · rintro ⟨x, b⟩ - ⟨x', b'⟩ - h
      cases b <;> cases b' <;>
        simp [clamp01_zero, clamp01_one, strand_zero, strand_one, chordPt] at h <;>
        exact ha (markedPoint_injective h)
    · rintro p (⟨j, hj, rfl⟩ | ⟨i, -⟩)
      · obtain ⟨⟨x, b⟩, hx⟩ := hs j hj
        refine ⟨(x, b), mem_univ _, ?_⟩
        cases b <;> simp [clamp01_zero, clamp01_one, strand_zero, strand_one, chordPt, hx]
      · exact i.elim0

/-- The colouring `p ↦ (chordSep w p < c)` is locally constant on `chords`. -/
theorem continuousOn_chords (a : Fin 2 × Bool → ℕ) (ha : Function.Injective a)
    (h4 : ∀ x, a x < 4) (hs : ∀ j < 4, ∃ x, a x = j) (w c : ℝ)
    (h0 : ∀ b, chordSep w (DiscDiagram.markedPoint (a (0, b))) < c)
    (h1 : ∀ b, c < chordSep w (DiscDiagram.markedPoint (a (1, b)))) :
    ContinuousOn (fun p : ℂ => decide (chordSep w p < c))
      (chords a ha h4 hs w c h0 h1).support := by
  set D := chords a ha h4 hs w c h0 h1
  have hP : ∀ x, IsClosed (D.curve (.inl x) '' Icc 0 1) := fun x =>
    (isCompact_Icc.image_of_continuousOn (D.smooth _).continuousOn).isClosed
  have hsub : D.support ⊆ D.curve (.inl 0) '' Icc 0 1 ∪ D.curve (.inl 1) '' Icc 0 1 := by
    intro p hp
    obtain ⟨s, hs⟩ := mem_iUnion.1 hp
    rcases s with x | l
    · rcases fin_two_cases x with rfl | rfl
      · exact Or.inl hs
      · exact Or.inr hs
    · exact l.elim0
  refine (ContinuousOn.union_of_isClosed ?_ ?_ (hP 0) (hP 1)).mono hsub
  · refine (continuousOn_const (c := true)).congr ?_
    rintro _ ⟨t, ht, rfl⟩
    show decide (chordSep w (strand _ _ (clamp01 t)) < c) = true
    rw [clamp01_of_mem ht]
    exact decide_eq_true (chordSep_lt h0 ht)
  · refine (continuousOn_const (c := false)).congr ?_
    rintro _ ⟨t, ht, rfl⟩
    show decide (chordSep w (strand _ _ (clamp01 t)) < c) = false
    rw [clamp01_of_mem ht]
    exact decide_eq_false (lt_chordSep h1 ht).not_gt

/-- The ends of the chords `ζ₀ζ₁`, `ζ₂ζ₃`. -/
def aD : Fin 2 × Bool → ℕ := fun x => ![![0, 1], ![2, 3]] x.1 (cond x.2 1 0)

/-- The ends of the chords `ζ₀ζ₃`, `ζ₁ζ₂`. -/
def aD' : Fin 2 × Bool → ℕ := fun x => ![![0, 3], ![1, 2]] x.1 (cond x.2 1 0)

/-- The chords `ζ₀ζ₁`, `ζ₂ζ₃`. -/
@[reducible] def chordsD : DiscDiagram 4 (fun i : Fin 0 => i.elim0) :=
  chords aD (by decide) (by decide) (by decide) 0 (7 / 10)
    (fun b => by cases b <;> simp [aD, chordSep, markedPoint_re] <;> norm_num)
    (fun b => by cases b <;> simp [aD, chordSep, markedPoint_re] <;> norm_num)

/-- The chords `ζ₀ζ₃`, `ζ₁ζ₂`. -/
@[reducible] def chordsD' : DiscDiagram 4 (fun i : Fin 0 => i.elim0) :=
  chords aD' (by decide) (by decide) (by decide) 1 (69 / 50)
    (fun b => by cases b <;> simp [aD', chordSep, markedPoint_re, markedPoint_im] <;> norm_num)
    (fun b => by cases b <;> simp [aD', chordSep, markedPoint_re, markedPoint_im] <;> norm_num)

theorem mem_col_chordsD : ![true, true, false, false] ∈ Col chordsD (fun i => i.elim0) := by
  refine ⟨fun p => decide (chordSep 0 p < 7 / 10), continuousOn_chords _ _ _ _ _ _ _ _,
    fun j => ?_, fun i => i.elim0⟩
  fin_cases j <;> simp [chordSep, markedPoint_re] <;> norm_num

theorem not_mem_col_chordsD' : ![true, true, false, false] ∉ Col chordsD' (fun i => i.elim0) := by
  rintro ⟨φ, hφ, hf, -⟩
  have hseg : DiscDiagram.markedPoint 0 ∈ chordsD'.curve (.inl 0) '' Icc 0 1 ∧
      DiscDiagram.markedPoint 3 ∈ chordsD'.curve (.inl 0) '' Icc 0 1 :=
    ⟨⟨0, ⟨le_rfl, zero_le_one⟩, by simp [clamp01, strand_zero, chordPt, aD']⟩,
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [clamp01, strand_one, chordPt, aD']⟩⟩
  have hsub : chordsD'.curve (.inl 0) '' Icc 0 1 ⊆ chordsD'.support :=
    subset_iUnion_of_subset (.inl 0) le_rfl
  have h03 := (isPreconnected_Icc.image _ (chordsD'.smooth _).continuousOn).constant
    (hφ.mono hsub) hseg.1 hseg.2
  have e0 : φ (DiscDiagram.markedPoint 0) = true := (hf 0).symm
  have e3 : φ (DiscDiagram.markedPoint 3) = false := (hf 3).symm
  rw [e0, e3] at h03
  exact Bool.noConfusion h03

/-- The two crossingless ways to join four output points give different diagrams, even with the
orientations forgotten. -/
theorem toUnorientedClass_chords_ne : chordsD.toUnorientedClass ≠ chordsD'.toUnorientedClass :=
  fun e => not_mem_col_chordsD' (col_isotopic (Quotient.exact e) _ mem_col_chordsD)

/-- No picture has the two straight segments `ζ₀ζ₂` and `ζ₁ζ₃` as arcs: they cross. -/
theorem not_crossing_chords (D : DiscDiagram 4 (fun i : Fin 0 => i.elim0))
    (a b : Fin D.nA) (hab : a ≠ b)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1,
      D.curve (.inl a) t = strand (DiscDiagram.markedPoint 0) (DiscDiagram.markedPoint 2) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1,
      D.curve (.inl b) t = strand (DiscDiagram.markedPoint 1) (DiscDiagram.markedPoint 3) t) :
    False := by
  have h₁ : (15 / 16 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h₂ : (17 / 32 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  refine hab (Sum.inl_injective (D.inj _ _ _ h₁ _ h₂ ?_).1)
  rw [ha _ h₁, hb _ h₂]
  apply Complex.ext <;> simp [strand, markedPoint_re, markedPoint_im] <;> norm_num

/-- The Koszul sign at multidegree `(3, 5)`: `+1` on the first slot, `(-1)³ = -1` on the second. -/
theorem koszulSign_three_five :
    FlatTangle.CobordismPlanarAlgebra.koszulSign ![(3 : ℤ), 5] 0 = 1 ∧
      FlatTangle.CobordismPlanarAlgebra.koszulSign ![(3 : ℤ), 5] 1 = -1 := by
  refine ⟨?_, ?_⟩
  · rw [FlatTangle.CobordismPlanarAlgebra.koszulSign,
      show (∑ j ∈ Finset.univ.filter (· < (0 : Fin 2)), (![(3 : ℤ), 5] : Fin 2 → ℤ) j) = 0 by
        decide, Int.negOnePow_zero]
  · rw [FlatTangle.CobordismPlanarAlgebra.koszulSign,
      show (∑ j ∈ Finset.univ.filter (· < (1 : Fin 2)), (![(3 : ℤ), 5] : Fin 2 → ℤ) j) = 3 by
        decide]
    exact Int.negOnePow_odd 3 ⟨1, rfl⟩

/-- The least slot carries no Koszul sign, whatever the multidegree. -/
theorem koszulSign_least {ι : Type} [Fintype ι] [LinearOrder ι] (r : ι → ℤ) (i : ι)
    (hi : ∀ j, i ≤ j) : FlatTangle.CobordismPlanarAlgebra.koszulSign r i = 1 := by
  rw [FlatTangle.CobordismPlanarAlgebra.koszulSign,
    Finset.filter_false_of_mem fun j _ => not_lt.2 (hi j), Finset.sum_empty, Int.negOnePow_zero]



section Koszul

open FlatTangle.CobordismPlanarAlgebra

/-- The Koszul sign at multidegree `(2, 5)` is `+1` on both slots: the sign on the second slot is
`(-1)^{r₁} = (-1)²`, the parity of the degree to its left, not of its position. -/
theorem koszulSign_two_five :
    koszulSign ![(2 : ℤ), 5] 0 = 1 ∧ koszulSign ![(2 : ℤ), 5] 1 = 1 := by
  refine ⟨?_, ?_⟩
  · rw [koszulSign,
      show (∑ j ∈ Finset.univ.filter (· < (0 : Fin 2)), (![(2 : ℤ), 5] : Fin 2 → ℤ) j) = 0 by
        decide, Int.negOnePow_zero]
  · rw [koszulSign,
      show (∑ j ∈ Finset.univ.filter (· < (1 : Fin 2)), (![(2 : ℤ), 5] : Fin 2 → ℤ) j) = 2 by
        decide]
    exact Int.negOnePow_even 2 ⟨1, rfl⟩

/-- The Koszul signs at multidegree `(1, 2, 4)` are `+1`, `(-1)¹ = -1`, `(-1)^{1+2} = -1`: the
third sign is the parity of the sum of both degrees to its left. -/
theorem koszulSign_one_two_four :
    koszulSign ![(1 : ℤ), 2, 4] 0 = 1 ∧ koszulSign ![(1 : ℤ), 2, 4] 1 = -1 ∧
      koszulSign ![(1 : ℤ), 2, 4] 2 = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [koszulSign,
      show (∑ j ∈ Finset.univ.filter (· < (0 : Fin 3)), (![(1 : ℤ), 2, 4] : Fin 3 → ℤ) j) = 0 by
        decide, Int.negOnePow_zero]
  · rw [koszulSign,
      show (∑ j ∈ Finset.univ.filter (· < (1 : Fin 3)), (![(1 : ℤ), 2, 4] : Fin 3 → ℤ) j) = 1 by
        decide]
    exact Int.negOnePow_one
  · rw [koszulSign,
      show (∑ j ∈ Finset.univ.filter (· < (2 : Fin 3)), (![(1 : ℤ), 2, 4] : Fin 3 → ℤ) j) = 3 by
        decide]
    exact Int.negOnePow_odd 3 ⟨1, rfl⟩

/-- Recursion: passing from slot `i` to the next slot multiplies the Koszul sign by `(-1)^{r_i}`.
With `koszulSign_least` this determines the sign: it is `(-1)^{r_1 + ⋯ + r_{i-1}}`. -/
theorem koszulSign_succ {d : ℕ} (r : Fin (d + 1) → ℤ) (i : Fin d) :
    koszulSign r i.succ = koszulSign r i.castSucc * (r i.castSucc).negOnePow := by
  rw [koszulSign, koszulSign, ← Int.negOnePow_add]
  congr 1
  rw [show Finset.univ.filter (· < i.succ) =
      insert i.castSucc (Finset.univ.filter (· < i.castSucc)) by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [Fin.lt_def, Fin.lt_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    omega,
    Finset.sum_insert (by simp), add_comm]

/-- Raising the degree in slot `i` leaves the Koszul sign of every slot `j ≤ i` unchanged. -/
theorem koszulSign_update_of_le {ι : Type} [Fintype ι] [LinearOrder ι] (r : ι → ℤ) {i j : ι}
    (h : j ≤ i) (v : ℤ) : koszulSign (Function.update r i v) j = koszulSign r j := by
  rw [koszulSign, koszulSign]
  congr 1
  refine Finset.sum_congr rfl fun a ha => Function.update_of_ne ?_ _ _
  exact ne_of_lt (lt_of_lt_of_le (Finset.mem_filter.1 ha).2 h)

/-- Raising the degree in slot `i` by one flips the Koszul sign of every later slot `j > i`. -/
theorem koszulSign_update_of_lt {ι : Type} [Fintype ι] [LinearOrder ι] (r : ι → ℤ) {i j : ι}
    (h : i < j) : koszulSign (Function.update r i (r i + 1)) j = -koszulSign r j := by
  rw [koszulSign, koszulSign, ← Int.negOnePow_succ]
  congr 1
  have hi : i ∈ Finset.univ.filter (· < j) := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  rw [Finset.sum_update_of_mem hi, ← Finset.add_sum_erase _ r hi, Finset.sdiff_singleton_eq_erase]
  ring

/-- The anticommutation law behind `d² = 0`: for two different slots, applying `d_i` and then
`d_j` carries the opposite sign to applying `d_j` and then `d_i`. -/
theorem koszulSign_anticomm {ι : Type} [Fintype ι] [LinearOrder ι] (r : ι → ℤ) {i j : ι}
    (hij : i ≠ j) :
    (koszulSign r i : ℤ) * koszulSign (Function.update r i (r i + 1)) j +
      koszulSign r j * koszulSign (Function.update r j (r j + 1)) i = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [koszulSign_update_of_lt r h, koszulSign_update_of_le r h.le, Units.val_neg]
    ring
  · rw [koszulSign_update_of_lt r h, koszulSign_update_of_le r h.le, Units.val_neg]
    ring

end Koszul

/-- The circle of radius `1/2` and an input disc of radius `1/8` about `c`, off the circle. -/
@[reducible] def loopAround (c : ℂ) (hsub : closedBall c (1 / 8) ⊆ ball 0 1)
    (hoff : ∀ z, ‖z‖ = 1 / 2 → z ∉ closedBall c (1 / 8)) :
    DiscDiagram 0 (fun _ : Fin 1 => 0) where
  center _ := c
  base _ := c + 1 / 8
  base_ne _ := by simp
  hole_sub _ := by simpa using hsub
  hole_disjoint i j h := (h (Subsingleton.elim i j)).elim
  nA := 0
  nL := 1
  curve _ := loopPt
  clamp a := a.elim0
  periodic _ := loopPt_periodic
  smooth _ := contDiff_loopPt.contDiffOn
  smooth_loop _ := contDiff_loopPt
  regular := circleLoop.regular
  inj := circleLoop.inj
  interior _ t _ := by
    refine ⟨mem_ball_zero_iff.2 (by rw [norm_loopPt]; norm_num), ?_⟩
    simpa using hoff _ (norm_loopPt t)
  ends := ⟨fun x _ => x.1.elim0, fun x _ => x.1.elim0, by
    rintro p (⟨j, hj, -⟩ | ⟨i, j, hj, -⟩) <;> exact absurd hj (Nat.not_lt_zero j)⟩

/-- The circle around the input disc. -/
@[reducible] def loopOutside : DiscDiagram 0 (fun _ : Fin 1 => 0) :=
  loopAround 0 (closedBall_subset_ball (by norm_num)) fun z hz h => by
    rw [mem_closedBall_zero_iff, hz] at h; norm_num at h

/-- The circle beside the input disc. -/
@[reducible] def loopBeside : DiscDiagram 0 (fun _ : Fin 1 => 0) :=
  loopAround (3 / 4)
    (fun z hz => by
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      calc ‖z‖ = ‖z - 3 / 4 + 3 / 4‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - 3 / 4‖ + ‖(3 / 4 : ℂ)‖ := norm_add_le _ _
        _ < 1 := by norm_num at hz ⊢; linarith)
    fun z hz h => by
      rw [mem_closedBall, dist_eq_norm] at h
      have := norm_sub_norm_le (3 / 4 : ℂ) z
      rw [norm_sub_rev] at this
      norm_num at h this hz
      linarith

/-- A loop around an input disc is not isotopic to one beside it. -/
theorem loopOutside_not_isotopic_loopBeside :
    ¬ loopOutside.UnorientedIsotopic loopBeside := by
  rintro ⟨h, σ, φ, H⟩
  obtain ⟨-, -, hfix, hhole, hcurve⟩ := H
  set g := h 1
  set A := {z : ℂ | 1 / 2 < ‖z‖}
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 / 2 → ∃ t, loopPt t = z := by
    intro z hz
    refine ⟨Complex.arg z / (2 * Real.pi), ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at h
    rw [loopPt]
    push_cast at h ⊢
    rw [show ((z.arg : ℂ) / (2 * Real.pi)) * (2 * Real.pi * Complex.I) =
      z.arg * Complex.I by field_simp]
    linear_combination h
  have hinv : ∀ z, ‖z‖ = 1 / 2 → ‖g z‖ = 1 / 2 := by
    intro z hz
    obtain ⟨t, rfl⟩ := hcirc z hz
    rw [hcurve (.inr 0) t]
    exact norm_loopPt _
  have hinv' : ∀ z, ‖g z‖ = 1 / 2 → ‖z‖ = 1 / 2 := by
    intro z hz
    obtain ⟨t, ht⟩ := hcirc _ hz
    have : g (loopPt ((φ (σ.symm (.inr 0))).symm t)) = g z := by
      rw [← ht]
      exact (hcurve (σ.symm (.inr 0)) _).trans (by rw [Homeomorph.apply_symm_apply])
    rw [← g.injective this]
    exact norm_loopPt _
  have hrad : ∀ z : ℂ, z ∈ A → ∀ s : ℝ, 1 ≤ s → (s : ℂ) * z ∈ A := fun z hz s hs => by
    show 1 / 2 < ‖(s : ℂ) * z‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact lt_of_lt_of_le hz (le_mul_of_one_le_left (norm_nonneg z) hs)
  have h0 : ‖g 0‖ ∈ Ioi (1 / 2 : ℝ) := by
    have hm : g 0 ∈ closedBall (3 / 4 : ℂ) ‖(3 / 4 + 1 / 8 : ℂ) - 3 / 4‖ := by
      rw [← (hhole 0).1]
      exact mem_image_of_mem _ (mem_closedBall_self (norm_nonneg _))
    rw [mem_closedBall, dist_eq_norm] at hm
    have := norm_sub_norm_le (3 / 4 : ℂ) (g 0)
    rw [norm_sub_rev] at this
    norm_num at hm this ⊢
    linarith
  let ray : ℝ → ℂ := fun s => g.symm ((s : ℂ) * g 0)
  have hc : ContinuousOn (fun s => ‖ray s‖) (Icc 1 3) := by fun_prop
  have e1 : ‖ray 1‖ = 0 := by simp [ray]
  have e3 : 1 ≤ ‖ray 3‖ := by
    have hb : 1 ≤ ‖((3 : ℝ) : ℂ) * g 0‖ := by
      rw [norm_mul, Complex.norm_real]
      norm_num
      linarith [mem_Ioi.1 h0]
    have e : ray 3 = ((3 : ℝ) : ℂ) * g 0 := g.symm_apply_eq.2 (hfix 1 _ hb).symm
    rw [e]; exact hb
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 3) hc
    (show (1 / 2 : ℝ) ∈ Icc ‖ray 1‖ ‖ray 3‖ from ⟨by rw [e1]; norm_num, by linarith⟩)
  have := hinv _ hs'
  simp only [ray, Homeomorph.apply_symm_apply] at this
  have := hrad _ (show g 0 ∈ A from h0) s hs.1
  simp only [A, mem_ofPred_eq] at this
  linarith

/-- The place of an input disc counts: two pictures with the same curves and differently placed
input discs need not be isotopic. -/
theorem exists_same_curves_not_isotopic :
    ∃ (D D' : DiscDiagram 0 (fun _ : Fin 1 => 0)) (σ : Fin D.nA ⊕ Fin D.nL ≃ Fin D'.nA ⊕ Fin D'.nL),
      (∀ s, D.curve s = D'.curve (σ s)) ∧ ¬ D.UnorientedIsotopic D' :=
  ⟨loopOutside, loopBeside, Equiv.refl _, fun _ => rfl, loopOutside_not_isotopic_loopBeside⟩

/-- The picture without curves whose one input disc is about `0` and has base point `b`. -/
@[reducible] def holeOnly (b : ℂ) (h0 : b ≠ 0) (h1 : ‖b‖ < 1) :
    DiscDiagram 0 (fun _ : Fin 1 => 0) where
  center _ := 0
  base _ := b
  base_ne _ := h0
  hole_sub _ := closedBall_subset_ball (by simpa using h1)
  hole_disjoint i j h := (h (Subsingleton.elim i j)).elim
  nA := 0
  nL := 0
  curve s := s.elim (fun a => a.elim0) fun l => l.elim0
  clamp a := a.elim0
  periodic l := l.elim0
  smooth s := s.elim (fun a => a.elim0) fun l => l.elim0
  smooth_loop l := l.elim0
  regular s := s.elim (fun a => a.elim0) fun l => l.elim0
  inj s := s.elim (fun a => a.elim0) fun l => l.elim0
  interior s := s.elim (fun a => a.elim0) fun l => l.elim0
  ends := ⟨fun x _ => x.1.elim0, fun x _ => x.1.elim0, by
    rintro p (⟨j, hj, -⟩ | ⟨i, j, hj, -⟩)
    · exact absurd hj (Nat.not_lt_zero j)
    · exact absurd hj (Nat.not_lt_zero j)⟩

/-- The angle of a twist: `θ` on the disc of radius `1/4`, and `0` outside that of radius `1/2`. -/
def twistAngle (θ ρ : ℝ) : ℝ := θ * max 0 (min 1 (2 - 4 * ρ))

/-- The twist turns every circle about `0` by the angle of its radius. -/
def twist (θ : ℝ) : ℂ ≃ₜ ℂ where
  toFun z := Complex.exp ((twistAngle θ ‖z‖ : ℝ) * Complex.I) * z
  invFun z := Complex.exp ((-twistAngle θ ‖z‖ : ℝ) * Complex.I) * z
  left_inv z := by
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [← mul_assoc, ← Complex.exp_add, Complex.ofReal_neg, neg_mul, neg_add_cancel,
      Complex.exp_zero, one_mul]
  right_inv z := by
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [← mul_assoc, ← Complex.exp_add, Complex.ofReal_neg, neg_mul, add_neg_cancel,
      Complex.exp_zero, one_mul]
  continuous_toFun := by simp only [twistAngle]; fun_prop
  continuous_invFun := by simp only [twistAngle]; fun_prop

/-- Value. An isotopy may turn an input disc: the picture whose one input disc has base point
`1/4` is isotopic to the one in which the base point is turned to `i/4`. -/
theorem holeOnly_isotopic_turned :
    (holeOnly (1 / 4) (by norm_num) (by norm_num)).Isotopic
      (holeOnly (Complex.I / 4) (by simp [Complex.I_ne_zero]) (by norm_num)) := by
  refine ⟨fun t => twist ((t : ℝ) * (π / 2)), Equiv.refl _, fun _ => Homeomorph.refl ℝ,
    ⟨?_, ?_, fun t z hz => ?_, fun i => ⟨?_, ?_⟩,
      fun s => s.elim (fun a => a.elim0) fun l => l.elim0⟩,
    fun _ => strictMono_id⟩
  · simp only [twist, twistAngle, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]; fun_prop
  · ext z; simp [twist, twistAngle]
  · have : max 0 (min 1 (2 - 4 * ‖z‖)) = 0 :=
      max_eq_left ((min_le_right _ _).trans (by linarith))
    simp [twist, twistAngle, this]
  · ext w
    simp only [mem_image, mem_closedBall, dist_eq_norm, sub_zero]
    refine ⟨?_, fun hw => ⟨(twist ((1 : ℝ) * (π / 2))).symm w, ?_, ?_⟩⟩
    · rintro ⟨z, hz, rfl⟩
      simpa [twist, norm_mul, Complex.norm_exp_ofReal_mul_I] using hz
    · simpa [twist, norm_mul, Complex.norm_exp] using hw
    · exact Homeomorph.apply_symm_apply _ w
  · have : (π / 2 : ℝ) * max 0 (min 1 (2 - 4 * (1 / 4 : ℝ))) = π / 2 := by norm_num
    show Complex.exp ((twistAngle ((1 : ℝ) * (π / 2)) ‖(1 / 4 : ℂ)‖ : ℝ) * Complex.I) * (1 / 4) =
      Complex.I / 4
    rw [twistAngle, one_mul, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num, this]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I]
    ring

/-- Two different pictures with one diagram: an input disc turned in its place. -/
theorem exists_ne_toClass_eq :
    ∃ D D' : DiscDiagram 0 (fun _ : Fin 1 => 0), D.base ≠ D'.base ∧ D.toClass = D'.toClass ∧
      D.toUnorientedClass = D'.toUnorientedClass := by
  refine ⟨_, _, fun h => ?_, Quotient.sound holeOnly_isotopic_turned,
    Quotient.sound (unorientedIsotopic_of_isotopic holeOnly_isotopic_turned)⟩
  have := congrArg Complex.re (congrFun h 0)
  norm_num at this

end DiscDiagramSanity
