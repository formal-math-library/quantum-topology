import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Slab.Squeeze
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Detour.Profile

/-!
# A square less a disc squeezed onto a graph

The square less a disc in the horizontal plane is carried by a diffeomorphism of space, supported
in a thickening of an annulus, into any open set around the union of the unit circle, a horizontal
segment below it and a vertical segment joining them, and nothing near the circle or the
horizontal segment moves: first along the horizontal lines towards the vertical segment, then
along the rays towards the circle.

## Main results

* `HandleCalculus.Detour.exists_diffeomorph_radial`
* `HandleCalculus.Detour.exists_squeeze`
-/

noncomputable section

open Set Filter Real Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Detour

private abbrev Model := (ℝ × ℝ) × ℝ

/-- A positive factor which is one far from the axis, with `t ↦ t * g (t • P, z)` increasing,
gives a diffeomorphism of space along the horizontal rays. -/
theorem exists_diffeomorph_radial {g : Model → ℝ} (hg : ContDiff ℝ ∞ g) (hpos : ∀ p, 0 < g p)
    (hray : ∀ p : Model, 0 < g p + fderiv ℝ g p (p.1, 0)) {B : ℝ}
    (hfar : ∀ p : Model, B ≤ p.1.1 ^ 2 + p.1.2 ^ 2 → g p = 1) :
    ∃ E : Model ≃ₘ[ℝ] Model, ∀ p, E p = (g p • p.1, p.2) := by
  set f : Model → Model := fun p => (g p • p.1, p.2)
  have hf : ContDiff ℝ ∞ f := (hg.smul contDiff_fst).prodMk contDiff_snd
  have hd : ∀ p, HasFDerivAt f ((g p • ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ +
      (fderiv ℝ g p).smulRight p.1).prod (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)) p := fun p =>
    ((hg.differentiable (by simp) p).hasFDerivAt.smul hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hinjd : ∀ p, Injective (fderiv ℝ f p) := fun p => by
    rw [(hd p).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ : g p • v.1 + fderiv ℝ g p v • p.1 = 0 ∧ v.2 = 0 := Prod.mk.inj hv
    set c := -(fderiv ℝ g p v / g p)
    have hv1 : v = c • ((p.1, 0) : Model) := by
      refine Prod.ext ?_ (by simpa using h2)
      show v.1 = c • p.1
      rw [← eq_neg_iff_add_eq_zero] at h1
      rw [← inv_smul_smul₀ (hpos p).ne' v.1, h1, smul_neg, smul_smul, ← neg_smul]
      congr 1
      simp only [c]
      field_simp
    have h3 : c * (g p + fderiv ℝ g p (p.1, 0)) = 0 := by
      have hc : fderiv ℝ g p v = c * fderiv ℝ g p (p.1, 0) := by
        conv_lhs => rw [hv1, map_smul, smul_eq_mul]
      rw [mul_add, ← hc]
      simp only [c]
      field_simp [(hpos p).ne']
      ring
    rw [hv1, (mul_eq_zero.1 h3).resolve_right (hray p).ne', zero_smul]
  have hmono : ∀ p : Model, StrictMono fun t : ℝ => t * g (t • p.1, p.2) := fun p => by
    have hline : ∀ t, HasDerivAt (fun t : ℝ => g (t • p.1, p.2))
        (fderiv ℝ g (t • p.1, p.2) (p.1, 0)) t := fun t =>
      (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq t
        ((by simpa using (hasDerivAt_id' t).smul_const p.1 :
          HasDerivAt (fun t : ℝ => t • p.1) p.1 t).prodMk (hasDerivAt_const t p.2)) rfl
    refine strictMono_of_hasDerivAt_pos (fun t => (hasDerivAt_id' t).fun_mul (hline t)) fun t => ?_
    rcases eq_or_ne t 0 with rfl | ht
    · simpa using hpos _
    · have h := hray (t • p.1, p.2)
      rw [show (((t • p.1, p.2) : Model).1, (0 : ℝ)) = t • ((p.1, 0) : Model) from
        Prod.ext rfl (smul_zero t).symm, map_smul, smul_eq_mul] at h
      simpa using h
  have hinj : Injective f := fun p p' e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have hp : p.1 = (g p' / g p) • p'.1 := by
      rw [div_eq_inv_mul, mul_smul, ← e1, inv_smul_smul₀ (hpos p).ne']
    rcases eq_or_ne p'.1 0 with h0 | h0
    · exact Prod.ext (by rw [hp, h0, smul_zero]) e2
    set t := g p' / g p
    have hgp : g (t • p'.1, p'.2) = g p := by rw [← hp, ← e2]
    have h : (fun t : ℝ => t * g (t • p'.1, p'.2)) t = (fun t : ℝ => t * g (t • p'.1, p'.2)) 1 := by
      simp only [hgp, one_smul, one_mul, t]
      exact div_mul_cancel₀ _ (hpos p).ne'
    exact Prod.ext (by rw [hp, (hmono p').injective h, one_smul]) e2
  have hsurj : Surjective f := fun p => by
    rcases eq_or_ne p.1 0 with h0 | h0
    · exact ⟨p, Prod.ext (by simp [f, h0]) rfl⟩
    have hs : 0 < p.1.1 ^ 2 + p.1.2 ^ 2 := by
      rcases not_and_or.1 (mt Prod.mk_eq_zero.2 h0) with h | h <;>
        nlinarith [sq_pos_of_ne_zero h, sq_nonneg p.1.1, sq_nonneg p.1.2]
    set T := max 1 (B / (p.1.1 ^ 2 + p.1.2 ^ 2))
    have hT : g (T • p.1, p.2) = 1 := hfar _ (by
      have h1 : 1 ≤ T := le_max_left _ _
      have h2 := (div_le_iff₀ hs).1 (le_max_right 1 (B / (p.1.1 ^ 2 + p.1.2 ^ 2)))
      show B ≤ (T * p.1.1) ^ 2 + (T * p.1.2) ^ 2
      nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ T * (p.1.1 ^ 2 + p.1.2 ^ 2))])
    have hc : Continuous fun t : ℝ => t * g (t • p.1, p.2) := by
      have := hg.continuous
      fun_prop
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one.trans (le_max_left _ _) : (0 : ℝ) ≤ T)
      hc.continuousOn (show (1 : ℝ) ∈ Icc _ _ by
        simp only [zero_mul, hT, mul_one, mem_Icc]
        exact ⟨zero_le_one, le_max_left _ _⟩)
    refine ⟨(t • p.1, p.2), Prod.ext ?_ rfl⟩
    show g (t • p.1, p.2) • t • p.1 = p.1
    rw [smul_smul, mul_comm]
    simp only at ht
    rw [ht, one_smul]
  obtain ⟨E, hE⟩ := Canon.exists_diffeomorph_of_bijective hf ⟨hinj, hsurj⟩ hinjd
  exact ⟨E, fun p => congrFun hE p⟩

/-- The share of the distance to the centre taken off at the squared distance `s` by pushing down
to the radius `a`, to the accuracy `e`. -/
def pushShare (a e s : ℝ) : ℝ := e * ramp ((√s - a) / e) / √s

/-- Up to the radius `a` nothing is taken off. -/
theorem pushShare_of_le {a e s : ℝ} (he : 0 < e) (h : √s ≤ a) : pushShare a e s = 0 := by
  rw [pushShare, ramp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) he.le)]
  simp

/-- The share taken off is smooth. -/
theorem contDiff_pushShare {a e : ℝ} (ha : 0 < a) (he : 0 < e) : ContDiff ℝ ∞ (pushShare a e) := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases lt_or_ge s (a ^ 2) with h | h
  · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => 0) ?_
    filter_upwards [Iio_mem_nhds h] with r hr
    exact pushShare_of_le he ((sqrt_le_left ha.le).2 (le_of_lt hr))
  · have hs : 0 < s := (by positivity : 0 < a ^ 2).trans_le h
    have hq : ContDiffAt ℝ ∞ sqrt s := contDiffAt_sqrt hs.ne'
    exact (contDiffAt_const.mul (contDiff_ramp.contDiffAt.comp s
      ((hq.sub contDiffAt_const).div_const e))).div hq (sqrt_pos.2 hs).ne'

/-- The share lies in `[0, 1)`, and what is left of the distance lies within `a + e`. -/
theorem pushShare_mem {a e : ℝ} (ha : 0 < a) (he : 0 < e) (s : ℝ) :
    pushShare a e s ∈ Ico (0 : ℝ) 1 ∧
      (a ≤ √s → a ≤ (1 - pushShare a e s) * √s ∧ (1 - pushShare a e s) * √s ≤ a + e) := by
  rcases le_or_gt (√s) a with h | h
  · rw [pushShare_of_le he h]
    exact ⟨⟨le_rfl, one_pos⟩, fun h' => by constructor <;> linarith⟩
  have hr : 0 < √s := ha.trans h
  have h1 := mul_le_mul_of_nonneg_left (sub_ramp_le ((√s - a) / e)) he.le
  rw [mul_sub, mul_div_cancel₀ _ he.ne', mul_one] at h1
  have h2 := mul_le_mul_of_nonneg_left (ramp_le ((√s - a) / e)) he.le
  rw [max_eq_left (div_nonneg (by linarith) he.le), mul_div_cancel₀ _ he.ne'] at h2
  have h3 : 0 ≤ e * ramp ((√s - a) / e) := mul_nonneg he.le (ramp_nonneg _)
  rw [pushShare, sub_mul, div_mul_cancel₀ _ hr.ne', one_mul]
  exact ⟨⟨div_nonneg h3 hr.le, by rw [div_lt_one hr]; linarith⟩,
    fun _ => ⟨by linarith, by linarith⟩⟩

/-- What is left of the distance increases. -/
theorem pushShare_add_deriv_lt {a e : ℝ} (ha : 0 < a) (he : 0 < e) (s : ℝ) :
    pushShare a e s + 2 * s * deriv (pushShare a e) s < 1 := by
  rcases lt_or_ge s (a ^ 2) with h | h
  · have he' : pushShare a e =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with r hr
      exact pushShare_of_le he ((sqrt_le_left ha.le).2 (le_of_lt hr))
    rw [he'.deriv_eq, he'.eq_of_nhds, deriv_const]
    simp
  have hs : 0 < s := (by positivity : 0 < a ^ 2).trans_le h
  have hr : 0 < √s := sqrt_pos.2 hs
  set v := (√s - a) / e
  have hrv : HasDerivAt ramp (deriv ramp v) v :=
    (contDiff_ramp.differentiable (by simp) v).hasDerivAt
  have hd : HasDerivAt (fun r => e * ramp ((√r - a) / e) / √r)
      ((e * (deriv ramp v * (1 / (2 * √s) / e)) * √s - e * ramp v * (1 / (2 * √s))) / √s ^ 2) s :=
    ((hrv.comp_of_eq s (((hasDerivAt_sqrt hs.ne').sub_const a).div_const e) rfl).const_mul e).div
      (hasDerivAt_sqrt hs.ne') hr.ne'
  rw [show pushShare a e = fun r => e * ramp ((√r - a) / e) / √r from rfl, hd.deriv]
  have e2 : √s ^ 2 = s := sq_sqrt hs.le
  have key : e * ramp v / √s + 2 * s *
      ((e * (deriv ramp v * (1 / (2 * √s) / e)) * √s - e * ramp v * (1 / (2 * √s))) / √s ^ 2) =
        deriv ramp v := by
    rw [e2]
    field_simp
    ring
  exact lt_of_eq_of_lt key (deriv_ramp_lt_one v)

/-- The thickened square less a disc of squared radius one half. -/
def squeezeRegion : Set Model :=
  {p | 1 / 2 ≤ p.1.1 ^ 2 + p.1.2 ^ 2 ∧ |p.1.1| ≤ 15 / 2 ∧ |p.1.2| ≤ 15 / 2 ∧ |p.2| ≤ 1 / 2}

/-- The thickened square less a disc is compact. -/
theorem isCompact_squeezeRegion : IsCompact squeezeRegion := by
  have hc : IsClosed squeezeRegion := by
    simp only [squeezeRegion, ofPred_and]
    exact (isClosed_le continuous_const (by fun_prop)).inter ((isClosed_le (by fun_prop)
      continuous_const).inter ((isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const)))
  exact ((isCompact_Icc (a := (-(15 / 2) : ℝ)) (b := 15 / 2)).prod
    (isCompact_Icc (a := (-(15 / 2) : ℝ)) (b := 15 / 2)) |>.prod
      (isCompact_Icc (a := (-(1 / 2) : ℝ)) (b := 1 / 2))).of_isClosed_subset hc
        fun p ⟨_, h1, h2, h3⟩ => ⟨⟨abs_le.1 h1, abs_le.1 h2⟩, abs_le.1 h3⟩

/-- The union of the unit circle, the segment of the line `y = -3` and the vertical segment below
the circle. -/
def squeezeGraph : Set Model :=
  {p | p.2 = 0 ∧ (p.1.1 ^ 2 + p.1.2 ^ 2 = 1 ∨ p.1.2 = -3 ∧ |p.1.1| ≤ 5 ∨
    p.1.1 = 0 ∧ p.1.2 ∈ Icc (-5) (-1))}

/-- The graph is compact. -/
theorem isCompact_squeezeGraph : IsCompact squeezeGraph := by
  have hc : IsClosed squeezeGraph := by
    simp only [squeezeGraph, ofPred_and, ofPred_or, mem_Icc]
    exact (isClosed_eq (by fun_prop) continuous_const).inter ((isClosed_eq (by fun_prop)
      continuous_const).union (((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const)).union ((isClosed_eq (by fun_prop)
          continuous_const).inter ((isClosed_le continuous_const (by fun_prop)).inter
            (isClosed_le (by fun_prop) continuous_const)))))
  refine ((isCompact_Icc (a := (-5 : ℝ)) (b := 5)).prod
    (isCompact_Icc (a := (-5 : ℝ)) (b := 5)) |>.prod
      (isCompact_singleton (x := (0 : ℝ)))).of_isClosed_subset hc fun p ⟨h0, h⟩ => ⟨?_, h0⟩
  rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · have hx : p.1.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.1.2]
    have hy : p.1.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.1.1]
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · exact ⟨abs_le.1 h', by rw [h]; norm_num⟩
  · exact ⟨by rw [h]; norm_num, h'.1, by linarith [h'.2]⟩

/-- The horizontal squeeze: for small `e` a diffeomorphism along the lines `y = const` which
shrinks the square by `e` outside thin strips about `y = -3` and above `y = -1 - 2e`. -/
theorem exists_squeeze_horizontal {e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 10) :
    ∃ E : Model ≃ₘ[ℝ] Model,
      (∀ p, (E p).1.2 = p.1.2 ∧ (E p).2 = p.2 ∧ |(E p).1.1| ≤ |p.1.1|) ∧
      (∀ p, (|p.1.2 + 3| ≤ e ∨ -1 - e ≤ p.1.2 ∨ p ∉ squeezeRegion) → E p = p) ∧
      ∀ p : Model, p.2 = 0 → |p.1.1| ≤ 5 →
        p.1.2 ∈ Icc (-5) (-3 - 2 * e) ∪ Icc (-3 + 2 * e) (-1 - 2 * e) →
          |(E p).1.1| ≤ 5 * e := by
  obtain ⟨β, hβs, hβ, hβ1, hβ0, hβm⟩ := Canon.exists_plateau
    (show (-(26 / 5) : ℝ) < -5 by norm_num) (show (5 : ℝ) < 26 / 5 by norm_num)
  obtain ⟨μ₁, hμ₁s, hμ₁, hμ₁1, hμ₁0, -⟩ := Canon.exists_plateau
    (show (-6 : ℝ) < -5 by norm_num) (show -3 - 2 * e < -3 - e by linarith)
  obtain ⟨μ₂, hμ₂s, hμ₂, hμ₂1, hμ₂0, -⟩ := Canon.exists_plateau
    (show -3 + e < -3 + 2 * e by linarith) (show -1 - 2 * e < -1 - e by linarith)
  obtain ⟨χ, hχs, hχ, hχ1, hχ0, -⟩ := Canon.exists_plateau
    (show (-(1 / 2) : ℝ) < -(1 / 4) by norm_num) (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
  have hμ : ∀ y, μ₁ y + μ₂ y ∈ Icc (0 : ℝ) 1 := fun y => by
    rcases le_total y (-3) with h | h
    · rw [hμ₂0 y (.inl (by linarith)), add_zero]
      exact hμ₁ y
    · rw [hμ₁0 y (.inr (by linarith)), zero_add]
      exact hμ₂ y
  set c : Model → ℝ := fun p => (1 - e) * χ p.2 * (μ₁ p.1.2 + μ₂ p.1.2) * β p.1.1
  have hc : ∀ p, c p ∈ Icc (0 : ℝ) (1 - e) := fun p => by
    refine ⟨mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (hχ _).1) (hμ _).1) (hβ _).1, ?_⟩
    calc c p ≤ (1 - e) * 1 * 1 * 1 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hχ _).2
          (by linarith)) (hμ _).2 (hμ _).1 (by linarith)) (hβ _).2 (hβ _).1 (by linarith)
      _ = 1 - e := by ring
  have hc0 : ∀ p : Model, (|p.1.2 + 3| ≤ e ∨ -1 - e ≤ p.1.2 ∨ p ∉ squeezeRegion) → c p = 0 := by
    intro p hp
    simp only [c, mul_eq_zero]
    by_contra hne
    push Not at hne
    obtain ⟨⟨⟨-, hχp⟩, hμp⟩, hβp⟩ := hne
    have hx : |p.1.1| < 26 / 5 := by
      by_contra h
      rcases le_abs.1 (not_lt.1 h) with h | h
      exacts [hβp (hβ0 _ (.inr h)), hβp (hβ0 _ (.inl (by linarith)))]
    have hz : |p.2| < 1 / 2 := by
      by_contra h
      rcases le_abs.1 (not_lt.1 h) with h | h
      exacts [hχp (hχ0 _ (.inr h)), hχp (hχ0 _ (.inl (by linarith)))]
    have hy : (-6 < p.1.2 ∧ p.1.2 < -3 - e) ∨ (-3 + e < p.1.2 ∧ p.1.2 < -1 - e) := by
      by_contra h
      push Not at h
      refine hμp ?_
      rw [hμ₁0 _ (or_iff_not_imp_left.2 fun a => h.1 (not_le.1 a)),
        hμ₂0 _ (or_iff_not_imp_left.2 fun a => h.2 (not_le.1 a)), add_zero]
    rcases hp with h | h | h
    · obtain ⟨a, b⟩ := abs_le.1 h
      rcases hy with h' | h' <;> linarith
    · rcases hy with h' | h' <;> linarith
    · refine h ⟨?_, by linarith, ?_, hz.le⟩
      · rcases hy with h' | h' <;> nlinarith [sq_nonneg p.1.1]
      · rw [abs_le]
        rcases hy with h' | h' <;> constructor <;> linarith
  set w : Model → ℝ := fun p => -(c p * p.1.1)
  have hw : ContDiff ℝ ∞ w := by
    simp only [w, c]
    fun_prop
  have hwb : ∀ p, |w p| ≤ 15 / 2 := fun p => by
    by_cases hp : p ∈ squeezeRegion
    · rw [abs_neg, abs_mul, abs_of_nonneg (hc p).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hc p).2])).trans hp.2.1
    · simp [w, hc0 p (.inr (.inr hp))]
      norm_num
  have hpos : ∀ p : Model, 0 < 1 + fderiv ℝ w p ((1, 0), 0) := fun p => by
    have h1 : HasDerivAt (fun r : ℝ => w ((r, p.1.2), p.2)) (fderiv ℝ w p ((1, 0), 0)) p.1.1 :=
      (hw.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq p.1.1
        (((hasDerivAt_id' p.1.1).prodMk (hasDerivAt_const _ p.1.2)).prodMk
          (hasDerivAt_const _ p.2)) rfl
    have h2 : HasDerivAt (fun r : ℝ => w ((r, p.1.2), p.2))
        (-((1 - e) * χ p.2 * (μ₁ p.1.2 + μ₂ p.1.2) * deriv β p.1.1 * p.1.1 +
          (1 - e) * χ p.2 * (μ₁ p.1.2 + μ₂ p.1.2) * β p.1.1 * 1)) p.1.1 := by
      have := ((((hβs.differentiable (by simp)) p.1.1).hasDerivAt.const_mul
        ((1 - e) * χ p.2 * (μ₁ p.1.2 + μ₂ p.1.2))).fun_mul (hasDerivAt_id' p.1.1)).fun_neg
      exact this
    rw [h1.unique h2]
    have e1 := hβm 0 (by norm_num) p.1.1
    rw [sub_zero] at e1
    have e2 : 0 ≤ (1 - e) * χ p.2 * (μ₁ p.1.2 + μ₂ p.1.2) :=
      mul_nonneg (mul_nonneg (by linarith) (hχ _).1) (hμ _).1
    have e3 : (1 - e) * χ p.2 * (μ₁ p.1.2 + μ₂ p.1.2) * β p.1.1 ≤ 1 - e := (hc p).2
    nlinarith [mul_nonpos_of_nonneg_of_nonpos e2 e1]
  obtain ⟨T, V, hT, hV, hVT, hTV, -, hT1, -⟩ :=
    Canon.exists_isotopy_along hw hwb ((1, 0), 0) hpos
  refine ⟨⟨⟨T 1, V 1, hVT 1, hTV 1⟩, (hT.comp (contDiff_const.prodMk contDiff_id)).contMDiff,
    (hV.comp (contDiff_const.prodMk contDiff_id)).contMDiff⟩, fun p => ?_, fun p hp => ?_,
      fun p hz hx hy => ?_⟩
  · show (T 1 p).1.2 = p.1.2 ∧ (T 1 p).2 = p.2 ∧ |(T 1 p).1.1| ≤ |p.1.1|
    rw [hT1]
    refine ⟨by simp, by simp, ?_⟩
    simp only [w, Prod.fst_add, Prod.smul_mk, smul_eq_mul, mul_one]
    rw [show p.1.1 + -(c p * p.1.1) = (1 - c p) * p.1.1 by ring, abs_mul,
      abs_of_nonneg (by linarith [(hc p).2])]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hc p).1])
  · show T 1 p = p
    simp [hT1, w, hc0 p hp]
  · show |(T 1 p).1.1| ≤ 5 * e
    rw [hT1]
    simp only [w, Prod.fst_add, Prod.smul_mk, smul_eq_mul, mul_one]
    have h1 : μ₁ p.1.2 + μ₂ p.1.2 = 1 := by
      rcases hy with h | h
      · rw [hμ₁1 _ h, hμ₂0 _ (.inl (by linarith [h.2])), add_zero]
      · rw [hμ₁0 _ (.inr (by linarith [h.1])), hμ₂1 _ h, zero_add]
    simp only [c, h1, hz, hχ1 0 (by norm_num), hβ1 _ (abs_le.1 hx)]
    rw [show p.1.1 + -((1 - e) * 1 * 1 * 1 * p.1.1) = e * p.1.1 by ring, abs_mul,
      abs_of_pos he]
    nlinarith [abs_nonneg p.1.1]

/-- The radial squeeze: for small `e` a diffeomorphism along the rays which pushes the square
above `y = -1 - 2e` down to within `2e` of the unit circle and moves nothing below
`y = -1 - 3e`. -/
theorem exists_squeeze_radial {e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 10) :
    ∃ E : Model ≃ₘ[ℝ] Model,
      (∀ p, ∃ g ∈ Ioc (0 : ℝ) 1, E p = (g • p.1, p.2) ∧
        (1 + e ≤ √(p.1.1 ^ 2 + p.1.2 ^ 2) → 1 + e ≤ g * √(p.1.1 ^ 2 + p.1.2 ^ 2))) ∧
      (∀ p, (√(p.1.1 ^ 2 + p.1.2 ^ 2) ≤ 1 + e ∨ p.1.2 ≤ -1 - 3 * e ∨ p ∉ squeezeRegion) →
        E p = p) ∧
      ∀ p : Model, p.2 = 0 → |p.1.1| ≤ 5 → |p.1.2| ≤ 5 → -1 - 2 * e ≤ p.1.2 →
        1 + e ≤ √(p.1.1 ^ 2 + p.1.2 ^ 2) → ∃ g, E p = (g • p.1, p.2) ∧
          g * √(p.1.1 ^ 2 + p.1.2 ^ 2) ∈ Icc (1 + e) (1 + 2 * e) := by
  obtain ⟨φ, hφs, hφ, hφ1, hφ0, hφm⟩ := Canon.exists_plateau
    (show (-2 : ℝ) < -1 by norm_num) (show (50 : ℝ) < 56 by norm_num)
  obtain ⟨χ, hχs, hχ, hχ1, hχ0, -⟩ := Canon.exists_plateau
    (show (-(1 / 2) : ℝ) < -(1 / 4) by norm_num) (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
  set ν : ℝ → ℝ := fun y => smoothTransition ((y + 1 + 3 * e) / e)
  have hνs : ContDiff ℝ ∞ ν := smoothTransition.contDiff.comp (by fun_prop)
  have hν : ∀ y, ν y ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hν0 : ∀ y, y ≤ -1 - 3 * e → ν y = 0 := fun y hy =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) he.le)
  have hν1 : ∀ y, -1 - 2 * e ≤ y → ν y = 1 := fun y hy =>
    smoothTransition.one_of_one_le ((one_le_div he).2 (by linarith))
  have hνm : ∀ y, deriv ν y * y ≤ 0 := fun y => by
    rcases le_or_gt y (-1) with hy | hy
    · exact mul_nonpos_of_nonneg_of_nonpos
        (smoothTransition.monotone.comp fun a b h => by gcongr : Monotone ν).deriv_nonneg
        (by linarith)
    · have : ν =ᶠ[𝓝 y] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds hy] with r hr
        exact hν1 r (by linarith [hr.out])
      simp [this.deriv_eq]
  have ha : (0 : ℝ) < 1 + e := by linarith
  set Φ : ℝ → ℝ := fun s => φ s * pushShare (1 + e) e s
  have hΦs : ContDiff ℝ ∞ Φ := hφs.mul (contDiff_pushShare ha he)
  have hΦ : ∀ s, Φ s ∈ Ico (0 : ℝ) 1 := fun s => by
    obtain ⟨⟨a, b⟩, -⟩ := pushShare_mem ha he s
    exact ⟨mul_nonneg (hφ s).1 a, lt_of_le_of_lt (mul_le_of_le_one_left a (hφ s).2) b⟩
  have hΦm : ∀ s, 0 ≤ s → Φ s + 2 * s * deriv Φ s < 1 := fun s hs => by
    have hk := pushShare_add_deriv_lt ha he s
    obtain ⟨⟨a, b⟩, -⟩ := pushShare_mem ha he s
    rw [show deriv Φ s = _ from (((hφs.differentiable (by simp)) s).hasDerivAt.fun_mul
      (((contDiff_pushShare ha he).differentiable (by simp)) s).hasDerivAt).deriv]
    have h1 : s * deriv φ s ≤ 0 := by
      have := hφm 0 (by norm_num) s
      rwa [sub_zero, mul_comm] at this
    calc φ s * pushShare (1 + e) e s + 2 * s * (deriv φ s * pushShare (1 + e) e s +
          φ s * deriv (pushShare (1 + e) e) s)
        = φ s * (pushShare (1 + e) e s + 2 * s * deriv (pushShare (1 + e) e) s) +
          2 * (s * deriv φ s * pushShare (1 + e) e s) := by ring
      _ < 1 := by
        have h2 := mul_nonpos_of_nonpos_of_nonneg h1 a
        rcases (hφ s).1.eq_or_lt with h | h
        · rw [← h, zero_mul]
          linarith
        · nlinarith [(hφ s).2, mul_lt_mul_of_pos_left hk h]
  set g : Model → ℝ := fun p => 1 - χ p.2 * ν p.1.2 * Φ (p.1.1 ^ 2 + p.1.2 ^ 2)
  have hg : ContDiff ℝ ∞ g := by
    simp only [g]
    fun_prop
  have hgm : ∀ p, g p ∈ Ioc (0 : ℝ) 1 := fun p => by
    obtain ⟨a, b⟩ := hΦ (p.1.1 ^ 2 + p.1.2 ^ 2)
    have hcν : χ p.2 * ν p.1.2 ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (hχ _).1 (hν _).1, mul_le_one₀ (hχ _).2 (hν _).1 (hν _).2⟩
    exact ⟨by nlinarith [mul_le_of_le_one_left a hcν.2], by nlinarith [mul_nonneg hcν.1 a]⟩
  have hray : ∀ p : Model, 0 < g p + fderiv ℝ g p (p.1, 0) := fun p => by
    have h1 : HasDerivAt (fun t : ℝ => g ((t * p.1.1, t * p.1.2), p.2))
        (fderiv ℝ g p ((1 * p.1.1, 1 * p.1.2), 0)) 1 :=
      (hg.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 1
        ((((hasDerivAt_id' (1 : ℝ)).mul_const p.1.1).prodMk
          ((hasDerivAt_id' (1 : ℝ)).mul_const p.1.2)).prodMk (hasDerivAt_const _ p.2))
        (by simp)
    set s := p.1.1 ^ 2 + p.1.2 ^ 2
    have d1 : HasDerivAt (fun t : ℝ => ν (t * p.1.2)) (deriv ν p.1.2 * p.1.2) 1 := by
      have hν' : HasDerivAt ν (deriv ν p.1.2) p.1.2 :=
        ((hνs.differentiable (by simp)) p.1.2).hasDerivAt
      exact hν'.comp_of_eq 1 (by simpa using (hasDerivAt_id' (1 : ℝ)).mul_const p.1.2 :
        HasDerivAt (fun t : ℝ => t * p.1.2) p.1.2 1) (one_mul _).symm
    have d2 : HasDerivAt (fun t : ℝ => Φ ((t * p.1.1) ^ 2 + (t * p.1.2) ^ 2))
        (deriv Φ s * (2 * s)) 1 := by
      have h0 : HasDerivAt (fun t : ℝ => t ^ 2 * s) (2 * s) 1 := by
        simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const s
      have := ((hΦs.differentiable (by simp)) s).hasDerivAt.comp_of_eq 1 h0 (by simp)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      show Φ _ = Φ _
      congr 1
      simp only [s]
      ring
    have h2 : HasDerivAt (fun t : ℝ => g ((t * p.1.1, t * p.1.2), p.2))
        (-(χ p.2 * (deriv ν p.1.2 * p.1.2) * Φ ((1 * p.1.1) ^ 2 + (1 * p.1.2) ^ 2) +
          χ p.2 * ν (1 * p.1.2) * (deriv Φ s * (2 * s)))) 1 :=
      ((d1.const_mul (χ p.2)).fun_mul d2).const_sub 1
    have hD := h1.unique h2
    simp only [one_mul, Prod.mk.eta] at hD
    rw [hD]
    have hm := hΦm s (by positivity)
    obtain ⟨a, b⟩ := hΦ s
    have c1 := mul_nonneg (mul_nonneg (hχ p.2).1 (neg_nonneg.2 (hνm p.1.2))) a
    have c2 : χ p.2 * ν p.1.2 ≤ 1 := mul_le_one₀ (hχ _).2 (hν _).1 (hν _).2
    have c3 : 0 ≤ χ p.2 * ν p.1.2 := mul_nonneg (hχ _).1 (hν _).1
    simp only [g]
    rcases c3.eq_or_lt with h | h
    · have hz : ∀ u : ℝ, χ p.2 * ν p.1.2 * u = 0 := fun u => by rw [← h, zero_mul]
      rw [hz, hz]
      linarith
    · nlinarith [mul_lt_mul_of_pos_left hm h]
  have hg1 : ∀ p : Model, (√(p.1.1 ^ 2 + p.1.2 ^ 2) ≤ 1 + e ∨ p.1.2 ≤ -1 - 3 * e ∨
      p ∉ squeezeRegion) → g p = 1 := by
    intro p hp
    simp only [g, Φ]
    by_contra hne
    simp only [sub_eq_self, mul_eq_zero] at hne
    push Not at hne
    obtain ⟨⟨hχp, hνp⟩, hφp, hkp⟩ := hne
    rcases hp with h | h | h
    · exact hkp (pushShare_of_le he h)
    · exact hνp (hν0 _ h)
    · have hs1 : 1 + e < √(p.1.1 ^ 2 + p.1.2 ^ 2) :=
        not_le.1 fun h' => hkp (pushShare_of_le he h')
      rw [lt_sqrt ha.le] at hs1
      have hs2 : p.1.1 ^ 2 + p.1.2 ^ 2 < 56 := not_le.1 fun h' => hφp (hφ0 _ (.inr h'))
      have hz : |p.2| < 1 / 2 := by
        by_contra h'
        rcases le_abs.1 (not_lt.1 h') with h' | h'
        exacts [hχp (hχ0 _ (.inr h')), hχp (hχ0 _ (.inl (by linarith)))]
      refine h ⟨by nlinarith, ?_, ?_, hz.le⟩ <;>
        exact abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  obtain ⟨E, hE⟩ := exists_diffeomorph_radial hg (fun p => (hgm p).1) hray (B := 113) fun p hp =>
    hg1 p (by
      by_cases h : p ∈ squeezeRegion
      · obtain ⟨-, h1, h2, -⟩ := h
        have hx : p.1.1 ^ 2 ≤ (15 / 2) ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
        have hy : p.1.2 ^ 2 ≤ (15 / 2) ^ 2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
        linarith
      · exact .inr (.inr h))
  have hleft : ∀ p : Model, 1 + e ≤ √(p.1.1 ^ 2 + p.1.2 ^ 2) →
      (1 - pushShare (1 + e) e (p.1.1 ^ 2 + p.1.2 ^ 2)) ≤ g p := fun p _ => by
    obtain ⟨⟨a, -⟩, -⟩ := pushShare_mem ha he (p.1.1 ^ 2 + p.1.2 ^ 2)
    have hc : χ p.2 * ν p.1.2 * φ (p.1.1 ^ 2 + p.1.2 ^ 2) ≤ 1 :=
      mul_le_one₀ (mul_le_one₀ (hχ _).2 (hν _).1 (hν _).2) (hφ _).1 (hφ _).2
    have := mul_le_of_le_one_left a hc
    simp only [g, Φ]
    linarith
  refine ⟨E, fun p => ⟨g p, hgm p, hE p, fun h => ?_⟩, fun p hp => ?_, fun p hz hx hy hν' hr => ?_⟩
  · exact ((pushShare_mem ha he _).2 h).1.trans
      (mul_le_mul_of_nonneg_right (hleft p h) (sqrt_nonneg _))
  · rw [hE, hg1 p hp, one_smul]
  · refine ⟨g p, hE p, ?_⟩
    obtain ⟨a, b⟩ := (pushShare_mem ha he (p.1.1 ^ 2 + p.1.2 ^ 2)).2 hr
    have h0 : g p = 1 - pushShare (1 + e) e (p.1.1 ^ 2 + p.1.2 ^ 2) := by
      simp only [g, Φ, hz, hχ1 0 (by norm_num), hν1 _ hν', one_mul]
      have h1 : p.1.1 ^ 2 ≤ 25 := by nlinarith [sq_abs p.1.1, abs_nonneg p.1.1]
      have h2 : p.1.2 ^ 2 ≤ 25 := by nlinarith [sq_abs p.1.2, abs_nonneg p.1.2]
      rw [hφ1 _ ⟨by nlinarith, by linarith⟩, one_mul]
    rw [h0]
    exact ⟨a, by linarith⟩

/-- The factors of the squeeze: a diffeomorphism along horizontal lines and one along the rays,
both supported in the region and fixing a neighbourhood of the circle and of the horizontal
segment, one after the other carry a thin thickening inwards of the square less the unit disc, in
the plane, into any open set about the graph. -/
theorem exists_squeeze_factors {O : Set Model} (hO : IsOpen O) (hS : squeezeGraph ⊆ O) :
    ∃ (H R : Model ≃ₘ[ℝ] Model) (η : ℝ), 0 < η ∧
      (∀ p, (H p).1.2 = p.1.2 ∧ (H p).2 = p.2) ∧
      (∀ p, ∃ g ∈ Ioc (0 : ℝ) 1, R p = (g • p.1, p.2)) ∧
      (∀ p, p ∉ squeezeRegion → H p = p ∧ R p = p) ∧
      (∀ p : Model, (|p.1.2 + 3| ≤ η ∨ p.1.1 ^ 2 + p.1.2 ^ 2 ≤ 1 + η) → H p = p ∧ R p = p) ∧
      ∀ p : Model, p.2 = 0 → 1 - η ≤ p.1.1 ^ 2 + p.1.2 ^ 2 → |p.1.1| ≤ 5 → |p.1.2| ≤ 5 →
        R (H p) ∈ O := by
  obtain ⟨δ, hδ, hδO⟩ := isCompact_squeezeGraph.exists_thickening_subset_open hO hS
  set e := min (1 / 10) (δ / 8)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he' : e ≤ 1 / 10 := min_le_left _ _
  have heδ : 8 * e ≤ δ := by linarith [min_le_right (1 / 10 : ℝ) (δ / 8)]
  obtain ⟨H, hH, hH0, hH1⟩ := exists_squeeze_horizontal he he'
  obtain ⟨R, hR, hR0, hR1⟩ := exists_squeeze_radial he he'
  refine ⟨H, R, e, he, fun p => ⟨(hH p).1, (hH p).2.1⟩,
    fun p => (hR p).imp fun g hg => ⟨hg.1, hg.2.1⟩,
    fun p hp => ⟨hH0 p (.inr (.inr hp)), hR0 p (.inr (.inr hp))⟩, fun p hp => ?_,
    fun p hz hs hx hy => hδO ?_⟩
  · rcases hp with h | h
    · exact ⟨hH0 p (.inl h), hR0 p (.inr (.inl (by linarith [(abs_le.1 h).2])))⟩
    · have hy : p.1.2 ^ 2 ≤ (1 + e) ^ 2 := by nlinarith [sq_nonneg p.1.1]
      exact ⟨hH0 p (.inr (.inl (by linarith [(abs_le_of_sq_le_sq' hy (by linarith)).1]))),
        hR0 p (.inl ((sqrt_le_left (by linarith)).2 (by nlinarith)))⟩
  -- a point close to the graph
  have near : ∀ (P : ℝ × ℝ) (Q : Model), (Q : Model) ∈ squeezeGraph → |P.1 - Q.1.1| ≤ 6 * e →
      |P.2 - Q.1.2| ≤ 6 * e → ((P, 0) : Model) ∈ Metric.thickening δ squeezeGraph :=
    fun P Q hQ h1 h2 => by
      refine Metric.mem_thickening_iff.2 ⟨Q, hQ, ?_⟩
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, hQ.1]
      simp only [max_lt_iff, dist_self]
      exact ⟨⟨by linarith, by linarith⟩, hδ⟩
  obtain ⟨hHy, hHz, hHx⟩ := hH p
  obtain ⟨x, y, hp'⟩ : ∃ x y, H p = ((x, y), 0) :=
    ⟨_, _, Prod.ext rfl (hHz.trans hz)⟩
  rw [hp'] at hHy hHx
  simp only at hHy hHx
  subst hHy
  show R (H p) ∈ _
  rw [hp']
  set P : Model := ((x, p.1.2), 0)
  obtain ⟨g, hg, hgP, hgr⟩ := hR P
  by_cases hline : |p.1.2 + 3| < 2 * e
  · rw [hR0 P (.inr (.inl (show p.1.2 ≤ _ by linarith [(abs_lt.1 hline).2])))]
    refine near _ ((x, -3), 0) ⟨rfl, .inr (.inl ⟨rfl, hHx.trans hx⟩)⟩ (by simp [he.le]) ?_
    show |p.1.2 - -3| ≤ _
    rw [sub_neg_eq_add]
    linarith
  by_cases hlow : p.1.2 < -1 - 2 * e
  · have hcol : |x| ≤ 5 * e := by
      have := hH1 p hz hx (by
        rcases le_or_gt (-3 + 2 * e) p.1.2 with h | h
        · exact .inr ⟨h, hlow.le⟩
        · refine .inl ⟨(abs_le.1 hy).1, ?_⟩
          by_contra h'
          exact hline (abs_lt.2 ⟨by linarith, by linarith⟩))
      rwa [hp'] at this
    rw [hgP]
    have hr : 1 + e ≤ √(x ^ 2 + p.1.2 ^ 2) :=
      (le_sqrt' (by linarith)).2 (by nlinarith [sq_nonneg x])
    have hr' := hgr hr
    have hsq : √(x ^ 2 + p.1.2 ^ 2) ≤ -p.1.2 + 5 * e := by
      refine (sqrt_le_left (by linarith)).2 ?_
      nlinarith [sq_abs x, abs_nonneg x]
    refine near _ ((0, min (g * p.1.2) (-1)), 0) ⟨rfl, .inr (.inr ⟨rfl, ?_, min_le_right _ _⟩)⟩
      ?_ ?_
    · refine le_min ?_ (by norm_num)
      nlinarith [(abs_le.1 hy).1, hg.1, hg.2]
    · show |g * x - 0| ≤ _
      rw [sub_zero, abs_mul, abs_of_pos hg.1]
      nlinarith [hg.2, abs_nonneg x]
    · show |g * p.1.2 - min (g * p.1.2) (-1)| ≤ _
      rw [abs_of_nonneg (sub_nonneg.2 (min_le_left _ _))]
      rcases min_choice (g * p.1.2) (-1) with h | h <;> rw [h]
      · linarith
      · nlinarith [mul_le_mul_of_nonneg_left hsq hg.1.le, hg.2]
  have hnear : ∀ r : ℝ, |r - 1| ≤ 2 * e → ∀ Q : ℝ × ℝ, Q.1 ^ 2 + Q.2 ^ 2 = r ^ 2 → 0 < r →
      ((Q, 0) : Model) ∈ Metric.thickening δ squeezeGraph := fun r hr Q hQ hr0 => by
    refine near _ ((Q.1 / r, Q.2 / r), 0) ⟨rfl, .inl ?_⟩ ?_ ?_
    · show (Q.1 / r) ^ 2 + (Q.2 / r) ^ 2 = 1
      rw [div_pow, div_pow, ← add_div, hQ, div_self (by positivity)]
    all_goals
      show |_ - _ / r| ≤ _
      rw [sub_div' hr0.ne', abs_div, abs_of_pos hr0, div_le_iff₀ hr0]
    · have : |Q.1| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg Q.2]) hr0.le
      calc |Q.1 * r - Q.1| = |Q.1| * |r - 1| := by rw [← abs_mul, mul_sub, mul_one]
        _ ≤ r * (2 * e) := mul_le_mul this hr (abs_nonneg _) hr0.le
        _ ≤ _ := by nlinarith
    · have : |Q.2| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg Q.1]) hr0.le
      calc |Q.2 * r - Q.2| = |Q.2| * |r - 1| := by rw [← abs_mul, mul_sub, mul_one]
        _ ≤ r * (2 * e) := mul_le_mul this hr (abs_nonneg _) hr0.le
        _ ≤ _ := by nlinarith
  have hnorm : ∀ Q : ℝ × ℝ, √(Q.1 ^ 2 + Q.2 ^ 2) ^ 2 = Q.1 ^ 2 + Q.2 ^ 2 := fun Q =>
    sq_sqrt (by positivity)
  rcases le_or_gt (√(x ^ 2 + p.1.2 ^ 2)) (1 + e) with hr | hr
  · rw [hR0 P (.inl hr)]
    have hlow' : 1 - e ≤ √(x ^ 2 + p.1.2 ^ 2) := by
      refine (le_sqrt' (by linarith)).2 ?_
      rcases lt_or_ge p.1.2 (-1 - e) with h | h
      · nlinarith [sq_nonneg x]
      · have hfix := hH0 p (.inr (.inl h))
        rw [hp'] at hfix
        have hx' : x = p.1.1 := congrArg (fun q : Model => q.1.1) hfix
        subst hx'
        nlinarith
    exact hnear _ (abs_le.2 ⟨by linarith, by linarith⟩) (x, p.1.2) (hnorm (x, p.1.2)).symm
      (lt_of_lt_of_le (by linarith) hlow')
  · obtain ⟨g', hg', hmem⟩ := hR1 P rfl (hHx.trans hx) hy (not_lt.1 hlow) hr.le
    rw [hg']
    obtain ⟨ha, hb⟩ := hmem
    refine hnear (g' * √(x ^ 2 + p.1.2 ^ 2)) ?_ (g' * x, g' * p.1.2) ?_ (lt_of_lt_of_le (by linarith) ha)
    · show |g' * √(x ^ 2 + p.1.2 ^ 2) - 1| ≤ _
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · show (g' * x) ^ 2 + (g' * p.1.2) ^ 2 = _
      rw [mul_pow g' (√_), hnorm (x, p.1.2)]
      ring

/-- **The squeeze.** A diffeomorphism supported in the region carries a thin thickening inwards
of the square less the unit disc, in the plane, into any open set about the graph and fixes a
neighbourhood of the circle and of the horizontal segment. -/
theorem exists_squeeze {O : Set Model} (hO : IsOpen O) (hS : squeezeGraph ⊆ O) :
    ∃ (E : Model ≃ₘ[ℝ] Model) (η : ℝ), 0 < η ∧
      (∀ p, p ∉ squeezeRegion → E p = p) ∧
      (∀ p : Model, (|p.1.2 + 3| ≤ η ∨ p.1.1 ^ 2 + p.1.2 ^ 2 ≤ 1 + η) → E p = p) ∧
      ∀ p : Model, p.2 = 0 → 1 - η ≤ p.1.1 ^ 2 + p.1.2 ^ 2 → |p.1.1| ≤ 5 → |p.1.2| ≤ 5 →
        E p ∈ O := by
  obtain ⟨H, R, η, hη, -, -, hout, hfix, hin⟩ := exists_squeeze_factors hO hS
  exact ⟨H.trans R, η, hη, fun p hp => (congrArg R (hout p hp).1).trans (hout p hp).2,
    fun p hp => (congrArg R (hfix p hp).1).trans (hfix p hp).2, hin⟩

end HandleCalculus.Detour

end
