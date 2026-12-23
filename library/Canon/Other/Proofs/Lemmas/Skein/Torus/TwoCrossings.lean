import Mathlib.Analysis.Calculus.Deriv.Shift
import Canon.Other.Proofs.Lemmas.Skein.Torus.DoubleCrossing

/-!
# The product of the two diagonals

The diagonal of slope `1` stacked on that of slope `-1` is resolved at its two crossings. The
resolutions are two meridians, two longitudes and null-homotopic circles, so the product is
`A² (0, 1)² + A⁻² (1, 0)² - 2 (A² + A⁻²)`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set

namespace Canon.Skein.Torus

lemma deriv_ne_zero_of_snd {f : ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) {t c : ℝ}
    (h : HasDerivAt (fun x => (f x).2) c t) (hc : c ≠ 0) : deriv f t ≠ 0 := by
  intro h0
  have hd : HasDerivAt f 0 t := h0 ▸ (hf.differentiable (by simp) t).hasDerivAt
  exact hc (h.unique ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd))

lemma exists_eq_add_of_mul {c : ℝ} (hc : c ≠ 0) {s t : ℝ} {m : ℤ} (h : c * s = c * t + m * c) :
    ∃ k : ℤ, t = s + k := by
  refine ⟨-m, mul_left_cancel₀ hc ?_⟩
  push_cast
  linarith

/-! ### The links -/

lemma isAngleLink_double {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : IsAngleLink doubleV (doubleZ u) := by
  have hp := periodic_periodicBump Real.pi_pos
  have hne : ∀ s t : ℝ, angleMap 1 (2 * π * s, 2 * π * s) = angleMap 1 (-(2 * π * t), 2 * π * t) →
      (1 - u) * (3 / 4) + u * (1 / 2 + periodicBump Real.pi_pos (2 * π * s) / 8) ≠
        (1 - u) / 4 + u / 2 := fun s t hst he => by
    obtain ⟨⟨m, hm⟩, n, hn⟩ := angleMap_one_eq_iff.1 hst
    simp only at hm hn
    have hb : periodicBump Real.pi_pos (2 * π * s) = periodicBump Real.pi_pos 0 := by
      rw [show 2 * π * s = 0 + ((m + n : ℤ) : ℝ) * π by push_cast; linarith]
      exact hp.int_mul (m + n) 0
    have h0 := periodicBump_zero Real.pi_pos
    rw [hb] at he
    rcases eq_or_lt_of_le hu.1 with h | h
    · subst h; norm_num at he
    · nlinarith [mul_pos h h0, hu.2]
  refine ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩,
    Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩, Fin.forall_fin_two.2
      ⟨fun t => ?_, fun t => ?_⟩,
    Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩, ?_,
    Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩⟩
  · exact (contDiff_const.mul contDiff_id).prodMk (contDiff_const.mul contDiff_id)
  · exact (contDiff_const.mul contDiff_id).neg.prodMk (contDiff_const.mul contDiff_id)
  · exact contDiff_const.add (contDiff_const.mul (contDiff_const.add
      (((contDiff_periodicBump Real.pi_pos (by linarith [one_lt_pi])).comp
        (contDiff_const.mul contDiff_id)).div_const 8)))
  · exact contDiff_const
  · have h1 := periodicBump_nonneg Real.pi_pos (2 * π * t)
    have h2 := periodicBump_le Real.pi_pos (2 * π * t)
    show (1 - u) * (3 / 4) + u * (1 / 2 + periodicBump Real.pi_pos (2 * π * t) / 8) ∈ _
    constructor <;> nlinarith [hu.1, hu.2]
  · show (1 - u) / 4 + u / 2 ∈ _
    constructor <;> linarith [hu.1, hu.2]
  · exact angleMap_one_eq_iff.2 ⟨⟨1, by simp [doubleV]; ring⟩, 1, by simp [doubleV]; ring⟩
  · exact angleMap_one_eq_iff.2 ⟨⟨-1, by simp [doubleV]; ring⟩, 1, by simp [doubleV]; ring⟩
  · show (1 - u) * (3 / 4) + u * (1 / 2 + periodicBump Real.pi_pos (2 * π * (t + 1)) / 8) = _
    rw [show 2 * π * (t + 1) = 2 * π * t + ((2 : ℤ) : ℝ) * π by push_cast; ring, hp.int_mul]
    rfl
  · rfl
  · have key : ∀ s t : ℝ, (∃ m : ℤ, 2 * π * s = 2 * π * t + m * (2 * π)) → ∃ k : ℤ, t = s + k :=
      fun s t ⟨m, hm⟩ => exists_eq_add_of_mul Real.two_pi_pos.ne' hm
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact fun s t hv _ => ⟨rfl, key s t (angleMap_one_eq_iff.1 hv).1⟩
    · exact fun s t hv hz => absurd hz (hne s t hv)
    · exact fun s t hv hz => absurd hz.symm (hne t s hv.symm)
    · exact fun s t hv _ => ⟨rfl, key s t (angleMap_one_eq_iff.1 hv).2⟩
  · refine deriv_ne_zero_of_snd ((contDiff_const.mul contDiff_id).prodMk
      (contDiff_const.mul contDiff_id)) (c := 2 * π) ?_ Real.two_pi_pos.ne'
    simpa [doubleV] using (hasDerivAt_id t).const_mul (2 * π)
  · refine deriv_ne_zero_of_snd ((contDiff_const.mul contDiff_id).neg.prodMk
      (contDiff_const.mul contDiff_id)) (c := 2 * π) ?_ Real.two_pi_pos.ne'
    simpa [doubleV] using (hasDerivAt_id t).const_mul (2 * π)

lemma wideZigzag_periodic : Function.Periodic wideZigzag (4 * π) := by
  have := periodic_zigzag Real.two_pi_pos
  rwa [show 2 * (2 * π) = 4 * π by ring] at this

/-- Only the odd multiples of `π` are sent to `π` by the wide zigzag. -/
lemma exists_of_wideZigzag_eq_pi {s : ℝ} (h : wideZigzag s = π) :
    ∃ i : ℤ, s = π + i * (4 * π) ∨ s = -π + i * (4 * π) := by
  have hπ := Real.two_le_pi
  by_cases hnear : ∀ k : ℤ, 1 / 8 ≤ |s - k * (2 * π)|
  · obtain ⟨i, hi⟩ := zigzag_far Real.two_pi_pos one_lt_two_pi hnear
    rw [wideZigzag, hi] at h
    refine ⟨i, ?_⟩
    rcases eq_or_eq_neg_of_abs_eq h with e | e
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  · push Not at hnear
    obtain ⟨k, hk⟩ := hnear
    obtain ⟨l, hl⟩ := zigzag_near Real.two_pi_pos one_lt_two_pi hk
    rw [← wideZigzag, h, show π - ((k : ℝ) + 2 * l) * (2 * π) =
      ((1 - 2 * (k + 2 * l) : ℤ) : ℝ) * π by push_cast; ring, abs_mul, abs_of_pos Real.pi_pos] at hl
    have h1 : (1 : ℝ) ≤ |((1 - 2 * (k + 2 * l) : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (by omega : (1 - 2 * (k + 2 * l) : ℤ) ≠ 0)
    nlinarith

lemma isAngleLink_twist : IsAngleLink twistV twistZ := by
  have hsm : ContDiff ℝ ∞ fun t : ℝ => (wideZigzag (4 * π * t), 4 * π * t) :=
    ((contDiff_zigzag Real.two_pi_pos one_lt_two_pi).comp (contDiff_const.mul contDiff_id)).prodMk
      (contDiff_const.mul contDiff_id)
  have hb := periodic_periodicBump four_pi_pos
  have hπ := one_lt_pi
  refine ⟨fun _ => hsm, fun _ => contDiff_const.add
      (((contDiff_periodicBump four_pi_pos (by linarith)).comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).div_const 8),
    fun _ t => ?_, fun _ t => ?_, fun _ t => ?_, fun i j s t hv hz => ⟨Subsingleton.elim i j, ?_⟩,
    fun _ t => ?_⟩
  · have h1 := periodicBump_nonneg four_pi_pos (4 * π * t - π)
    have h2 := periodicBump_le four_pi_pos (4 * π * t - π)
    constructor <;> simp only [twistZ] <;> linarith
  · have hE : wideZigzag (4 * π * (t + 1)) = wideZigzag (4 * π * t) := by
      rw [mul_add, mul_one, wideZigzag_periodic]
    exact angleMap_one_eq_iff.2 ⟨⟨0, by simp [twistV, hE]⟩, 2, by simp [twistV]; ring⟩
  · simp only [twistZ]
    rw [show 4 * π * (t + 1) - π = 4 * π * t - π + 4 * π by ring, hb]
  · obtain ⟨⟨m, hm⟩, k, hk⟩ := angleMap_one_eq_iff.1 hv
    simp only [twistV] at hm hk
    simp only [twistZ] at hz
    set σ := 4 * π * s with hσ
    set τ := 4 * π * t with hτ
    obtain ⟨i, rfl | rfl⟩ := Int.even_or_odd' k
    · exact exists_eq_add_of_mul (c := 4 * π) four_pi_pos.ne' (m := i)
          (by push_cast at hk; linarith)
    exfalso
    have hflip : wideZigzag σ = 2 * π - wideZigzag τ := by
      rw [hk, show τ + ((2 * i + 1 : ℤ) : ℝ) * (2 * π) = τ + 2 * π + (i : ℤ) * (4 * π) by
        push_cast; ring, wideZigzag_periodic.int_mul]
      exact zigzag_add_half Real.two_pi_pos one_lt_two_pi τ
    obtain ⟨e1, e2⟩ := zigzag_mem Real.two_pi_pos one_lt_two_pi τ
    have hm0 : m = 0 := by
      have h1 : (m : ℝ) * (2 * π) = 2 * π - 2 * wideZigzag τ := by linarith
      refine eq_zero_of_abs_mul_lt Real.two_pi_pos ?_
      rw [h1, abs_lt]
      constructor <;> simp only [wideZigzag] <;> linarith
    subst hm0
    have hτ' : wideZigzag τ = π := by simp only [Int.cast_zero, zero_mul, add_zero] at hm; linarith
    have h0 := periodicBump_zero four_pi_pos
    have hzero : periodicBump four_pi_pos (2 * π) = 0 :=
      periodicBump_eq_zero_of_abs _ (by rw [abs_of_pos (by linarith)]; linarith)
        (by rw [abs_of_pos (by linarith)]; linarith)
    obtain ⟨j, hj | hj⟩ := exists_of_wideZigzag_eq_pi hτ'
    · have eτ : periodicBump four_pi_pos (τ - π) = periodicBump four_pi_pos 0 := by
        rw [show τ - π = 0 + (j : ℤ) * (4 * π) by linarith]
        exact hb.int_mul j 0
      have eσ : periodicBump four_pi_pos (σ - π) = 0 := by
        rw [show σ - π = 2 * π + ((i + j : ℤ) : ℝ) * (4 * π) by push_cast at hk ⊢; linarith]
        exact (hb.int_mul _ _).trans hzero
      rw [eτ, eσ] at hz
      linarith
    · have eτ : periodicBump four_pi_pos (τ - π) = 0 := by
        rw [show τ - π = 2 * π + ((j - 1 : ℤ) : ℝ) * (4 * π) by push_cast; linarith]
        exact (hb.int_mul _ _).trans hzero
      have eσ : periodicBump four_pi_pos (σ - π) = periodicBump four_pi_pos 0 := by
        rw [show σ - π = 0 + ((i + j : ℤ) : ℝ) * (4 * π) by push_cast at hk ⊢; linarith]
        exact hb.int_mul _ _
      rw [eτ, eσ] at hz
      linarith
  · refine deriv_ne_zero_of_snd hsm (c := 4 * π) ?_ four_pi_pos.ne'
    simpa using (hasDerivAt_id t).const_mul (4 * π)

lemma contDiff_pairV (i : Fin 2) : ContDiff ℝ ∞ fun p : ℝ × ℝ => pairV p.1 i p.2 := by
  have hD : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * zigzag Real.pi_pos (2 * π * p.2) :=
    (contDiff_const.sub contDiff_fst).mul ((contDiff_zigzag Real.pi_pos one_lt_pi).comp
      (contDiff_const.mul contDiff_snd))
  fin_cases i
  · exact hD.prodMk (contDiff_const.mul contDiff_snd)
  · exact hD.neg.prodMk (contDiff_const.mul contDiff_snd)

lemma contDiff_pairZ (i : Fin 2) : ContDiff ℝ ∞ fun p : ℝ × ℝ => pairZ p.1 i p.2 := by
  fin_cases i
  · exact contDiff_const.add (contDiff_fst.div_const 4)
  · exact contDiff_const.sub (contDiff_fst.div_const 4)

lemma isAngleLink_pair {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : IsAngleLink (pairV u) (pairZ u) := by
  have hp : ∀ t : ℝ, zigzag Real.pi_pos (2 * π * (t + 1)) = zigzag Real.pi_pos (2 * π * t) :=
    fun t => by rw [mul_add, mul_one, periodic_zigzag Real.pi_pos]
  have hv : ∀ i, ContDiff ℝ ∞ (pairV u i) := fun i =>
    (contDiff_pairV i).comp (contDiff_const.prodMk contDiff_id)
  have key : ∀ s t : ℝ, (∃ m : ℤ, 2 * π * s = 2 * π * t + m * (2 * π)) → ∃ k : ℤ, t = s + k :=
    fun s t ⟨m, hm⟩ => exists_eq_add_of_mul Real.two_pi_pos.ne' hm
  have hne : ∀ s t : ℝ, angleMap 1 (pairV u 0 s) = angleMap 1 (pairV u 1 t) →
      pairZ u 0 s ≠ pairZ u 1 t := fun s t hst he => by
    simp only [pairZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at he
    obtain rfl : u = 0 := by linarith
    obtain ⟨⟨m, hm⟩, n, hn⟩ := angleMap_one_eq_iff.1 hst
    simp only [pairV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero,
      one_mul] at hm hn
    have hD : zigzag Real.pi_pos (2 * π * s) = zigzag Real.pi_pos (2 * π * t) := by
      rw [hn, (periodic_zigzag _).int_mul]
    obtain ⟨e1, e2⟩ := zigzag_mem Real.pi_pos one_lt_pi (2 * π * t)
    have hm0 : m = 0 := eq_zero_of_abs_mul_lt Real.two_pi_pos (by
      rw [show (m : ℝ) * (2 * π) = 2 * zigzag Real.pi_pos (2 * π * t) by linarith, abs_lt]
      constructor <;> linarith)
    subst hm0
    push_cast at hm
    linarith
  refine ⟨hv, fun i => (contDiff_pairZ i).comp (contDiff_const.prodMk contDiff_id),
    Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩, Fin.forall_fin_two.2
      ⟨fun t => ?_, fun t => ?_⟩,
    Fin.forall_fin_two.2 ⟨fun t => rfl, fun t => rfl⟩, ?_,
    Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩⟩
  · show 1 / 2 + u / 4 ∈ _
    constructor <;> linarith [hu.1, hu.2]
  · show 1 / 2 - u / 4 ∈ _
    constructor <;> linarith [hu.1, hu.2]
  · exact angleMap_one_eq_iff.2 ⟨⟨0, by simp [pairV, hp]⟩, 1, by simp [pairV]; ring⟩
  · exact angleMap_one_eq_iff.2 ⟨⟨0, by simp [pairV, hp]⟩, 1, by simp [pairV]; ring⟩
  · refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact fun s t hst _ => ⟨rfl, key s t (angleMap_one_eq_iff.1 hst).2⟩
    · exact fun s t hst hz => absurd hz (hne s t hst)
    · exact fun s t hst hz => absurd hz.symm (hne t s hst.symm)
    · exact fun s t hst _ => ⟨rfl, key s t (angleMap_one_eq_iff.1 hst).2⟩
  all_goals
    refine deriv_ne_zero_of_snd (hv _) (c := 2 * π) ?_ Real.two_pi_pos.ne'
    simpa [pairV] using (hasDerivAt_id t).const_mul (2 * π)

lemma contDiff_loopCoord : ContDiff ℝ ∞ fun p : ℝ × ℝ => loopCoord p.1 p.2 :=
  ((contDiff_const.sub contDiff_fst).mul (((contDiff_zigzag Real.two_pi_pos one_lt_two_pi).comp
    contDiff_snd).sub contDiff_const)).add (contDiff_fst.mul
      ((Real.contDiff_cos.comp (contDiff_snd.div_const 2)).neg.div_const 8))

lemma contDiff_loopV (i : Fin 1) : ContDiff ℝ ∞ fun p : ℝ × ℝ => loopV p.1 i p.2 :=
  (contDiff_const.add (contDiff_loopCoord.comp
      (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))).prodMk
    (contDiff_loopCoord.comp (contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).sub
      contDiff_const)))

lemma antiperiodic_loopCoord (u : ℝ) : Function.Antiperiodic (loopCoord u) (2 * π) := fun s => by
  rw [loopCoord, loopCoord, wideZigzag, zigzag_add_half _ one_lt_two_pi,
    show (s + 2 * π) / 2 = s / 2 + π by ring, Real.cos_add_pi]
  ring

lemma antiperiodic_deriv {f : ℝ → ℝ} {c : ℝ} (h : Function.Antiperiodic f c) :
    Function.Antiperiodic (deriv f) c := fun s => by
  rw [← deriv_comp_add_const, show (fun x => f (x + c)) = fun x => -f x from funext h,
      deriv.fun_neg]

lemma loopCoord_lt_pi {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (s : ℝ) : |loopCoord u s| < π := by
  obtain ⟨e1, e2⟩ := zigzag_mem Real.two_pi_pos one_lt_two_pi s
  have hc1 := Real.neg_one_le_cos (s / 2)
  have hc2 := Real.cos_le_one (s / 2)
  have hπ := one_lt_pi
  rw [abs_lt, loopCoord, wideZigzag]
  constructor <;> nlinarith [hu.1, hu.2]

/-- A function that changes sign with the half turn, at the two points of a pair `τ`, `τ - π`. -/
lemma exists_quarter {f : ℝ → ℝ} (hf : Function.Antiperiodic f (2 * π)) (τ : ℝ) :
    ∃ r ∈ Ioc (-(π / 2)) (π / 2), ∃ i : ℤ,
      (τ = r + i * (4 * π) ∧ f τ = f r ∧ f (τ - π) = f (r - π)) ∨
      (τ = r + π + i * (4 * π) ∧ f τ = -f (r - π) ∧ f (τ - π) = f r) ∨
      (τ = r + 2 * π + i * (4 * π) ∧ f τ = -f r ∧ f (τ - π) = -f (r - π)) ∨
      (τ = r + 3 * π + i * (4 * π) ∧ f τ = f (r - π) ∧ f (τ - π) = -f r) := by
  have hp : Function.Periodic f (4 * π) := by
    have := hf.periodic_two_mul
    rwa [show 2 * (2 * π) = 4 * π by ring] at this
  obtain ⟨h1, h2⟩ := toIocMod_mem_Ioc Real.pi_pos (-(π / 2)) τ
  set r := toIocMod Real.pi_pos (-(π / 2)) τ with hr
  set k := toIocDiv Real.pi_pos (-(π / 2)) τ
  have hτ : τ = r + (k : ℝ) * π := by
    rw [hr, ← zsmul_eq_mul, toIocMod_add_toIocDiv_zsmul]
  refine ⟨r, ⟨h1, by linarith⟩, k / 4, ?_⟩
  have e := Int.emod_add_mul_ediv k 4
  have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  have hτ' : τ = r + ((k % 4 : ℤ) : ℝ) * π + ((k / 4 : ℤ) : ℝ) * (4 * π) := by
    rw [hτ]
    conv_lhs => rw [← e]
    push_cast
    ring
  set i := k / 4
  clear_value r k i
  have hred : ∀ x, f (x + (i : ℝ) * (4 * π)) = f x := fun x => hp.int_mul i x
  have hm : f (r + π) = -f (r - π) := by rw [← hf, show r - π + 2 * π = r + π by ring]
  have h3 : f (r + 3 * π) = f (r - π) := by
    rw [show r + 3 * π = r + π + 2 * π by ring, hf, hm, neg_neg]
  have hsub : ∀ x, f (x + (i : ℝ) * (4 * π) - π) = f (x - π) := fun x => by
    rw [show x + (i : ℝ) * (4 * π) - π = x - π + i * (4 * π) by ring, hred]
  rcases hk with h | h | h | h <;> rw [h] at hτ' <;> push_cast at hτ'
  · refine .inl ?_
    rw [zero_mul, add_zero] at hτ'
    subst hτ'
    exact ⟨rfl, hred _, hsub _⟩
  · refine .inr (.inl ?_)
    rw [one_mul] at hτ'
    subst hτ'
    exact ⟨rfl, (hred _).trans hm, (hsub _).trans (by rw [add_sub_cancel_right])⟩
  · refine .inr (.inr (.inl ?_))
    subst hτ'
    refine ⟨rfl, (hred _).trans (hf r), (hsub _).trans ?_⟩
    rw [← hm]
    congr 1
    ring
  · refine .inr (.inr (.inr ?_))
    subst hτ'
    refine ⟨rfl, (hred _).trans h3, (hsub _).trans ?_⟩
    rw [← hf]
    congr 1
    ring

lemma loopCoord_sub_pi {u r : ℝ} (hr : |r| ≤ π - 1 / 8) :
    loopCoord u (r - π) = -((1 - u) * r) - u * Real.sin (r / 2) / 8 := by
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  have hπ := one_lt_pi
  rw [loopCoord, wideZigzag_eq_abs (by rw [abs_of_neg (by linarith)]; linarith)
    (by rw [abs_of_neg (by linarith)]; linarith), abs_of_neg (by linarith),
    show (r - π) / 2 = r / 2 - π / 2 by ring, Real.cos_sub_pi_div_two]
  ring

lemma loopCoord_cone {u r : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hr : r ∈ Ioc (-(π / 2)) (π / 2)) :
    loopCoord u r ≤ loopCoord u (r - π) ∧ loopCoord u (r - π) < -loopCoord u r := by
  obtain ⟨hr1, hr2⟩ := hr
  have hπ := Real.two_le_pi
  have habs : |r| ≤ π / 2 := abs_le.2 ⟨by linarith, hr2⟩
  rw [loopCoord_sub_pi (by linarith), loopCoord, wideZigzag_eq_cornerDist (by linarith)]
  obtain ⟨hu0, hu1⟩ := hu
  have hcd : cornerDist r + |r| ≤ π := by
    rcases le_total (3 / 16) |r| with h | h
    · have := cornerDist_le_max r
      rw [max_eq_right h] at this
      linarith
    · have := cornerDist_le_max r
      rw [max_eq_left h] at this
      linarith
  have hr' := le_abs_self r
  have hr'' := neg_le_abs r
  have hsin : Real.sin (r / 2) ≤ Real.cos (r / 2) := by
    rcases le_total 0 r with h | h
    · rw [← Real.sin_pi_div_two_sub]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    · exact (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)).trans
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
  have hsin' : -Real.sin (r / 2) < Real.cos (r / 2) := by
    rcases le_total 0 r with h | h
    · exact (neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))).trans_lt
        (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    · rw [← Real.sin_neg, ← Real.cos_neg, ← Real.sin_pi_div_two_sub]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  refine ⟨by nlinarith, ?_⟩
  rcases eq_or_lt_of_le hu0 with rfl | hu'
  · rcases le_total 0 r with h0 | h0
    · linarith [cornerDist_le_max r, max_lt (show (3 / 16 : ℝ) < π by linarith)
        (show |r| < π by linarith)]
    · have hlt : |r| < π / 2 := by rw [abs_of_nonpos h0]; linarith
      linarith [cornerDist_le_max r, max_lt (show (3 / 16 : ℝ) < π / 2 by linarith) hlt]
  · nlinarith [mul_lt_mul_of_pos_left hsin' hu']

lemma isAngleLink_loop {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : IsAngleLink (loopV u) loopZ := by
  have hπ := one_lt_pi
  have hanti := antiperiodic_loopCoord u
  have hper : Function.Periodic (loopCoord u) (4 * π) := by
    have := hanti.periodic_two_mul
    rwa [show 2 * (2 * π) = 4 * π by ring] at this
  have hloop : ContDiff ℝ ∞ (loopCoord u) :=
    contDiff_loopCoord.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun i => (contDiff_loopV i).comp (contDiff_const.prodMk contDiff_id),
    fun _ => contDiff_const, fun _ _ => by simp only [loopZ]; norm_num, fun _ t => ?_,
        fun _ _ => rfl,
    fun i j s t hv _ => ⟨Subsingleton.elim i j, ?_⟩, fun _ t h0 => ?_⟩
  · simp only [loopV, mul_add, mul_one]
    rw [hper, show 4 * π * t + 4 * π - π = 4 * π * t - π + 4 * π by ring, hper]
  · simp only [loopV] at hv
    obtain ⟨hX, hY⟩ := angleMap_eq_iff_angle.1 hv
    have hb : ∀ a b, |loopCoord u a - loopCoord u b| < 2 * π := fun a b =>
      (abs_sub _ _).trans_lt (by linarith [loopCoord_lt_pi hu a, loopCoord_lt_pi hu b])
    rw [angle_eq_iff_of_lt (by simpa using hb _ _), add_right_inj] at hX
    rw [angle_eq_iff_of_lt (hb _ _)] at hY
    obtain ⟨r, hr, i, hσ⟩ := exists_quarter hanti (4 * π * s)
    obtain ⟨r', hr', i', hτ⟩ := exists_quarter hanti (4 * π * t)
    obtain ⟨c1, c2⟩ := loopCoord_cone hu hr
    obtain ⟨c1', c2'⟩ := loopCoord_cone hu hr'
    have hmono : loopCoord u (r - π) = loopCoord u (r' - π) → r = r' := fun he => by
      obtain ⟨a1, a2⟩ := hr
      obtain ⟨b1, b2⟩ := hr'
      rw [loopCoord_sub_pi (abs_le.2 ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩),
        loopCoord_sub_pi (abs_le.2 ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩)]
        at he
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := r / 2) (y := r' / 2) (by linarith)
          (by linarith) (by linarith)
        rcases eq_or_lt_of_le hu.1 with hu' | hu'
        · nlinarith
        · nlinarith [mul_lt_mul_of_pos_left this hu', hu.2]
      · have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := r' / 2) (y := r / 2) (by linarith)
          (by linarith) (by linarith)
        rcases eq_or_lt_of_le hu.1 with hu' | hu'
        · nlinarith
        · nlinarith [mul_lt_mul_of_pos_left this hu', hu.2]
    have done : r = r' → ∀ j : ℝ, 4 * π * s = r + j + i * (4 * π) →
        4 * π * t = r' + j + i' * (4 * π) → ∃ k : ℤ, t = s + k := fun h j h1 h2 =>
      exists_eq_add_of_mul four_pi_pos.ne' (m := i - i') (by push_cast; subst h; linarith)
    rcases hσ with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;>
      rcases hτ with ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩ <;>
        rw [a1, b1] at hX <;> rw [a2, b2] at hY
    · exact done (hmono hY) 0 (by linarith) (by linarith)
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exact done (hmono (neg_inj.1 hX)) π a0 b0
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exact done (hmono (neg_inj.1 hY)) (2 * π) a0 b0
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exact done (hmono hX) (3 * π) a0 b0
  · set τ := 4 * π * t
    have hd : ∀ a, HasDerivAt (fun x => loopCoord u (4 * π * x - a))
        (deriv (loopCoord u) (τ - a) * (4 * π)) t := fun a => by
      have h2 : HasDerivAt (fun x : ℝ => 4 * π * x - a) (4 * π) t := by
        simpa using ((hasDerivAt_id t).const_mul (4 * π)).sub_const a
      exact (hloop.differentiable (by simp) _).hasDerivAt.comp t h2
    have hV := ((hd 0).const_add π).prodMk (hd π)
    simp only [sub_zero] at hV
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hV.deriv.symm.trans h0)
    simp only [Prod.fst_zero, Prod.snd_zero, mul_eq_zero, four_pi_pos.ne', or_false] at e1 e2
    obtain ⟨r, hr, i, hτ⟩ := exists_quarter (antiperiodic_deriv hanti) τ
    have hq : deriv (loopCoord u) (r - π) = 0 := by
      rcases hτ with ⟨-, a1, a2⟩ | ⟨-, a1, a2⟩ | ⟨-, a1, a2⟩ | ⟨-, a1, a2⟩
      · exact a2.symm.trans e2
      · exact neg_eq_zero.1 (a1.symm.trans e1)
      · exact neg_eq_zero.1 (a2.symm.trans e2)
      · exact a1.symm.trans e1
    obtain ⟨r1, r2⟩ := hr
    have hform : (fun x => loopCoord u (x - π)) =ᶠ[𝓝 r]
        fun x => -((1 - u) * x) - u * Real.sin (x / 2) / 8 := by
      filter_upwards [Ioo_mem_nhds (show -(π - 1 / 8) < r by linarith [Real.two_le_pi])
        (show r < π - 1 / 8 by linarith [Real.two_le_pi])] with x hx
      exact loopCoord_sub_pi (abs_le.2 ⟨hx.1.le, hx.2.le⟩)
    have hder : HasDerivAt (fun x : ℝ => -((1 - u) * x) - u * Real.sin (x / 2) / 8)
        (-(1 - u) - u * (Real.cos (r / 2) * (1 / 2)) / 8) r := by
      have h1 := ((hasDerivAt_id r).div_const 2).sin
      have h2 := (((hasDerivAt_id r).const_mul (1 - u)).fun_neg).fun_sub
        ((h1.const_mul u).div_const 8)
      simpa using h2
    have hd' : deriv (loopCoord u) (r - π) = -(1 - u) - u * (Real.cos (r / 2) * (1 / 2)) / 8 := by
      rw [← deriv_comp_sub_const, hform.deriv_eq, hder.deriv]
    have hcos : 0 < Real.cos (r / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [hq] at hd'
    rcases eq_or_lt_of_le hu.1 with hu' | hu'
    · subst hu'; linarith
    · nlinarith [mul_pos hu' hcos, hu.2]

/-! ### The classes -/

variable {R : Type*} [CommRing R] (A : Rˣ)

lemma mk_stack_diagonals :
    SkeinAlgebra.mk orientation R A (curve 1 1 1 isCoprime_one_left).flatLift *
        SkeinAlgebra.mk orientation R A (curve 1 (-1) 1 isCoprime_one_right).flatLift =
      SkeinAlgebra.mk orientation R A (angleLink (1 / 8) (by norm_num)
        (isAngleLink_double (u := 1) (by norm_num))) := by
  rw [SkeinAlgebra.mk_mul_mk]
  refine SkeinAlgebra.mk_eq_of_isIsotopic _ _ _
    (.trans _ (angleLink (1 / 2) (by norm_num) (isAngleLink_double (u := 0) (by norm_num)))
      _ (FramedLink.isIsotopic_of_support_eq ?_) ?_)
  · rw [flatLift_curve, flatLift_curve, support_stack_angleLink, support_angleLink]
    ext x
    simp only [mem_union, mem_range, mem_iUnion, Fin.exists_fin_two, doubleV, doubleZ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num [mul_comm]
  · refine isIsotopic_angleLink (fun u => (1 - u) / 2 + u / 8) (fun i p => doubleV i p.2)
      (fun i p => doubleZ p.1 i p.2) (by fun_prop) ?_ ?_
      (fun u hu => by nlinarith [hu.1, hu.2]) (fun u hu => isAngleLink_double hu)
      ⟨by norm_num, fun i t => ⟨rfl, rfl⟩⟩ ⟨by norm_num, fun i t => ⟨rfl, rfl⟩⟩
    · exact fun i => ((isAngleLink_double (u := 0) (by norm_num)).smooth i).comp contDiff_snd
    · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · exact ((contDiff_const.sub contDiff_fst).mul contDiff_const).add
          (contDiff_fst.mul (contDiff_const.add
            (((contDiff_periodicBump Real.pi_pos (by linarith [one_lt_pi])).comp
              (contDiff_const.mul contDiff_snd)).div_const 8)))
      · exact ((contDiff_const.sub contDiff_fst).div_const 4).add (contDiff_fst.div_const 2)

/-- The isotopy of two zigzags to the stack of two meridians, and its mirror image. -/
lemma mk_pair :
    SkeinAlgebra.mk orientation R A (angleLink (1 / 8) (by norm_num)
        (isAngleLink_pair (u := 0) (by norm_num))) =
      SkeinAlgebra.mk orientation R A (curve 1 0 1 isCoprime_one_right).flatLift ^ 2 ∧
    SkeinAlgebra.mk orientation R A (angleLink (1 / 8) (by norm_num)
        (isAngleLink_pair (u := 0) (by norm_num)).swap) =
      SkeinAlgebra.mk orientation R A (curve 1 1 0 isCoprime_one_left).flatLift ^ 2 := by
  have hC : ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) / 8 + u / 2 ≠ 0 := fun u hu => by
    nlinarith [hu.1, hu.2]
  constructor <;> rw [sq, SkeinAlgebra.mk_mul_mk] <;> refine
    SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ ?_
  · refine .trans _ (angleLink (1 / 2) (by norm_num) (isAngleLink_pair (u := 1) (by norm_num))) _
      (isIsotopic_angleLink (fun u => (1 - u) / 8 + u / 2) (fun i p => pairV p.1 i p.2)
        (fun i p => pairZ p.1 i p.2) (by fun_prop) contDiff_pairV contDiff_pairZ hC
        (fun u hu => isAngleLink_pair hu) ⟨by norm_num, fun i t => ⟨rfl, rfl⟩⟩
        ⟨by norm_num, fun i t => ⟨rfl, rfl⟩⟩) (FramedLink.isIsotopic_of_support_eq ?_)
    rw [flatLift_curve, support_stack_angleLink, support_angleLink]
    ext x
    simp only [mem_union, mem_range, mem_iUnion, Fin.exists_fin_two, pairV, pairZ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num [mul_comm]
  · refine .trans _ (angleLink (1 / 2) (by norm_num) (isAngleLink_pair (u := 1) (by norm_num)).swap)
      _ (isIsotopic_angleLink (fun u => (1 - u) / 8 + u / 2) (fun i p => (pairV p.1 i p.2).swap)
        (fun i p => pairZ p.1 i p.2) (by fun_prop)
        (fun i => (contDiff_snd.comp (contDiff_pairV i)).prodMk
          (contDiff_fst.comp (contDiff_pairV i))) contDiff_pairZ hC
        (fun u hu => (isAngleLink_pair hu).swap) ⟨by norm_num, fun i t => ⟨rfl, rfl⟩⟩
        ⟨by norm_num, fun i t => ⟨rfl, rfl⟩⟩) (FramedLink.isIsotopic_of_support_eq ?_)
    rw [flatLift_curve, support_stack_angleLink, support_angleLink]
    ext x
    simp only [mem_union, mem_range, mem_iUnion, Fin.exists_fin_two, pairV, pairZ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.swap_prod_mk]
    norm_num [mul_comm]

/-- In the window around its centre a small round circle at the middle height is the model circle,
and it lies in the cube of that window. -/
lemma axisWindow_circle (c : ℝ × ℝ) {V : Fin 1 → ℝ → ℝ × ℝ}
    (hV : ∀ v, (∃ t, angleMap 1 v = angleMap 1 (V 0 t)) ↔
      ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 / 64 ∧ angleMap 1 v = angleMap 1 (c.1 + a, c.2 + b)) :
    (∀ p ∈ modelBox, ((axisWindow c).angles (p 0) (p 1), Window.height (p 2)) ∈ coverSet V loopZ ↔
        p ∈ unknotModel) ∧
      ∀ i t, (V i t, loopZ i t) ∈ (axisWindow c).boxSet := by
  have small : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 / 64 → |a| ≤ 1 / 8 := fun a b hab =>
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg b]) (by norm_num)
  refine ⟨fun p hp => ?_, fun i t => ?_⟩
  · rw [axisWindow_angles]
    simp only [coverSet, mem_ofPred_eq, loopZ, Fin.exists_fin_one, exists_and_right,
      height_eq_half_iff, unknotModel]
    rw [hV]
    simp only [angleMap_eq_iff_angle]
    refine and_congr_left fun _ => ?_
    have h0 : |p 0| < 1 := hp 0
    have h1 : |p 1| < 1 := hp 1
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      have hπ := one_lt_pi
      have ea := small a b hab
      have eb := small b a (by linarith)
      rw [angle_eq_iff_of_lt] at ha hb
      · obtain rfl : a = p 0 * modelScale := by linarith
        obtain rfl : b = p 1 * modelScale := by linarith
        unfold modelScale at hab
        linarith
      all_goals
        rw [add_sub_add_left_eq_sub]
        refine (abs_sub _ _).trans_lt ?_
        rw [abs_mul, show |modelScale| = 1 / 4 by norm_num [modelScale]]
        linarith
    · intro hab
      exact ⟨p 0 * modelScale, p 1 * modelScale, by unfold modelScale; linarith, rfl, rfl⟩
  · obtain rfl := Fin.fin_one_eq_zero i
    obtain ⟨a, b, hab, he⟩ := (hV (V 0 t)).1 ⟨t, rfl⟩
    have ea := small a b hab
    have eb := small b a (by linarith)
    refine ⟨!₂[4 * a, 4 * b, 0], fun k => ?_, ?_, by simp [loopZ, Window.height]⟩
    · fin_cases k <;> simp [abs_mul] <;> linarith
    · rw [axisWindow_angles, he]
      congr 1
      simp [modelScale]
      constructor <;> ring

/-- A small round circle at the middle height is a trivial circle. -/
lemma mk_circle (c : ℝ × ℝ) {V : Fin 1 → ℝ → ℝ × ℝ} (h : IsAngleLink V loopZ)
    (hV : ∀ v, (∃ t, angleMap 1 v = angleMap 1 (V 0 t)) ↔
      ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 / 64 ∧ angleMap 1 v = angleMap 1 (c.1 + a, c.2 + b)) :
    SkeinAlgebra.mk orientation R A (angleLink (1 / 8) (by norm_num) h) =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • (1 : SkeinAlgebra orientation R A) :=
  SkeinModule.mk_trivialCircleExtension (Window.isTrivialCircleExtension_angleLink h
    (axisWindow_circle c hV).1 (axisWindow_circle c hV).2)

lemma exists_circle_param {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1 / 64) :
    ∃ θ : ℝ, -Real.cos θ / 8 = a ∧ -Real.sin θ / 8 = b := by
  have h1 : -1 ≤ -(8 * a) := by nlinarith [sq_nonneg b]
  have h2 : -(8 * a) ≤ 1 := by nlinarith [sq_nonneg b]
  have hs : Real.sin (Real.arccos (-(8 * a))) = |8 * b| := by
    rw [Real.sin_arccos, ← Real.sqrt_sq_eq_abs]
    congr 1
    linarith
  rcases le_total b 0 with hb | hb
  · refine ⟨Real.arccos (-(8 * a)), by rw [Real.cos_arccos h1 h2]; ring, ?_⟩
    rw [hs, abs_of_nonpos (by linarith)]; ring
  · refine ⟨-Real.arccos (-(8 * a)), by rw [Real.cos_neg, Real.cos_arccos h1 h2]; ring, ?_⟩
    rw [Real.sin_neg, hs, abs_of_nonneg (by linarith)]; ring

lemma loopV_one (i : Fin 1) (t : ℝ) :
    loopV 1 i t = (π + -Real.cos (2 * π * t) / 8, -Real.sin (2 * π * t) / 8) := by
  simp only [loopV, loopCoord, sub_self, zero_mul, zero_add, one_mul]
  rw [show (4 * π * t - π) / 2 = 2 * π * t - π / 2 by ring, Real.cos_sub_pi_div_two,
    show 4 * π * t / 2 = 2 * π * t by ring]

/-- The two null-homotopic loops are trivial circles. -/
lemma mk_loop :
    SkeinAlgebra.mk orientation R A (angleLink (1 / 8) (by norm_num)
        (isAngleLink_loop (u := 0) (by norm_num))) =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • (1 : SkeinAlgebra orientation R A) ∧
    SkeinAlgebra.mk orientation R A (angleLink (1 / 8) (by norm_num)
        (isAngleLink_loop (u := 0) (by norm_num)).swap) =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • (1 : SkeinAlgebra orientation R A) := by
  have hv : ∀ v, (∃ t, angleMap 1 v = angleMap 1 (loopV 1 0 t)) ↔
      ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 / 64 ∧ angleMap 1 v = angleMap 1 (π + a, 0 + b) := fun v => by
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨-Real.cos (2 * π * t) / 8, -Real.sin (2 * π * t) / 8, ?_,
        by rwa [loopV_one, ← zero_add (-Real.sin _ / 8)] at ht⟩
      have := Real.sin_sq_add_cos_sq (2 * π * t)
      linarith
    · rintro ⟨a, b, hab, he⟩
      obtain ⟨θ, rfl, rfl⟩ := exists_circle_param hab
      refine ⟨θ / (2 * π), ?_⟩
      rw [loopV_one, mul_div_cancel₀ _ Real.two_pi_pos.ne', he, zero_add]
  constructor
  · refine (SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ ?_).trans
      (mk_circle A (π, 0) (isAngleLink_loop (u := 1) (by norm_num)) hv)
    exact isIsotopic_angleLink (fun _ => 1 / 8) (fun i p => loopV p.1 i p.2)
        (fun i p => loopZ i p.2)
      contDiff_const contDiff_loopV (fun _ => contDiff_const) (fun u _ => by norm_num)
      (fun u hu => isAngleLink_loop hu) ⟨rfl, fun i t => ⟨rfl, rfl⟩⟩ ⟨rfl, fun i t => ⟨rfl, rfl⟩⟩
  · refine (SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ ?_).trans
      (mk_circle A (0, π) (isAngleLink_loop (u := 1) (by norm_num)).swap fun v => ?_)
    · exact isIsotopic_angleLink (fun _ => 1 / 8) (fun i p => (loopV p.1 i p.2).swap)
        (fun i p => loopZ i p.2) contDiff_const
        (fun i => (contDiff_snd.comp (contDiff_loopV i)).prodMk
          (contDiff_fst.comp (contDiff_loopV i)))
        (fun _ => contDiff_const) (fun u _ => by norm_num)
        (fun u hu => (isAngleLink_loop hu).swap) ⟨rfl, fun i t => ⟨rfl, rfl⟩⟩
        ⟨rfl, fun i t => ⟨rfl, rfl⟩⟩
    · have := hv v.swap
      simp only [← angleMap_swap_eq (v := v.swap), Prod.swap_swap, Prod.swap_prod_mk] at this
      rw [this]
      exact ⟨fun ⟨a, b, hab, h⟩ => ⟨b, a, by linarith, h⟩,
        fun ⟨a, b, hab, h⟩ => ⟨b, a, by linarith, h⟩⟩

/-- The two diagonals multiply to `A² (0, 1)² + A⁻² (1, 0)² - 2 (A² + A⁻²)`. -/
theorem diagonal_mul_antidiagonal :
    SkeinAlgebra.mk orientation R A (curve 1 1 1 isCoprime_one_left).flatLift *
        SkeinAlgebra.mk orientation R A (curve 1 (-1) 1 isCoprime_one_right).flatLift =
      ((A ^ 2 : Rˣ) : R) •
          SkeinAlgebra.mk orientation R A (curve 1 0 1 isCoprime_one_right).flatLift ^ 2 +
        (((A⁻¹) ^ 2 : Rˣ) : R) •
          SkeinAlgebra.mk orientation R A (curve 1 1 0 isCoprime_one_left).flatLift ^ 2 -
      (2 * ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) • (1 : SkeinAlgebra orientation R A) := by
  have hT := isAngleLink_twist
  have h1 := resolves_double
  rw [← coverSet_swap] at h1
  have h2 := resolves_twist
  have h3 := h2.mirror
  rw [← coverSet_swap, ← coverSet_swap, ← coverSet_swap] at h3
  have e1 := SkeinModule.mk_kauffmanTriple (A := A)
    (h1.isKauffmanTriple (isAngleLink_double (u := 1) (by norm_num)) hT hT.swap)
  have e2 := SkeinModule.mk_kauffmanTriple (A := A)
    (h2.isKauffmanTriple hT (isAngleLink_pair (u := 0) (by norm_num))
      (isAngleLink_loop (u := 0) (by norm_num)))
  have e3 := SkeinModule.mk_kauffmanTriple (A := A)
    (h3.isKauffmanTriple hT.swap (isAngleLink_loop (u := 0) (by norm_num)).swap
      (isAngleLink_pair (u := 0) (by norm_num)).swap)
  rw [mk_stack_diagonals]
  change SkeinAlgebra.mk orientation R A _ = (A : R) • SkeinAlgebra.mk orientation R A _ +
    (↑A⁻¹ : R) • SkeinAlgebra.mk orientation R A _ at e1 e2 e3
  rw [e1, e2, e3, (mk_pair A).1, (mk_pair A).2, (mk_loop A).1, (mk_loop A).2]
  have hA : (A : R) * (↑A⁻¹ : R) = 1 := A.mul_inv
  simp only [Units.val_pow_eq_pow_val]
  match_scalars
  · ring
  · linear_combination (-2 * ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) * hA
  · ring

end Canon.Skein.Torus
