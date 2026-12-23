import Canon.Other.Proofs.Lemmas.Subfactor.HyperfiniteUniqueness.MatrixApproximation
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

/-!
# Tools for the classification in a finite von Neumann algebra

Exact polar forms below a prescribed projection, extension of partial isometries to unitaries,
limits of decreasing sequences of projections, and the expectation onto a finite dimensional
subalgebra.

## Main results

* `Canon.Subfactor.PopaClassification.exists_partialIsometry_polar_le`
* `Canon.Subfactor.PopaClassification.exists_unitary_extends`
* `Canon.Subfactor.PopaClassification.exists_projection_tendsto`
* `Canon.Subfactor.PopaClassification.exists_isTraceExpectation`
-/

noncomputable section

open Filter Topology
open scoped InnerProductSpace ComplexOrder

universe u

namespace Canon.FiniteVonNeumannAlgebra

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]

/-- The norm of the trace is at most the norm of the algebra. -/
theorem norm_toL2_le_norm (a : M) : ‖toL2 a‖ ≤ ‖a‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg a)
    ((norm_toL2_sq a).trans_le (tr_star_mul_self_re_le a))

/-- The trace of a continuous function of a self-adjoint element is monotone in the function. -/
theorem tr_cfc_mono {b : M} {f g : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ b))
    (hg : ContinuousOn g (spectrum ℝ b)) (h : ∀ t ∈ spectrum ℝ b, f t ≤ g t) :
    (tr (cfc f b)).re ≤ (tr (cfc g b)).re :=
  (Complex.le_def.1 (OrderHomClass.mono (tracePos M) (cfc_mono h hf hg))).1

/-- Polar decomposition: a partial isometry `v` with `v |x| = x`. -/
theorem exists_polar (x : M) :
    ∃ v : M, IsStarProjection (star v * v) ∧ v * (star v * v) = v ∧
      v * cfc Real.sqrt (star x * x) = x ∧ (∀ r, r * x = x → r * v = v) ∧
      ∀ r, x * r = x → star v * v * r = star v * v := by
  set b := star x * x with hb
  have hb0 : ∀ t ∈ spectrum ℝ b, 0 ≤ t := fun t ht =>
    spectrum_nonneg_of_nonneg (star_mul_self_nonneg x) ht
  have hbsa : IsSelfAdjoint b := IsSelfAdjoint.star_mul_self x
  set c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hc
  have hc0 : ∀ n, 0 < c n := fun n => by positivity
  have hcanti : ∀ {n m}, n ≤ m → c m ≤ c n := fun {n m} h => by
    have : (n : ℝ) ≤ m := by exact_mod_cast h
    simp only [hc]; gcongr
  set g : ℕ → ℝ → ℝ := fun n t => (Real.sqrt (max t 0 + c n))⁻¹ with hg
  have hgpos : ∀ n t, 0 < g n t := fun n t =>
    inv_pos.2 (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (le_max_right _ _) (hc0 n)))
  have hgc : ∀ n, Continuous (g n) := fun n => by
    refine Continuous.inv₀ (by fun_prop) fun t => ?_
    exact (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (le_max_right _ _) (hc0 n))).ne'
  set φ : ℕ → ℝ → ℝ := fun n t => g n t * t * g n t with hφ
  have hφc : ∀ n, Continuous (φ n) := fun n => ((hgc n).mul continuous_id).mul (hgc n)
  have hφeq : ∀ n, ∀ t ∈ spectrum ℝ b, φ n t = t / (t + c n) := fun n t ht => by
    have h : 0 < t + c n := add_pos_of_nonneg_of_pos (hb0 t ht) (hc0 n)
    simp only [hφ, hg, max_eq_left (hb0 t ht)]
    rw [mul_comm _ t, mul_assoc, ← mul_inv, Real.mul_self_sqrt h.le, div_eq_mul_inv]
  set y : ℕ → M := fun n => x * cfc (g n) b with hy
  have hconj : ∀ h : ℝ → ℝ, ContinuousOn h (spectrum ℝ b) →
      star (x * cfc h b) * (x * cfc h b) = cfc (fun t => h t * t * h t) b := fun h hh => by
    rw [cfc_mul (fun t => h t * t) h b (hh.mul continuousOn_id) hh,
      cfc_mul h (fun t => t) b hh continuousOn_id, cfc_id' ℝ b, star_mul,
      (cfc_predicate h b).star_eq, hb]
    simp only [mul_assoc]
  have hyφ : ∀ n, star (y n) * y n = cfc (φ n) b := fun n => hconj _ (hgc n).continuousOn
  have hφle : ∀ n, ∀ t ∈ spectrum ℝ b, φ n t ≤ 1 := fun n t ht => by
    rw [hφeq n t ht, div_le_one (add_pos_of_nonneg_of_pos (hb0 t ht) (hc0 n))]
    linarith [hc0 n]
  have hφ0 : ∀ n, ∀ t ∈ spectrum ℝ b, 0 ≤ φ n t := fun n t ht => by
    rw [hφeq n t ht]
    exact div_nonneg (hb0 t ht) (add_pos_of_nonneg_of_pos (hb0 t ht) (hc0 n)).le
  have hqn : ∀ n, ‖cfc (φ n) b‖ ≤ 1 := fun n => norm_cfc_le zero_le_one fun t ht => by
    rw [Real.norm_of_nonneg (hφ0 n t ht)]; exact hφle n t ht
  have hyn : ∀ n, ‖y n‖ ≤ 1 := fun n => by
    refine le_of_pow_le_pow_left₀ two_ne_zero zero_le_one ?_
    rw [sq, ← CStarRing.norm_star_mul_self, hyφ, one_pow]
    exact hqn n
  have hsq : ∀ n m, n ≤ m →
      ‖toL2 (y m - y n)‖ ^ 2 ≤ (tr (cfc (φ m) b)).re - (tr (cfc (φ n) b)).re :=
    fun n m hnm => by
    rw [norm_toL2_sq, hy, ← mul_sub, ← cfc_sub (g m) (g n) b (hgc m).continuousOn
      (hgc n).continuousOn, hconj (fun t => g m t - g n t) (by fun_prop), ← Complex.sub_re,
      ← map_sub, ← cfc_sub (φ m) (φ n) b (hφc m).continuousOn (hφc n).continuousOn]
    refine tr_cfc_mono (by fun_prop) (by fun_prop) fun t ht => ?_
    have h1 : g n t ≤ g m t := by
      refine inv_anti₀ (Real.sqrt_pos.2
        (add_pos_of_nonneg_of_pos (le_max_right _ _) (hc0 m))) (Real.sqrt_le_sqrt ?_)
      linarith [hcanti hnm]
    have h3 : (g m t - g n t) * (g m t - g n t) ≤ g m t * g m t - g n t * g n t := by
      nlinarith [mul_nonneg (hgpos n t).le (sub_nonneg.2 h1)]
    have h4 := mul_le_mul_of_nonneg_left h3 (hb0 t ht)
    simp only [hφ]
    linarith
  have hmono : Monotone fun n => (tr (cfc (φ n) b)).re := fun n m h => by
    show (tr (cfc (φ n) b)).re ≤ (tr (cfc (φ m) b)).re
    nlinarith [hsq n m h, sq_nonneg ‖toL2 (y m - y n)‖]
  have hbdd : BddAbove (Set.range fun n => (tr (cfc (φ n) b)).re) := ⟨1, by
    rintro _ ⟨n, rfl⟩
    simpa [cfc_const_one ℝ b, tr_one] using
      tr_cfc_mono (b := b) (hφc n).continuousOn continuousOn_const (hφle n)⟩
  have hcau : CauchySeq fun n => toL2 (y n) := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff'.1
      (tendsto_atTop_ciSup hmono hbdd).cauchySeq (ε ^ 2) (by positivity)
    refine ⟨K, fun n hn => ?_⟩
    have h := hK n hn
    rw [Real.dist_eq] at h
    rw [dist_eq_norm, ← map_sub]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le ((hsq K n hn).trans_lt ((le_abs_self _).trans_lt h))
  obtain ⟨v, -, hlim⟩ := exists_tendsto_toL2 hyn hcau
  have hP : Tendsto (fun n => toL2 (cfc (φ n) b)) atTop (𝓝 (toL2 (star v * v))) := by
    simpa only [hyφ] using tendsto_toL2_mul hyn (tendsto_toL2_star hlim) hlim
  have hec : ∀ m, star v * v * cfc (φ m) b = cfc (φ m) b := fun m => toL2_injective <|
    tendsto_nhds_unique
      (tendsto_toL2_mul (y := fun _ => cfc (φ m) b) (fun _ => hqn m) hP tendsto_const_nhds) <| by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((c m)⁻¹))
    rw [← map_sub, ← cfc_mul (φ n) (φ m) b (hφc n).continuousOn (hφc m).continuousOn,
      ← cfc_sub (fun t => φ n t * φ m t) (φ m) b ((hφc n).mul (hφc m)).continuousOn
        (hφc m).continuousOn]
    refine (norm_toL2_le_norm _).trans (norm_cfc_le (by positivity) fun t ht => ?_)
    have h1 : 0 < t + c n := add_pos_of_nonneg_of_pos (hb0 t ht) (hc0 n)
    have h2 : 0 < t + c m := add_pos_of_nonneg_of_pos (hb0 t ht) (hc0 m)
    rw [hφeq n t ht, hφeq m t ht, show t / (t + c n) * (t / (t + c m)) - t / (t + c m) =
      -(t * c n / ((t + c n) * (t + c m))) by field_simp; ring, norm_neg,
      Real.norm_of_nonneg (div_nonneg (mul_nonneg (hb0 t ht) (hc0 n).le) (mul_pos h1 h2).le),
      div_le_iff₀ (mul_pos h1 h2)]
    have h3 : t * c m ≤ (t + c n) * (t + c m) := by
      nlinarith [hb0 t ht, hc0 n, hc0 m, mul_nonneg (hb0 t ht) (hb0 t ht),
        mul_nonneg (hb0 t ht) (hc0 n).le, mul_pos (hc0 n) (hc0 m)]
    calc t * c n = (c m)⁻¹ * c n * (t * c m) := by field_simp [(hc0 m).ne']
      _ ≤ (c m)⁻¹ * c n * ((t + c n) * (t + c m)) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg (inv_pos.2 (hc0 m)).le (hc0 n).le)
      _ = _ := by simp [hc]
  have hee : IsIdempotentElem (star v * v) := toL2_injective <| tendsto_nhds_unique
    (tendsto_toL2_mul (x := fun _ => star v * v) hqn tendsto_const_nhds hP)
    (hP.congr fun n => by rw [hec n])
  refine ⟨v, ⟨hee, IsSelfAdjoint.star_mul_self v⟩, ?_, ?_, fun r hr => ?_, fun r hr => ?_⟩
  · refine (sub_eq_zero.1 (CStarRing.star_mul_self_eq_zero_iff _ |>.1 ?_)).symm
    have hee' : star v * (v * (star v * v)) = star v * v := by rw [← mul_assoc]; exact hee
    rw [star_sub, star_mul v (star v * v), star_mul (star v) v, star_star, sub_mul, mul_sub,
      mul_sub, hee', mul_assoc (star v * v) (star v) v, hee,
      show star v * v * star v * (v * (star v * v)) = star v * v * (star v * v) * (star v * v) by
        noncomm_ring, hee, hee, sub_self]
  · refine toL2_injective (tendsto_nhds_unique (tendsto_toL2_mul
      (y := fun _ => cfc Real.sqrt b) (fun _ => le_rfl) hlim tendsto_const_nhds) ?_)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (?_ : Tendsto
      (fun n => Real.sqrt (c n)) atTop (𝓝 0))
    · rw [← map_sub, show y n * cfc Real.sqrt b - x =
          x * cfc (fun t => g n t * Real.sqrt t - 1) b by
        rw [cfc_sub (fun t => g n t * Real.sqrt t) (fun _ => 1) b
          ((hgc n).mul Real.continuous_sqrt).continuousOn continuousOn_const,
          cfc_mul (g n) Real.sqrt b (hgc n).continuousOn Real.continuous_sqrt.continuousOn,
          cfc_const_one ℝ b, mul_sub, mul_one, hy]
        simp only [mul_assoc]]
      refine (norm_toL2_le_norm _).trans (Real.le_sqrt_of_sq_le ?_)
      rw [sq, ← CStarRing.norm_star_mul_self,
        hconj (fun t => g n t * Real.sqrt t - 1) (by fun_prop)]
      refine norm_cfc_le (hc0 n).le fun t ht => ?_
      have ht0 := hb0 t ht
      obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = t :=
        ⟨Real.sqrt t, Real.sqrt_nonneg _, Real.sq_sqrt ht0⟩
      have hq : 0 < Real.sqrt (r ^ 2 + c n) :=
        Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos ht0 (hc0 n))
      set q := Real.sqrt (r ^ 2 + c n) with hqdef
      have hq2 : q ^ 2 = r ^ 2 + c n := Real.sq_sqrt (by linarith [hc0 n])
      have hrq : r ≤ q := by nlinarith [hc0 n]
      simp only [hg, max_eq_left ht0, Real.sqrt_sq hr, ← hqdef]
      rw [Real.norm_of_nonneg (by nlinarith [mul_self_nonneg ((q⁻¹ * r - 1) * r)]),
        show (q⁻¹ * r - 1) * r ^ 2 * (q⁻¹ * r - 1) = r ^ 2 * (q - r) ^ 2 / q ^ 2 by
          field_simp; ring, div_le_iff₀ (pow_pos hq 2)]
      calc r ^ 2 * (q - r) ^ 2 ≤ q ^ 2 * (q - r) ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hrq 2) (sq_nonneg _)
        _ ≤ c n * q ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 hrq) hr]
    · simpa [hc] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt
  · refine toL2_injective (tendsto_nhds_unique
      (tendsto_toL2_mul (x := fun _ => r) hyn tendsto_const_nhds hlim)
      (hlim.congr fun n => ?_))
    simp only [hy, ← mul_assoc, hr]
  · refine toL2_injective (tendsto_nhds_unique
      (tendsto_toL2_mul (y := fun _ => r) (fun _ => le_rfl) hP tendsto_const_nhds)
      (hP.congr fun n => ?_))
    rw [show cfc (φ n) b = cfc (fun t => g n t * g n t) b * b by
      conv_rhs => arg 2; rw [← cfc_id' ℝ b]
      rw [← cfc_mul (fun t => g n t * g n t) (fun t => t) b ((hgc n).mul (hgc n)).continuousOn
        continuousOn_id]
      exact cfc_congr fun t _ => by simp only [hφ]; ring, hb, mul_assoc, mul_assoc, hr]

variable [IIOneFactor M]

/-- An element of a corner is as near to a partial isometry onto that corner as its square is to
the unit of the corner. -/
theorem exists_partialIsometry_near_polar {x P R : M} (hP : IsStarProjection P)
    (hxP : x * P = x) (hR : IsStarProjection R) (hRx : R * x = x)
    (htr : (tr P).re ≤ (tr R).re) :
    ∃ V, star V * V = P ∧ R * V = V ∧ ‖toL2 (x - V)‖ ≤ ‖toL2 (star x * x - P)‖ := by
  obtain ⟨v, he, hve, hvs, hleft, hright⟩ := exists_polar x
  have heP : star v * v * P = star v * v := hright P hxP
  have hRv : R * v = v := hleft R hRx
  have hQ : IsStarProjection (v * star v) := ⟨by
    show v * star v * (v * star v) = v * star v
    rw [← mul_assoc, mul_assoc v (star v) v, hve], IsSelfAdjoint.mul_star_self v⟩
  have hQR : v * star v * R = v * star v := by
    have h := congrArg star hRv
    rw [star_mul, hR.isSelfAdjoint.star_eq] at h
    rw [mul_assoc, h]
  obtain ⟨r, hr, -, hRr⟩ := exists_partialIsometry_of_tr_le (he.sub_of_mul_eq_left hP heP)
    (hQ.sub_of_mul_eq_left hR hQR) (by
      rw [map_sub, map_sub, Complex.sub_re, Complex.sub_re, tr_mul_comm v (star v)]
      linarith)
  have hev : star v * v * star v = star v := by
    simpa [mul_assoc] using congrArg star hve
  have hvr : star v * r = 0 := by
    rw [← hRr, ← mul_assoc, mul_sub, ← mul_assoc (star v) v, hev,
      show star v * R = star v by simpa [hR.isSelfAdjoint.star_eq] using congrArg star hRv,
      sub_self, zero_mul]
  have hrv : star r * v = 0 := by simpa using congrArg star hvr
  have hVV : star (v + r) * (v + r) = P := by
    rw [star_add, add_mul, mul_add, mul_add, hvr, hrv, hr, add_zero, zero_add, add_sub_cancel]
  refine ⟨v + r, hVV, ?_, ?_⟩
  · rw [mul_add, hRv, ← hRr, ← mul_assoc, mul_sub, hR.isIdempotentElem.eq, ← mul_assoc, hRv]
  set b := star x * x with hb
  set s := cfc Real.sqrt b with hs
  have hssa : star s = s := (cfc_predicate Real.sqrt b).star_eq
  have hb0 : ∀ t ∈ spectrum ℝ b, 0 ≤ t := fun t ht =>
    spectrum_nonneg_of_nonneg (star_mul_self_nonneg x) ht
  have hbsa : IsSelfAdjoint b := IsSelfAdjoint.star_mul_self x
  have hss : s * s = b := by
    rw [hs, ← cfc_mul Real.sqrt Real.sqrt b Real.continuous_sqrt.continuousOn
      Real.continuous_sqrt.continuousOn]
    conv_rhs => rw [← cfc_id' ℝ b]
    exact cfc_congr fun t ht => Real.mul_self_sqrt (hb0 t ht)
  have hPs : P * star x = star x := by
    simpa [hP.isSelfAdjoint.star_eq] using congrArg star hxP
  have hbP : b * P = b := by rw [hb, mul_assoc, hxP]
  have hPb : P * b = b := by rw [hb, ← mul_assoc, hPs]
  have hsP : s * P = s := by
    refine sub_eq_zero.1 (CStarRing.star_mul_self_eq_zero_iff _ |>.1 ?_)
    rw [star_sub, star_mul, hssa, hP.isSelfAdjoint.star_eq, sub_mul, mul_sub, mul_sub,
      ← mul_assoc s s P, mul_assoc P s s, mul_assoc P s (s * P), ← mul_assoc s s P, hss, hbP,
      hPb, sub_self]
  have hses : s * (star v * v) * s = b := by
    rw [hb, ← hvs, star_mul, hssa]; simp only [mul_assoc]
  have hes : star v * v * s = s := by
    refine sub_eq_zero.1 (CStarRing.star_mul_self_eq_zero_iff _ |>.1 ?_)
    rw [star_sub, star_mul, hssa, he.isSelfAdjoint.star_eq, sub_mul, mul_sub, mul_sub,
      show s * (star v * v) * (star v * v * s) = s * (star v * v * (star v * v)) * s by
        noncomm_ring, he.isIdempotentElem.eq, ← mul_assoc s (star v * v) s, hses, hss,
      sub_self]
  have hVx : star (v + r) * x = s := by
    rw [star_add, add_mul, ← hvs, ← mul_assoc, ← mul_assoc, hrv, zero_mul, add_zero, hes]
  have hxV : star x * (v + r) = s := by
    simpa [hssa] using congrArg star hVx
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [norm_toL2_sq, norm_toL2_sq, star_sub, star_sub, hbsa.star_eq, hP.isSelfAdjoint.star_eq]
  simp only [sub_mul, mul_sub, hVx, hxV, hVV, hPb, hbP, hP.isIdempotentElem.eq, ← hb]
  rw [← sub_nonneg, ← Complex.sub_re, ← map_sub]
  refine (Complex.le_def.1 (trace_nonneg (a := _) ?_)).1
  rw [show b * b - b - (b - P) - (b - s - (s - P)) = b * b - (3 : ℝ) • b + (2 : ℝ) • s by
    module]
  rw [show b * b - (3 : ℝ) • b + (2 : ℝ) • s =
      cfc (fun t => t * t - 3 * t + 2 * Real.sqrt t) b by
    rw [cfc_add (a := b) (fun t => t * t - 3 * t) (fun t => 2 * Real.sqrt t)
        (by fun_prop) (by fun_prop),
      cfc_sub (fun t => t * t) (fun t => 3 * t) b (by fun_prop) (by fun_prop),
      cfc_mul (fun t => t) (fun t => t) b (by fun_prop) (by fun_prop),
      cfc_const_mul 3 (fun t => t) b (by fun_prop), cfc_const_mul 2 Real.sqrt b (by fun_prop),
      cfc_id' ℝ b, hs]]
  refine cfc_nonneg fun t ht => ?_
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝ, 0 ≤ q ∧ q ^ 2 = t :=
    ⟨Real.sqrt t, Real.sqrt_nonneg _, Real.sq_sqrt (hb0 t ht)⟩
  rw [Real.sqrt_sq hq]
  nlinarith [mul_nonneg (mul_nonneg hq (sq_nonneg (q - 1))) (by linarith : (0 : ℝ) ≤ q + 2)]

/-- A partial isometry extends to a unitary. -/
theorem exists_unitary_extension {W : M} (hW : IsStarProjection (W * star W)) :
    ∃ U ∈ unitary M, U * (star W * W) = W ∧
      ‖toL2 (U - W)‖ ^ 2 = 1 - (tr (W * star W)).re := by
  have hWW : W * (star W * W) = W := by
    refine sub_eq_zero.1 (CStarRing.mul_star_self_eq_zero_iff _ |>.1 ?_)
    have h := hW.isIdempotentElem.eq
    simp only [star_sub, star_mul, star_star, sub_mul, mul_sub,
      show W * (star W * W) * (star W * W * star W) =
        W * star W * (W * star W) * (W * star W) by noncomm_ring,
      show W * (star W * W) * star W = W * star W * (W * star W) by noncomm_ring,
      show W * (star W * W * star W) = W * star W * (W * star W) by noncomm_ring, h, sub_self]
  have hI : IsStarProjection (star W * W) := ⟨by
    show star W * W * (star W * W) = star W * W
    rw [mul_assoc, hWW], IsSelfAdjoint.star_mul_self W⟩
  obtain ⟨r, hr, hr', hrI, hQr⟩ := exists_partialIsometry_of_tr_eq hW.one_sub hI.one_sub (by
    rw [map_sub, map_sub, tr_mul_comm W (star W)])
  have hIW : star W * W * star W = star W := by simpa [mul_assoc] using congrArg star hWW
  have h1 : star W * r = 0 := by
    rw [← hQr, ← mul_assoc, mul_sub, mul_one, ← mul_assoc, hIW, sub_self, zero_mul]
  have h2 : star r * W = 0 := by simpa using congrArg star h1
  have h3 : r * (star W * W) = 0 := by
    rw [← hrI, mul_assoc, sub_mul, one_mul, hI.isIdempotentElem.eq, sub_self, mul_zero]
  have h4 : r * star W = 0 := by
    rw [← hIW, ← mul_assoc, h3, zero_mul]
  have h5 : W * star r = 0 := by simpa using congrArg star h4
  refine ⟨W + r, Unitary.mem_iff.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [star_add, add_mul, mul_add, mul_add, h1, h2, hr, add_zero, zero_add, add_sub_cancel]
  · rw [star_add, add_mul, mul_add, mul_add, h4, h5, hr', add_zero, zero_add, add_sub_cancel]
  · rw [add_mul, hWW, h3, add_zero]
  · rw [norm_toL2_sq, add_sub_cancel_left, hr, map_sub, tr_one, Complex.sub_re, Complex.one_re,
      tr_mul_comm (star W) W]

omit [IIOneFactor M] in
/-- A decreasing sequence of projections converges in the norm of the trace to a projection below
all of them. -/
theorem exists_isStarProjection_tendsto {R : ℕ → M} (hR : ∀ k, IsStarProjection (R k))
    (hmono : ∀ k, R (k + 1) * R k = R (k + 1)) :
    ∃ R', IsStarProjection R' ∧ (∀ k, R' * R k = R') ∧
      Tendsto (fun k => toL2 (R k)) atTop (𝓝 (toL2 R')) := by
  have hchain : ∀ n m, n ≤ m → R m * R n = R m := fun n m h => by
    induction m, h using Nat.le_induction with
    | base => exact (hR n).isIdempotentElem.eq
    | succ m _ ih => rw [← hmono m, mul_assoc, ih]
  have hd : ∀ n m, n ≤ m → ‖toL2 (R m - R n)‖ ^ 2 = (tr (R n)).re - (tr (R m)).re :=
    fun n m h => by
    rw [map_sub, norm_sub_rev, ← map_sub, ← Complex.sub_re, ← map_sub,
      tr_re_isStarProjection ((hR m).sub_of_mul_eq_left (hR n) (hchain n m h))]
  have hmono' : Monotone fun n => -(tr (R n)).re := fun n m h => by
    show -(tr (R n)).re ≤ -(tr (R m)).re
    nlinarith [hd n m h, sq_nonneg ‖toL2 (R m - R n)‖]
  have hbdd : BddAbove (Set.range fun n => -(tr (R n)).re) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    beta_reduce
    rw [tr_re_isStarProjection (hR n)]
    exact neg_nonpos.2 (sq_nonneg _)⟩
  have hcau : CauchySeq fun n => toL2 (R n) := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff'.1
      (tendsto_atTop_ciSup hmono' hbdd).cauchySeq (ε ^ 2) (by positivity)
    refine ⟨K, fun n hn => ?_⟩
    have h := hK n hn
    rw [Real.dist_eq] at h
    rw [dist_eq_norm, ← map_sub]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    rw [hd K n hn]
    linarith [le_abs_self (-(tr (R n)).re - -(tr (R K)).re)]
  have hn : ∀ n, ‖R n‖ ≤ 1 := fun n => (hR n).norm_le
  obtain ⟨R', -, hlim⟩ := exists_tendsto_toL2 hn hcau
  refine ⟨R', ⟨toL2_injective <| tendsto_nhds_unique (tendsto_toL2_mul hn hlim hlim)
      (hlim.congr fun n => by rw [(hR n).isIdempotentElem.eq]),
    toL2_injective <| tendsto_nhds_unique (tendsto_toL2_star hlim)
      (hlim.congr fun n => by rw [(hR n).isSelfAdjoint.star_eq])⟩, fun k => ?_, hlim⟩
  exact toL2_injective <| tendsto_nhds_unique
    (tendsto_toL2_mul (y := fun _ => R k) (fun _ => le_rfl) hlim tendsto_const_nhds)
    (hlim.congr' (eventually_atTop.2 ⟨k, fun m hm => by simp only [hchain k m hm]⟩))

omit [FiniteVonNeumannAlgebra M] [IIOneFactor M] in
/-- A finite dimensional subalgebra is closed. -/
theorem isClosed_of_finiteDimensional (A : StarSubalgebra ℂ M) [FiniteDimensional ℂ A] :
    IsClosed (A : Set M) :=
  have : FiniteDimensional ℂ A.toSubalgebra.toSubmodule := ‹FiniteDimensional ℂ A›
  A.toSubalgebra.toSubmodule.closed_of_finiteDimensional

end Canon.FiniteVonNeumannAlgebra

namespace Canon.Subfactor.PopaClassification

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

/-- An element of the corner of a projection is near a partial isometry onto that projection
whose initial projection lies below a given one. -/
theorem exists_partialIsometry_polar_le (S : Subfactor M) {T P R : M} (hT : T ∈ S) (hP : P ∈ S)
    (hPp : IsStarProjection P) (hPT : P * T = T) (hR : R ∈ S) (hRp : IsStarProjection R)
    (hTR : T * R = T) (htr : (tr P).re ≤ (tr R).re) :
    ∃ W ∈ S, W * star W = P ∧ W * R = W ∧ twoNorm (T - W) ≤ twoNorm (T * star T - P) := by
  let T' : S := ⟨T, hT⟩
  let P' : S := ⟨P, hP⟩
  let R' : S := ⟨R, hR⟩
  have hP' : IsStarProjection P' :=
    ⟨Subtype.ext hPp.isIdempotentElem.eq, Subtype.ext hPp.isSelfAdjoint.star_eq⟩
  have hR' : IsStarProjection R' :=
    ⟨Subtype.ext hRp.isIdempotentElem.eq, Subtype.ext hRp.isSelfAdjoint.star_eq⟩
  obtain ⟨V, hV, hRV, hle⟩ := exists_partialIsometry_near_polar (x := star T') hP'
    (Subtype.ext (by simpa [hPp.isSelfAdjoint.star_eq, T', P'] using congrArg star hPT)) hR'
    (Subtype.ext (by simpa [hRp.isSelfAdjoint.star_eq, T', R'] using congrArg star hTR)) htr
  refine ⟨star (V : M), star_mem V.2, ?_, ?_, ?_⟩
  · rw [star_star]; exact congrArg Subtype.val hV
  · simpa [hRp.isSelfAdjoint.star_eq, R'] using congrArg (fun z : S => star (z : M)) hRV
  · rw [← star_star (T' : S), star_star (star T')] at hle
    rw [← norm_toL2, ← norm_toL2, ← norm_toL2_star (T - _), star_sub, star_star, norm_toL2,
      norm_toL2]
    rw [norm_toL2, norm_toL2, star_star] at hle
    exact hle

/-- A partial isometry of a subfactor extends to a unitary of it. -/
theorem exists_unitary_extends (S : Subfactor M) {W : M} (hW : W ∈ S)
    (hWp : IsStarProjection (W * star W)) :
    ∃ U ∈ S, U ∈ unitary M ∧ U * (star W * W) = W ∧
      twoNorm (U - W) ^ 2 = 1 - (tr (W * star W)).re := by
  obtain ⟨U, hU, hUW, hn⟩ := exists_unitary_extension (W := (⟨W, hW⟩ : S))
    ⟨Subtype.ext hWp.isIdempotentElem.eq, Subtype.ext hWp.isSelfAdjoint.star_eq⟩
  obtain ⟨h1, h2⟩ := Unitary.mem_iff.1 hU
  rw [norm_toL2] at hn
  exact ⟨U, U.2, Unitary.mem_iff.2 ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩,
    congrArg Subtype.val hUW, hn⟩

/-- A decreasing sequence of projections of a subfactor has a limit there. -/
theorem exists_projection_tendsto (S : Subfactor M) (R : ℕ → M) (hS : ∀ k, R k ∈ S)
    (hR : ∀ k, IsStarProjection (R k)) (hmono : ∀ k, R (k + 1) * R k = R (k + 1)) :
    ∃ R' ∈ S, IsStarProjection R' ∧ (∀ k, R' * R k = R') ∧
      Filter.Tendsto (fun k => twoNorm (R k - R')) Filter.atTop (nhds 0) := by
  obtain ⟨R', hR', hle, hlim⟩ :=
    exists_isStarProjection_tendsto (R := fun k => (⟨R k, hS k⟩ : S))
      (fun k => ⟨Subtype.ext (hR k).isIdempotentElem.eq,
        Subtype.ext (hR k).isSelfAdjoint.star_eq⟩) fun k => Subtype.ext (hmono k)
  refine ⟨R', R'.2, ⟨congrArg Subtype.val hR'.isIdempotentElem.eq,
    congrArg Subtype.val hR'.isSelfAdjoint.star_eq⟩, fun k => congrArg Subtype.val (hle k), ?_⟩
  refine (tendsto_iff_norm_sub_tendsto_zero.1 hlim).congr fun k => ?_
  rw [← map_sub, norm_toL2]
  rfl

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

omit [IIOneFactor M] in
/-- The expectation onto a finite dimensional subalgebra exists, contracts the norm and gives
the nearest element in the norm of the trace. -/
theorem exists_isTraceExpectation (A : StarSubalgebra ℂ M) [FiniteDimensional ℂ A] (x : M) :
    ∃ a, IsTraceExpectation tr A x a ∧ ‖a‖ ≤ ‖x‖ ∧
      ∀ b ∈ A, twoNorm (x - a) ≤ twoNorm (x - b) := by
  have : FiniteDimensional ℂ A.toSubalgebra.toSubmodule := ‹FiniteDimensional ℂ A›
  have : IsClosed (A : Set M) := isClosed_of_finiteDimensional A
  set K := A.toSubalgebra.toSubmodule.map (toL2 (M := M)) with hK
  have : FiniteDimensional ℂ K := inferInstance
  have : CompleteSpace K := FiniteDimensional.complete ℂ K
  obtain ⟨a, (ha : a ∈ A), hproj⟩ := K.starProjection_apply_mem (toL2 x)
  have horth : ∀ z ∈ A, tr (z * a) = tr (z * x) := fun z hz => by
    have hzK : toL2 (star z) ∈ K := ⟨star z, (star_mem hz : star z ∈ A), rfl⟩
    have h : ⟪toL2 (star z), toL2 a⟫_ℂ = ⟪toL2 (star z), toL2 x⟫_ℂ := by
      rw [hproj, ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.2 hzK]
    simpa [inner_toL2] using h
  refine ⟨a, ⟨ha, horth⟩, ?_, fun b hb => ?_⟩
  · set B := star a * a with hB
    set h : ℝ → ℝ := fun t => max 0 (t - ‖x‖ ^ 2) with hh
    have hhc : Continuous h := continuous_const.max (continuous_id.sub continuous_const)
    have hBsa : IsSelfAdjoint B := IsSelfAdjoint.star_mul_self a
    have hBA : B ∈ A := mul_mem (star_mem ha) ha
    have hhA : cfc h B ∈ A := cfc_mem (𝕜' := ℂ) h hBA
    set k := cfc (fun t => Real.sqrt (h t)) B with hk
    have hkk : k * k = cfc h B := by
      rw [hk, ← cfc_mul (fun t => Real.sqrt (h t)) (fun t => Real.sqrt (h t)) B
        (Real.continuous_sqrt.comp hhc).continuousOn (Real.continuous_sqrt.comp hhc).continuousOn]
      exact cfc_congr fun t _ => Real.mul_self_sqrt (le_max_left _ _)
    have hksa : star k = k := (cfc_predicate (fun t => Real.sqrt (h t)) B).star_eq
    have h1 : tr (star (a * k) * (a * k)) = tr (star (a * k) * (x * k)) := by
      have h0 := horth (cfc h B * star a) (mul_mem hhA (star_mem ha))
      rw [← hkk] at h0
      simp only [star_mul, hksa]
      rw [tr_mul_comm (k * star a) (a * k), tr_mul_comm (k * star a) (x * k),
        show a * k * (k * star a) = a * (k * k * star a) by noncomm_ring,
        show x * k * (k * star a) = x * (k * k * star a) by noncomm_ring,
        tr_mul_comm a, tr_mul_comm x]
      exact h0
    have h2 : ‖toL2 (a * k)‖ ≤ ‖x‖ * ‖toL2 k‖ := by
      have h3 : ‖toL2 (a * k)‖ ^ 2 ≤ ‖toL2 (a * k)‖ * ‖toL2 (x * k)‖ := by
        rw [norm_toL2_sq, h1, ← inner_toL2]
        exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      nlinarith [norm_nonneg (toL2 (a * k)), norm_toL2_mul_le x k, norm_nonneg (toL2 k),
        norm_nonneg x, norm_nonneg (toL2 (x * k))]
    have h3 : (tr (cfc (fun t => h t * (t - ‖x‖ ^ 2)) B)).re ≤ 0 := by
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      rw [mul_pow, norm_toL2_sq, norm_toL2_sq, hksa, hkk, star_mul, hksa,
        show k * star a * (a * k) = k * (star a * a * k) by simp only [mul_assoc],
        tr_mul_comm k, mul_assoc (star a * a) k k, hkk, ← hB, tr_mul_comm B] at h4
      rw [cfc_mul h (fun t => t - ‖x‖ ^ 2) B hhc.continuousOn (by fun_prop),
        cfc_sub (fun t : ℝ => t) (fun _ => ‖x‖ ^ 2) B (by fun_prop) continuousOn_const,
        cfc_id' ℝ B, cfc_const (‖x‖ ^ 2) B, Algebra.algebraMap_eq_smul_one, mul_sub,
        mul_smul_comm, mul_one, map_sub, ← Complex.coe_smul, map_smul, smul_eq_mul,
        Complex.sub_re, Complex.re_ofReal_mul]
      linarith
    have h5 : cfc h B = 0 := by
      refine eq_zero_of_trace_star_mul_self_re_le_zero ?_
      rw [(cfc_predicate h B).star_eq, ← cfc_mul h h B hhc.continuousOn hhc.continuousOn]
      refine le_of_eq_of_le ?_ h3
      congr 2
      refine cfc_congr fun t _ => ?_
      simp only [hh]
      rcases max_cases 0 (t - ‖x‖ ^ 2) with ⟨h6, -⟩ | ⟨h6, -⟩ <;> simp [h6]
    have h6 : ∀ t ∈ spectrum ℝ B, t ≤ ‖x‖ ^ 2 := fun t ht => by
      have h7 : h t ∈ spectrum ℝ (cfc h B) := by
        rw [cfc_map_spectrum h B hBsa hhc.continuousOn]; exact ⟨t, ht, rfl⟩
      rw [h5] at h7
      have h8 : h t = 0 := by
        by_contra hne
        exact (spectrum.mem_iff.1 h7)
          (by simpa using (isUnit_iff_ne_zero.2 hne).map (algebraMap ℝ M))
      linarith [le_max_right 0 (t - ‖x‖ ^ 2), (show max 0 (t - ‖x‖ ^ 2) = 0 from h8)]
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) ?_
    rw [sq ‖a‖, ← CStarRing.norm_star_mul_self, ← hB, ← cfc_id' ℝ B]
    refine norm_cfc_le (sq_nonneg _) fun t ht => ?_
    rw [Real.norm_of_nonneg (spectrum_nonneg_of_nonneg (star_mul_self_nonneg a) ht)]
    exact h6 t ht
  · have horth' : ⟪toL2 (x - a), toL2 (a - b)⟫_ℂ = 0 := by
      rw [← inner_conj_symm, map_eq_zero, inner_toL2, mul_sub, map_sub,
        horth _ (star_mem (sub_mem ha hb)), sub_self]
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth'
    rw [← map_add, sub_add_sub_cancel] at hpy
    rw [← norm_toL2, ← norm_toL2]
    nlinarith [norm_nonneg (toL2 (x - a)), norm_nonneg (toL2 (x - b)),
      mul_self_nonneg ‖toL2 (a - b)‖]

end Canon.Subfactor.PopaClassification

end
