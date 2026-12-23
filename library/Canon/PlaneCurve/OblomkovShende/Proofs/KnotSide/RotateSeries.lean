/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.GermRing
import Canon.PlaneCurve.OblomkovShende.Proofs.Branches.Rotation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Convergent series in unitary coordinates

A convergent series in the coordinates of a unit vector is a convergent series again: in each
degree its form is the form of the series composed with the rotation.  This gives an automorphism
of `ℂ{x, y}`, which keeps orders and Milnor numbers.

## Main results

* `SkeinStructure.PlaneCurve.exists_algEquiv_rotate`: the automorphism.
* `SkeinStructure.PlaneCurve.milnorNumber_eq_of_rotate`: it keeps the Milnor number.
-/

open scoped ComplexConjugate Topology
open Filter MvPowerSeries

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve

variable {w : ℂ × ℂ} {g : convergentSeries}

/-- The function of a series is the sum of its homogeneous parts. -/
theorem hasSum_form {R : ℝ} (hg : ConvergesOn g R) {p : ℂ × ℂ} (hp : ‖p‖ < R) :
    HasSum (fun m => form g m p) (germFun g p) := by
  classical
  refine ((hasSum_germFun hg hp).tsum_fiberwise fun d => d 0 + d 1).congr_fun fun m => ?_
  have hinj : Set.InjOn (fun i => pairIndex i (m - i)) (Finset.range (m + 1) : Set ℕ) :=
    fun i _ j _ h => by simpa [pairIndex_apply_zero] using DFunLike.congr_fun h 0
  rw [_root_.tsum_subtype _ fun d : Fin 2 →₀ ℕ => coeff d g.1 * p.1 ^ d 0 * p.2 ^ d 1,
    tsum_eq_sum (s := (Finset.range (m + 1)).image fun i => pairIndex i (m - i)) fun d hd => ?_,
    Finset.sum_image hinj, form]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [Set.indicator_of_mem (by simp [pairIndex_apply_zero, pairIndex_apply_one]; omega),
      pairIndex_apply_zero, pairIndex_apply_one]
  · refine Set.indicator_of_notMem (fun h => hd (Finset.mem_image.2 ?_)) _
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at h
    exact ⟨d 0, Finset.mem_range.2 (by omega),
      by rw [show m - d 0 = d 1 by omega, pairIndex_eta]⟩

/-- A polynomial times a product of linear factors has coefficients bounded by the bounds. -/
private theorem norm_coeff_linear_pow_mul_le (a b : ℂ) {P : Polynomial ℂ} {A : ℝ}
    (hP : ∀ j, ‖P.coeff j‖ ≤ A) (k j : ℕ) :
    ‖((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k * P).coeff j‖ ≤
      (‖a‖ + ‖b‖) ^ k * A := by
  induction k generalizing j with
  | zero => simpa using hP j
  | succ k ih =>
    have hA : 0 ≤ (‖a‖ + ‖b‖) ^ k * A := (norm_nonneg _).trans (ih 0)
    rw [pow_succ', mul_assoc, add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, pow_succ', mul_assoc]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (ih j) (norm_nonneg a))
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg b))
    rcases j with _ | j
    · simpa using hA
    · rw [Polynomial.coeff_X_mul]
      exact ih j

/-- The form of degree `m` in the new coordinates at `(1, t)`. -/
private def rotPoly (w : ℂ × ℂ) (g : convergentSeries) (m : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (m + 1),
    (Polynomial.C (-conj w.2) + Polynomial.C w.1 * Polynomial.X) ^ i *
      ((Polynomial.C (conj w.1) + Polynomial.C w.2 * Polynomial.X) ^ (m - i) *
        Polynomial.C (coeff (pairIndex i (m - i)) g.1))

/-- The polynomial of a degree is the rotated homogeneous part on the points `(1, t)`. -/
private theorem eval_rotPoly (m : ℕ) (t : ℂ) :
    (rotPoly w g m).eval t = form g m (rotate w (1, t)) := by
  simp only [rotPoly, form, Polynomial.eval_finsetSum, rotate_apply, mul_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

/-- The polynomial of degree `m` has degree at most `m`. -/
private theorem natDegree_rotPoly_le (m : ℕ) : (rotPoly w g m).natDegree ≤ m := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have h : ∀ (a b : ℂ) (k : ℕ),
      ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k).natDegree ≤ k := fun a b k =>
    (Polynomial.natDegree_pow_le_of_le k (by
      rw [add_comm]; exact Polynomial.natDegree_linear_le)).trans (mul_one k).le
  refine (Polynomial.natDegree_mul_le_of_le (h _ _ i)
    (Polynomial.natDegree_mul_le_of_le (h _ _ (m - i)) (Polynomial.natDegree_C _).le)).trans ?_
  rw [Finset.mem_range] at hi
  omega

/-- The series in the new coordinates, formally. -/
private def rotFormal (w : ℂ × ℂ) (g : convergentSeries) : MvPowerSeries (Fin 2) ℂ :=
  fun d => (rotPoly w g (d 0 + d 1)).coeff (d 1)

/-- The coefficients of the rotated series. -/
private theorem coeff_rotFormal (d : Fin 2 →₀ ℕ) :
    coeff d (rotFormal w g) = (rotPoly w g (d 0 + d 1)).coeff (d 1) := rfl

/-- The rotated series converges. -/
private theorem isConvergent_rotFormal (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) :
    IsConvergent (rotFormal w g) := by
  obtain ⟨r, hr, C, hC⟩ := g.2
  have hC0 : 0 ≤ C := (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)).trans (hC 0)
  refine ⟨r / 4, by positivity, C, fun d => ?_⟩
  set m := d 0 + d 1 with hm
  have h1 : ‖-conj w.2‖ + ‖w.1‖ ≤ 2 := by
    rw [norm_neg, Complex.norm_conj]
    nlinarith [sq_nonneg (‖w.1‖ - 1), sq_nonneg (‖w.2‖ - 1)]
  have h2 : ‖conj w.1‖ + ‖w.2‖ ≤ 2 := by
    rw [Complex.norm_conj]
    nlinarith [sq_nonneg (‖w.1‖ - 1), sq_nonneg (‖w.2‖ - 1)]
  have hb : ∀ i ∈ Finset.range (m + 1),
      ‖((Polynomial.C (-conj w.2) + Polynomial.C w.1 * Polynomial.X) ^ i *
        ((Polynomial.C (conj w.1) + Polynomial.C w.2 * Polynomial.X) ^ (m - i) *
          Polynomial.C (coeff (pairIndex i (m - i)) g.1))).coeff (d 1)‖ ≤
        2 ^ m * (C / r ^ m) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hi' : i + (m - i) = m := by omega
    have hc : ∀ j, ‖(Polynomial.C (coeff (pairIndex i (m - i)) g.1)).coeff j‖ ≤ C / r ^ m := by
      intro j
      rw [Polynomial.coeff_C]
      split_ifs
      · rw [le_div_iff₀ (by positivity)]
        simpa [pairIndex_apply_zero, pairIndex_apply_one, hi'] using hC (pairIndex i (m - i))
      · rw [norm_zero]; positivity
    refine (norm_coeff_linear_pow_mul_le _ _ (norm_coeff_linear_pow_mul_le _ _ hc _) i
      (d 1)).trans ?_
    rw [← mul_assoc, show (2 : ℝ) ^ m = 2 ^ i * 2 ^ (m - i) by rw [← pow_add, hi']]
    gcongr
  rw [coeff_rotFormal, ← hm, rotPoly, Polynomial.finsetSum_coeff]
  calc ‖_‖ * (r / 4) ^ m ≤ (Finset.range (m + 1)).sum (fun _ => 2 ^ m * (C / r ^ m)) *
        (r / 4) ^ m := mul_le_mul_of_nonneg_right
          ((norm_sum_le _ _).trans (Finset.sum_le_sum hb)) (by positivity)
    _ = (((m + 1 : ℕ) : ℝ) / 2 ^ m) * C := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_pow,
          show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]
        field_simp
    _ ≤ C := by
        refine mul_le_of_le_one_left hC0 ((div_le_one (by positivity)).2 ?_)
        exact_mod_cast Nat.lt_two_pow_self

/-- The series in the new coordinates. -/
private def rotSeries (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) (g : convergentSeries) :
    convergentSeries :=
  ⟨rotFormal w g, isConvergent_rotFormal hw⟩

/-- The coefficients of the rotated germ. -/
private theorem coeff_rotSeries (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) (d : Fin 2 →₀ ℕ) :
    coeff d (rotSeries hw g).1 = (rotPoly w g (d 0 + d 1)).coeff (d 1) := rfl

/-- The homogeneous parts of the rotated germ are the rotated ones. -/
private theorem form_rotSeries (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) (m : ℕ) (p : ℂ × ℂ) :
    form (rotSeries hw g) m p = form g m (rotate w p) := by
  have hslope : slopePoly (rotSeries hw g) m = rotPoly w g m := by
    ext j
    simp only [slopePoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j ≤ m
    · rw [Finset.sum_eq_single (m - j)]
      · rw [if_pos (by omega), coeff_rotSeries, pairIndex_apply_zero, pairIndex_apply_one,
          show m - j + (m - (m - j)) = m by omega, show m - (m - j) = j by omega]
      · intro i hi hij
        rw [Finset.mem_range] at hi
        exact if_neg (by omega)
      · intro h
        exact absurd (Finset.mem_range.2 (by omega)) h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_rotPoly_le m).trans_lt (by omega))]
      exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
  have h1 : ∀ a : ℂ, a ≠ 0 → ∀ b : ℂ,
      form (rotSeries hw g) m (a, b) = form g m (rotate w (a, b)) := by
    intro a ha b
    have e : ((a, b) : ℂ × ℂ) = a • (1, b / a) := by simp [mul_div_cancel₀ _ ha]
    rw [e, map_smul]
    generalize hq : rotate w (1, b / a) = q
    obtain ⟨q1, q2⟩ := q
    simp only [Prod.smul_mk, smul_eq_mul]
    rw [form_mul, form_mul, ← eval_slopePoly, hslope, eval_rotPoly, hq]
  obtain ⟨a, b⟩ := p
  by_cases ha : a = 0
  · subst ha
    refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ))
      ((continuous_form _ m).comp (continuous_id.prodMk continuous_const))
      (((continuous_form g m).comp (rotate w).continuous).comp
        (continuous_id.prodMk continuous_const)) fun x hx => h1 x hx b) 0
  · exact h1 a ha b

/-- Near the origin the rotated germ has the rotated values. -/
private theorem germFun_rotSeries (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) :
    germFun (rotSeries hw g) =ᶠ[𝓝 0] germFun g ∘ rotate w := by
  obtain ⟨R, hR, hg⟩ := exists_convergesOn g
  obtain ⟨R', hR', hg'⟩ := exists_convergesOn (rotSeries hw g)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ × ℂ) (lt_min (half_pos hR) hR')] with p hp
  rw [mem_ball_zero_iff, lt_min_iff] at hp
  have h := hasSum_form hg' hp.2
  simp only [form_rotSeries] at h
  exact h.unique (hasSum_form hg (by linarith [norm_rotate_le hw p, hp.1]))

/-- Rotation keeps the order. -/
private theorem isOrder_rotSeries (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) {n : ℕ} (hn : IsOrder g n) :
    IsOrder (rotSeries hw g) n := by
  constructor
  · intro d hd
    rw [coeff_rotSeries, rotPoly, Finset.sum_eq_zero, Polynomial.coeff_zero]
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hn.1 (pairIndex i (d 0 + d 1 - i))
      (by rw [pairIndex_apply_zero, pairIndex_apply_one]; omega), Polynomial.C_0, mul_zero,
      mul_zero]
  · obtain ⟨t, ht⟩ := hn.exists_form_ne_zero
    by_contra h
    push Not at h
    refine ht ?_
    rw [← rotate_unrotate hw (1, t), ← form_rotSeries hw, form]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [h _ (by rw [pairIndex_apply_zero, pairIndex_apply_one]; omega), zero_mul, zero_mul]

/-- The conjugate vector gives the inverse coordinates. -/
private theorem norm_sq_swap (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) :
    ‖(w.1, conj w.2).1‖ ^ 2 + ‖(w.1, conj w.2).2‖ ^ 2 = 1 := by
  simpa using hw

/-- The rotation by the reflected vector is the inverse rotation. -/
private theorem rotate_swap (w q : ℂ × ℂ) : rotate (w.1, conj w.2) q = unrotate w q := by
  simp [rotate_apply, unrotate]

/-- A germ is determined by its values near the origin. -/
private theorem eq_of_germFun_eventuallyEq {a b : convergentSeries}
    (h : germFun a =ᶠ[𝓝 0] germFun b) : a = b :=
  germHom_injective (by rw [germHom_apply, germHom_apply]; exact Germ.coe_eq.2 h)

/-- The rotation fixes the origin continuously. -/
private theorem rotate_tendsto (w : ℂ × ℂ) : Tendsto (rotate w) (𝓝 0) (𝓝 0) :=
  (rotate w).continuous.tendsto' 0 0 (map_zero _)

/-- Linear changes of unitary coordinates are automorphisms of `ℂ{x, y}`. -/
theorem exists_algEquiv_rotate (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) :
    ∃ ρ : convergentSeries ≃ₐ[ℂ] convergentSeries, ∀ g,
      (germFun (ρ g) =ᶠ[𝓝 0] germFun g ∘ rotate w) ∧
      (∀ m p, form (ρ g) m p = form g m (rotate w p)) ∧
      ∀ n, IsOrder g n → IsOrder (ρ g) n := by
  have hw' := norm_sq_swap hw
  have hgerm : ∀ g, germHom (rotSeries hw g) =
      (germHom g).compTendsto _ (rotate_tendsto w) := fun g => by
    rw [germHom_apply, germHom_apply, Germ.coe_compTendsto]
    exact Germ.coe_eq.2 (germFun_rotSeries hw)
  have hl : ∀ g, rotSeries hw' (rotSeries hw g) = g := fun g => by
    refine eq_of_germFun_eventuallyEq ((germFun_rotSeries hw').trans
      (((germFun_rotSeries hw).comp_tendsto (rotate_tendsto _)).trans
        (Eventually.of_forall fun q => ?_)))
    simp [rotate_swap, rotate_unrotate hw]
  have hr : ∀ g, rotSeries hw (rotSeries hw' g) = g := fun g => by
    refine eq_of_germFun_eventuallyEq ((germFun_rotSeries hw).trans
      (((germFun_rotSeries hw').comp_tendsto (rotate_tendsto _)).trans
        (Eventually.of_forall fun q => ?_)))
    simp [rotate_swap, unrotate_rotate hw]
  let ρ : convergentSeries ≃ₐ[ℂ] convergentSeries :=
    AlgEquiv.ofBijective
      { toFun := rotSeries hw
        map_one' := germHom_injective (by rw [hgerm, map_one]; rfl)
        map_mul' := fun a b => germHom_injective (by
          rw [map_mul, hgerm, hgerm, hgerm, map_mul]
          induction germHom a using Germ.inductionOn
          induction germHom b using Germ.inductionOn
          rfl)
        map_zero' := germHom_injective (by rw [hgerm, map_zero]; rfl)
        map_add' := fun a b => germHom_injective (by
          rw [map_add, hgerm, hgerm, hgerm, map_add]
          induction germHom a using Germ.inductionOn
          induction germHom b using Germ.inductionOn
          rfl)
        commutes' := fun c => by
          refine eq_of_germFun_eventuallyEq ((germFun_rotSeries hw).trans
            (Eventually.of_forall fun q => ?_))
          simp [germFun_algebraMap] }
      ⟨Function.LeftInverse.injective hl, Function.RightInverse.surjective hr⟩
  exact ⟨ρ, fun g => ⟨germFun_rotSeries hw, form_rotSeries hw, fun n => isOrder_rotSeries hw⟩⟩

/-- The partial derivatives in the new coordinates are combinations of the old ones. -/
private theorem span_partialDeriv_le (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1)
    {ρ : convergentSeries ≃ₐ[ℂ] convergentSeries}
    (hρ : ∀ g, germFun (ρ g) =ᶠ[𝓝 0] germFun g ∘ rotate w) {f f' : convergentSeries}
    (h : germFun f' =ᶠ[𝓝 0] germFun f ∘ rotate w) :
    Ideal.span {partialDeriv 0 f', partialDeriv 1 f'} ≤
      (Ideal.span {partialDeriv 0 f, partialDeriv 1 f}).map ρ := by
  obtain ⟨R, hR, hf⟩ := exists_convergesOn f
  obtain ⟨R', hR', hf'⟩ := exists_convergesOn f'
  have hd : ∀ᶠ p in 𝓝 0, ∀ v : ℂ × ℂ,
      germFun (partialDeriv 0 f') p * v.1 + germFun (partialDeriv 1 f') p * v.2 =
      germFun (partialDeriv 0 f) (rotate w p) * (rotate w v).1 +
        germFun (partialDeriv 1 f) (rotate w p) * (rotate w v).2 := by
    filter_upwards [eventually_eventually_nhds.2 h,
      Metric.ball_mem_nhds (0 : ℂ × ℂ) (lt_min (half_pos hR) hR')] with p hp hb v
    rw [mem_ball_zero_iff, lt_min_iff] at hb
    have e := (hasFDerivAt_germFun hf' hb.2).fderiv
    rw [EventuallyEq.fderiv_eq hp, ((hasFDerivAt_germFun hf
      (show ‖rotate w p‖ < R by linarith [norm_rotate_le hw p, hb.1])).comp p
        (rotate w).hasFDerivAt).fderiv] at e
    simpa using (DFunLike.congr_fun e v).symm
  have key : ∀ (i : Fin 2) (v : ℂ × ℂ), ![v.1, v.2] = Pi.single i 1 →
      partialDeriv i f' ∈ (Ideal.span {partialDeriv 0 f, partialDeriv 1 f}).map ρ := by
    intro i v hv
    have e : partialDeriv i f' =
        algebraMap ℂ convergentSeries (rotate w v).1 * ρ (partialDeriv 0 f) +
          algebraMap ℂ convergentSeries (rotate w v).2 * ρ (partialDeriv 1 f) := by
      refine germHom_injective ?_
      rw [map_add, map_mul, map_mul, germHom_apply, germHom_apply, germHom_apply, germHom_apply,
        germHom_apply]
      refine Germ.coe_eq.2 ?_
      filter_upwards [hd, hρ (partialDeriv 0 f), hρ (partialDeriv 1 f)] with p hp h0 h1
      have hv0 : v.1 = (Pi.single i 1 : Fin 2 → ℂ) 0 := congrFun hv 0
      have hv1 : v.2 = (Pi.single i 1 : Fin 2 → ℂ) 1 := congrFun hv 1
      show germFun (partialDeriv i f') p =
        germFun (algebraMap ℂ convergentSeries (rotate w v).1) p * germFun (ρ _) p +
          germFun (algebraMap ℂ convergentSeries (rotate w v).2) p * germFun (ρ _) p
      rw [germFun_algebraMap, germFun_algebraMap, h0, h1, Function.comp_apply,
        Function.comp_apply, mul_comm (rotate w v).1, mul_comm (rotate w v).2, ← hp v]
      fin_cases i <;> simp [hv0, hv1]
    rw [e]
    exact add_mem (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))))
      (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))))
  rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨key 0 (1, 0) (by ext j; fin_cases j <;> simp),
    key 1 (0, 1) (by ext j; fin_cases j <;> simp)⟩

/-- Unitary coordinates keep the Milnor number. -/
theorem milnorNumber_eq_of_rotate {f f' : convergentSeries} (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1)
    (h : germFun f' =ᶠ[𝓝 0] germFun f ∘ rotate w) : milnorNumber f' = milnorNumber f := by
  obtain ⟨ρ, hρ⟩ := exists_algEquiv_rotate hw
  obtain ⟨σ, hσ⟩ := exists_algEquiv_rotate (norm_sq_swap hw)
  have hback : ∀ g g', germFun g' =ᶠ[𝓝 0] germFun g ∘ rotate w →
      germFun g =ᶠ[𝓝 0] germFun g' ∘ rotate (w.1, conj w.2) := fun g g' hg =>
    ((hg.comp_tendsto (rotate_tendsto _)).trans (Eventually.of_forall fun q => by
      simp [rotate_swap, rotate_unrotate hw])).symm
  have hσρ : ∀ g, σ (ρ g) = g := fun g =>
    eq_of_germFun_eventuallyEq ((hσ (ρ g)).1.trans (hback g (ρ g) (hρ g).1).symm)
  have h1 := span_partialDeriv_le hw (fun g => (hρ g).1) h
  have h2 := span_partialDeriv_le (norm_sq_swap hw) (fun g => (hσ g).1) (hback f f' h)
  have e : Ideal.span {partialDeriv 0 f', partialDeriv 1 f'} =
      (Ideal.span {partialDeriv 0 f, partialDeriv 1 f}).map ρ := by
    have hρσ : ∀ g, ρ (σ g) = g := fun g => by
      obtain ⟨g', rfl⟩ := ρ.surjective g
      rw [hσρ]
    refine le_antisymm h1 (Ideal.map_le_iff_le_comap.2 (h2.trans
      (Ideal.map_le_iff_le_comap.2 fun (g : convergentSeries) hg => ?_)))
    rw [Ideal.mem_comap, Ideal.mem_comap, hρσ]
    exact hg
  exact (Ideal.quotientEquivAlg _ _ ρ e).toLinearEquiv.finrank_eq.symm

end SkeinStructure.PlaneCurve
