/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.AnnulusClosure.Hecke
import Canon.Lemmas.SkeinStructure.Deformation.Assembly
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Pattern.SchurExpansion
import Canon.Lemmas.SkeinStructure.SolidTorus.PowerSumImage
import Canon.Lemmas.SkeinStructure.UnknotEvaluation.Existence
import Canon.Lemmas.SkeinStructure.UnknotEvaluation.PowerSumValue
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.LinkLaw
import Mathlib.RingTheory.Algebraic.Integral

/-!
# The field of a reading, its patterns and their evaluation

A reading of series is injective, so its field has characteristic zero and `s` is transcendental.
The embedding of the symmetric functions then takes the power sums to the elements `P_k`, and the
evaluation at the unknot of the image of a function of degree `n` is `(v s) ^ (-n)` times the
principal specialisation at `s ^ (-2)`, `v ^ 2`, which is the reading of the specialised series.

## Main results

* `SkeinStructure.PlaneCurve.SkeinReading.hasPattern_of_word`: one word determines the pattern.
* `SkeinStructure.PlaneCurve.SkeinReading.emb_powerSum`: the image of a power sum.
* `SkeinStructure.PlaneCurve.ev_pattern`: the evaluation of a pattern.
-/

noncomputable section

namespace SkeinStructure.PlaneCurve

open Homfly Homfly.FramedAnnulus Braid
open SymmetricFunction (schur schurBasis schurBasis_apply)

namespace SkeinReading

variable {K : Type} [Field K] {v s : Kˣ} (R : SkeinReading K v s)

include R in
/-- The field of a reading has characteristic zero. -/
theorem charZero : CharZero K :=
  ⟨fun a b h => by
    have h' : (a : PowerSeries (Polynomial ℤ)) = b :=
      R.read_injective (by rw [map_natCast, map_natCast]; exact h)
    have h'' := congrArg PowerSeries.constantCoeff h'
    rwa [map_natCast, map_natCast, Nat.cast_inj] at h''⟩

include R in
/-- The parameter `s` of a reading is transcendental. -/
theorem transcendental_s : Transcendental ℤ (s : K) := by
  intro hs
  have hq : IsAlgebraic ℤ ((s : K) ^ (-2 : ℤ)) := by
    rw [zpow_neg, IsAlgebraic.inv_iff, zpow_ofNat]
    exact hs.pow 2
  obtain ⟨p, hp0, hp⟩ := hq
  have h : ∀ q : Polynomial ℤ, R.read ((q.map Polynomial.C : Polynomial (Polynomial ℤ)) :
      PowerSeries (Polynomial ℤ)) = Polynomial.aeval ((s : K) ^ (-2 : ℤ)) q := fun q => by
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [Polynomial.map_add, Polynomial.coe_add, map_add, map_add, hq, hr]
    | monomial k c =>
      rw [Polynomial.map_monomial, Polynomial.coe_monomial, Polynomial.aeval_monomial,
        PowerSeries.monomial_eq_C_mul_X_pow, map_mul, map_pow, R.read_X, eq_intCast, map_intCast,
        map_intCast, eq_intCast]
  refine hp0 ((Polynomial.map_eq_zero_iff Polynomial.C_injective).1 (Polynomial.coe_inj.1
    (R.read_injective ?_)))
  rw [h, hp, Polynomial.coe_zero, map_zero]

include R in
/-- `s - s⁻¹` is not zero. -/
theorem s_sub_inv_ne_zero : (s : K) - ↑s⁻¹ ≠ 0 := fun h =>
  R.s_pow_ne_one 2 (by norm_num) (by
    have h' : s = s⁻¹ := Units.ext (sub_eq_zero.1 h)
    rw [zpow_ofNat, pow_two]
    exact mul_eq_one_iff_eq_inv.2 h')

/-- Conjugate braids have the same closure in the solid torus. -/
theorem closure_eq_of_isConj {n : ℕ} {w w' : List (Fin (n - 1) × Bool)}
    (h : IsConj (BraidGroup.mk n (FreeGroup.mk w)) (BraidGroup.mk n (FreeGroup.mk w'))) :
    (closure _ _ _ w : AnnulusAlgebra v s) = closure _ _ _ w' := by
  obtain ⟨τ, hτ, htr, -⟩ := AnnulusClosure.exists_closureMap (K := K) (v := v) (s := s)
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  rw [← hτ, ← hτ, ← hc, htr n (c * _) c⁻¹, inv_mul_cancel_left]

/-- **One word of the braid determines the pattern.** -/
theorem hasPattern_of_word {n : ℕ} {S : RootSystem n} {G : PowerSeries (MvPolynomial ℕ ℤ)}
    (w₀ : List (Fin (n - 1) × Bool)) (h₀ : S.HasBraid (BraidGroup.mk n (FreeGroup.mk w₀)))
    (h : closure _ _ _ w₀ = ((s : K) ^ Multiplicative.toAdd
      (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w₀)))) • R.pattern n G) :
    R.HasPattern S G := fun w hw => by
  obtain ⟨c, hc⟩ := isConj_iff.1 (h₀.isConj S hw)
  rw [← closure_eq_of_isConj (h₀.isConj S hw), h, ← hc, BraidGroup.exponentSum_conj]

/-- The pattern as a sum over the diagrams of `n` cells. -/
theorem pattern_eq_sum (n : ℕ) (G : PowerSeries (MvPolynomial ℕ ℤ)) :
    R.pattern n G = ∑ μ ∈ YoungDiagram.ofCard n,
      R.read (PowerSeries.map (Int.castRingHom _) (schurSeries μ G)) • R.emb (schur K μ) := by
  rw [pattern, finsum_eq_sum_of_support_subset _ (s := YoungDiagram.ofCard n) fun μ hμ => ?_]
  · exact Finset.sum_congr rfl fun μ hμ => if_pos (YoungDiagram.mem_ofCard.1 hμ)
  · by_contra h
    exact hμ (if_neg fun e => h (YoungDiagram.mem_ofCard.2 e))

/-- The reading of a constant. -/
theorem read_map_C (c : ℤ) :
    R.read (PowerSeries.map (Int.castRingHom _) (PowerSeries.C c)) = (c : K) := by
  rw [eq_intCast (PowerSeries.C), map_intCast, map_intCast]

/-- The image of an integral symmetric function of one degree. -/
theorem emb_map_eq_sum {n : ℕ} {f : MvPolynomial ℕ ℤ}
    (hf : ∀ μ : YoungDiagram, μ.cells.card ≠ n → (schurBasis ℤ).repr f μ = 0) :
    R.emb (MvPolynomial.map (Int.castRingHom K) f) =
      ∑ μ ∈ YoungDiagram.ofCard n, ((schurBasis ℤ).repr f μ : K) • R.emb (schur K μ) := by
  conv_lhs => rw [eq_sum_repr_of_forall_card hf, map_sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_zsmul, Deformation.map_schur, ← Int.cast_smul_eq_zsmul K, map_smul]

/-- The pattern of a series of one symmetric function of degree `n`. -/
theorem pattern_C {n : ℕ} {f : MvPolynomial ℕ ℤ}
    (hf : ∀ μ : YoungDiagram, μ.cells.card ≠ n → (schurBasis ℤ).repr f μ = 0) :
    R.pattern n (PowerSeries.C f) = R.emb (MvPolynomial.map (Int.castRingHom K) f) := by
  rw [R.pattern_eq_sum, R.emb_map_eq_sum hf]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← one_mul (PowerSeries.C f), ← map_one (PowerSeries.map (Int.castRingHom _)),
    schurSeries_map_mul_C, one_mul, read_map_C]

/-- **The power sums go to the elements `P_k`.** -/
theorem emb_powerSum (k : ℕ) (hk : 0 < k) :
    R.emb (SymmetricFunction.powerSum K k) = FramedAnnulus.powerSum v s k := by
  have := R.charZero
  obtain ⟨τ, hτ, htr, hblock⟩ := AnnulusClosure.exists_closureMap (K := K) (v := v) (s := s)
  exact map_powerSum τ hτ htr hblock R.emb R.isIdempotentClosure_emb R.transcendental_s k hk

/-- The specialisation at `(1 - A) / (1 - Q)` is read as the principal specialisation. -/
theorem read_unknotEval (f : MvPolynomial ℕ ℤ) :
    R.read (unknotEval f) = SymmetricFunction.principalSpecialization ((s : K) ^ 2)⁻¹ ((v : K) ^ 2)
      (MvPolynomial.map (Int.castRingHom K) f) := by
  refine RingHom.congr_fun (MvPolynomial.ringHom_ext
    (f := R.read.comp unknotEval) (g := (SymmetricFunction.principalSpecialization
      ((s : K) ^ 2)⁻¹ ((v : K) ^ 2)).toRingHom.comp (MvPolynomial.map (Int.castRingHom K)))
    (fun c => by simp) fun m => ?_) f
  simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_apply,
    MvPolynomial.map_X, unknotEval, SymmetricFunction.principalSpecialization,
    MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply,
    map_prod]
  have hX : R.read PowerSeries.X = ((s : K) ^ 2)⁻¹ := by
    rw [R.read_X, zpow_neg, zpow_ofNat]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hinv : R.read (PowerSeries.invOfUnit (1 - PowerSeries.X ^ (i + 1)) 1) =
      (1 - ((s : K) ^ 2)⁻¹ ^ (i + 1))⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← hX, ← map_pow, ← map_one R.read, ← map_sub, ← map_mul,
      PowerSeries.mul_invOfUnit _ _ (by simp)]
  rw [map_mul, hinv, map_sub, map_one, map_mul, map_pow, R.read_A, hX]

/-- **The evaluation of the image of a Schur function.** -/
theorem ev_emb_schur (μ : YoungDiagram) :
    R.ev (R.emb (schur K μ)) * ((v : K) * s) ^ μ.cells.card =
      R.read (unknotEval (schur ℤ μ)) := by
  have := R.charZero
  have hclos := (UnknotEvaluation.existsUnique_isUnknotEvaluation R.s_sub_inv_ne_zero
    R.v_sq_ne_one).2 R.ev R.isUnknotEvaluation_ev
  rw [Deformation.eval_symmetric R.s_pow_ne_one R.isUnknotEvaluation_ev
    (fun k hk => UnknotEvaluation.apply_powerSum_of_skeinTrace R.s_pow_ne_one R.v_sq_ne_one
      hclos hk) R.emb R.emb_powerSum (SymmetricFunction.isWeightedHomogeneous_schur K μ),
    R.read_unknotEval, Deformation.map_schur, mul_right_comm, Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val, Units.val_mul, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ (mul_ne_zero v.ne_zero s.ne_zero)), one_mul]

end SkeinReading

variable {K : Type} [Field K] {v s : Kˣ} (R : SkeinReading K v s)

/-- **The evaluation of a pattern** is the specialised series. -/
theorem ev_pattern (n : ℕ) (G : PowerSeries (MvPolynomial ℕ ℤ))
    (hG : ∀ l (μ : YoungDiagram), μ.cells.card ≠ n →
      (schurBasis ℤ).repr (PowerSeries.coeff l G) μ = 0) :
    R.ev (R.pattern n G) * ((v : K) * s) ^ n = R.read (evalSeries G) := by
  rw [R.pattern_eq_sum, evalSeries_eq_sum hG, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [map_smul, smul_eq_mul, map_mul, mul_assoc, ← R.ev_emb_schur,
    show μ.cells.card = n from YoungDiagram.mem_ofCard.1 hμ]

end SkeinStructure.PlaneCurve

end
