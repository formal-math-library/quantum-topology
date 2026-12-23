import Canon.Topology.Knot.ColoredJones.Habiro
import Canon.NumberTheory.HabiroRing.Basic
import Mathlib.Algebra.Polynomial.Laurent


noncomputable section

open Polynomial QuantumSl2 BottomTangleDiagram
open scoped PowerSeries LaurentPolynomial

universe u

namespace ColoredJones

variable {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]

def towerLimit (s : ℕ → A) (hs : ∀ m n, m ≤ n → s m ∣ s n) :
    Subring (∀ k, A ⧸ Ideal.span {s k}) where
  carrier := {f | ∀ m n (h : m ≤ n), Ideal.Quotient.factor
    (Ideal.span_singleton_le_span_singleton.2 (hs m n h)) (f n) = f m}
  one_mem' := fun m n h => by simp only [Pi.one_apply, map_one]
  mul_mem' := fun ha hb m n h => by simp only [Pi.mul_apply, map_mul, ha m n h, hb m n h]
  zero_mem' := fun m n h => by simp only [Pi.zero_apply, map_zero]
  add_mem' := fun ha hb m n h => by simp only [Pi.add_apply, map_add, ha m n h, hb m n h]
  neg_mem' := fun ha m n h => by simp only [Pi.neg_apply, map_neg, ha m n h]

def towerLimit.of (s : ℕ → A) (hs : ∀ m n, m ≤ n → s m ∣ s n) :
    A →+* towerLimit s hs :=
  (RingHom.pi fun k => Ideal.Quotient.mk _).codRestrict _ fun a m n h => by
    simp only [RingHom.pi_apply, Ideal.Quotient.factor_mk]

def towerLimit.lift {s : ℕ → A} {hs : ∀ m n, m ≤ n → s m ∣ s n} {s' : ℕ → B}
    {hs' : ∀ m n, m ≤ n → s' m ∣ s' n} (f : ∀ k, A →+* B ⧸ Ideal.span {s' k})
    (hf : ∀ k, f k (s k) = 0) (hc : ∀ m n (h : m ≤ n), (Ideal.Quotient.factor
      (Ideal.span_singleton_le_span_singleton.2 (hs' m n h))).comp (f n) = f m) :
    towerLimit s hs →+* towerLimit s' hs' :=
  (RingHom.pi fun k => (Ideal.Quotient.lift _ (f k) fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, hf, mul_zero]).comp
    ((Pi.evalRingHom _ k).comp (towerLimit s hs).subtype)).codRestrict _ fun x m n h => by
    have hx : ∀ m n (h : m ≤ n), Ideal.Quotient.factor _ (x.1 n) = x.1 m := x.2
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.1 n)
    simp only [RingHom.pi_apply, RingHom.comp_apply, Subring.coe_subtype, Pi.evalRingHom_apply]
    rw [← hx m n h, ← ha, Ideal.Quotient.factor_mk, Ideal.Quotient.lift_mk,
      Ideal.Quotient.lift_mk, ← RingHom.comp_apply, hc m n h]

def towerLimit.map {s : ℕ → A} {hs : ∀ m n, m ≤ n → s m ∣ s n} {s' : ℕ → B}
    {hs' : ∀ m n, m ≤ n → s' m ∣ s' n} (f : A →+* B) (hf : ∀ k, s' k ∣ f (s k)) :
    towerLimit s hs →+* towerLimit s' hs' :=
  towerLimit.lift (fun k => (Ideal.Quotient.mk _).comp f)
    (fun k => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (hf k)))
    fun m n h => by rw [← RingHom.comp_assoc, Ideal.Quotient.factor_comp_mk]

def qSum (q : Rˣ) (i : ℤ) : R := (q : R) ^ i.natAbs + ((q⁻¹ : Rˣ) : R) ^ i.natAbs

def sigma (q : Rˣ) (k : ℕ) : R[X] :=
  ∏ j ∈ Finset.range k, (X - C (qSum q ((j + 1 : ℕ) : ℤ)))

abbrev Lambda (q : Rˣ) : Type _ :=
  towerLimit (sigma q) fun _ _ h =>
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.2 h)

abbrev LambdaTilde (q : Rˣ) : Type _ :=
  towerLimit
    (fun k => aeval (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : R[T;T⁻¹]) (sigma q k))
    fun _ _ h => map_dvd _ (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.2 h))

def Lambda.toLambdaTilde (q : Rˣ) : Lambda q →+* LambdaTilde q :=
  towerLimit.map (aeval (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : R[T;T⁻¹])).toRingHom
    fun _ => dvd_rfl

def LambdaTilde.invert (q : Rˣ) : LambdaTilde q →+* LambdaTilde q :=
  towerLimit.map (LaurentPolynomial.invert (R := R)).toRingEquiv.toRingHom fun k => dvd_of_eq <| by
    change _ = LaurentPolynomial.invert _
    rw [← aeval_algHom_apply, map_add, LaurentPolynomial.invert_T, LaurentPolynomial.invert_T,
      neg_neg, add_comm]

def tVar (q : Rˣ) : (LambdaTilde q)ˣ where
  val := towerLimit.of _ _ (LaurentPolynomial.T 1)
  inv := towerLimit.of _ _ (LaurentPolynomial.T (-1))
  val_inv := by
    rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
  inv_val := by
    rw [← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one]

def alphaSq (q : Rˣ) : Lambda q := towerLimit.of _ _ (X - 2)

def theta (q : Rˣ) (i : ℤ) : R[X] →ₐ[R] R := aeval (qSum q i)

def thetaHat (q : Rˣ) (i : ℤ) (hi : i ≠ 0) : Lambda q →+* R :=
  (Ideal.Quotient.lift _ (theta q i).toRingHom fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    have h0 : 0 < i.natAbs := Int.natAbs_pos.2 hi
    rw [map_mul, sigma, map_prod]
    refine mul_eq_zero_of_right _
      (Finset.prod_eq_zero (Finset.mem_range.2 (Nat.sub_lt h0 one_pos)) ?_)
    rw [show i.natAbs - 1 + 1 = i.natAbs by omega]
    simp only [theta, qSum, Int.natAbs_natCast]
    simp only [AlgHom.toRingHom_eq_coe, coe_aeval_eq_evalRingHom, map_add, map_pow,
      coe_evalRingHom, eval_sub, eval_X, eval_add, eval_pow, eval_C, sub_self]).comp
  ((Pi.evalRingHom _ i.natAbs).comp (towerLimit _ _).subtype)

def qLaurent : (ℤ[T;T⁻¹])ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

def laurentToPochhammer (n : ℕ) : ℤ[T;T⁻¹] →+* ℤ[X] ⧸ Ideal.span {qPochhammer ℤ n} :=
  have h : X ∣ qPochhammer ℤ n - 1 :=
    X_dvd_iff.2 (by
      simp only [qPochhammer, coeff_zero_eq_eval_zero, eval_sub, eval_prod, eval_one, eval_pow,
        eval_X, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
        sub_zero, Finset.prod_const_one, sub_self])
  LaurentPolynomial.eval₂ (Int.castRingHom _) (IsUnit.of_mul_eq_one (a := Ideal.Quotient.mk _ X)
    (Ideal.Quotient.mk _ (-h.choose)) (by
      rw [← map_mul, mul_neg, ← h.choose_spec, neg_sub, map_sub, map_one,
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), sub_zero])).unit

def thetaZeroHat : Lambda qLaurent →+* HabiroRing :=
  (RingEquiv.subringCongr (s := towerLimit (qPochhammer ℤ) fun _ _ h =>
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.2 h))
    (t := cyclotomicCompletionSubring ℤ) (Subring.ext fun _ => Iff.rfl)).toRingHom.comp
  (towerLimit.lift (fun n => (laurentToPochhammer n).comp (theta qLaurent 0).toRingHom)
    (fun n => by
      have hy : laurentToPochhammer n (LaurentPolynomial.T 1) = Ideal.Quotient.mk _ X := by
        simp only [laurentToPochhammer, LaurentPolynomial.eval₂_T, zpow_ofNat, pow_one,
          IsUnit.unit_spec]
      have key : ∀ j : ℕ, laurentToPochhammer n (theta qLaurent 0 (X - C (qSum qLaurent
          ((j + 1 : ℕ) : ℤ)))) = Ideal.Quotient.mk _ (1 - X ^ (j + 1)) *
          (-laurentToPochhammer n (LaurentPolynomial.T (-1)) ^ (j + 1) *
            (1 - laurentToPochhammer n (LaurentPolynomial.T 1) ^ (j + 1))) := fun j => by
        have h1 : laurentToPochhammer n (LaurentPolynomial.T 1) ^ (j + 1) *
            laurentToPochhammer n (LaurentPolynomial.T (-1)) ^ (j + 1) = 1 := by
          rw [← mul_pow, ← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel,
            LaurentPolynomial.T_zero, map_one, one_pow]
        simp only [theta, qSum, map_sub, map_add, map_pow, map_one, aeval_X, aeval_C,
          Algebra.algebraMap_self, RingHom.id_apply, Int.natAbs_zero, pow_zero,
          Int.natAbs_natCast, qLaurent, Units.val_mk, Units.inv_mk]
        rw [← hy]
        linear_combination (laurentToPochhammer n (LaurentPolynomial.T 1) ^ (j + 1) - 2) * h1
      show laurentToPochhammer n (theta qLaurent 0 (sigma qLaurent n)) = 0
      rw [sigma, map_prod, map_prod, Finset.prod_congr rfl fun j _ => key j,
        Finset.prod_mul_distrib, ← map_prod]
      exact mul_eq_zero_of_left (Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.mem_span_singleton_self _)) _)
    fun m n h => by
      have hL : ∀ F : (ℤ[X] ⧸ Ideal.span {qPochhammer ℤ n}) →+* ℤ[X] ⧸ Ideal.span
          {qPochhammer ℤ m}, F (Ideal.Quotient.mk _ X) = Ideal.Quotient.mk _ X →
          F.comp (laurentToPochhammer n) = laurentToPochhammer m := fun F hF => by
        have hX : ∀ k, laurentToPochhammer k (LaurentPolynomial.T 1) = Ideal.Quotient.mk _ X :=
          fun k => by
            simp only [laurentToPochhammer, LaurentPolynomial.eval₂_T, zpow_ofNat, pow_one,
              IsUnit.unit_spec]
        have hinv : ∀ k, laurentToPochhammer k (LaurentPolynomial.T 1) *
            laurentToPochhammer k (LaurentPolynomial.T (-1)) = 1 := fun k => by
          rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
            map_one]
        have h1 : F (laurentToPochhammer n (LaurentPolynomial.T 1)) =
            laurentToPochhammer m (LaurentPolynomial.T 1) := by rw [hX, hX, hF]
        have h2 : F (laurentToPochhammer n (LaurentPolynomial.T (-1))) =
            laurentToPochhammer m (LaurentPolynomial.T (-1)) := by
          have hac := congrArg F (hinv n)
          rw [map_mul, map_one, h1] at hac
          linear_combination laurentToPochhammer m (LaurentPolynomial.T (-1)) * hac -
            F (laurentToPochhammer n (LaurentPolynomial.T (-1))) * hinv m
        have hC : ∀ (ψ : ℤ[T;T⁻¹] →+* ℤ[X] ⧸ Ideal.span {qPochhammer ℤ m})
            (a : ℤ),
            ψ (LaurentPolynomial.C a) = a := fun ψ a =>
          eq_intCast (ψ.comp LaurentPolynomial.C) a
        refine RingHom.ext fun g => ?_
        induction g using LaurentPolynomial.induction_on' with
        | add p r hp hr => rw [map_add, map_add, hp, hr]
        | C_mul_T k a =>
          obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
          · rw [show (LaurentPolynomial.T (k : ℤ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 ^ k by
              rw [LaurentPolynomial.T_pow, mul_one]]
            simp only [RingHom.comp_apply, map_mul, map_pow, h1, hC]
          · rw [show (LaurentPolynomial.T (-(k : ℤ)) : ℤ[T;T⁻¹]) =
                LaurentPolynomial.T (-1) ^ k by rw [LaurentPolynomial.T_pow, mul_neg_one]]
            simp only [RingHom.comp_apply, map_mul, map_pow, h2, hC]
      rw [← RingHom.comp_assoc, hL _ (Ideal.Quotient.factor_mk _ _)])

def laurentToPowerSeries : ℤ[T;T⁻¹] →+* ℚ⟦X⟧ :=
  LaurentPolynomial.eval₂ (Int.castRingHom _) qUnit

end ColoredJones
