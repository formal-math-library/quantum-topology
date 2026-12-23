import Canon.Published3.QuantumAffine.CartanEigenvalue
import Canon.QuantumGroup.QuantumAffineQCharacter
import Canon.Lemmas.QuantumAffine.OfModule
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExampleModules
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Tests of the eigenvalues of the generators `h_{i,r}`

* a vector on which the elements `φ^±_{i,n}` have the eigenvalues of a monomial is an eigenvector of
  every `h_{i,r}`, with the eigenvalue `hEigenvalue`;
* the eigenvalues of a product of monomials are the sums of those of the factors;
* the values for one variable and for the evaluation module of `sl(2)`.
-/

namespace Published3.HEigenvalueSanity

open QuantumGroup QuantumGroup.QuantumAffine Published3.QuantumAffine
open _root_.QuantumAffine (monomialSeries monomialSeriesInfty variableSeries invertPoints)

variable {I : Type*} (C : CartanDatum I) (q : ℂˣ)

/-- The exponents of a monomial at one node have finite support. -/
theorem finite_support (m : I × ℂˣ →₀ ℤ) (i : I) (r : ℤ) :
    (Function.support fun a : ℂˣ => (m (i, a) : ℂ) * ((a ^ r : ℂˣ) : ℂ)).Finite :=
  (m.hasFiniteSupport.preimage (Prod.mk_right_injective i).injOn).subset fun a ha h0 =>
    ha (by simp only [h0, Int.cast_zero, zero_mul])

/-- Property. The eigenvalue of a product of monomials is the sum of the eigenvalues. -/
theorem hEigenvalue_add (m n : I × ℂˣ →₀ ℤ) (i : I) (r : ℤ) :
    hEigenvalue C q (m + n) i r = hEigenvalue C q m i r + hEigenvalue C q n i r := by
  rw [hEigenvalue, hEigenvalue, hEigenvalue, ← mul_add,
    ← finsum_add_distrib (finite_support m i r) (finite_support n i r)]
  refine congrArg _ (finsum_congr fun a => ?_)
  rw [Finsupp.add_apply, Int.cast_add, add_mul]

/-- Value. The eigenvalue for a power of one variable `Y_{j,a}`: zero for `j ≠ i`, and
`e [r]_{q_i} a ^ r / r` for `Y_{i,a} ^ e`. -/
theorem hEigenvalue_single [DecidableEq I] (j i : I) (a : ℂˣ) (e r : ℤ) :
    hEigenvalue C q (Finsupp.single (j, a) e) i r =
      if j = i then qInt (qPow C q i) r / r * (e * ((a ^ r : ℂˣ) : ℂ)) else 0 := by
  classical
  rw [hEigenvalue]
  split_ifs with h
  · subst h
    rw [finsum_eq_single _ a fun b hb => by
      rw [Finsupp.single_apply, if_neg fun h => hb (congrArg Prod.snd h).symm, Int.cast_zero,
        zero_mul], Finsupp.single_eq_same]
  · rw [finsum_eq_zero_of_forall_eq_zero fun b => by
      rw [Finsupp.single_apply, if_neg fun h' => h (congrArg Prod.fst h'), Int.cast_zero, zero_mul],
      mul_zero]

/-- The logarithmic derivative of a unit power series. -/
noncomputable def logDerivative : Additive (PowerSeries ℂ)ˣ →+ PowerSeries ℂ where
  toFun U := PowerSeries.derivative ℂ (U.toMul : PowerSeries ℂ) *
    ((U.toMul⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)
  map_zero' := by simp
  map_add' U V := by
    have hU : (U.toMul : PowerSeries ℂ) * ((U.toMul⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 1 :=
      U.toMul.mul_inv
    have hV : (V.toMul : PowerSeries ℂ) * ((V.toMul⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 1 :=
      V.toMul.mul_inv
    rw [toMul_add, Units.val_mul, Derivation.leibniz, mul_inv, Units.val_mul, smul_eq_mul,
      smul_eq_mul]
    linear_combination (PowerSeries.derivative ℂ (V.toMul : PowerSeries ℂ) *
      ((V.toMul⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) * hU +
      (PowerSeries.derivative ℂ (U.toMul : PowerSeries ℂ) *
      ((U.toMul⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) * hV

/-- The logarithmic derivative of `1 - a X`. -/
theorem logDerivative_linearUnit (a : ℂˣ) (n : ℕ) :
    PowerSeries.coeff n (logDerivative (Additive.ofMul (_root_.QuantumAffine.linearUnit a))) =
      -(a : ℂ) ^ (n + 1) := by
  have h : logDerivative (Additive.ofMul (_root_.QuantumAffine.linearUnit a)) =
      PowerSeries.mk fun n => -(a : ℂ) ^ (n + 1) := by
    show PowerSeries.derivative ℂ (_root_.QuantumAffine.linearUnit a : PowerSeries ℂ) *
      (((_root_.QuantumAffine.linearUnit a)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = _
    rw [Units.mul_inv_eq_iff_eq_mul, _root_.QuantumAffine.coe_linearUnit]
    ext n
    rw [mul_sub, mul_one, mul_left_comm, PowerSeries.coeff_derivative]
    rcases n with - | n
    · simp [PowerSeries.coeff_one]
    · rw [map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      simp [PowerSeries.coeff_X, PowerSeries.coeff_one, pow_succ]
      ring
  rw [h, PowerSeries.coeff_mk]

/-- The logarithmic derivative of the eigenvalue series of a monomial at a node. -/
theorem coeff_logDerivative_monomialSeries (r : I → ℂˣ) (i : I) (m : I × ℂˣ →₀ ℤ) (n : ℕ) :
    PowerSeries.coeff n (logDerivative (monomialSeries r i m)) =
      ((r i : ℂ) ^ (n + 1) - (r i : ℂ)⁻¹ ^ (n + 1)) *
        ∑ᶠ a : ℂˣ, (m (i, a) : ℂ) * ((a ^ ((n + 1 : ℕ) : ℤ) : ℂˣ) : ℂ) := by
  classical
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m m' hm hm' =>
    rw [map_add, map_add, map_add, hm, hm', ← mul_add,
      ← finsum_add_distrib (finite_support m i _) (finite_support m' i _)]
    refine congrArg _ (finsum_congr fun a => ?_)
    rw [Finsupp.add_apply, Int.cast_add, add_mul]
  | single x e =>
    obtain ⟨j, a⟩ := x
    rw [_root_.QuantumAffine.monomialSeries_single, map_zsmul]
    by_cases h : j = i
    · subst h
      rw [if_pos rfl, finsum_eq_single _ a fun b hb => by
        rw [Finsupp.single_apply, if_neg fun h => hb (congrArg Prod.snd h).symm, Int.cast_zero,
          zero_mul], Finsupp.single_eq_same]
      have hc : logDerivative (Additive.ofMul (_root_.QuantumAffine.constUnit (r j))) = 0 := by
        show PowerSeries.derivative ℂ (PowerSeries.C (r j : ℂ)) * _ = 0
        rw [PowerSeries.derivative_C, zero_mul]
      have hs : logDerivative (Additive.ofMul (variableSeries (r j) a)) =
          logDerivative (Additive.ofMul (_root_.QuantumAffine.linearUnit (a * (r j)⁻¹))) -
            logDerivative (Additive.ofMul (_root_.QuantumAffine.linearUnit (a * r j))) := by
        rw [variableSeries, ofMul_mul, ofMul_mul, ofMul_inv, map_add, map_add, map_neg, hc,
          zero_add, sub_eq_add_neg]
      rw [map_zsmul, hs, map_sub, logDerivative_linearUnit, logDerivative_linearUnit, zsmul_eq_mul,
        zpow_natCast, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_inv_eq_inv_val, mul_pow, mul_pow]
      ring
    · rw [if_neg h, finsum_eq_zero_of_forall_eq_zero fun b => by
        rw [Finsupp.single_apply, if_neg fun h' => h (congrArg Prod.fst h'), Int.cast_zero,
          zero_mul]]
      simp

/-- Inverting the points of a monomial at a node. -/
theorem finsum_invertPoints (m : I × ℂˣ →₀ ℤ) (i : I) (n : ℕ) :
    ∑ᶠ a : ℂˣ, (invertPoints m (i, a) : ℂ) * ((a ^ (n : ℤ) : ℂˣ) : ℂ) =
      ∑ᶠ a : ℂˣ, (m (i, a) : ℂ) * ((a ^ (-(n : ℤ)) : ℂˣ) : ℂ) := by
  refine (finsum_comp_equiv (Equiv.inv ℂˣ)).symm.trans (finsum_congr fun a => ?_)
  have hinj : Function.Injective fun x : I × ℂˣ => (x.1, x.2⁻¹) := fun x y h =>
    Prod.ext (Prod.ext_iff.1 h).1 (inv_injective (Prod.ext_iff.1 h).2)
  have h : invertPoints m (i, a⁻¹) = m (i, a) := Finsupp.mapDomain_apply hinj m (i, a)
  rw [Equiv.inv_apply, h, zpow_neg, inv_zpow]

/-- The eigenvalues of the `φ^s_{i,s n}` satisfy the recursion of the exponential of the numbers
`s (q_i - q_i⁻¹) hEigenvalue`. -/
theorem lWeightEigenvalue_succ (m : I × ℂˣ →₀ ℤ) (s : ℤˣ) (i : I) (n : ℕ) :
    ((n : ℂ) + 1) * lWeightEigenvalue C q m s i (n + 1) = ∑ t ∈ Finset.range (n + 1),
      (((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹) * (t + 1 : ℕ)) *
        hEigenvalue C q m i ((s : ℤ) * (t + 1 : ℕ)) * lWeightEigenvalue C q m s i (n - t) := by
  set U : Additive (PowerSeries ℂ)ˣ := if s = 1 then monomialSeries (qPow C q) i m
    else monomialSeriesInfty (qPow C q) i m with hU
  have hL : ∀ t : ℕ, PowerSeries.coeff t (logDerivative U) =
      (((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹) * (t + 1 : ℕ)) *
        hEigenvalue C q m i ((s : ℤ) * (t + 1 : ℕ)) := by
    intro t
    have hq := sub_inv_mul_qInt (qPow C q i) ((t + 1 : ℕ) : ℤ)
    rw [Units.val_inv_eq_inv_val, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val] at hq
    have ht : ((t + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 t.succ_ne_zero
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [hU, if_pos rfl, coeff_logDerivative_monomialSeries, hEigenvalue, Units.val_one, one_mul,
        Int.cast_one, one_mul, inv_pow, ← hq, Int.cast_natCast]
      field_simp
    · rw [hU, if_neg (by decide), monomialSeriesInfty, AddMonoidHom.comp_apply,
        coeff_logDerivative_monomialSeries, finsum_invertPoints, hEigenvalue, Units.val_neg,
        Units.val_one, neg_one_mul, qInt_neg, Units.val_inv_eq_inv_val, inv_inv, inv_pow]
      rw [← neg_sub, ← hq, Int.cast_neg, Int.cast_neg, Int.cast_one, Int.cast_natCast]
      field_simp
  have hder : PowerSeries.derivative ℂ (U.toMul : PowerSeries ℂ) =
      logDerivative U * (U.toMul : PowerSeries ℂ) :=
    (Units.inv_mul_cancel_right _ U.toMul).symm
  have h := congrArg (PowerSeries.coeff n) hder
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [mul_comm]
  refine h.trans (Finset.sum_congr rfl fun t _ => ?_)
  rw [hL]
  rfl

/-- Property. A vector on which the elements `φ^s_{i,s n}` have the eigenvalues of a monomial `m`
is an eigenvector of `h_{i,r}`, with the eigenvalue `hEigenvalue C q m i r`. -/
theorem h_smul {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumGroup.QuantumAffine C q) V]
    [IsScalarTower ℂ (QuantumGroup.QuantumAffine C q) V] (hc : ∀ v : V, cHalf C q 1 • v = v) {i : I}
    (hq : (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) {m : I × ℂˣ →₀ ℤ} {v : V}
    (hv : ∀ (s : ℤˣ) (n : ℕ), phi C q s i ((s : ℤ) * n) • v = lWeightEigenvalue C q m s i n • v)
    (r : {r : ℤ // r ≠ 0}) : h C q i r • v = hEigenvalue C q m i r • v := by
  have key : ∀ (s : ℤˣ) (n : ℕ), imagMode C q V i ((s : ℤ) * (n + 1 : ℕ)) v =
      hEigenvalue C q m i ((s : ℤ) * (n + 1 : ℕ)) • v := by
    intro s n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hphi : ∀ n, phiMode C q V s i n v = lWeightEigenvalue C q m s i n • v := hv s
      have h1 := LinearMap.congr_fun (natCast_smul_phiMode (V := V) hc s i (n + 1)) v
      rw [LinearMap.smul_apply, hphi, smul_smul, Nat.cast_add_one, lWeightEigenvalue_succ,
        Finset.sum_smul, LinearMap.sum_apply, Finset.sum_range_succ, Finset.sum_range_succ] at h1
      have h2 : ∀ t ∈ Finset.range n, ((((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹) *
          (t + 1 : ℕ)) • (imagMode C q V i ((s : ℤ) * (t + 1 : ℕ)) *
            phiMode C q V s i (n + 1 - 1 - t))) v =
          ((((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹) * (t + 1 : ℕ)) *
            hEigenvalue C q m i ((s : ℤ) * (t + 1 : ℕ)) *
              lWeightEigenvalue C q m s i (n - t)) • v := by
        intro t ht
        rw [LinearMap.smul_apply, Module.End.mul_apply, hphi, map_smul,
          ih t (Finset.mem_range.1 ht), smul_smul, smul_smul, Nat.add_sub_cancel, mul_right_comm]
      rw [Finset.sum_congr rfl h2, add_right_inj, LinearMap.smul_apply, Module.End.mul_apply, hphi,
        map_smul, Nat.add_sub_cancel, Nat.sub_self, smul_smul, mul_right_comm, mul_smul] at h1
      have h0 : lWeightEigenvalue C q m s i 0 ≠ 0 := by
        rw [lWeightEigenvalue, PowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact (PowerSeries.isUnit_constantCoeff _ (Units.isUnit _)).ne_zero
      refine (smul_right_injective V (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ hq) ?_) h0) h1).symm
      · exact Int.cast_ne_zero.2 s.ne_zero
      · exact Nat.cast_ne_zero.2 n.succ_ne_zero
  obtain ⟨r, hr⟩ := r
  obtain ⟨s, n, rfl⟩ : ∃ (s : ℤˣ) (n : ℕ), r = (s : ℤ) * (n + 1 : ℕ) := by
    rcases lt_or_gt_of_ne hr with h | h
    · exact ⟨-1, (-r).toNat - 1, by push_cast; omega⟩
    · exact ⟨1, r.toNat - 1, by push_cast; omega⟩
  have h1 := key s n
  rwa [imagMode, dif_neg hr] at h1

/-- Value. In the two-dimensional evaluation module of `sl(2)` at `a`, whose highest weight is the
monomial `Y_{a v⁻¹}`, `v = q ^ d`, the generator `h_r` multiplies the highest weight vector by
`hEigenvalue`, which is `[r]_v (a v⁻¹) ^ r / r`. -/
theorem eval_h_smul (C : CartanDatum (Fin 1)) (a : ℂˣ)
    (hv : (qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ) ≠ 0) (r : {r : ℤ // r ≠ 0}) :
    h C q 0 r • RepModule.of (evalEnd C q a hv) ![1, 0] =
        hEigenvalue C q (Finsupp.single (0, a * (qPow C q 0)⁻¹) 1) 0 r •
          RepModule.of (evalEnd C q a hv) ![1, 0] ∧
      hEigenvalue C q (Finsupp.single (0, a * (qPow C q 0)⁻¹) 1) 0 r =
        qInt (qPow C q 0) r / r * ((a : ℂ) / qPow C q 0) ^ (r : ℤ) := by
  have h1 : hEigenvalue C q (Finsupp.single (0, a * (qPow C q 0)⁻¹) 1) 0 r =
      qInt (qPow C q 0) r / r * ((a : ℂ) / qPow C q 0) ^ (r : ℤ) := by
    rw [hEigenvalue_single, if_pos rfl, Int.cast_one, one_mul, Units.val_zpow_eq_zpow_val,
      Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv (a : ℂ)]
  refine ⟨?_, h1⟩
  rw [h1, RepModule.smul_of, ← map_smul]
  congr 1
  funext j
  fin_cases j
  · simp [evalEnd_apply, evalRep, h, freeH, evalGen, Matrix.smul_mulVec, Matrix.mulVec_diagonal,
      div_zpow]
    ring
  · simp [evalEnd_apply, evalRep, h, freeH, evalGen, Matrix.smul_mulVec, Matrix.mulVec_diagonal]

end Published3.HEigenvalueSanity
