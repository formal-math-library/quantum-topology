/-
Tests for the ℓ-weight of a monomial.
-/
import Canon.Lemmas.ComparisonTheorems.QCharacter.EvalPhi
import Canon.Lemmas.GarsideBaxter.Baxter.SlTwo
import Canon.Lemmas.QuantumAffine.HighestVectorMonomial
import Canon.QuantumGroup.QuantumAffineQCharacter.BorelComparison

/-!
# Tests for `m(φ(z))`

* `m ↦ m(φ(z))` is an injective group morphism for `q` not a root of unity.
* The value on a variable `Y_{i,a}`, and so, by multiplicativity, on every monomial; the value on
  `A_{i,a}`.
* Its coefficients are the eigenvalues of the `φ^+_{i,n}` in the ℓ-weight space of `m`, those of the
  `φ^-_{i,-n}` are the coefficients of the same rational function at `∞`.
* `m(φ(z))` is rational, and its constant terms are the eigenvalues of the `k_i` on vectors of the
  weight of `m`.  The series `1 - b z` is no `m(φ(z))`.
* Highest ℓ-weight vectors, and the bases of the Kirillov–Reshetikhin modules of `sl(2)`.
* At `q = 1` all monomials have the same ℓ-weight.
-/

namespace ComparisonTheorems.QCharacter.Sanity

open QuantumGroup QuantumGroup.QuantumAffine
open _root_.QuantumAffine (constUnit linearUnit coe_constUnit coe_linearUnit variableSeries
  monomialSeries monomialSeriesInfty monomialSeries_single)

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

/-- The components of `m(φ(z))` as invertible series. -/
theorem evalPhi_apply (m : I × ℂˣ →₀ ℤ) (i : I) :
    evalPhi C q m i = ((monomialSeries (qPow C q) i m).toMul : (PowerSeries ℂ)ˣ) := by
  rw [evalPhi_eq]
  rfl

/-- Property. The ℓ-weight of the monomial `1` is `1`. -/
theorem evalPhi_zero : evalPhi C q 0 = 1 := by
  funext i
  simp [evalPhi_apply]

/-- Property. `m ↦ m(φ(z))` takes products of monomials to products of ℓ-weights. -/
theorem evalPhi_add (m m' : I × ℂˣ →₀ ℤ) :
    evalPhi C q (m + m') = evalPhi C q m * evalPhi C q m' := by
  funext i
  simp [evalPhi_apply]

/-- Property. For `q` not a root of unity `m ↦ m(φ(z))` is an injective morphism from the group of
monomials to that of invertible ℓ-weights. -/
theorem exists_injective_monoidHom (hq : ¬ IsOfFinOrder q) :
    ∃ f : Multiplicative (I × ℂˣ →₀ ℤ) →* (I → (PowerSeries ℂ)ˣ),
      Function.Injective f ∧ ∀ m i, (f (.ofAdd m) i : PowerSeries ℂ) = evalPhi C q m i := by
  have h := evalPhi_apply C q
  refine ⟨MonoidHom.pi fun i => (monomialSeries (qPow C q) i).toMultiplicativeLeft, fun m m' hm =>
    Multiplicative.toAdd.injective (evalPhi_injective (C := C) hq (funext fun i => ?_)),
    fun m i => (h m i).symm⟩
  rw [h, h]
  exact congrArg Units.val (congrFun hm i)

/-- Property. The component at `i` of `Y_{i,a}(φ(z))` is `q_i (1 - a q_i⁻¹ z) / (1 - a q_i z)`. -/
theorem evalPhi_single_self (i : I) (a : ℂˣ) :
    evalPhi C q (Finsupp.single (i, a) 1) i *
        (1 - PowerSeries.C ((a : ℂ) * qPow C q i) * PowerSeries.X) =
      PowerSeries.C (qPow C q i : ℂ) *
        (1 - PowerSeries.C ((a : ℂ) * (qPow C q i : ℂ)⁻¹) * PowerSeries.X) := by
  classical
  rw [evalPhi_apply, monomialSeries_single, one_zsmul, toMul_ofMul, if_pos rfl, variableSeries,
    show (1 - PowerSeries.C ((a : ℂ) * qPow C q i) * PowerSeries.X) =
      (linearUnit (a * qPow C q i) : PowerSeries ℂ) by simp, ← Units.val_mul, inv_mul_cancel_right]
  simp

/-- Property. The component of `Y_{i,a}(φ(z))` at every other node is `1`. -/
theorem evalPhi_single_of_ne {i j : I} (h : j ≠ i) (a : ℂˣ) (n : ℤ) :
    evalPhi C q (Finsupp.single (i, a) n) j = 1 := by
  classical
  rw [evalPhi_apply, monomialSeries_single, if_neg (Ne.symm h)]
  simp

/-- Value. At the node `j` the series of `A_{i,a}` is `t (1 - a t⁻¹ z) / (1 - a t z)` with
`t = q^{d_j C_{ji}}`. -/
theorem evalPhi_aExponent [Fintype I] [DecidableEq I] (i j : I) (a : ℂˣ) :
    evalPhi C q (aExponent C q i a) j *
        (1 - PowerSeries.C ((a * q ^ ((C.d j : ℤ) * C.cartan j i) : ℂˣ) : ℂ) * PowerSeries.X) =
      PowerSeries.C ((q ^ ((C.d j : ℤ) * C.cartan j i) : ℂˣ) : ℂ) *
        (1 - PowerSeries.C ((a * (q ^ ((C.d j : ℤ) * C.cartan j i))⁻¹ : ℂˣ) : ℂ) *
          PowerSeries.X) := by
  have h := _root_.QuantumAffine.monomialSeries_rootExponent (C := fun i j => C.cartan i j)
    C.cartan_diag C.cartan_nonpos C.d q i j a
  rw [evalPhi_apply, show monomialSeries (qPow C q) j (aExponent C q i a) = _ from h, toMul_ofMul,
    _root_.QuantumAffine.shiftSeries, ← coe_linearUnit, ← coe_linearUnit, ← Units.val_mul,
    inv_mul_cancel_right, Units.val_mul, coe_constUnit]

/-- The power series `f` is the expansion at `z = 0`, and `g` the expansion in `1 / z` at `z = ∞`,
of one rational function, a quotient of polynomials of one degree that are not `0` at `0`. -/
def AreExpansions (f g : PowerSeries ℂ) : Prop :=
  ∃ P Q : Polynomial ℂ, P.natDegree = Q.natDegree ∧ P.coeff 0 ≠ 0 ∧ Q.coeff 0 ≠ 0 ∧
    f * (Q : PowerSeries ℂ) = (P : PowerSeries ℂ) ∧
      g * (Q.reverse : PowerSeries ℂ) = (P.reverse : PowerSeries ℂ)

/-- The expansions of products are products. -/
theorem AreExpansions.mul {f f' g g' : PowerSeries ℂ} (h : AreExpansions f g)
    (h' : AreExpansions f' g') : AreExpansions (f * f') (g * g') := by
  obtain ⟨P, Q, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨P', Q', h1', h2', h3', h4', h5'⟩ := h'
  have hne : ∀ {R : Polynomial ℂ}, R.coeff 0 ≠ 0 → R ≠ 0 := fun h h0 => h (by simp [h0])
  refine ⟨P * P', Q * Q', ?_, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_mul (hne h2) (hne h2'), Polynomial.natDegree_mul (hne h3) (hne h3'),
      h1, h1']
  · rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero h2 h2'
  · rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero h3 h3'
  · rw [Polynomial.coe_mul, Polynomial.coe_mul, ← h4, ← h4']; ring
  · rw [Polynomial.reverse_mul_of_domain, Polynomial.reverse_mul_of_domain, Polynomial.coe_mul,
      Polynomial.coe_mul, ← h5, ← h5']; ring

/-- The expansions of an inverse are inverse. -/
theorem AreExpansions.inv {f g : (PowerSeries ℂ)ˣ} (h : AreExpansions f g) :
    AreExpansions (f⁻¹ : (PowerSeries ℂ)ˣ) (g⁻¹ : (PowerSeries ℂ)ˣ) := by
  obtain ⟨P, Q, h1, h2, h3, h4, h5⟩ := h
  exact ⟨Q, P, h1.symm, h3, h2, by rw [← h4, Units.inv_mul_cancel_left],
    by rw [← h5, Units.inv_mul_cancel_left]⟩

/-- The polynomial `1 - b z` has degree `1` and its reverse is `z - b`. -/
theorem natDegree_and_reverse_one_sub {b : ℂ} (hb : b ≠ 0) :
    (1 - Polynomial.C b * Polynomial.X).natDegree = 1 ∧
      (1 - Polynomial.C b * Polynomial.X).reverse = Polynomial.X - Polynomial.C b := by
  have h : (1 - Polynomial.C b * Polynomial.X).natDegree = 1 := by
    rw [show 1 - Polynomial.C b * Polynomial.X = Polynomial.C (-b) * Polynomial.X +
      Polynomial.C 1 by rw [Polynomial.C_neg, Polynomial.C_1]; ring]
    exact Polynomial.natDegree_linear (neg_ne_zero.2 hb)
  refine ⟨h, ?_⟩
  ext n
  rw [Polynomial.reverse, h, Polynomial.coeff_reflect]
  rcases n with - | - | n
  · simp [show Polynomial.revAt 1 0 = 1 from rfl, Polynomial.coeff_one]
  · simp [show Polynomial.revAt 1 1 = 0 from rfl, Polynomial.coeff_one, Polynomial.coeff_X]
  · simp [Polynomial.revAt_eq_self_of_lt (show 1 < n + 2 by omega), Polynomial.coeff_one,
      Polynomial.coeff_X]

/-- The two series of a variable, for `r` and for its inverse, are expansions of one function. -/
theorem areExpansions_variableSeries (r a : ℂˣ) :
    AreExpansions (variableSeries r a : (PowerSeries ℂ)ˣ)
      (variableSeries r⁻¹ a⁻¹ : (PowerSeries ℂ)ˣ) := by
  obtain ⟨d1, e1⟩ := natDegree_and_reverse_one_sub (b := (a : ℂ) * (r : ℂ)⁻¹) (by simp)
  obtain ⟨d2, e2⟩ := natDegree_and_reverse_one_sub (b := (a : ℂ) * r) (by simp)
  refine ⟨Polynomial.C (r : ℂ) * (1 - Polynomial.C ((a : ℂ) * (r : ℂ)⁻¹) * Polynomial.X),
    1 - Polynomial.C ((a : ℂ) * r) * Polynomial.X, ?_, by simp, by simp, ?_, ?_⟩
  · rw [Polynomial.natDegree_C_mul r.ne_zero, d1, d2]
  · rw [show ((1 - Polynomial.C ((a : ℂ) * r) * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) =
      linearUnit (a * r) by simp, variableSeries, ← Units.val_mul, inv_mul_cancel_right]
    simp
  · have h1 : ((a⁻¹ * r⁻¹ : ℂˣ) : ℂ) * -((a : ℂ) * r) = -1 := by push_cast; field_simp
    have h2 : ((r⁻¹ : ℂˣ) : ℂ) * -((a : ℂ) * r) = -a := by push_cast; field_simp
    have h3 : ((a⁻¹ * r⁻¹⁻¹ : ℂˣ) : ℂ) * -(a : ℂ) = -r := by push_cast; field_simp
    have h4 : PowerSeries.C (r : ℂ) * PowerSeries.C ((a : ℂ) * (r : ℂ)⁻¹) =
        PowerSeries.C (a : ℂ) := by rw [← map_mul]; congr 1; field_simp
    have hX : ((Polynomial.X - Polynomial.C ((a : ℂ) * r) : Polynomial ℂ) : PowerSeries ℂ) =
        linearUnit (a⁻¹ * r⁻¹) * PowerSeries.C (-((a : ℂ) * r)) := by
      rw [coe_linearUnit, sub_mul, one_mul, mul_right_comm, ← map_mul, h1]
      simp only [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, map_neg, map_one]
      ring
    rw [e2, Polynomial.reverse_mul_of_domain, Polynomial.reverse_C, e1, hX, variableSeries,
      ← mul_assoc, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, coe_constUnit,
      coe_linearUnit, mul_right_comm, ← map_mul, h2, mul_sub, mul_one, mul_left_comm, ← mul_assoc,
      ← map_mul, h3]
    simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, map_neg]
    linear_combination h4

/-- Property. `m(φ(z))` at the node `i` and the series in `1 / z` of the eigenvalues of the
`φ^-_{i,-n}` in the ℓ-weight space of `m` are the expansions of one rational function at `0` and
at `∞`. -/
theorem areExpansions_evalPhi (m : I × ℂˣ →₀ ℤ) (i : I) :
    AreExpansions (evalPhi C q m i) (PowerSeries.mk (lWeightEigenvalue C q m (-1) i)) := by
  classical
  have hg : ∀ m : I × ℂˣ →₀ ℤ, PowerSeries.mk (lWeightEigenvalue C q m (-1) i) =
      ((monomialSeriesInfty (qPow C q) i m).toMul : (PowerSeries ℂ)ˣ) := fun m => by
    ext n
    rw [PowerSeries.coeff_mk, lWeightEigenvalue, if_neg (by decide)]
  have hone : AreExpansions 1 1 :=
    ⟨1, 1, rfl, by simp, by simp, by simp, by simp⟩
  have hY : ∀ x : I × ℂˣ, AreExpansions
      ((monomialSeries (qPow C q) i (Finsupp.single x 1)).toMul : (PowerSeries ℂ)ˣ)
      ((monomialSeriesInfty (qPow C q) i (Finsupp.single x 1)).toMul : (PowerSeries ℂ)ˣ) := by
    rintro ⟨j, a⟩
    rw [monomialSeriesInfty, AddMonoidHom.comp_apply, _root_.QuantumAffine.invertPoints,
      Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, monomialSeries_single,
      monomialSeries_single, one_zsmul, one_zsmul, toMul_ofMul, toMul_ofMul]
    by_cases hj : j = i
    · subst hj
      rw [if_pos rfl, if_pos rfl]
      exact areExpansions_variableSeries _ a
    · rwa [if_neg hj, if_neg hj]
  rw [hg, evalPhi_apply]
  induction m using Finsupp.induction_linear with
  | zero => simpa using hone
  | add m m' h h' => simpa [Units.val_mul] using h.mul h'
  | single x n =>
    induction n with
    | zero => simpa using hone
    | succ n h => simpa [Finsupp.single_add, Units.val_mul] using h.mul (hY x)
    | pred n h =>
      have := h.mul (hY x).inv
      simpa [sub_eq_add_neg, Finsupp.single_add, Units.val_mul] using this

/-- Property. The coefficients of `m(φ(z))` are the eigenvalues of the `φ^+_{i,n}` in the ℓ-weight
space of `m`. -/
theorem coeff_evalPhi (m : I × ℂˣ →₀ ℤ) (i : I) (n : ℕ) :
    PowerSeries.coeff n (evalPhi C q m i) = lWeightEigenvalue C q m 1 i n := by
  rw [evalPhi_apply, lWeightEigenvalue, if_pos rfl]

/-- Property. `m(φ(z))` is a rational ℓ-weight. -/
theorem isRationalLWeight_evalPhi (m : I × ℂˣ →₀ ℤ) : Borel.IsRationalLWeight (evalPhi C q m) := by
  intro i
  obtain ⟨P, Q, -, h2, h3, h4, -⟩ := areExpansions_evalPhi C q m i
  refine ⟨fun h0 => h2 ?_, P, Q, h3, h4⟩
  rw [← Polynomial.coeff_coe, ← h4, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, h0,
    zero_mul]

/-- Property. The ℓ-weight `1 - b z` of a positive prefundamental module, which is infinite
dimensional, is that of no monomial. -/
theorem evalPhi_ne_prefundamentalLWeight [DecidableEq I] (m : I × ℂˣ →₀ ℤ) (i : I) (b : ℂˣ) :
    evalPhi C q m ≠ Borel.prefundamentalLWeight i b 1 := by
  intro h
  obtain ⟨P, Q, h1, -, h3, h4, -⟩ := areExpansions_evalPhi C q m i
  obtain ⟨hl, -⟩ := natDegree_and_reverse_one_sub b.ne_zero
  have h5 : (1 - Polynomial.C (b : ℂ) * Polynomial.X) * Q = P := by
    refine Polynomial.coe_injective ℂ ?_
    rw [Polynomial.coe_mul, ← h4, h, Borel.prefundamentalLWeight, Function.update_self, if_pos rfl]
    simp
  have h6 := Polynomial.natDegree_mul (p := 1 - Polynomial.C (b : ℂ) * Polynomial.X) (q := Q)
    (fun h0 => by simp [h0] at hl) fun h0 => h3 (by simp [h0])
  rw [h5, hl] at h6
  omega

/-- Property. For `m = ∏ Y_{i,a}^{u_{i,a}}` the constant term of `m(φ(z))` at `i` is `q_i` to the
power `∑_a u_{i,a}`, the eigenvalue of `k_i` on vectors of the weight of `m`. -/
theorem constantCoeff_evalPhi [DecidableEq I] (m : I × ℂˣ →₀ ℤ) (i : I) :
    PowerSeries.constantCoeff (evalPhi C q m i) =
      ((qPow C q i ^ m.sum fun x u => if x.1 = i then u else 0 : ℂˣ) : ℂ) := by
  induction m using Finsupp.induction_linear with
  | zero => simp [evalPhi_zero]
  | add m m' h h' =>
    rw [evalPhi_add, Pi.mul_apply, map_mul, h, h',
      Finsupp.sum_add_index' (by simp) fun x u u' => by split_ifs <;> simp, zpow_add, Units.val_mul]
  | single x n =>
    obtain ⟨j, a⟩ := x
    rw [Finsupp.sum_single_index (by simp)]
    rcases eq_or_ne i j with rfl | hij
    · rw [evalPhi_apply, monomialSeries_single, toMul_zsmul, toMul_ofMul, if_pos rfl, if_pos rfl]
      change ((Units.map (PowerSeries.constantCoeff : PowerSeries ℂ →+* ℂ).toMonoidHom _ : ℂˣ) :
        ℂ) = _
      rw [map_zpow]
      congr 2
      ext
      simp [variableSeries]
    · simp [evalPhi_single_of_ne C q hij, Ne.symm hij]

section slTwo

variable (q a : ℂˣ)

/-- Three identities in commutative groups. -/
theorem commGroup_identities {G : Type*} [CommGroup G] (c x y z u v w : G) :
    y / (c * x) * (z / (c * y)) = z / (c ^ 2 * x) ∧
      c * (x * y) / (z * u) * (v * w / x) = c * v * (w * y) / (z * u) ∧
        c * (x * y) / (z * u) * (z / (v * w)) = c / v * (x * y) / (u * w) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [div_mul_div_comm, div_eq_div_iff_mul_eq_mul, pow_two]
    ac_rfl
  · rw [div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
    ac_rfl
  · rw [div_mul_div_comm, div_mul_eq_mul_div, div_div, div_eq_div_iff_mul_eq_mul]
    ac_rfl

/-- The component of a power of `Y_b` at the node of `sl(2)`, where `q_i = q`. -/
theorem evalPhi_slTwo_single (b : ℂˣ) (n : ℤ) :
    evalPhi CartanDatum.slTwo q (Finsupp.single (0, b) n) 0 =
      ((constUnit q * linearUnit (b * q⁻¹) / linearUnit (b * q)) ^ n : (PowerSeries ℂ)ˣ) := by
  rw [evalPhi_apply, monomialSeries_single, if_pos rfl, toMul_zsmul, toMul_ofMul, variableSeries,
    GarsideBaxter.Baxter.qPow_slTwo_zero, div_eq_mul_inv]

/-- The component of `A_b⁻¹ = Y_{b/q}⁻¹ Y_{b q}⁻¹` at the node of `sl(2)`. -/
theorem evalPhi_slTwo_neg_aExponent (b : ℂˣ) :
    evalPhi CartanDatum.slTwo q (-aExponent CartanDatum.slTwo q 0 b) 0 =
      (linearUnit (b * q ^ 2) / (constUnit q ^ 2 * linearUnit (b * q ^ (-2 : ℤ))) :
        (PowerSeries ℂ)ˣ) := by
  have h : aExponent CartanDatum.slTwo q 0 b =
      Finsupp.single (0, b * q⁻¹) 1 + Finsupp.single (0, b * q) 1 := by
    simp [aExponent, _root_.QuantumAffine.rootExponent, CartanDatum.slTwo, CartanDatum.typeA,
      CartanDatum.ofSymm]
  rw [h, neg_add, ← Finsupp.single_neg, ← Finsupp.single_neg, evalPhi_add, Pi.mul_apply,
    evalPhi_slTwo_single, evalPhi_slTwo_single, ← Units.val_mul, zpow_neg_one, zpow_neg_one,
    inv_mul_cancel_right, mul_inv_cancel_right, mul_assoc b, mul_assoc b, ← pow_two,
    ← pow_two, zpow_neg, zpow_ofNat, inv_pow, inv_div, inv_div,
    (commGroup_identities (constUnit q) (linearUnit (b * (q ^ 2)⁻¹)) (linearUnit b)
      (linearUnit (b * q ^ 2)) 1 1 1).1]

/-- The series of the `j`-th basis vector of the module `W_k` of `sl(2)`, as a unit. -/
theorem evalPhi_slTwo_string (k j : ℕ) :
    evalPhi CartanDatum.slTwo q
        (∑ t ∈ Finset.range k, Finsupp.single (0, a * q ^ (-(2 * t + 1 : ℤ))) 1 -
          ∑ t ∈ Finset.range j, aExponent CartanDatum.slTwo q 0 (a * q ^ (-(2 * t : ℤ)))) 0 =
      (constUnit q ^ (k - 2 * j : ℤ) * (linearUnit (a * q ^ (-(2 * k : ℤ))) *
        linearUnit (a * q ^ (2 : ℤ))) / (linearUnit (a * q ^ (2 - 2 * j : ℤ)) *
          linearUnit (a * q ^ (-(2 * j : ℤ)))) : (PowerSeries ℂ)ˣ) := by
  induction j with
  | zero =>
    rw [Finset.sum_range_zero, sub_zero]
    induction k with
    | zero => simp [evalPhi_zero, mul_comm]
    | succ k ih =>
      have h1 : a * q ^ (-(2 * k + 1 : ℤ)) * q⁻¹ = a * q ^ (-(2 * ((k + 1 : ℕ) : ℤ))) := by
        rw [mul_assoc, ← zpow_sub_one,
          show -(2 * k + 1 : ℤ) - 1 = -(2 * ((k + 1 : ℕ) : ℤ)) by push_cast; ring]
      have h2 : a * q ^ (-(2 * k + 1 : ℤ)) * q = a * q ^ (-(2 * k : ℤ)) := by
        rw [mul_assoc, ← zpow_add_one, neg_add, neg_add_cancel_right]
      rw [Finset.sum_range_succ, evalPhi_add, Pi.mul_apply, ih, evalPhi_slTwo_single,
        ← Units.val_mul, zpow_one, h1, h2, (commGroup_identities _ _ _ _ _ _ _).2.1,
        ← zpow_add_one, Nat.cast_succ, add_sub_right_comm]
  | succ j ih =>
    have h1 : a * q ^ (-(2 * j : ℤ)) * q ^ 2 = a * q ^ (2 - 2 * j : ℤ) := by
      rw [mul_assoc, ← zpow_ofNat, ← zpow_add, neg_add_eq_sub]
    have h2 : a * q ^ (-(2 * j : ℤ)) * q ^ (-2 : ℤ) = a * q ^ (-(2 * ((j + 1 : ℕ) : ℤ))) := by
      rw [mul_assoc, ← zpow_add,
        show -(2 * j : ℤ) + -2 = -(2 * ((j + 1 : ℕ) : ℤ)) by push_cast; ring]
    have h4 : constUnit q ^ (k - 2 * ((j + 1 : ℕ) : ℤ)) =
        constUnit q ^ (k - 2 * j : ℤ) / constUnit q ^ 2 := by
      rw [show (k - 2 * ((j + 1 : ℕ) : ℤ)) = (k - 2 * j : ℤ) - 2 by push_cast; ring, zpow_sub,
        zpow_ofNat, div_eq_mul_inv]
    rw [Finset.sum_range_succ, ← sub_sub, sub_eq_add_neg _ (aExponent _ _ _ _), evalPhi_add,
      Pi.mul_apply, ih, evalPhi_slTwo_neg_aExponent, ← Units.val_mul, h1, h2, h4,
      (commGroup_identities _ _ _ _ _ _ _).2.2,
      show (2 - 2 * ((j + 1 : ℕ) : ℤ)) = -(2 * j : ℤ) by push_cast; ring]

/-- Value. The Kirillov–Reshetikhin module of `sl(2)` with highest monomial
`Y_{a/q} Y_{a/q³} ⋯ Y_{a/q^{2k-1}}` has a basis whose `j`-th vector has the monomial got from it by
the `j` factors `A_a⁻¹ A_{a/q²}⁻¹ ⋯`.  On this vector `φ^+(z)` acts as
`q^{k-2j} (1 - q^{-2k} a z) (1 - q² a z)` over `(1 - q^{2-2j} a z) (1 - q^{-2j} a z)`. -/
theorem evalPhi_kirillovReshetikhin_slTwo (k j : ℕ) :
    evalPhi CartanDatum.slTwo q
        (∑ t ∈ Finset.range k, Finsupp.single (0, a * q ^ (-(2 * t + 1 : ℤ))) 1 -
          ∑ t ∈ Finset.range j, aExponent CartanDatum.slTwo q 0 (a * q ^ (-(2 * t : ℤ)))) 0 *
        ((1 - PowerSeries.C ((a * q ^ (2 - 2 * j : ℤ) : ℂˣ) : ℂ) * PowerSeries.X) *
          (1 - PowerSeries.C ((a * q ^ (-(2 * j : ℤ)) : ℂˣ) : ℂ) * PowerSeries.X)) =
      PowerSeries.C ((q ^ (k - 2 * j : ℤ) : ℂˣ) : ℂ) *
        ((1 - PowerSeries.C ((a * q ^ (-(2 * k : ℤ)) : ℂˣ) : ℂ) * PowerSeries.X) *
          (1 - PowerSeries.C ((a * q ^ (2 : ℤ) : ℂˣ) : ℂ) * PowerSeries.X)) := by
  rw [← coe_linearUnit, ← coe_linearUnit, ← coe_linearUnit, ← coe_linearUnit, ← coe_constUnit,
    evalPhi_slTwo_string, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
    div_mul_cancel, show constUnit (q ^ (k - 2 * j : ℤ)) = constUnit q ^ (k - 2 * j : ℤ) from
    map_zpow (Units.map (PowerSeries.C : ℂ →+* PowerSeries ℂ).toMonoidHom) q _]

end slTwo

/-- Property. On a highest ℓ-weight vector with the polynomials `P_i = ∏ (1 - b u)`, `b` in `μ_i`,
each `φ^+_{i,n}` acts as the coefficient of `zⁿ` in `m(φ(z))` for `m = ∏ Y_{i,b}`. -/
theorem phi_smul_of_isHighestLWeightVector {I : Type} [Fintype I] (C : CartanDatum I) (q : ℂˣ)
    (hq : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) (V : Type) [AddCommGroup V] [Module ℂ V]
    [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]
    (hc : ∀ v : V, cHalf C q 1 • v = v) (P : I → Polynomial ℂ) (μ : I → Multiset ℂˣ)
    (hP : ∀ i, P i = ((μ i).map fun b : ℂˣ => 1 - Polynomial.C (b : ℂ) * Polynomial.X).prod)
    (v : V) (hv : IsHighestLWeightVector C q V P v) (i : I) (n : ℕ) :
    phi C q 1 i n • v = PowerSeries.coeff n
      (evalPhi C q (∑ i, ((μ i).map fun b => Finsupp.single (i, b) 1).sum) i) • v := by
  have h := cartan_eq_of_isHighestLWeightVector hc hq hP hv (Sum.inl (i, n))
  simp only [loopAction, Sum.elim_inl, phiMode, _root_.QuantumAffine.monomialEigen, Units.val_one,
    one_mul] at h
  rw [evalPhi_apply]
  exact h

/-- Property. At `q = 1` all variables have the ℓ-weight `1`: that `m ↦ m(φ(z))` is injective needs
`q` not to be a root of unity. -/
theorem evalPhi_one {I : Type} (C : CartanDatum I) (m : I × ℂˣ →₀ ℤ) : evalPhi C 1 m = 1 := by
  classical
  funext i
  have h : ∀ a : ℂˣ, variableSeries 1 a = 1 := fun a => by
    rw [variableSeries, _root_.QuantumAffine.constUnit_one, inv_one, one_mul, mul_inv_cancel]
  rw [evalPhi_apply, ← m.sum_single, Finsupp.sum, map_sum, Finset.sum_eq_zero fun x _ => by
    rw [monomialSeries_single, qPow, one_pow, h, ite_self, ofMul_one, smul_zero]]
  simp

end ComparisonTheorems.QCharacter.Sanity
