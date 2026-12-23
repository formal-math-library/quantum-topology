/-
Tests for q-characters.
-/
import Canon.Lemmas.QuantumAffine.CharacterPushforward
import Canon.Lemmas.QuantumAffine.HighestVectorMonomial
import Canon.Lemmas.QuantumAffine.LWeightSpace
import Canon.Lemmas.QuantumAffine.TensorCharacter
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalJet
import Canon.Lemmas.QuantumGroup.QuantumAffine.Trivial
import Canon.Lemmas.QuantumGroup.QuantumAffine.UnboundedJordan
import Canon.QuantumGroup.QuantumAffineQCharacter
import Canon.QuantumGroup.QuantumAffineModule.Sanity
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.PowerSeries.Derivative
import Canon.QuantumGroup.QuantumAffineQCharacter.Witnesses.FermionFock

/-!
# Tests for q-characters

The eigenvalues of one variable and of its inverse, those of any monomial through their
logarithmic derivative, the monomials `A_{i,a}` in small rank, dominant monomials, and the
q-characters of the trivial module (`1`) and of the evaluation module of quantum affine `sl(2)`
(`Y_{a/v} + Y_{a v}⁻¹`).  For finite-dimensional type 1 modules the q-character has the
dimensions of the ℓ-weight spaces as coefficients, is additive and multiplicative, and maps to the
character.
-/

namespace QuantumGroup

namespace QuantumAffineQCharacterSanity

open QuantumGroup.QuantumAffine

/-- The coefficients of `r (1 - a u / r) / (1 - a u r)`. -/
theorem coeff_variableSeries (r a : ℂˣ) (n : ℕ) :
    PowerSeries.coeff n (_root_.QuantumAffine.variableSeries r a : PowerSeries ℂ) =
      if n = 0 then (r : ℂ) else ((r : ℂ) - (r : ℂ)⁻¹) * ((a : ℂ) * r) ^ n := by
  set F : PowerSeries ℂ := PowerSeries.mk fun n =>
    if n = 0 then (r : ℂ) else ((r : ℂ) - (r : ℂ)⁻¹) * ((a : ℂ) * r) ^ n
  suffices h : (_root_.QuantumAffine.variableSeries r a : PowerSeries ℂ) = F by
    rw [h, PowerSeries.coeff_mk]
  rw [_root_.QuantumAffine.variableSeries, Units.val_mul, Units.mul_inv_eq_iff_eq_mul,
    Units.val_mul, _root_.QuantumAffine.coe_constUnit, _root_.QuantumAffine.coe_linearUnit,
    _root_.QuantumAffine.coe_linearUnit]
  ext m
  rcases m with _ | m
  · simp [F]
  · rw [mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, map_sub, map_sub,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_mul_X]
    rcases m with _ | m
    · simp [F]
      field_simp
      ring
    · simp only [PowerSeries.coeff_mul_C, ← map_mul]
      simp [F]
      field_simp
      ring

/-- Inverting `r` inverts the series of a variable. -/
theorem variableSeries_inv (r a : ℂˣ) :
    _root_.QuantumAffine.variableSeries r⁻¹ a = (_root_.QuantumAffine.variableSeries r a)⁻¹ := by
  simp only [_root_.QuantumAffine.variableSeries, _root_.QuantumAffine.constUnit_inv, inv_inv,
    mul_inv]
  rw [mul_assoc, mul_assoc, mul_comm (_root_.QuantumAffine.linearUnit (a * r⁻¹))⁻¹]

section Eigenvalue

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

/-- Value. The empty monomial has the eigenvalues of the trivial module. -/
theorem lWeightEigenvalue_zero (s : ℤˣ) (i : I) (n : ℕ) :
    lWeightEigenvalue C q 0 s i n = if n = 0 then 1 else 0 := by
  rw [lWeightEigenvalue]
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [PowerSeries.coeff_one]

/-- Value. At its node a variable has eigenvalues `q_i` and `(q_i - q_i⁻¹) (a q_i)ⁿ` at zero and
the same for the inverses at infinity. -/
theorem lWeightEigenvalue_single (s : ℤˣ) (i : I) (a : ℂˣ) (n : ℕ) :
    lWeightEigenvalue C q (Finsupp.single (i, a) 1) s i n =
      if n = 0 then ((qPow C q i ^ (s : ℤ) : ℂˣ) : ℂ)
      else (((qPow C q i ^ (s : ℤ) : ℂˣ) : ℂ) - ((qPow C q i ^ (-(s : ℤ)) : ℂˣ) : ℂ)) *
        (((a * qPow C q i) ^ (s : ℤ) : ℂˣ) : ℂ) ^ n := by
  classical
  rw [lWeightEigenvalue]
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [if_pos rfl, _root_.QuantumAffine.monomialSeries_single, one_zsmul, toMul_ofMul, if_pos rfl,
      coeff_variableSeries]
    simp
  · rw [if_neg (by decide), _root_.QuantumAffine.monomialSeriesInfty, AddMonoidHom.comp_apply,
      show _root_.QuantumAffine.invertPoints (Finsupp.single (i, a) (1 : ℤ)) =
        Finsupp.single (i, a⁻¹) 1 from Finsupp.mapDomain_single,
      _root_.QuantumAffine.monomialSeries_single, one_zsmul, toMul_ofMul, if_pos rfl,
      coeff_variableSeries]
    simp [mul_comm]

/-- Value. The inverse of a variable inverts `q_i`. -/
theorem lWeightEigenvalue_single_neg (s : ℤˣ) (i : I) (a : ℂˣ) (n : ℕ) :
    lWeightEigenvalue C q (Finsupp.single (i, a) (-1)) s i n =
      if n = 0 then ((qPow C q i ^ (-(s : ℤ)) : ℂˣ) : ℂ)
      else (((qPow C q i ^ (-(s : ℤ)) : ℂˣ) : ℂ) - ((qPow C q i ^ (s : ℤ) : ℂˣ) : ℂ)) *
        (((a * (qPow C q i)⁻¹) ^ (s : ℤ) : ℂˣ) : ℂ) ^ n := by
  classical
  rw [lWeightEigenvalue]
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [if_pos rfl, _root_.QuantumAffine.monomialSeries_single, neg_one_zsmul, toMul_neg,
      toMul_ofMul, if_pos rfl, ← variableSeries_inv, coeff_variableSeries]
    simp
  · rw [if_neg (by decide), _root_.QuantumAffine.monomialSeriesInfty, AddMonoidHom.comp_apply,
      show _root_.QuantumAffine.invertPoints (Finsupp.single (i, a) (-1 : ℤ)) =
        Finsupp.single (i, a⁻¹) (-1) from Finsupp.mapDomain_single,
      _root_.QuantumAffine.monomialSeries_single, neg_one_zsmul, toMul_neg, toMul_ofMul,
      if_pos rfl, ← variableSeries_inv, coeff_variableSeries]
    simp [mul_comm]

/-- Value. At another node a variable has the eigenvalues of the trivial module. -/
theorem lWeightEigenvalue_single_of_ne {i j : I} (h : j ≠ i) (a : ℂˣ) (n : ℕ) :
    lWeightEigenvalue C q (Finsupp.single (j, a) 1) 1 i n = if n = 0 then 1 else 0 := by
  classical
  rw [lWeightEigenvalue, if_pos rfl, _root_.QuantumAffine.monomialSeries_single, one_zsmul,
    toMul_ofMul, if_neg h]
  simp [PowerSeries.coeff_one]

/-- Value. The string of `W_r(a)`, `Y_{i,a q_i^{1-r}} ⋯ Y_{i,a q_i^{r-1}}`, has at zero the
eigenvalues of `q_i^r (1 - a q_i^{-r} u) / (1 - a q_i^r u)`: the inner factors cancel. -/
theorem lWeightEigenvalue_string (i : I) (a : ℂˣ) (r n : ℕ) :
    lWeightEigenvalue C q
        (∑ k ∈ Finset.range r, Finsupp.single (i, a * qPow C q i ^ (2 * (k : ℤ) + 1 - r)) 1) 1 i n =
      if n = 0 then ((qPow C q i ^ r : ℂˣ) : ℂ)
      else (((qPow C q i ^ r : ℂˣ) : ℂ) - ((qPow C q i ^ r : ℂˣ) : ℂ)⁻¹) *
        ((a : ℂ) * ((qPow C q i ^ r : ℂˣ) : ℂ)) ^ n := by
  classical
  rw [lWeightEigenvalue, if_pos rfl, map_sum, toMul_sum, Finset.prod_congr rfl fun k _ => by
      rw [_root_.QuantumAffine.monomialSeries_single, one_zsmul, toMul_ofMul, if_pos rfl]]
  dsimp only
  rw [_root_.QuantumAffine.prod_variableSeries_string]
  exact coeff_variableSeries _ a n

/-- Value. The string of `W_r(a)` at infinity: the same with `q_i` and `a` inverted. -/
theorem lWeightEigenvalue_string_infty (i : I) (a : ℂˣ) (r n : ℕ) :
    lWeightEigenvalue C q
        (∑ k ∈ Finset.range r, Finsupp.single (i, a * qPow C q i ^ (2 * (k : ℤ) + 1 - r)) 1)
          (-1) i n =
      if n = 0 then (((qPow C q i)⁻¹ ^ r : ℂˣ) : ℂ)
      else ((((qPow C q i)⁻¹ ^ r : ℂˣ) : ℂ) - (((qPow C q i)⁻¹ ^ r : ℂˣ) : ℂ)⁻¹) *
        (((a⁻¹ : ℂˣ) : ℂ) * (((qPow C q i)⁻¹ ^ r : ℂˣ) : ℂ)) ^ n := by
  classical
  rw [lWeightEigenvalue, if_neg (by decide), map_sum, toMul_sum, Finset.prod_congr rfl fun k _ => by
      rw [_root_.QuantumAffine.monomialSeriesInfty, AddMonoidHom.comp_apply,
        show _root_.QuantumAffine.invertPoints (Finsupp.single
            (i, a * qPow C q i ^ (2 * (k : ℤ) + 1 - r)) (1 : ℤ)) =
          Finsupp.single (i, (a * qPow C q i ^ (2 * (k : ℤ) + 1 - r))⁻¹) 1 from
          Finsupp.mapDomain_single,
        _root_.QuantumAffine.monomialSeries_single, one_zsmul, toMul_ofMul, if_pos rfl,
        mul_inv, ← inv_zpow]]
  dsimp only
  rw [_root_.QuantumAffine.prod_variableSeries_string]
  exact coeff_variableSeries _ a⁻¹ n

/-- Property. Translating every point of a monomial by `z`, as in a spectral shift of a module,
multiplies the eigenvalue of `φ^±_{i,±n}` by `z^{±n}`. -/
theorem lWeightEigenvalue_translate (m : I × ℂˣ →₀ ℤ) (z : ℂˣ) (s : ℤˣ) (i : I) (n : ℕ) :
    lWeightEigenvalue C q (Finsupp.mapDomain (fun x : I × ℂˣ => (x.1, z * x.2)) m) s i n =
      ((z ^ (s : ℤ) : ℂˣ) : ℂ) ^ n * lWeightEigenvalue C q m s i n := by
  classical
  have hvar : ∀ r b w : ℂˣ, (_root_.QuantumAffine.variableSeries r (w * b) : PowerSeries ℂ) =
      PowerSeries.rescale (w : ℂ) (_root_.QuantumAffine.variableSeries r b : PowerSeries ℂ) := by
    intro r b w
    refine PowerSeries.ext fun k => ?_
    rw [PowerSeries.coeff_rescale, coeff_variableSeries, coeff_variableSeries]
    rcases k with _ | k
    · simp
    · simp [mul_pow]
      ring
  have key : ∀ (r : I → ℂˣ) (w : ℂˣ) (m : I × ℂˣ →₀ ℤ),
      (((_root_.QuantumAffine.monomialSeries r i
          (Finsupp.mapDomain (fun x : I × ℂˣ => (x.1, w * x.2)) m)).toMul : (PowerSeries ℂ)ˣ) :
            PowerSeries ℂ) =
        PowerSeries.rescale (w : ℂ)
          ((_root_.QuantumAffine.monomialSeries r i m).toMul : (PowerSeries ℂ)ˣ) := by
    intro r w m
    refine congrArg Units.val (?_ : _ = Units.map (PowerSeries.rescale (w : ℂ)).toMonoidHom
      (_root_.QuantumAffine.monomialSeries r i m).toMul)
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [Finsupp.mapDomain_add, map_add, toMul_add, map_mul, hf, hg]
    | single x e =>
      rw [Finsupp.mapDomain_single, _root_.QuantumAffine.monomialSeries_single,
        _root_.QuantumAffine.monomialSeries_single, toMul_zsmul, toMul_zsmul, map_zpow]
      congr 1
      split
      · exact Units.ext (hvar _ _ _)
      · simp
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp only [lWeightEigenvalue, if_true]
    rw [key, PowerSeries.coeff_rescale]
    simp
  · simp only [lWeightEigenvalue, if_neg (by decide : ¬ ((-1 : ℤˣ) = 1)),
      _root_.QuantumAffine.monomialSeriesInfty, AddMonoidHom.comp_apply]
    rw [show _root_.QuantumAffine.invertPoints
        (Finsupp.mapDomain (fun x : I × ℂˣ => (x.1, z * x.2)) m) =
      Finsupp.mapDomain (fun x : I × ℂˣ => (x.1, z⁻¹ * x.2))
        (_root_.QuantumAffine.invertPoints m) by
        rw [_root_.QuantumAffine.invertPoints, Finsupp.mapDomain.addMonoidHom_apply,
          Finsupp.mapDomain.addMonoidHom_apply, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
        exact Finsupp.mapDomain_congr fun x _ => by simp [mul_inv, mul_comm],
      key, PowerSeries.coeff_rescale]
    simp

/-- The eigenvalues of all modes at zero determine the monomial. -/
theorem eq_of_lWeightEigenvalue {q : ℂˣ} (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
    {m m' : I × ℂˣ →₀ ℤ}
    (h : ∀ i n, lWeightEigenvalue C q m 1 i n = lWeightEigenvalue C q m' 1 i n) : m = m' :=
  _root_.QuantumAffine.monomialSeries_injective hq fun j =>
    Additive.toMul.injective (Units.ext (PowerSeries.ext fun n => by
      simpa [lWeightEigenvalue] using h j n))

end Eigenvalue

section GeneralMonomial

open Finsupp (mapDomain)

/-- The logarithmic derivative of an invertible power series. -/
noncomputable def logDeriv : Additive (PowerSeries ℂ)ˣ →+ PowerSeries ℂ where
  toFun u := ((u.toMul⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) *
    PowerSeries.derivative ℂ (u.toMul : PowerSeries ℂ)
  map_zero' := by simp
  map_add' u v := by
    simp only [toMul_add, mul_inv, Units.val_mul, Derivation.leibniz, smul_eq_mul]
    linear_combination
      ((v.toMul⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) *
          PowerSeries.derivative ℂ (v.toMul : PowerSeries ℂ) * u.toMul.inv_mul +
        ((u.toMul⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) *
          PowerSeries.derivative ℂ (u.toMul : PowerSeries ℂ) * v.toMul.inv_mul

/-- An invertible series with logarithmic derivative `G` solves `F' = F G`. -/
theorem derivative_eq_mul_logDeriv (u : Additive (PowerSeries ℂ)ˣ) :
    PowerSeries.derivative ℂ (u.toMul : PowerSeries ℂ) = u.toMul * logDeriv u := by
  simp [logDeriv]

/-- The logarithmic derivative of `1 - b u` is `-∑ b^(k+1) u^k`. -/
theorem logDeriv_linearUnit (b : ℂˣ) :
    logDeriv (Additive.ofMul (_root_.QuantumAffine.linearUnit b)) =
      PowerSeries.mk fun k => -(b : ℂ) ^ (k + 1) := by
  simp only [logDeriv, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul,
      Units.inv_mul_eq_iff_eq_mul,
    _root_.QuantumAffine.coe_linearUnit]
  refine PowerSeries.ext fun k => ?_
  rw [PowerSeries.coeff_derivative, sub_mul, one_mul, mul_assoc, map_sub, map_sub,
    PowerSeries.coeff_one, if_neg k.succ_ne_zero, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  rcases k with _ | k
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_X, if_neg (by omega)]
    ring

/-- The series of a monomial at node `j`: its constant term and its logarithmic derivative. -/
theorem monomialSeries_logDeriv {I : Type} [DecidableEq I] (r : I → ℂˣ) (j : I)
    (m : I × ℂˣ →₀ ℤ) :
    PowerSeries.constantCoeff ((_root_.QuantumAffine.monomialSeries r j m).toMul : PowerSeries ℂ) =
        ((r j ^ mapDomain Prod.fst m j : ℂˣ) : ℂ) ∧
      logDeriv (_root_.QuantumAffine.monomialSeries r j m) = PowerSeries.mk fun k =>
        m.sum fun x e => if x.1 = j then
          (e : ℂ) * ((((x.2 * r j) ^ (k + 1) : ℂˣ) : ℂ) - (((x.2 * (r j)⁻¹) ^ (k + 1) : ℂˣ) : ℂ))
        else 0 := by
  induction m using Finsupp.induction_linear with
  | zero => exact ⟨by simp, PowerSeries.ext fun k => by simp⟩
  | add f g hf hg =>
    refine ⟨?_, ?_⟩
    · rw [map_add, toMul_add, Units.val_mul, map_mul, hf.1, hg.1, Finsupp.mapDomain_add,
        Finsupp.add_apply, zpow_add, Units.val_mul]
    · rw [map_add, map_add, hf.2, hg.2]
      refine PowerSeries.ext fun k => ?_
      rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        Finsupp.sum_add_index' (fun x => by simp) fun x e e' => ?_]
      split <;> simp [add_mul]
  | single x e =>
    rw [_root_.QuantumAffine.monomialSeries_single, Finsupp.mapDomain_single]
    by_cases hx : x.1 = j
    · subst hx
      rw [if_pos rfl, Finsupp.single_eq_same, toMul_zsmul, toMul_ofMul, map_zsmul]
      constructor
      · have hu : Units.map (PowerSeries.constantCoeff (R := ℂ)).toMonoidHom
            (_root_.QuantumAffine.variableSeries (r x.1) x.2) = r x.1 := Units.ext (by
          simp [_root_.QuantumAffine.variableSeries])
        have h := congrArg (fun u : ℂˣ => ((u ^ e : ℂˣ) : ℂ)) hu
        simpa [← map_zpow] using h
      · refine PowerSeries.ext fun k => ?_
        rw [map_zsmul (PowerSeries.coeff k)]
        simp only [_root_.QuantumAffine.variableSeries, ofMul_mul, ofMul_inv, map_add, map_neg,
          logDeriv_linearUnit]
        simp [logDeriv, zsmul_eq_mul]
        ring
    · rw [if_neg hx, Finsupp.single_eq_of_ne (Ne.symm hx), ofMul_one, smul_zero]
      exact ⟨by simp, PowerSeries.ext fun k => by simp [hx]⟩

variable {I : Type} [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- Value. For any monomial the eigenvalue series starts with `q_i` to the power of its weight at
`i` and has the logarithmic derivative `∑ (q_i^n - q_i^{-n}) (∑ a^n - ∑ b^n) u^{n-1}` at zero, and
the same with `q_i`, `a`, `b` inverted at infinity: the source's eigenvalues of the `h_{i,n}`. -/
theorem lWeightEigenvalue_logDeriv (m : I × ℂˣ →₀ ℤ) (s : ℤˣ) (i : I) :
    lWeightEigenvalue C q m s i 0 =
        ((qPow C q i ^ ((s : ℤ) * mapDomain Prod.fst m i) : ℂˣ) : ℂ) ∧
      PowerSeries.derivative ℂ (PowerSeries.mk (lWeightEigenvalue C q m s i)) =
        PowerSeries.mk (lWeightEigenvalue C q m s i) * PowerSeries.mk fun k =>
          (((qPow C q i ^ ((s : ℤ) * (k + 1)) : ℂˣ) : ℂ) -
              ((qPow C q i ^ (-((s : ℤ) * (k + 1))) : ℂˣ) : ℂ)) *
            m.sum fun x e =>
              if x.1 = i then (e : ℂ) * ((x.2 ^ ((s : ℤ) * (k + 1)) : ℂˣ) : ℂ) else 0 := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · obtain ⟨h0, hl⟩ := monomialSeries_logDeriv (qPow C q) i m
    have hF : PowerSeries.mk (lWeightEigenvalue C q m 1 i) =
        ((_root_.QuantumAffine.monomialSeries (qPow C q) i m).toMul : PowerSeries ℂ) :=
      PowerSeries.ext fun n => by rw [PowerSeries.coeff_mk, lWeightEigenvalue, if_pos rfl]
    refine ⟨?_, ?_⟩
    · rw [lWeightEigenvalue, if_pos rfl, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
      simp
    · rw [hF, derivative_eq_mul_logDeriv, hl]
      congr 1
      refine PowerSeries.ext fun k => ?_
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, Finsupp.mul_sum]
      refine Finsupp.sum_congr fun x _ => ?_
      rw [show ((1 : ℤˣ) : ℤ) * ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by simp, zpow_neg, zpow_natCast,
        zpow_natCast]
      split
      · simp only [mul_pow, inv_pow, Units.val_mul, Units.val_inv_eq_inv_val,
          Units.val_pow_eq_pow_val]
        ring
      · simp
  · obtain ⟨h0, hl⟩ := monomialSeries_logDeriv (fun j => (qPow C q j)⁻¹) i
      (_root_.QuantumAffine.invertPoints m)
    have hF : PowerSeries.mk (lWeightEigenvalue C q m (-1) i) =
        ((_root_.QuantumAffine.monomialSeriesInfty (qPow C q) i m).toMul : PowerSeries ℂ) :=
      PowerSeries.ext fun n => by
        rw [PowerSeries.coeff_mk, lWeightEigenvalue, if_neg (by decide)]
    have hw : mapDomain Prod.fst (_root_.QuantumAffine.invertPoints m) = mapDomain Prod.fst m := by
      rw [_root_.QuantumAffine.invertPoints, Finsupp.mapDomain.addMonoidHom_apply,
        ← Finsupp.mapDomain_comp]
      rfl
    refine ⟨?_, ?_⟩
    · rw [lWeightEigenvalue, if_neg (by decide), PowerSeries.coeff_zero_eq_constantCoeff_apply,
        _root_.QuantumAffine.monomialSeriesInfty, AddMonoidHom.comp_apply, h0, hw]
      simp
    · rw [hF, derivative_eq_mul_logDeriv, _root_.QuantumAffine.monomialSeriesInfty,
        AddMonoidHom.comp_apply, hl]
      congr 1
      refine PowerSeries.ext fun k => ?_
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, _root_.QuantumAffine.invertPoints,
        Finsupp.mapDomain.addMonoidHom_apply,
        Finsupp.sum_mapDomain_index (fun x => by simp) fun x e e' => by split <;> simp [add_mul],
        Finsupp.mul_sum]
      refine Finsupp.sum_congr fun x _ => ?_
      rw [show ((-1 : ℤˣ) : ℤ) * ((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by simp, neg_neg, zpow_neg,
        zpow_natCast, zpow_neg, zpow_natCast]
      split
      · simp only [mul_pow, inv_pow, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val,
          Units.val_pow_eq_pow_val]
        ring
      · simp

end GeneralMonomial

section Monomials

/-- Value. For `sl(2)`, `A_a = Y_{a/q} Y_{a q}`. -/
theorem aExponent_slTwo (q a : ℂˣ) :
    aExponent (CartanDatum.typeA 1) q 0 a =
      Finsupp.single (0, a * q⁻¹) 1 + Finsupp.single (0, a * q) 1 := by
  simp [aExponent, _root_.QuantumAffine.rootExponent, CartanDatum.typeA, CartanDatum.ofSymm]

/-- Value. For `sl(3)`, `A_{1,a} = Y_{1,a/q} Y_{1,aq} Y_{2,a}⁻¹`. -/
theorem aExponent_slThree (q a : ℂˣ) :
    aExponent (CartanDatum.typeA 2) q 0 a =
      Finsupp.single (0, a * q⁻¹) 1 + Finsupp.single (0, a * q) 1 - Finsupp.single (1, a) 1 := by
  have h : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  simp [aExponent, _root_.QuantumAffine.rootExponent, CartanDatum.typeA, CartanDatum.ofSymm,
    CartanMatrix.A, h]

/-- Value. At a neighbour with Cartan entry `-2` the monomial `A` has two inverse variables, at
`a q_j^{±1}`. -/
theorem aExponent_double (C : CartanDatum (Fin 2)) (h : C.cartan 1 0 = -2) (q a : ℂˣ) :
    aExponent C q 0 a = Finsupp.single (0, a * (q ^ C.d 0)⁻¹) 1 +
      Finsupp.single (0, a * q ^ C.d 0) 1 -
      (Finsupp.single (1, a * (q ^ C.d 1)⁻¹) 1 + Finsupp.single (1, a * q ^ C.d 1) 1) := by
  have he : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  simp [aExponent, _root_.QuantumAffine.rootExponent, he, h, Finset.sum_range_succ, zpow_neg]

/-- Value. In type `B₂`, with the second root long, `A_{2,a}` is
`Y_{2,a q²} Y_{2,a q⁻²} Y_{1,aq}⁻¹ Y_{1,a q⁻¹}⁻¹`. -/
theorem aExponent_typeB2 (q a : ℂˣ) :
    aExponent CartanDatum.typeB2 q 1 a =
      Finsupp.single (1, a * (q ^ 2)⁻¹) 1 + Finsupp.single (1, a * q ^ 2) 1 -
        (Finsupp.single (0, a * q⁻¹) 1 + Finsupp.single (0, a * q) 1) := by
  have he : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  simp [aExponent, _root_.QuantumAffine.rootExponent, he, CartanDatum.typeB2, CartanMatrix.B,
    Finset.sum_range_succ, zpow_neg]

/-- Property. The weight of `A_{i,a}` is the simple root `α_i`: at the node `j` it is
`C_{ji}`. -/
theorem aExponent_weight {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q a : ℂˣ)
    (i j : I) : Finsupp.mapDomain Prod.fst (aExponent C q i a) j = C.cartan j i := by
  rw [aExponent, _root_.QuantumAffine.rootExponent]
  have h : ∀ x : I × ℂˣ, Finsupp.mapDomain Prod.fst (Finsupp.single x (1 : ℤ)) =
      Finsupp.single x.1 1 := fun x => Finsupp.mapDomain_single
  simp only [← Finsupp.mapDomain.addMonoidHom_apply, map_sub, map_add, map_sum]
  simp only [Finsupp.mapDomain.addMonoidHom_apply, h, Finsupp.coe_sub, Finsupp.coe_add,
    Pi.sub_apply, Pi.add_apply, Finsupp.finset_sum_apply]
  by_cases hij : j = i
  · subst hij
    rw [Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun k _ => by
      simp [Finsupp.single_apply, Finset.ne_of_mem_erase hl]]
    simp [C.cartan_diag]
  · rw [Finset.sum_eq_single j
      (fun l _ hl => Finset.sum_eq_zero fun k _ => by simp [Finsupp.single_apply, hl])
      (fun hj => absurd (Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩) hj)]
    simp [Finsupp.single_apply, Ne.symm hij, C.cartan_nonpos j i hij]

/-- Value. In type `G₂` the monomial of the short root has the one inverse variable `Y_{2,a}`, that
of the long root the string `Y_{1,a q⁻²}`, `Y_{1,a}`, `Y_{1,a q²}`. -/
theorem aExponent_typeG2 (q a : ℂˣ) :
    aExponent CartanDatum.typeG2 q 0 a =
        Finsupp.single (0, a * q⁻¹) 1 + Finsupp.single (0, a * q) 1 - Finsupp.single (1, a) 1 ∧
      aExponent CartanDatum.typeG2 q 1 a =
        Finsupp.single (1, a * (q ^ 3)⁻¹) 1 + Finsupp.single (1, a * q ^ 3) 1 -
          (Finsupp.single (0, a * (q ^ 2)⁻¹) 1 + Finsupp.single (0, a) 1 +
            Finsupp.single (0, a * q ^ 2) 1) := by
  have h0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have h1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  constructor <;>
    simp [aExponent, _root_.QuantumAffine.rootExponent, h0, h1, CartanDatum.typeG2,
      CartanMatrix.G₂, Finset.sum_range_succ, zpow_neg, zpow_ofNat]

/-- Property. At the node `j` the eigenvalues of `A_{i,a}` at zero are those of the rational
function `t (1 - a t⁻¹ u) / (1 - a t u)` with `t = q^{d_j C_{ji}}`: the factor by which the
current `x^-_i` lowers an ℓ-weight. -/
theorem lWeightEigenvalue_aExponent {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (q a : ℂˣ) (i j : I) (n : ℕ) :
    lWeightEigenvalue C q (aExponent C q i a) 1 j n =
      if n = 0 then ((q ^ ((C.d j : ℤ) * C.cartan j i) : ℂˣ) : ℂ)
      else (((q ^ ((C.d j : ℤ) * C.cartan j i) : ℂˣ) : ℂ) -
          ((q ^ ((C.d j : ℤ) * C.cartan j i) : ℂˣ) : ℂ)⁻¹) *
        ((a : ℂ) * ((q ^ ((C.d j : ℤ) * C.cartan j i) : ℂˣ) : ℂ)) ^ n := by
  rw [lWeightEigenvalue, if_pos rfl, aExponent,
    show qPow C q = fun l => q ^ C.d l from rfl,
    _root_.QuantumAffine.monomialSeries_rootExponent (fun l => C.cartan_diag l)
      (fun k l h => C.cartan_nonpos k l h), toMul_ofMul]
  exact coeff_variableSeries _ a n

/-- A monomial is dominant exactly when it is dominant at every node. -/
theorem isDominant_iff_forall {I : Type} (m : I × ℂˣ →₀ ℤ) :
    IsDominant m ↔ ∀ j, IsDominantAt j m :=
  ⟨fun h j a => h (j, a), fun h x => h x.1 x.2⟩

/-- A variable is dominant and its inverse is dominant at the other nodes only. -/
theorem isDominant_single {I : Type} [DecidableEq I] (i j : I) (a : ℂˣ) :
    IsDominant (Finsupp.single (i, a) (1 : ℤ)) ∧ ¬ IsDominant (Finsupp.single (i, a) (-1 : ℤ)) ∧
      (IsDominantAt j (Finsupp.single (i, a) (-1 : ℤ)) ↔ j ≠ i) := by
  classical
  refine ⟨fun x => ?_, fun h => ?_, fun h e => ?_, fun h b => ?_⟩
  · rw [Finsupp.single_apply]; split <;> simp
  · simpa using h (i, a)
  · subst e; simpa using h a
  · rw [Finsupp.single_eq_of_ne]
    exact fun e => h (congrArg Prod.fst e)

/-- A dominant monomial has dominant weight, but `Y_{i,a} Y_{i,b}⁻¹` has weight zero and is not
dominant, nor dominant at `i`. -/
theorem isDominant_weight {I : Type} (i : I) (a b : ℂˣ) (h : a ≠ b) :
    (∀ m : I × ℂˣ →₀ ℤ, IsDominant m → ∀ j, 0 ≤ Finsupp.mapDomain Prod.fst m j) ∧
      Finsupp.mapDomain Prod.fst
          (Finsupp.single (i, a) (1 : ℤ) + Finsupp.single (i, b) (-1)) = 0 ∧
      ¬ IsDominant (Finsupp.single (i, a) (1 : ℤ) + Finsupp.single (i, b) (-1)) ∧
      ¬ IsDominantAt i (Finsupp.single (i, a) (1 : ℤ) + Finsupp.single (i, b) (-1)) := by
  classical
  have hb : (Finsupp.single (i, a) (1 : ℤ) + Finsupp.single (i, b) (-1) : I × ℂˣ →₀ ℤ) (i, b) =
      -1 := by
    simp [Finsupp.single_eq_of_ne (show (i, b) ≠ (i, a) by simp [Ne.symm h])]
  refine ⟨fun m hm j => ?_, ?_, fun hd => ?_, fun hd => ?_⟩
  · rw [Finsupp.mapDomain, Finsupp.sum_apply]
    refine Finset.sum_nonneg fun x _ => ?_
    dsimp only
    rw [Finsupp.single_apply]
    split
    · exact hm x
    · exact le_rfl
  · rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      ← Finsupp.single_add, add_neg_cancel, Finsupp.single_zero]
  · exact absurd (hd (i, b)) (by rw [hb]; decide)
  · exact absurd (hd b) (by rw [hb]; decide)

/-- A monomial is dominant at `j` exactly when its part in the variables `Y_{j,·}` is dominant. -/
theorem isDominantAt_iff_filter {I : Type} [DecidableEq I] (j : I) (m : I × ℂˣ →₀ ℤ) :
    IsDominantAt j m ↔ IsDominant (m.filter fun x => x.1 = j) := by
  refine ⟨fun h x => ?_, fun h a => ?_⟩
  · obtain ⟨i, a⟩ := x
    rw [Finsupp.filter_apply]
    split
    · rename_i hx
      obtain rfl : i = j := hx
      exact h a
    · exact le_rfl
  · simpa using h (j, a)

/-- The variables and their inverses are free: a homomorphism into a commutative ring is given by
any units, the values of the variables. -/
theorem qCharacterRing_existsUnique_ringHom {I R : Type} [CommRing R] (f : I × ℂˣ → Rˣ) :
    ∃! φ : QCharacterRing I →+* R,
      ∀ x, φ (AddMonoidAlgebra.single (Finsupp.single x 1) 1) = f x := by
  let F : Multiplicative (I × ℂˣ →₀ ℤ) →* Rˣ := AddMonoidHom.toMultiplicativeLeft
    (Finsupp.liftAddHom fun x => zmultiplesHom _ (Additive.ofMul (f x)))
  refine ⟨(AddMonoidAlgebra.lift ℤ R _ ((Units.coeHom R).comp F)).toRingHom, fun x => ?_,
    fun φ h => ?_⟩
  · simp [F]
  · have key : ((φ : QCharacterRing I →* R).comp (AddMonoidAlgebra.of ℤ _)).toHomUnits = F := by
      refine AddMonoidHom.toMultiplicativeLeft.symm.injective ?_
      ext x
      simp [F, h]
    refine AddMonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _) (MonoidHom.ext fun m => ?_)
    simpa using congrArg Units.val (DFunLike.congr_fun key m)

/-- The coefficients are integers: without variables the ring is `ℤ`. -/
theorem qCharacterRing_empty : ∃ f : QCharacterRing Empty → ℤ, Function.Bijective f := by
  refine ⟨fun P => P.coeff 0, fun P Q h => ?_, fun n => ⟨AddMonoidAlgebra.single 0 n, by simp⟩⟩
  ext
  rw [Subsingleton.elim (default : Empty × ℂˣ →₀ ℤ) 0]
  exact h

end Monomials

section Modules

/-- The ℓ-weight spaces of the trivial module. -/
theorem trivial_lWeightSpace {I : Type} (C : CartanDatum I) (q : ℂˣ)
    (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) (m : I × ℂˣ →₀ ℤ) :
    (m = 0 → lWeightSpace C q (RepModule (trivialEnd C q)) m = ⊤) ∧
      (m ≠ 0 → lWeightSpace C q (RepModule (trivialEnd C q)) m = ⊥) := by
  have hphi : ∀ (s : ℤˣ) (i : I) (n : ℕ) (w : RepModule (trivialEnd C q)),
      Algebra.lsmul ℂ ℂ (RepModule (trivialEnd C q)) (phi C q s i ((s : ℤ) * n)) w =
        lWeightEigenvalue C q 0 s i n • w := fun s i n w => by
    change phi C q s i ((s : ℤ) * n) • w = _
    rw [QuantumAffineModuleSanity.trivial_smul, lWeightEigenvalue_zero, trivialHom, phi, lift_mk,
      trivial_freePhi]
    simp [s.ne_zero]
  refine ⟨fun hm => eq_top_iff.2 fun w _ => ?_, fun hm => (Submodule.eq_bot_iff _).2 fun w hw => ?_⟩
  · subst hm
    refine mem_lWeightSpace.2 ⟨1, fun s i n => ?_⟩
    simp [hphi s i n w]
  · by_contra hw0
    replace hw := fun s i n => lWeightSpace_le_maxGenEigenspace s i n hw
    refine hm (eq_of_lWeightEigenvalue C hq fun i n => ?_)
    by_contra hne
    exact hw0 (Submodule.disjoint_def.1
      (Module.End.disjoint_genEigenspace _ hne ⊤ ⊤) w (hw 1 i n)
      (Module.End.eigenspace_le_maxGenEigenspace
        (Module.End.mem_eigenspace_iff.2 (hphi 1 i n w))))

/-- Value. The q-character of the trivial module is `1`. -/
theorem trivial_qCharacter {I : Type} (C : CartanDatum I) (q : ℂˣ)
    (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) :
    qCharacter C q (RepModule (trivialEnd C q)) = 1 := by
  classical
  rw [qCharacter, finsum_eq_single _ 0 fun m hm => by
    rw [(trivial_lWeightSpace C q hq m).2 hm, finrank_bot]; simp]
  rw [(trivial_lWeightSpace C q hq 0).1 rfl, finrank_top,
    show Module.finrank ℂ (RepModule (trivialEnd C q)) = 1 from Module.finrank_self ℂ]
  simp [AddMonoidAlgebra.one_def]

/-- Value. The q-character of two copies of the trivial module is `2`: monomials are counted with
the dimensions of their spaces. -/
theorem trivial_sum_qCharacter {I : Type} (C : CartanDatum I) (q : ℂˣ)
    (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) :
    qCharacter C q (RepModule ((Algebra.lsmul ℂ ℂ (Fin 2 → ℂ)).comp (trivialHom C q))) =
      AddMonoidAlgebra.single 0 2 := by
  classical
  set V := RepModule ((Algebra.lsmul ℂ ℂ (Fin 2 → ℂ)).comp (trivialHom C q))
  have hphi : ∀ (s : ℤˣ) (i : I) (n : ℕ) (w : V),
      Algebra.lsmul ℂ ℂ V (phi C q s i ((s : ℤ) * n)) w =
        lWeightEigenvalue C q 0 s i n • w := fun s i n w => by
    change trivialHom C q (phi C q s i ((s : ℤ) * n)) • w = _
    rw [lWeightEigenvalue_zero, trivialHom, phi, lift_mk, trivial_freePhi]
    simp [s.ne_zero]
  have htop : lWeightSpace C q V 0 = ⊤ := eq_top_iff.2 fun w _ => by
    exact mem_lWeightSpace.2 ⟨1, fun s i n => by simp [hphi s i n w]⟩
  have hbot : ∀ m, m ≠ 0 → lWeightSpace C q V m = ⊥ := fun m hm =>
    (Submodule.eq_bot_iff _).2 fun w hw => by
      by_contra hw0
      replace hw := fun s i n => lWeightSpace_le_maxGenEigenspace s i n hw
      refine hm (eq_of_lWeightEigenvalue C hq fun i n => ?_)
      by_contra hne
      exact hw0 (Submodule.disjoint_def.1
        (Module.End.disjoint_genEigenspace _ hne ⊤ ⊤) w (hw 1 i n)
        (Module.End.eigenspace_le_maxGenEigenspace
          (Module.End.mem_eigenspace_iff.2 (hphi 1 i n w))))
  rw [qCharacter, finsum_eq_single _ 0 fun m hm => by rw [hbot m hm, finrank_bot]; simp,
    htop, finrank_top, show Module.finrank ℂ V = 2 from Module.finrank_fin_fun ℂ]
  norm_num

/-- Property. A highest ℓ-weight vector with the polynomials `P_i = ∏ (1 - b u)`, `b` in `μ_i`,
lies in the ℓ-weight space of the monomial `∏ Y_{i,b}`. -/
theorem highestLWeightVector_mem_lWeightSpace {I : Type} [Fintype I] (C : CartanDatum I) (q : ℂˣ)
    (hq : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) (V : Type) [AddCommGroup V] [Module ℂ V]
    [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]
    (hc : ∀ v : V, cHalf C q 1 • v = v) (P : I → Polynomial ℂ) (μ : I → Multiset ℂˣ)
    (hP : ∀ i, P i = ((μ i).map fun b : ℂˣ => 1 - Polynomial.C (b : ℂ) * Polynomial.X).prod)
    (v : V) (hv : IsHighestLWeightVector C q V P v) :
    v ∈ lWeightSpace C q V (∑ i, _root_.QuantumAffine.variablesAt i (μ i)) := by
  refine mem_lWeightSpace.2 ⟨1, fun s i n => ?_⟩
  rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
  rcases Int.units_eq_one_or s with rfl | rfl
  · have h := cartan_eq_of_isHighestLWeightVector hc hq hP hv (Sum.inl (i, n))
    simp only [loopAction, Sum.elim_inl, phiMode, _root_.QuantumAffine.monomialEigen] at h
    simp only [lWeightEigenvalue, if_true]
    exact h
  · have h := cartan_eq_of_isHighestLWeightVector hc hq hP hv (Sum.inr (i, n))
    simp only [loopAction, Sum.elim_inr, phiMode, _root_.QuantumAffine.monomialEigen] at h
    simp only [lWeightEigenvalue, if_neg (by decide : ¬ ((-1 : ℤˣ) = 1))]
    exact h

variable (C : CartanDatum (Fin 1)) (q a : ℂˣ)
  (hv : (qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ) ≠ 0)

/-- The two monomials of the evaluation module. -/
noncomputable def evalMonomial : Fin 2 → (Fin 1 × ℂˣ →₀ ℤ) :=
  ![Finsupp.single (0, a * (qPow C q 0)⁻¹) 1, Finsupp.single (0, a * qPow C q 0) (-1)]

/-- The Cartan modes act diagonally on the evaluation module, by the eigenvalues of the two
monomials. -/
theorem eval_phi_smul (s : ℤˣ) (i : Fin 1) (n : ℕ) (w : Fin 2 → ℂ) :
    phi C q s i ((s : ℤ) * n) • RepModule.of (evalEnd C q a hv) w =
      RepModule.of (evalEnd C q a hv)
        fun j => lWeightEigenvalue C q (evalMonomial C q a j) s i n * w j := by
  obtain rfl := Fin.eq_zero i
  rw [RepModule.smul_of]
  congr 1
  rw [evalEnd_apply, evalRep, phi, lift_mk, eval_freePhi,
    if_neg (by rcases Int.units_eq_one_or s with rfl | rfl <;> simp)]
  funext j
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.cast_zero, mul_zero, if_pos rfl]
    fin_cases j <;>
      simp only [evalMonomial, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        lWeightEigenvalue_single, lWeightEigenvalue_single_neg] <;>
      simp [evalGen, Matrix.mulVec_diagonal]
  · rw [if_neg (mul_ne_zero s.ne_zero (by simpa using hn))]
    fin_cases j <;> rcases Int.units_eq_one_or s with rfl | rfl <;>
      simp only [evalMonomial, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        lWeightEigenvalue_single, lWeightEigenvalue_single_neg, if_neg hn] <;>
      simp [Matrix.smul_mulVec, Matrix.mulVec_diagonal, mul_assoc, zpow_neg] <;>
      field_simp <;> ring

/-- The ℓ-weight spaces of the evaluation module. -/
theorem eval_mem_lWeightSpace (hq : ¬ IsOfFinOrder (qPow C q 0)) (m : Fin 1 × ℂˣ →₀ ℤ)
    (w : Fin 2 → ℂ) :
    RepModule.of (evalEnd C q a hv) w ∈ lWeightSpace C q (RepModule (evalEnd C q a hv)) m ↔
      ∀ j, w j ≠ 0 → m = evalMonomial C q a j := by
  have hpow : ∀ (s : ℤˣ) (i : Fin 1) (n k : ℕ) (u : Fin 2 → ℂ),
      ((Algebra.lsmul ℂ ℂ (RepModule (evalEnd C q a hv)) (phi C q s i ((s : ℤ) * n)) -
        lWeightEigenvalue C q m s i n • 1) ^ k) (RepModule.of (evalEnd C q a hv) u) =
      RepModule.of (evalEnd C q a hv) fun j =>
        (lWeightEigenvalue C q (evalMonomial C q a j) s i n -
          lWeightEigenvalue C q m s i n) ^ k * u j := by
    intro s i n k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [pow_succ, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply]
      change ((_ : Module.End ℂ (RepModule (evalEnd C q a hv))) ^ k)
        (phi C q s i ((s : ℤ) * n) • RepModule.of (evalEnd C q a hv) u - _) = _
      rw [eval_phi_smul, ← map_smul, ← map_sub, ih]
      congr 1
      funext j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  constructor
  · intro h j hj
    replace h := fun s i n =>
      (Module.End.mem_maxGenEigenspace _ _ _).1 (lWeightSpace_le_maxGenEigenspace s i n h)
    refine (eq_of_lWeightEigenvalue C (fun i => by rwa [Fin.eq_zero i]) fun i n => ?_).symm
    obtain ⟨k, hk⟩ := h 1 i n
    rw [hpow] at hk
    have hk' := congrFun ((RepModule.of (evalEnd C q a hv)).map_eq_zero_iff.1 hk) j
    exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero (mul_eq_zero.1 hk' |>.resolve_right hj))
  · intro h
    refine mem_lWeightSpace.2 ⟨1, fun s i n => ?_⟩
    rw [hpow, ← map_zero (RepModule.of (evalEnd C q a hv))]
    congr 1
    funext j
    by_cases hj : w j = 0
    · simp [hj]
    · simp [h j hj]

/-- Value. The q-character of the evaluation module is `Y_{a/v} + Y_{a v}⁻¹`. -/
theorem eval_qCharacter (hq : ¬ IsOfFinOrder (qPow C q 0)) :
    qCharacter C q (RepModule (evalEnd C q a hv)) =
      AddMonoidAlgebra.single (Finsupp.single (0, a * (qPow C q 0)⁻¹) 1) 1 +
        AddMonoidAlgebra.single (Finsupp.single (0, a * qPow C q 0) (-1)) 1 := by
  classical
  have hne : evalMonomial C q a 0 ≠ evalMonomial C q a 1 := fun h => by
    have := DFunLike.congr_fun h (0, a * (qPow C q 0)⁻¹)
    simp [evalMonomial, Finsupp.single_apply] at this
    split at this <;> simp at this
  have hline : ∀ j, Module.finrank ℂ
      (lWeightSpace C q (RepModule (evalEnd C q a hv)) (evalMonomial C q a j)) = 1 := by
    intro j
    have : lWeightSpace C q (RepModule (evalEnd C q a hv)) (evalMonomial C q a j) =
        ℂ ∙ RepModule.of (evalEnd C q a hv) (Pi.single j 1) := by
      refine le_antisymm (fun w hw => ?_) ?_
      · obtain ⟨u, rfl⟩ := (RepModule.of (evalEnd C q a hv)).surjective w
        rw [eval_mem_lWeightSpace C q a hv hq] at hw
        refine Submodule.mem_span_singleton.2 ⟨u j, ?_⟩
        rw [← map_smul]
        congr 1
        funext l
        by_cases hl : l = j
        · subst hl; simp
        · have : u l = 0 := by
            by_contra hu
            have e := hw l hu
            fin_cases l <;> fin_cases j <;> simp at hl <;> first | exact hne e | exact hne e.symm
          simp [hl, this]
      · rw [Submodule.span_singleton_le_iff_mem, eval_mem_lWeightSpace C q a hv hq]
        intro l hl
        rw [show l = j by by_contra e; exact hl (by simp [e])]
    rw [this]
    exact finrank_span_singleton (by simp)
  rw [qCharacter, finsum_eq_finsetSum_of_support_subset _
    (s := {evalMonomial C q a 0, evalMonomial C q a 1}) ?_]
  · rw [Finset.sum_pair hne, hline, hline]
    simp [evalMonomial]
  · intro m hm
    rw [Function.mem_support] at hm
    by_contra hout
    have : lWeightSpace C q (RepModule (evalEnd C q a hv)) m = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
      obtain ⟨u, rfl⟩ := (RepModule.of (evalEnd C q a hv)).surjective w
      rw [eval_mem_lWeightSpace C q a hv hq] at hw
      have : u = 0 := by
        funext j
        by_contra hu
        have e := hw j hu
        fin_cases j <;> simp [e] at hout
      simp [this]
    exact hm (by rw [this, finrank_bot]; simp)

/-- In the self-extension of the evaluation module by its derivative in `a`, the upper vector of
the second copy belongs to the ℓ-weight space of `Y_{a/v}` and is no eigenvector of `φ^+_1`: the
ℓ-weight spaces are generalised eigenspaces. -/
theorem evalJet_lWeightSpace :
    RepModule.of (evalJetEnd C q a hv) (Pi.single (Sum.inr 0) 1) ∈
        lWeightSpace C q (RepModule (evalJetEnd C q a hv))
          (Finsupp.single (0, a * (qPow C q 0)⁻¹) 1) ∧
      phi C q 1 0 1 • RepModule.of (evalJetEnd C q a hv) (Pi.single (Sum.inr 0) 1) ≠
        lWeightEigenvalue C q (Finsupp.single (0, a * (qPow C q 0)⁻¹) 1) 1 0 1 •
          RepModule.of (evalJetEnd C q a hv) (Pi.single (Sum.inr 0) 1) := by
  rw [show Finsupp.single (0, a * (qPow C q 0)⁻¹) (1 : ℤ) = evalMonomial C q a 0 from rfl]
  have hval : ∀ (s : ℤˣ) (n : ℕ), evalRep C q a hv (phi C q s 0 ((s : ℤ) * n)) 0 0 =
      lWeightEigenvalue C q (evalMonomial C q a 0) s 0 n := fun s n => by
    have h := congrFun ((RepModule.of (evalEnd C q a hv)).injective
      ((RepModule.smul_of _ _ _).symm.trans (eval_phi_smul C q a hv s 0 n (Pi.single 0 1)))) 0
    simpa [evalEnd_apply] using h
  refine ⟨?_, fun h => ?_⟩
  · refine mem_lWeightSpace.2 ⟨2, fun s i n => ?_⟩
    obtain rfl := Fin.eq_zero i
    set c := lWeightEigenvalue C q (evalMonomial C q a 0) s 0 n
    have hstep : ∀ u, (Algebra.lsmul ℂ ℂ (RepModule (evalJetEnd C q a hv))
          (phi C q s 0 ((s : ℤ) * n)) - c • 1) (RepModule.of (evalJetEnd C q a hv) u) =
        RepModule.of (evalJetEnd C q a hv)
          ((evalJet C q a hv (phi C q s 0 ((s : ℤ) * n))).mulVec u - c • u) := fun u => by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul]
      rfl
    rw [pow_two, Module.End.mul_apply, hstep, hstep,
      ← map_zero (RepModule.of (evalJetEnd C q a hv))]
    congr 1
    have h01 := evalDeriv_phi_offDiag a hv s n 1 0 one_ne_zero
    have h10 := evalRep_phi_offDiag hv s n 1 0 one_ne_zero a
    have h00 := hval s n
    funext x
    rcases x with j | j <;> fin_cases j <;>
      simp [evalJet, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, h10, h00, c]
  · rw [RepModule.smul_of, ← map_smul] at h
    have h' := congrFun ((RepModule.of (evalJetEnd C q a hv)).injective h) (Sum.inl 0)
    simp [evalJetEnd, evalJet, evalDeriv_phi_one] at h'
    exact hv (by simpa [sub_eq_zero] using h')

/-- Non-example. One power is asked for all operators at once: on the module with a Jordan block
of each size, the vector with `1` in every block is a generalised eigenvector of every
`φ^±_{i,±n}` for the eigenvalues of the monomial `1`, and is outside the ℓ-weight space of `1`. -/
theorem unboundedJordan_lWeightSpace :
    (∀ (s : ℤˣ) (i n : ℕ), ∃ p : ℕ,
      ((Algebra.lsmul ℂ ℂ (RepModule UnboundedJordan.rep)
          (phi UnboundedJordan.datum 1 s i ((s : ℤ) * n)) -
        lWeightEigenvalue UnboundedJordan.datum 1 0 s i n • 1) ^ p)
        (RepModule.of UnboundedJordan.rep 1) = 0) ∧
      RepModule.of UnboundedJordan.rep 1 ∉
        lWeightSpace UnboundedJordan.datum 1 (RepModule UnboundedJordan.rep) 0 := by
  have hpow : ∀ (s : ℤˣ) (i n p : ℕ),
      ((Algebra.lsmul ℂ ℂ (RepModule UnboundedJordan.rep)
          (phi UnboundedJordan.datum 1 s i ((s : ℤ) * n)) -
        lWeightEigenvalue UnboundedJordan.datum 1 0 s i n • 1) ^ p)
        (RepModule.of UnboundedJordan.rep 1) =
      RepModule.of UnboundedJordan.rep ((if n = 0 then
        ((UnboundedJordan.unipotent i ^ (s : ℤ) : UnboundedJordan.Blocksˣ) :
          UnboundedJordan.Blocks) - 1 else 0) ^ p) := by
    intro s i n p
    induction p with
    | zero => simp
    | succ p ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', LinearMap.sub_apply,
        LinearMap.smul_apply, Module.End.one_apply, lWeightEigenvalue_zero]
      change phi UnboundedJordan.datum 1 s i ((s : ℤ) * n) • RepModule.of UnboundedJordan.rep _ -
        _ = _
      rw [RepModule.smul_of, UnboundedJordan.rep_phi, ← map_smul, ← map_sub]
      split_ifs <;> simp [sub_mul]
  have hu : ∀ i, (UnboundedJordan.unipotent i : UnboundedJordan.Blocks) - 1 =
      UnboundedJordan.shift i := fun i => by simp [UnboundedJordan.unipotent]
  refine ⟨fun s i n => ⟨i + 1, ?_⟩, fun h => ?_⟩
  · rw [hpow, ← map_zero (RepModule.of UnboundedJordan.rep)]
    congr 1
    split_ifs
    · rcases Int.units_eq_one_or s with rfl | rfl
      · simp [hu, UnboundedJordan.shift_pow_succ]
      · set u := UnboundedJordan.unipotent i
        have : ((u⁻¹ : UnboundedJordan.Blocksˣ) : UnboundedJordan.Blocks) - 1 =
            -((u⁻¹ : UnboundedJordan.Blocksˣ) : UnboundedJordan.Blocks) *
              ((u : UnboundedJordan.Blocks) - 1) := by
          rw [neg_mul, mul_sub, Units.inv_mul, mul_one, neg_sub]
        rw [Units.val_neg, Units.val_one, zpow_neg_one, this, mul_pow,
          show (u : UnboundedJordan.Blocks) - 1 = UnboundedJordan.shift i from hu i,
          UnboundedJordan.shift_pow_succ, mul_zero]
    · simp
  · obtain ⟨p, hp⟩ := mem_lWeightSpace.1 h
    have h0 := hp 1 p 0
    rw [hpow, LinearEquiv.map_eq_zero_iff, if_pos rfl] at h0
    exact UnboundedJordan.shift_pow_ne_zero p (by simpa [hu] using h0)

/-- Non-example. Both series count: there is a module with a vector on which every `φ^+_n` acts as
on the trivial module and which is outside the ℓ-weight space of the monomial `1`, because
`φ^-_{-1}` fixes it.  The module is infinite-dimensional, an exterior algebra for `q² = -1`. -/
theorem exists_phi_one_smul_eq_and_notMem_lWeightSpace :
    ∃ (C : CartanDatum (Fin 1)) (q : ℂˣ) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : Module (QuantumAffine C q) V) (_ : IsScalarTower ℂ (QuantumAffine C q) V) (v : V),
      (∀ (i : Fin 1) (n : ℕ), phi C q 1 i n • v = lWeightEigenvalue C q 0 1 i n • v) ∧
        v ∉ lWeightSpace C q V 0 := by
  let C := CartanDatum.typeA 1
  let q := Units.mk0 Complex.I Complex.I_ne_zero
  have hq : (qPow C q 0 : ℂ) ^ 2 = -1 := by
    simp [C, q, qPow, CartanDatum.typeA, CartanDatum.ofSymm]
  refine ⟨C, q, RepModule (FermionFock.rep hq), inferInstance, inferInstance, inferInstance,
    inferInstance, RepModule.of _ 1, fun i n => ?_, fun h => ?_⟩
  · obtain rfl := Fin.eq_zero i
    rw [RepModule.smul_of, FermionFock.rep_phi_one, lWeightEigenvalue_zero, ← map_smul]
    simp
  · obtain ⟨p, hp⟩ := mem_lWeightSpace.1 h
    replace hp := hp (-1) 0 1
    set T := Algebra.lsmul ℂ ℂ (RepModule (FermionFock.rep hq))
      (phi C q (-1) 0 (((-1 : ℤˣ) : ℤ) * (1 : ℕ))) - lWeightEigenvalue C q 0 (-1) 0 1 • 1 with hT
    have h1 : T (RepModule.of _ 1) = RepModule.of _ 1 := by
      rw [hT, lWeightEigenvalue_zero, if_neg one_ne_zero, zero_smul, sub_zero]
      exact (RepModule.smul_of _ _ _).trans (congrArg _ (FermionFock.rep_phi_neg_one hq))
    have h2 : ∀ p : ℕ, (T ^ p) (RepModule.of _ 1) = RepModule.of _ 1 := fun p => by
      induction p with
      | zero => rfl
      | succ p ih => rw [pow_succ, Module.End.mul_apply, h1, ih]
    rw [h2, LinearEquiv.map_eq_zero_iff] at hp
    exact one_ne_zero hp

end Modules

section TypeOne

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

/-- The coefficient of `m` in the q-character of a finite-dimensional type 1 module is the
dimension of the ℓ-weight space of `m`. -/
theorem coeff_qCharacter_eq_finrank (hq : ¬ IsOfFinOrder q) (V : Type) [AddCommGroup V]
    [Module ℂ V] [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]
    [FiniteDimensional ℂ V] (h1 : QuantumAffine.IsTypeOne C q V) (m : I × ℂˣ →₀ ℤ) :
    (qCharacter C q V).coeff m = Module.finrank ℂ (lWeightSpace C q V m) := by
  rw [coeff_qCharacter h1 hq, lWeightSpace_eq_lSpace h1.1 (qPow_sub_inv_ne_zero hq)]

/-- The q-character is additive in short exact sequences. -/
theorem qCharacter_additive (hq : ¬ IsOfFinOrder q) (N M P : Type)
    [AddCommGroup N] [Module ℂ N] [Module (QuantumAffine C q) N]
    [IsScalarTower ℂ (QuantumAffine C q) N] [FiniteDimensional ℂ N]
    [AddCommGroup M] [Module ℂ M] [Module (QuantumAffine C q) M]
    [IsScalarTower ℂ (QuantumAffine C q) M] [FiniteDimensional ℂ M]
    [AddCommGroup P] [Module ℂ P] [Module (QuantumAffine C q) P]
    [IsScalarTower ℂ (QuantumAffine C q) P] [FiniteDimensional ℂ P]
    (hN : QuantumAffine.IsTypeOne C q N) (hM : QuantumAffine.IsTypeOne C q M)
    (hP : QuantumAffine.IsTypeOne C q P)
    (f : N →ₗ[QuantumAffine C q] M) (g : M →ₗ[QuantumAffine C q] P) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hex : Function.Exact f g) :
    qCharacter C q M = qCharacter C q N + qCharacter C q P := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_qCharacter hM hq,
    coeff_qCharacter hN hq, coeff_qCharacter hP hq, ← Nat.cast_add, Nat.cast_inj]
  exact _root_.QuantumAffine.LoopAction.finrank_lSpace_of_exact (f.restrictScalars ℂ)
    (g.restrictScalars ℂ) hf hg hex (cartan_intertwine f hN.1 hM.1 _)
    (cartan_intertwine g hM.1 hP.1 _) _

variable [Fintype I] [DecidableEq I]

/-- In finite type the ℓ-weight spaces exhaust a finite-dimensional type 1 module: the
coefficients add up to its dimension. -/
theorem qCharacter_total (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) (V : Type) [AddCommGroup V]
    [Module ℂ V] [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]
    [FiniteDimensional ℂ V] (h1 : QuantumAffine.IsTypeOne C q V) :
    ((qCharacter C q V).coeff.sum fun _ n => n) = Module.finrank ℂ V := by
  set A := loopAction C q V h1.1 (qPow_sub_inv_ne_zero hq)
  have htop : (⊤ : Submodule ℂ V) ≤
      ⨆ m ∈ (qCharacter C q V).coeff.support,
        A.lSpace (_root_.QuantumAffine.monomialEigen C.d q m) := by
    rw [← A.iSup_lSpace]
    refine iSup_le fun p => ?_
    by_cases hp : A.lSpace p = ⊥
    · simp [hp]
    · obtain ⟨m, rfl⟩ := exists_monomial hC hC.shortStrings h1 hq hp
      exact le_iSup₂_of_le m (Finsupp.mem_support_iff.2
        ((coeff_qCharacter_ne_zero_iff h1 hq m).2 hp)) le_rfl
  have hsum := finrank_biSup_of_iSupIndep
    (A.iSupIndep_lSpace.comp (_root_.QuantumAffine.monomialEigen_injective C.d_pos hq))
    (qCharacter C q V).coeff.support
  rw [← finrank_top ℂ V, ← top_le_iff.1 htop, Finsupp.sum]
  exact (Finset.sum_congr rfl fun m _ => coeff_qCharacter h1 hq m).trans (by
    rw [← Nat.cast_sum]; exact congrArg Nat.cast hsum.symm)

/-- Forgetting the points, `Y_{i,a} ↦ y_i`, turns the q-character into the character. -/
theorem qCharacter_forget (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) (V : Type) [AddCommGroup V]
    [Module ℂ V] [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]
    [FiniteDimensional ℂ V] (h1 : QuantumAffine.IsTypeOne C q V) :
    Finsupp.mapDomain (fun (m : I × ℂˣ →₀ ℤ) i => Finsupp.mapDomain Prod.fst m i)
        (qCharacter C q V).coeff = (QuantumAffine.character C q V).coeff := by
  have hw : ∀ m : I × ℂˣ →₀ ℤ, (fun i => Finsupp.mapDomain Prod.fst m i) =
      _root_.QuantumAffine.monomialWeight m := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp; rfl
    | add f g hf hg =>
      rw [map_add, ← hf, ← hg, Finsupp.mapDomain_add]
      rfl
    | single x n =>
      rw [_root_.QuantumAffine.monomialWeight_single, Finsupp.mapDomain_single]
      exact funext fun i => by simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  rw [funext hw, character_eq_mapDomain_qCharacter hC hq h1]
  rfl

/-- The q-character of a tensor product is the product of the q-characters. -/
theorem qCharacter_tensor (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {V W T : TypeOneModule C q} (h : IsTensorProduct C q V W T) :
    qCharacter C q T = qCharacter C q V * qCharacter C q W :=
  qCharacter_of_isTensorProduct hC hind hq V W T h

end TypeOne

end QuantumAffineQCharacterSanity

end QuantumGroup
