import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Scaling
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.CartanExpansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreUniqueness
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootComplete
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootMaps
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Basic
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.StandardData
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralDual.HalfScale

/-!
# Orthogonality of the even monomials for the clasp form

The clasp form pairs the scaled even monomial of an index with the scaled monomial of the simply
connected form of the same index only, and their value is the factor `(q; q)_J` times a unit of
`ℤ[v, v⁻¹]`.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Proposition 5.15.

## Main definitions

* `Canon.FormalQuantumGroup.evenPairingExponent`: the exponent of `v` in the unit.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.isClaspValue_evenMonomial`: the values.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

open scoped LaurentPolynomial
open LaurentPolynomial (T)
open NegativeHalf (halfScale)

section Sums

variable {R M ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A family extended by zero along an injective map has the same sum. -/
theorem _root_.Canon.HasAdicSum.extend_zero {t : R} {e : ι → κ} (he : Function.Injective e)
    {f : ι → M} {x : M} (hx : HasAdicSum t f x) : HasAdicSum t (Function.extend e f 0) x := by
  classical
  intro N
  obtain ⟨s, hs⟩ := hx N
  refine ⟨s.map ⟨e, he⟩, fun s' hs' ↦ ?_⟩
  obtain ⟨y, hy⟩ := hs (s'.preimage e he.injOn) fun i hi ↦
    Finset.mem_preimage.2 (hs' (Finset.mem_map_of_mem _ hi))
  refine ⟨y, ?_⟩
  rw [← hy]
  congr 1
  rw [← Finset.sum_preimage e s' he.injOn (Function.extend e f 0)
    fun j _ hj ↦ Function.extend_apply' _ _ _ fun ⟨i, hi⟩ ↦ hj ⟨i, hi⟩]
  exact Finset.sum_congr rfl fun i _ ↦ he.extend_apply _ _ i

variable {k : Type*} [CommRing k] {N : Type*} [AddCommGroup N] [Module (PowerSeries k) N]
  {I : Type*} [Fintype I] [DecidableEq I]

/-- A family on exponents whose truncations by the degree converge has that sum. -/
theorem hasAdicSum_of_degree_truncations {f : (I → ℕ) → N} {x : N}
    (hf : ∀ l, ∃ y, f l = (X : PowerSeries k) ^ (2 * ∑ i, l i) • y)
    (hx : ∀ n, ∃ v, x - ∑ m ∈ Finset.range n, ∑ l ∈ Finset.piAntidiag (Finset.univ : Finset I) m,
      f l = (X : PowerSeries k) ^ (2 * n) • v) :
    HasAdicSum (X : PowerSeries k) f x := by
  intro n
  obtain ⟨v, hv⟩ := hx n
  set s := (Finset.range n).biUnion fun m ↦ Finset.piAntidiag (Finset.univ : Finset I) m with hs
  have hsum : ∑ l ∈ s, f l =
      ∑ m ∈ Finset.range n, ∑ l ∈ Finset.piAntidiag (Finset.univ : Finset I) m, f l := by
    rw [hs, Finset.sum_biUnion]
    intro a _ b _ hab
    exact Finset.disjoint_left.2 fun l ha hb ↦
      hab ((Finset.mem_piAntidiag.1 ha).1.symm.trans (Finset.mem_piAntidiag.1 hb).1)
  choose y hy using hf
  refine ⟨s, fun s' hs' ↦ ?_⟩
  refine ⟨(X : PowerSeries k) ^ n • v -
    ∑ l ∈ s' \ s, (X : PowerSeries k) ^ (2 * (∑ i, l i) - n) • y l, ?_⟩
  have hrest : (X : PowerSeries k) ^ n •
      ∑ l ∈ s' \ s, (X : PowerSeries k) ^ (2 * (∑ i, l i) - n) • y l = ∑ l ∈ s' \ s, f l := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [smul_smul, ← pow_add, hy l, Nat.add_sub_cancel']
    by_contra hlt
    exact (Finset.mem_sdiff.1 hl).2 (Finset.mem_biUnion.2 ⟨∑ i, l i,
      Finset.mem_range.2 (by omega),
      Finset.mem_piAntidiag.2 ⟨rfl, fun _ _ ↦ Finset.mem_univ _⟩⟩)
  rw [← Finset.sum_sdiff hs', hsum, smul_sub, hrest, smul_smul, ← pow_add, ← two_mul, ← hv]
  abel

end Sums

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The scalar `∏ x_i ^ l_i / l_i!`. -/
def expCoefficient (x : I → ℂ) (l : I → ℕ) : ℂ := ∏ i, x i ^ l i / (l i).factorial

/-- The exponential of a sum of scalars in the monomials. -/
theorem hasAdicSum_expCoefficient (x : I → ℂ) :
    HasAdicSum (X : PowerSeries ℂ)
      (fun l : I → ℕ ↦ X ^ (2 * ∑ i, l i) * C (expCoefficient x l))
      (HAdic.squareParameter (k := ℂ) (QuantumGroup.formalExp (∑ i, x i) : PowerSeries ℂ)) := by
  refine hasAdicSum_of_degree_truncations (fun l ↦ ⟨C (expCoefficient x l), rfl⟩) fun n ↦ ?_
  have h : (X : PowerSeries ℂ) ^ n ∣ (QuantumGroup.formalExp (∑ i, x i) : PowerSeries ℂ) -
      ∑ m ∈ Finset.range n, ∑ l ∈ Finset.piAntidiag (Finset.univ : Finset I) m,
        X ^ (∑ i, l i) * C (expCoefficient x l) := by
    refine X_pow_dvd_iff.2 fun j hj ↦ ?_
    rw [map_sub, map_sum, sub_eq_zero, Finset.sum_eq_single j (fun m _ hmj ↦ ?_)
      (fun hh ↦ absurd (Finset.mem_range.2 hj) hh), map_sum]
    · simp only [QuantumGroup.formalExp, coeff_rescale, coeff_exp]
      rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_piAntidiag] at hl
      rw [coeff_X_pow_mul', if_pos hl.1.le, hl.1, Nat.sub_self, coeff_zero_C, expCoefficient,
        Finset.prod_div_distrib]
      have h := Nat.multinomial_spec Finset.univ l
      rw [hl.1] at h
      have hne : (∏ i, ((l i).factorial : ℂ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hm : (Nat.multinomial Finset.univ l : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.2 fun h0 ↦ Nat.factorial_ne_zero _
          (by rw [h0, mul_zero] at h; exact h.symm)
      rw [map_div₀, map_one, map_natCast, ← h, Nat.cast_mul, Nat.cast_prod]
      field_simp
    · rw [map_sum]
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [Finset.mem_piAntidiag] at hl
      rw [coeff_X_pow_mul', hl.1]
      split_ifs with hle
      · rw [coeff_C, if_neg (by omega)]
      · rfl
  obtain ⟨v, hv⟩ := h
  refine ⟨HAdic.squareParameter (k := ℂ) v, ?_⟩
  rw [smul_eq_mul, ← HAdic.squareParameter_X_pow (k := ℂ) (A := ℂ), ← map_mul, ← hv, map_sub,
    map_sum]
  simp only [map_sum, map_mul, HAdic.squareParameter_X_pow, HAdic.squareParameter_C]

variable {D : CartanDatum I} {d : I → ℂˣ} {w : List I}

/-- The quadratic exponent `∑ d_r m_r²`. -/
def squareExponent (D : CartanDatum I) {w : List I} (m : Fin w.length → ℕ) : ℤ :=
  ∑ r, (D.d (w.get r) : ℤ) * (m r : ℤ) ^ 2

omit [DecidableEq I] [Fintype I] in
/-- The factor of a root exponent is a power of `v` and of `ℏ` times the factor of the clasp. -/
theorem formalParameterHom_halfScale (hd : ∀ i, (d i : ℂ) = D.d i) (m : Fin w.length → ℕ) :
    formalParameterHom (halfScale D m) =
      X ^ (∑ r, m r) * formalParameterHom (T (squareExponent D m)) * claspFactor d w m := by
  have hT : formalParameterHom (T (squareExponent D m)) =
      ∏ r, formalParameterHom (T ((D.d (w.get r) : ℤ) * (m r : ℤ) ^ 2)) := by
    rw [squareExponent, ← map_prod]
    congr 1
    induction (Finset.univ : Finset (Fin w.length)) using Finset.induction with
    | empty => simp
    | insert r s hr ih =>
      rw [Finset.sum_insert hr, Finset.prod_insert hr, LaurentPolynomial.T_add, ih]
  rw [halfScale, map_prod, hT, claspFactor, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [map_qPochhammer, qPochhammer, ← mul_assoc, mul_assoc (X ^ m r),
    formalParameterHom_T ((D.d (w.get r) : ℤ) * (m r : ℤ) ^ 2), ← Units.val_mul,
    show QuantumGroup.formalExp ((((D.d (w.get r) : ℤ) * (m r : ℤ) ^ 2 : ℤ) : ℂ) *
        algebraMap ℚ ℂ (1 / 2)) * q d (w.get r) ^ (-((m r : ℤ) ^ 2)) = 1 by
      rw [q, half, hd, ← QuantumGroup.formalExp_intCast_mul, ← QuantumGroup.formalExp_add]
      refine Units.ext ?_
      rw [show (((D.d (w.get r) : ℤ) * (m r : ℤ) ^ 2 : ℤ) : ℂ) * algebraMap ℚ ℂ (1 / 2) +
        ((-((m r : ℤ) ^ 2) : ℤ) : ℂ) * (algebraMap ℚ ℂ (1 / 2) * (D.d (w.get r) : ℂ)) = 0 by
          push_cast; ring]
      simp [QuantumGroup.formalExp],
    Units.val_one, mul_one, ← Finset.card_range (m r), ← Finset.prod_const, Finset.card_range,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [formalParameterHom_T, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
    ← QuantumGroup.formalExp_intCast_mul, q, half, hd, ← zpow_natCast,
    ← QuantumGroup.formalExp_intCast_mul, X_mul_divX (by
      simp [QuantumGroup.formalExp, coeff_rescale, -coeff_zero_eq_constantCoeff])]
  congr 3
  push_cast
  ring

/-- The classes of the coroot rows. -/
theorem constClass_cartanRow_diagonal (a : I → I → ℤ) (d : I → ℂˣ) (i : I) :
    constClass a d (cartanRow (Matrix.diagonal fun j ↦ (d j : ℂ)) i) = (d i : ℂ) • H a d i := by
  simp [cartanRow, Matrix.diagonal_apply, constClass, constSeries, H]

/-- The classes of the rows of the inverse Gram matrix. -/
theorem constClass_cartanRow_gram (D : CartanDatum I) (d : I → ℂˣ) (i : I) :
    constClass D.a d (cartanRow (gramMatrix D.a d)⁻¹ i) = fundamentalH D d i := by
  simp [cartanRow, fundamentalH, constClass, constSeries, H]

/-- An exponential between two factors, in the monomials of the rows. -/
theorem hasAdicSum_rootLeg_expSeries (M : Matrix I I ℂ) (g : I → ℂ)
    (F E : FormalQuantumGroup D.a d) :
    HasAdicSum (X : PowerSeries ℂ)
      (fun l : I → ℕ ↦ (X ^ (2 * ∑ i, l i) * C (expCoefficient g l)) •
        rootLeg D.a d (0 : Fin 1) (F * Finset.univ.noncommProd
          (fun i ↦ constClass D.a d (cartanRow M i) ^ l i)
          (fun i _ j _ _ ↦ (commute_constClass_cartanRow D.a d M i j).pow_pow _ _) * E))
      (rootLeg D.a d 0 (F * mk D.a d (expSeries (k := ℂ) (∑ i, g i • cartanRow M i)) * E)) := by
  refine hasAdicSum_of_degree_truncations (fun l ↦ ⟨_, mul_smul _ _ _⟩) fun n ↦ ?_
  obtain ⟨v, hv⟩ := exists_mk_expSeries_sub_sum (a := D.a) (d := d) (cartanRow M)
    (commute_constClass_cartanRow D.a d M) g n
  refine ⟨rootLeg D.a d 0 (F * v * E), ?_⟩
  rw [← HAdic.squareParameter_X_pow (k := ℂ) (A := ℂ), ← rootLeg_smul, ← smul_mul_assoc,
    ← mul_smul_comm, ← hv, mul_sub, sub_mul, map_sub, Finset.mul_sum, Finset.sum_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_piAntidiag] at hl
  rw [mul_smul_comm, smul_mul_assoc, rootLeg_smul, map_mul (HAdic.squareParameter (k := ℂ)),
    HAdic.squareParameter_X_pow,
    HAdic.squareParameter_C, hl.1, expCoefficient]

/-- The sum over the exponentials of a scaled even Cartan monomial of the coefficient of a
monomial in the rows. -/
def evenExpansion (D : CartanDatum I) (κ l : I → ℕ) : PowerSeries ℂ :=
  ∑ f ∈ Fintype.piFinset fun i ↦ Finset.range (κ i + 1),
    parameterHom (evenCoefficient D.d κ f) *
      C (expCoefficient (fun i ↦ (evenExponent κ f i : ℂ)) l)

/-- The unit part of the factor of the two root exponents of an index. -/
def rootUnit (D : CartanDatum I) (d : I → ℂˣ) {w : List I} (J : PBWIndex w) : PowerSeries ℂ :=
  HAdic.squareParameter (k := ℂ) (formalParameterHom (T (squareExponent D J.1 +
    squareExponent D J.2.2)) * claspFactor d w J.1 * claspFactor d w J.2.2)

omit [DecidableEq I] [Fintype I] in
/-- The factor of the root exponents in `t`. -/
theorem parameterHom_halfScale (hd : ∀ i, (d i : ℂ) = D.d i) (J : PBWIndex w) :
    parameterHom (halfScale D J.1 * halfScale D J.2.2) =
      X ^ (2 * (∑ r, J.1 r) + 2 * ∑ r, J.2.2 r) * rootUnit D d J := by
  show HAdic.squareParameter (k := ℂ) (formalParameterHom _) = _
  rw [map_mul, formalParameterHom_halfScale hd, formalParameterHom_halfScale hd, rootUnit,
    LaurentPolynomial.T_add, pow_add, ← HAdic.squareParameter_X_pow (k := ℂ) (A := ℂ),
    ← HAdic.squareParameter_X_pow (k := ℂ) (A := ℂ)]
  simp only [map_mul]
  ring

omit [DecidableEq I] in
/-- The factor of an index splits into those of the roots and that of the Cartan part. -/
theorem pbwScale_eq (J : PBWIndex w) :
    pbwScale D J = halfScale D J.1 * halfScale D J.2.2 *
      ∏ i, qPochhammer (T (2 * D.d i : ℤ)) (J.2.1 i) := by
  rw [pbwScale, halfScale, halfScale]
  ring

/-- The insertion of a Cartan exponent between two root exponents. -/
def cartanSlot {w : List I} (K : PBWIndex w) (l : I → ℕ) : PBWIndex w := (K.1, l, K.2.2)

omit [Fintype I] [DecidableEq I] in
/-- It is injective. -/
theorem cartanSlot_injective (K : PBWIndex w) : Function.Injective (cartanSlot K) :=
  fun _ _ h ↦ congrArg (fun J : PBWIndex w ↦ J.2.1) h

/-- A scaled element `F Q E` in the monomials. -/
theorem hasAdicSum_scaled_even (hd : ∀ i, (d i : ℂ) = D.d i) (M : Matrix I I ℂ)
    (K : PBWIndex w) (F E : FormalQuantumGroup D.a d) :
    HasAdicSum (X : PowerSeries ℂ)
      (fun l : I → ℕ ↦ (X ^ (2 * (cartanSlot K l).degree) * rootUnit D d K *
          evenExpansion D K.2.1 l) •
        rootLeg D.a d (0 : Fin 1) (F * Finset.univ.noncommProd
          (fun i ↦ constClass D.a d (cartanRow M i) ^ l i)
          (fun i _ j _ _ ↦ (commute_constClass_cartanRow D.a d M i j).pow_pow _ _) * E))
      (parameterHom (pbwScale D K) •
        rootLeg D.a d 0 (F * evenCartanMonomial D.a d M K.2.1 * E)) := by
  have hx : parameterHom (pbwScale D K) •
      rootLeg D.a d (0 : Fin 1) (F * evenCartanMonomial D.a d M K.2.1 * E) =
      ∑ f ∈ Fintype.piFinset fun i ↦ Finset.range (K.2.1 i + 1),
        (parameterHom (halfScale D K.1 * halfScale D K.2.2) *
          parameterHom (evenCoefficient D.d K.2.1 f)) •
          rootLeg D.a d 0 (F * mk D.a d (expSeries (k := ℂ)
            (∑ i, (evenExponent K.2.1 f i : ℂ) • cartanRow M i)) * E) := by
    rw [pbwScale_eq, map_mul, mul_smul]
    conv_lhs => arg 2; rw [show parameterHom _ = HAdic.squareParameter (k := ℂ)
      (formalParameterHom (∏ i, qPochhammer (T (2 * D.d i : ℤ)) (K.2.1 i))) from rfl]
    rw [← rootLeg_smul, map_prod, ← smul_mul_assoc, ← mul_smul_comm,
      prod_pochhammer_smul_evenCartanMonomial hd (fun i ↦ (D.d_pos i).ne') M,
      Finset.mul_sum, Finset.sum_mul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc, rootLeg_smul, smul_smul]
    rfl
  rw [hx]
  have hsum : ∀ s : Finset (I → ℕ), HasAdicSum (X : PowerSeries ℂ)
      (fun l ↦ ∑ f ∈ s, (parameterHom (halfScale D K.1 * halfScale D K.2.2) *
          parameterHom (evenCoefficient D.d K.2.1 f)) •
        (X ^ (2 * ∑ i, l i) * C (expCoefficient (fun i ↦ (evenExponent K.2.1 f i : ℂ)) l)) •
          rootLeg D.a d (0 : Fin 1) (F * Finset.univ.noncommProd
            (fun i ↦ constClass D.a d (cartanRow M i) ^ l i)
            (fun i _ j _ _ ↦ (commute_constClass_cartanRow D.a d M i j).pow_pow _ _) * E))
      (∑ f ∈ s, (parameterHom (halfScale D K.1 * halfScale D K.2.2) *
          parameterHom (evenCoefficient D.d K.2.1 f)) •
          rootLeg D.a d 0 (F * mk D.a d (expSeries (k := ℂ)
            (∑ i, (evenExponent K.2.1 f i : ℂ) • cartanRow M i)) * E)) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simpa [Pi.zero_def] using (HasAdicSum.zero (t := (X : PowerSeries ℂ))
        (M := RootPower D.a d 1) (ι := I → ℕ))
    | insert f s hf ih =>
      simp only [Finset.sum_insert hf]
      exact ((hasAdicSum_rootLeg_expSeries M _ F E).smul _).add ih
  convert hsum _ using 2 with l
  rw [evenExpansion, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [smul_smul, parameterHom_halfScale hd,
    show (cartanSlot K l).degree = (∑ r, K.1 r) + (∑ i, l i) + ∑ r, K.2.2 r from rfl]
  congr 1
  ring

/-- The exponent of `v` in the pairing of the two monomials of an index. -/
def evenPairingExponent (D : CartanDatum I) {w : List I} (J : PBWIndex w) : ℤ :=
  squareExponent D J.1 + squareExponent D J.2.2 +
    2 * (∑ r, (J.2.2 r : ℤ) * ∑ i, D.wordRoot w r i * D.d i) -
    2 * ∑ i, (D.d i : ℤ) * (((J.2.1 i + 1) / 2 : ℕ) : ℤ) ^ 2

/-- The pairing of two exponents in a Laurent polynomial. -/
theorem sum_sum_evenCoefficient (κ κ' : I → ℕ) :
    ∑ f ∈ Fintype.piFinset fun i ↦ Finset.range (κ i + 1),
      ∑ g ∈ Fintype.piFinset fun i ↦ Finset.range (κ' i + 1),
        evenCoefficient D.d κ f * evenCoefficient D.d κ' g *
          ∏ i, T (-(2 * D.d i * evenExponent κ f i * evenExponent κ' g i)) =
      if κ = κ' then T (-(2 * ∑ i, (D.d i : ℤ) * (((κ' i + 1) / 2 : ℕ) : ℤ) ^ 2)) *
        ∏ i, qPochhammer (T (2 * D.d i : ℤ)) (κ' i) else 0 := by
  have key : ∀ f : I → ℕ, ∑ g ∈ Fintype.piFinset fun i ↦ Finset.range (κ' i + 1),
      evenCoefficient D.d κ f * evenCoefficient D.d κ' g *
        ∏ i, T (-(2 * D.d i * evenExponent κ f i * evenExponent κ' g i)) =
      ∏ i, (binomialPoly (D.d i) (κ i)).coeff (f i) *
        binomialValue (D.d i) (κ' i) (evenExponent κ f i) := fun f ↦ by
    simp only [binomialValue_eq_sum, Finset.mul_sum, Finset.prod_univ_sum, evenCoefficient,
      Finset.prod_mul_distrib, mul_assoc]
    rfl
  simp only [key]
  simp only [evenExponent]
  rw [← Finset.prod_univ_sum (fun i ↦ Finset.range (κ i + 1)) fun i b ↦
    (binomialPoly (D.d i) (κ i)).coeff b *
      binomialValue (D.d i) (κ' i) ((b : ℤ) - (κ i / 2 : ℕ))]
  simp only [sum_coeff_mul_binomialValue]
  split_ifs with h
  · subst h
    simp only [if_true, Finset.prod_mul_distrib]
    congr 1
    induction (Finset.univ : Finset I) using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, mul_add, neg_add, LaurentPolynomial.T_add,
        ih, mul_assoc 2 (D.d i : ℤ)]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

omit [DecidableEq I] in
/-- The coefficient `∏ (-d_i) ^ l_i / l_i!` times the inverse of the Cartan unit of the clasp. -/
theorem expCoefficient_mul_expCoefficient (f g : I → ℂ) (l : I → ℕ) :
    expCoefficient f l * expCoefficient g l *
      (∏ i, algebraMap ℚ ℂ ((-1) ^ l i / (l i).factorial) * (((d i)⁻¹ ^ l i : ℂˣ) : ℂ))⁻¹ =
      expCoefficient (fun i ↦ -((d i : ℂ) * f i * g i)) l := by
  simp only [expCoefficient, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h1 : ((l i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : ((-1 : ℂ) ^ l i) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  simp only [map_div₀, map_pow, map_neg, map_one, map_natCast, Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val, inv_pow, neg_pow (_ * _), mul_pow]
  field_simp
  rw [← pow_mul, pow_mul', neg_one_sq, one_pow, mul_one]

/-- The terms of the value, summed. -/
theorem hasAdicSum_evenExpansion_mul (hd : ∀ i, (d i : ℂ) = D.d i) (κ κ' : I → ℕ) :
    HasAdicSum (X : PowerSeries ℂ)
      (fun l : I → ℕ ↦ X ^ (2 * ∑ i, l i) * (evenExpansion D κ l * evenExpansion D κ' l *
        C (∏ i, algebraMap ℚ ℂ ((-1) ^ l i / (l i).factorial) * (((d i)⁻¹ ^ l i : ℂˣ) : ℂ))⁻¹))
      (parameterHom (if κ = κ' then T (-(2 * ∑ i, (D.d i : ℤ) *
        (((κ' i + 1) / 2 : ℕ) : ℤ) ^ 2)) * ∏ i, qPochhammer (T (2 * D.d i :
          ℤ)) (κ' i) else 0)) := by
  rw [← sum_sum_evenCoefficient, ← Finset.sum_product', map_sum]
  have hval : ∀ p : (I → ℕ) × (I → ℕ),
      parameterHom (∏ i, T (-(2 * D.d i * evenExponent κ p.1 i * evenExponent κ' p.2 i))) =
        HAdic.squareParameter (k := ℂ) (QuantumGroup.formalExp
          (∑ i, -((d i : ℂ) * (evenExponent κ p.1 i : ℂ) * (evenExponent κ' p.2 i : ℂ))) :
            PowerSeries ℂ) := fun p ↦ by
    induction (Finset.univ : Finset I) using Finset.induction with
    | empty => simp [QuantumGroup.formalExp]
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, map_mul, ih, Finset.sum_insert hi, QuantumGroup.formalExp_add,
        Units.val_mul, map_mul, parameterHom_T, hd]
      congr 4
      push_cast
      simp [map_ofNat]
      ring
  simp only [map_mul, hval]
  have hsum : ∀ s : Finset ((I → ℕ) × (I → ℕ)), HasAdicSum (X : PowerSeries ℂ)
      (fun l ↦ ∑ p ∈ s, parameterHom (evenCoefficient D.d κ p.1) *
          parameterHom (evenCoefficient D.d κ' p.2) * (X ^ (2 * ∑ i, l i) * C (expCoefficient
            (fun i ↦ -((d i : ℂ) * (evenExponent κ p.1 i : ℂ) * (evenExponent κ' p.2 i : ℂ))) l)))
      (∑ p ∈ s, parameterHom (evenCoefficient D.d κ p.1) *
        parameterHom (evenCoefficient D.d κ' p.2) * HAdic.squareParameter (k := ℂ)
          (QuantumGroup.formalExp (∑ i, -((d i : ℂ) * (evenExponent κ p.1 i : ℂ) *
            (evenExponent κ' p.2 i : ℂ))) : PowerSeries ℂ)) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simpa [Pi.zero_def] using (HasAdicSum.zero (t := (X : PowerSeries ℂ))
        (M := PowerSeries ℂ) (ι := I → ℕ))
    | insert p s hp ih =>
      simp only [Finset.sum_insert hp]
      exact ((hasAdicSum_expCoefficient _).smul _).add ih
  convert hsum _ using 2 with l
  rw [evenExpansion, evenExpansion, Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← expCoefficient_mul_expCoefficient (d := d), map_mul, map_mul]
  ring

namespace IsStandardData

/-- The clasp values of the scaled even monomials: orthogonality. -/
theorem isClaspValue_evenMonomial (h : IsStandardData D d w) (J K : PBWIndex w)
    [Decidable (J = K)] :
    IsClaspValue D d w (parameterHom (pbwScale D K) • rootLeg D.a d 0 (evenDualMonomial D d w K))
      (parameterHom (pbwScale D J) • rootLeg D.a d 0 (evenMonomial D d w J))
      (if J = K then parameterHom (T (evenPairingExponent D J) * pbwScale D J) else 0) := by
  classical
  have hd := h.coe_scaling
  set U : PBWIndex w → PowerSeries ℂ :=
    fun P ↦ HAdic.squareParameter (k := ℂ) (claspUnit D d w P) with hUdef
  have hU : ∀ P, constantCoeff (U P) ≠ 0 := fun P ↦ by
    rw [hUdef, ← coeff_zero_eq_constantCoeff_apply, HAdic.coeff_squareParameter]
    simpa using constantCoeff_claspUnit_ne_zero (D := D) (d := d) P
  set c : PBWIndex w → PowerSeries ℂ := Function.extend (cartanSlot J)
    (fun l ↦ X ^ (cartanSlot J l).degree * rootUnit D d J * evenExpansion D J.2.1 l) 0 with hc
  set e : PBWIndex w → PowerSeries ℂ := Function.extend (cartanSlot K)
    (fun l ↦ X ^ (cartanSlot K l).degree * rootUnit D d K * evenExpansion D K.2.1 l *
      (U (cartanSlot K l))⁻¹) 0 with he
  refine ⟨h, e, c, ?_, ?_, ?_, ?_⟩
  · have hs := ((hasAdicSum_scaled_even (D := D) hd (gramMatrix D.a d)⁻¹ K
      (pbwMonomial D d w K.2.2 0 0) (pbwMonomial D d w 0 0 K.1)).extend_zero
        (cartanSlot_injective K))
    convert hs using 1
    · funext P
      by_cases hP : ∃ l, cartanSlot K l = P
      · obtain ⟨l, rfl⟩ := hP
        rw [he, (cartanSlot_injective K).extend_apply, (cartanSlot_injective K).extend_apply,
          claspDual, smul_smul]
        congr 1
        · show _ * (U (cartanSlot K l) * _) = _
          rw [mul_assoc, ← mul_assoc (U (cartanSlot K l))⁻¹,
            PowerSeries.inv_mul_cancel _ (hU _), two_mul, pow_add]
          ring
        · simp [cartanSlot, fundamentalMonomial, constClass_cartanRow_gram]
      · rw [he, Function.extend_apply' _ _ _ hP, Function.extend_apply' _ _ _ hP]
        simp
    · rfl
  · intro N
    refine ((finite_degree_lt (n := 1) (w := w) N).image fun P ↦ P 0).subset
      fun P hP ↦ ⟨fun _ ↦ P, ?_, rfl⟩
    by_contra hlt
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_one, not_lt] at hlt
    refine hP ?_
    by_cases hP' : ∃ l, cartanSlot J l = P
    · obtain ⟨l, rfl⟩ := hP'
      exact ⟨X ^ ((cartanSlot J l).degree - N) * rootUnit D d J * evenExpansion D J.2.1 l, by
        rw [hc, (cartanSlot_injective J).extend_apply, smul_eq_mul, ← mul_assoc, ← mul_assoc,
          ← pow_add, Nat.add_sub_cancel' hlt]⟩
    · exact ⟨0, by rw [hc, Function.extend_apply' _ _ _ hP']; simp⟩
  · have hs := ((hasAdicSum_scaled_even (D := D) hd (Matrix.diagonal fun i ↦ (d i : ℂ)) J
      (pbwMonomial D d w J.1 0 0) (pbwMonomial D d w 0 0 J.2.2)).extend_zero
        (cartanSlot_injective J))
    convert hs using 1
    · funext P
      by_cases hP : ∃ l, cartanSlot J l = P
      · obtain ⟨l, rfl⟩ := hP
        rw [hc, (cartanSlot_injective J).extend_apply, (cartanSlot_injective J).extend_apply,
          coreTensorBasis, smul_smul, List.ofFn_succ, List.ofFn_zero, List.prod_singleton,
          Fin.sum_univ_one]
        congr 1
        · rw [two_mul, pow_add]; ring
        · congr 1
          simp [pbwMonomial, cartanSlot, mul_assoc]
          simp [cartanMonomial, constClass_cartanRow_diagonal]
      · rw [hc, Function.extend_apply' _ _ _ hP, Function.extend_apply' _ _ _ hP]
        simp
    · rfl
  · by_cases hmn : J.1 = K.1 ∧ J.2.2 = K.2.2
    · have hslot : cartanSlot J = cartanSlot K := funext fun l ↦ by
        simp [cartanSlot, hmn.1, hmn.2]
      have hunit : rootUnit D d J = rootUnit D d K := by rw [rootUnit, rootUnit, hmn.1, hmn.2]
      set ρ : PowerSeries ℂ := HAdic.squareParameter (k := ℂ) (QuantumGroup.formalExp
        (-(∑ r, (K.2.2 r : ℂ) * ∑ i, (D.wordRoot w r i : ℂ) * (d i : ℂ))) : PowerSeries ℂ)
      have hρ : ρ * parameterHom (T (2 * ∑ r, (K.2.2 r : ℤ) * ∑ i, D.wordRoot w r i * D.d i)) =
          1 := by
        rw [parameterHom_T, ← map_mul, ← Units.val_mul, ← QuantumGroup.formalExp_add]
        simp_rw [hd]
        push_cast
        simp [map_ofNat, QuantumGroup.formalExp]
        simp [mul_comm (2 : ℂ), neg_add_cancel]
      set S := parameterHom (halfScale D K.1 * halfScale D K.2.2) with hS
      have hterm := ((hasAdicSum_evenExpansion_mul (D := D) hd K.2.1 J.2.1).smul
        (S * parameterHom (T (squareExponent D K.1 + squareExponent D K.2.2)) *
          parameterHom (T (2 * ∑ r, (K.2.2 r : ℤ) * ∑ i, D.wordRoot w r i * D.d i)))).extend_zero
        (cartanSlot_injective K)
      convert hterm using 1
      · funext P
        by_cases hP : ∃ l, cartanSlot K l = P
        · obtain ⟨l, rfl⟩ := hP
          rw [hc, he, hslot, hunit, (cartanSlot_injective K).extend_apply,
            (cartanSlot_injective K).extend_apply, (cartanSlot_injective K).extend_apply,
            Pi.smul_apply, smul_eq_mul, hS, parameterHom_halfScale hd]
          have hUl : U (cartanSlot K l) = ρ * HAdic.squareParameter (k := ℂ) (claspFactor d w K.1) *
              C (∏ i, algebraMap ℚ ℂ ((-1) ^ l i / (l i).factorial) *
                (((d i)⁻¹ ^ l i : ℂˣ) : ℂ)) * HAdic.squareParameter (k := ℂ)
              (claspFactor d w K.2.2) := by
            simp [hUdef, claspUnit, cartanSlot, ρ, map_mul, HAdic.squareParameter_C]
            ring
          have hinv := PowerSeries.mul_inv_cancel (U (cartanSlot K l)) (hU _)
          rw [hUl] at hinv ⊢
          set c1 := HAdic.squareParameter (k := ℂ) (claspFactor d w K.1)
          set c2 := HAdic.squareParameter (k := ℂ) (claspFactor d w K.2.2)
          set u := ∏ i, algebraMap ℚ ℂ ((-1) ^ l i / (l i).factorial) *
            (((d i)⁻¹ ^ l i : ℂˣ) : ℂ) with hu
          have hu0 : C u * C u⁻¹ = (1 : PowerSeries ℂ) := by
            rw [← map_mul, mul_inv_cancel₀, map_one]
            exact Finset.prod_ne_zero_iff.2 fun i _ ↦ mul_ne_zero
              ((map_ne_zero _).2 (div_ne_zero (pow_ne_zero _ (by norm_num))
                (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))) (Units.ne_zero _)
          have hR : rootUnit D d K = parameterHom (T (squareExponent D K.1 +
              squareExponent D K.2.2)) * c1 * c2 := by
            rw [rootUnit, map_mul, map_mul]
            rfl
          rw [show (cartanSlot K l).degree = (∑ r, K.1 r) + (∑ i, l i) + ∑ r, K.2.2 r from rfl,
            hR]
          linear_combination
            (-(X ^ ((∑ r, K.1 r) + (∑ i, l i) + ∑ r, K.2.2 r)) ^ 2 *
              parameterHom (T (squareExponent D K.1 + squareExponent D K.2.2)) ^ 2 * c1 ^ 2 *
              c2 ^ 2 * evenExpansion D K.2.1 l * evenExpansion D J.2.1 l *
              (ρ * c1 * C u * c2)⁻¹ * C u * C u⁻¹) * hρ +
            ((X ^ ((∑ r, K.1 r) + (∑ i, l i) + ∑ r, K.2.2 r)) ^ 2 *
              parameterHom (T (squareExponent D K.1 + squareExponent D K.2.2)) ^ 2 * c1 * c2 *
              parameterHom (T (2 * ∑ r, (K.2.2 r : ℤ) * ∑ i, D.wordRoot w r i * D.d i)) *
              evenExpansion D K.2.1 l * evenExpansion D J.2.1 l * C u⁻¹) * hinv +
            (-(X ^ ((∑ r, K.1 r) + (∑ i, l i) + ∑ r, K.2.2 r)) ^ 2 *
              parameterHom (T (squareExponent D K.1 + squareExponent D K.2.2)) ^ 2 * c1 ^ 2 *
              c2 ^ 2 * evenExpansion D K.2.1 l * evenExpansion D J.2.1 l *
              (ρ * c1 * C u * c2)⁻¹) * hu0
        · rw [hc, hslot, he, Function.extend_apply' _ _ _ hP, Function.extend_apply' _ _ _ hP,
            Function.extend_apply' _ _ _ hP]
          simp
      · have hiff : J = K ↔ K.2.1 = J.2.1 :=
          ⟨fun h ↦ by rw [h], fun h ↦ Prod.ext hmn.1 (Prod.ext h.symm hmn.2)⟩
        by_cases hJK : J = K
        · subst hJK
          rw [if_pos rfl, if_pos rfl, smul_eq_mul, hS, pbwScale_eq, evenPairingExponent,
            LaurentPolynomial.T_sub]
          simp only [LaurentPolynomial.T_add, map_mul]
          ring
        · rw [if_neg hJK, if_neg fun h ↦ hJK (hiff.2 h), map_zero, smul_zero]
    · rw [if_neg fun hJK ↦ hmn ⟨by rw [hJK], by rw [hJK]⟩]
      convert HasAdicSum.zero (t := (X : PowerSeries ℂ)) (M := PowerSeries ℂ) (ι := PBWIndex w)
        using 1
      funext P
      simp only [Pi.zero_apply]
      by_cases hP : ∃ l, cartanSlot K l = P
      · obtain ⟨l, rfl⟩ := hP
        rw [hc, Function.extend_apply' _ _ _ fun ⟨l', hl'⟩ ↦ hmn
          ⟨by simpa [cartanSlot] using congrArg (fun P : PBWIndex w ↦ P.1) hl',
            by simpa [cartanSlot] using congrArg (fun P : PBWIndex w ↦ P.2.2) hl'⟩]
        simp
      · rw [he, Function.extend_apply' _ _ _ hP]
        simp

end IsStandardData

end Canon.FormalQuantumGroup

end
