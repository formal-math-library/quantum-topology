import Canon.TorusLinkHomology.Variables
import Canon.Lemmas.Soergel.Hochschild
import Canon.Lemmas.Soergel.FullTwistTwo
import Canon.Lemmas.TorusLinkHomology.EliasHogancamp
import Canon.Lemmas.TorusLinkHomology.Expansion
import Canon.Soergel.Rouquier
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Tests for the variables `q`, `a`, `t`

The three substitutions `q = Q²`, `a = Q⁻²A`, `t = T²Q⁻²` one by one, the lattice of exponents that
they reach (a series without `a` lives in Hochschild degree zero, the series `1` in degree
`(0, 0, 0)`), the rules for multiplying a series by `q`, `a` or `t`, the agreement on polynomials
with the expansion of rational functions in the variables of Hogancamp and Mellit
(`HogancampMellit.expansionCoeff`), and the two Poincaré series that
the source writes in these variables: that of the polynomial ring in `n` variables of degree two,
`1 / (1 - q) ^ n`, and that of its Hochschild cohomology, `(1 + a) ^ n / (1 - q) ^ n`, which is
compared with the dimensions of the triply graded homology of the bimodule `R`, and for at most one
strand with the series `f_∅` and `f_0` of Elias and Hogancamp.  The last test is Theorem 1.6 of the
source on two strands: the homology of every word of the full twist `σ_1²`, whose closure is the
Hopf link, has the Poincaré series `f_00` in the variables `q`, `a`, `t`; here a power of `t`
occurs.
-/

namespace EliasHogancamp

namespace VariablesTests

open PowerSeries

/-- `q = Q²`. -/
theorem qatIndex_q : qatIndex 2 0 0 = some (1, 0, 0) := by decide

/-- `a = Q⁻²A`. -/
theorem qatIndex_a : qatIndex (-2) 1 0 = some (0, 1, 0) := by decide

/-- `t = T²Q⁻²`. -/
theorem qatIndex_t : qatIndex (-2) 0 2 = some (0, 0, 1) := by decide

/-- The constant monomial. -/
theorem qatIndex_one : qatIndex 0 0 0 = some (0, 0, 0) := by decide

/-- `q² a² = Q⁰A²`. -/
theorem qatIndex_q_sq_a_sq : qatIndex 0 2 0 = some (2, 2, 0) := by decide

/-- `q³ a t² = Q⁰AT⁴`. -/
theorem qatIndex_mixed : qatIndex 0 1 4 = some (3, 1, 2) := by decide

/-- An odd power of `T` is not reached: it would need `t ^ (1/2)`. -/
theorem qatIndex_odd_T : qatIndex 0 0 1 = none := by decide

/-- An odd power of `Q` alone is not reached. -/
theorem qatIndex_odd_Q : qatIndex 1 0 0 = none := by decide

/-- `Q⁻²` alone would be `q⁻¹`, which is no monomial of a power series in `q`. -/
theorem qatIndex_neg_Q : qatIndex (-2) 0 0 = none := by decide

/-- A negative power of `A` is not reached. -/
theorem qatIndex_neg_A : qatIndex 0 (-1) 0 = none := by decide

/-- A negative power of `T` is not reached. -/
theorem qatIndex_neg_T : qatIndex 2 0 (-2) = none := by decide

/-- The monomial `q ^ d * a ^ e * t ^ g` becomes `Q ^ (2d - 2e - 2g) * A ^ e * T ^ (2g)`, and
only these exponents are reached, each by one monomial. -/
theorem qatIndex_eq_some_iff (i j k : ℤ) (d e g : ℕ) :
    qatIndex i j k = some (d, e, g) ↔ i = 2 * d - 2 * e - 2 * g ∧ j = e ∧ k = 2 * g := by
  constructor
  · intro h
    unfold qatIndex at h
    split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hd, he, hg⟩ := h
    omega
  · rintro ⟨rfl, rfl, rfl⟩
    have h : (0 : ℤ) ≤ e ∧ (0 : ℤ) ≤ 2 * g ∧ (2 * (d : ℤ) - 2 * e - 2 * g) % 2 = 0 ∧
        (2 * (g : ℤ)) % 2 = 0 ∧ (0 : ℤ) ≤ 2 * d - 2 * e - 2 * g + 2 * e + 2 * g := by
      refine ⟨by omega, by omega, by omega, by omega, by omega⟩
    rw [qatIndex, if_pos h]
    have h1 : ((2 * (d : ℤ) - 2 * e - 2 * g + 2 * e + 2 * g) / 2).toNat = d := by omega
    have h2 : ((2 * (g : ℤ)) / 2).toNat = g := by omega
    rw [h1, h2, Int.toNat_natCast]

/-- Off the lattice there is no monomial. -/
theorem qatIndex_eq_none_iff (i j k : ℤ) :
    qatIndex i j k = none ↔ ∀ d e g : ℕ, ¬ (i = 2 * d - 2 * e - 2 * g ∧ j = e ∧ k = 2 * g) := by
  constructor
  · intro h d e g hc
    rw [(qatIndex_eq_some_iff i j k d e g).mpr hc] at h
    exact absurd h (by simp)
  · intro h
    cases hq : qatIndex i j k with
    | none => rfl
    | some p =>
      obtain ⟨d, e, g⟩ := p
      exact absurd ((qatIndex_eq_some_iff i j k d e g).mp hq) (h d e g)

/-- On the lattice, `qatCoeff` reads off the coefficient of `q ^ d * a ^ e * t ^ g`. -/
theorem qatCoeff_lattice (f : PowerSeries (MvPolynomial (Fin 2) ℤ)) (d e g : ℕ) :
    qatCoeff f (2 * d - 2 * e - 2 * g) e (2 * g) =
      MvPolynomial.coeff (Finsupp.single 0 e + Finsupp.single 1 g) (coeff d f) := by
  rw [qatCoeff, (qatIndex_eq_some_iff _ _ _ d e g).mpr ⟨rfl, rfl, rfl⟩]

/-- Off the lattice, `qatCoeff` vanishes. -/
theorem qatCoeff_eq_zero_of_none (f : PowerSeries (MvPolynomial (Fin 2) ℤ)) (i j k : ℤ)
    (h : qatIndex i j k = none) : qatCoeff f i j k = 0 := by
  rw [qatCoeff, h]

/-- A series in `q`, `a`, `t` has no term of odd `T`-degree: a space with such a Poincaré series
lives in even homological degrees. -/
theorem qatCoeff_odd_T (f : PowerSeries (MvPolynomial (Fin 2) ℤ)) (i j k : ℤ) (hk : k % 2 = 1) :
    qatCoeff f i j k = 0 := by
  apply qatCoeff_eq_zero_of_none
  rw [qatIndex, if_neg]
  omega

/-- A series in which `a` does not occur has no term of non-zero `A`-degree: a space with such a
Poincaré series is a bigraded space, placed in Hochschild degree zero. -/
theorem qatCoeff_eq_zero_of_a_free (f : PowerSeries (MvPolynomial (Fin 2) ℤ))
    (hf : ∀ (d : ℕ) (m : Fin 2 →₀ ℕ), m 0 ≠ 0 → MvPolynomial.coeff m (coeff d f) = 0)
    (i j k : ℤ) (hj : j ≠ 0) : qatCoeff f i j k = 0 := by
  unfold qatCoeff
  cases hq : qatIndex i j k with
  | none => rfl
  | some p =>
    obtain ⟨d, e, g⟩ := p
    obtain ⟨rfl, rfl, rfl⟩ := (qatIndex_eq_some_iff i j k d e g).mp hq
    refine hf d _ ?_
    have he : e ≠ 0 := fun h => hj (by rw [h]; rfl)
    simpa using he

/-- The constant series `1` is the Poincaré series of a space of rank one in degree `(0, 0, 0)`:
an ungraded module, regarded as a triply graded one. -/
theorem qatCoeff_one (i j k : ℤ) :
    qatCoeff 1 i j k = if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0 := by
  unfold qatCoeff
  cases hq : qatIndex i j k with
  | none =>
    rw [if_neg]
    rintro ⟨rfl, rfl, rfl⟩
    rw [qatIndex_one] at hq
    exact absurd hq (by simp)
  | some p =>
    obtain ⟨d, e, g⟩ := p
    obtain ⟨rfl, rfl, rfl⟩ := (qatIndex_eq_some_iff i j k d e g).mp hq
    simp only [coeff_one]
    by_cases hd : d = 0
    · subst hd
      rw [if_pos rfl, MvPolynomial.coeff_one]
      by_cases h0 : e = 0 ∧ g = 0
      · obtain ⟨rfl, rfl⟩ := h0
        simp
      · rw [if_neg, if_neg]
        · intro h
          apply h0
          omega
        · intro h
          apply h0
          have h1 := DFunLike.congr_fun h 0
          have h2 := DFunLike.congr_fun h 1
          simp at h1 h2
          exact ⟨h1.symm, h2.symm⟩
    · rw [if_neg hd, MvPolynomial.coeff_zero, if_neg]
      intro h
      omega

/-- `qatCoeff` is additive in the series. -/
theorem qatCoeff_add (f f' : PowerSeries (MvPolynomial (Fin 2) ℤ)) (i j k : ℤ) :
    qatCoeff (f + f') i j k = qatCoeff f i j k + qatCoeff f' i j k := by
  unfold qatCoeff
  cases qatIndex i j k with
  | none => simp
  | some p => simp

/-- Multiplication by `q` raises the `Q`-degree by two. -/
theorem qatCoeff_X_mul (f : PowerSeries (MvPolynomial (Fin 2) ℤ)) (i j k : ℤ) :
    qatCoeff (X * f) i j k = qatCoeff f (i - 2) j k := by
  unfold qatCoeff
  cases hq : qatIndex i j k with
  | none =>
    have h' : qatIndex (i - 2) j k = none := by
      rw [qatIndex_eq_none_iff] at hq ⊢
      intro d e g hc
      exact hq (d + 1) e g ⟨by push_cast; omega, hc.2.1, hc.2.2⟩
    rw [h']
  | some p =>
    obtain ⟨d, e, g⟩ := p
    obtain ⟨rfl, rfl, rfl⟩ := (qatIndex_eq_some_iff i j k d e g).mp hq
    cases d with
    | zero =>
      have h' : qatIndex (2 * ((0 : ℕ) : ℤ) - 2 * e - 2 * g - 2) e (2 * g) = none := by
        rw [qatIndex_eq_none_iff]
        intro d' e' g' hc
        omega
      rw [h']
      simp
    | succ d =>
      have h' : qatIndex (2 * ((d + 1 : ℕ) : ℤ) - 2 * e - 2 * g - 2) e (2 * g) =
          some (d, e, g) := by
        rw [qatIndex_eq_some_iff]
        refine ⟨by push_cast; omega, rfl, rfl⟩
      rw [h']
      simp only [PowerSeries.coeff_succ_X_mul]

/-- Multiplication by `a` lowers the `Q`-degree by two and raises the `A`-degree by one. -/
theorem qatCoeff_a_mul (f : PowerSeries (MvPolynomial (Fin 2) ℤ)) (i j k : ℤ) :
    qatCoeff (C (MvPolynomial.X 0) * f) i j k = qatCoeff f (i + 2) (j - 1) k := by
  unfold qatCoeff
  cases hq : qatIndex i j k with
  | none =>
    have h' : qatIndex (i + 2) (j - 1) k = none := by
      rw [qatIndex_eq_none_iff] at hq ⊢
      intro d e g hc
      exact hq d (e + 1) g ⟨by push_cast; omega, by push_cast; omega, hc.2.2⟩
    rw [h']
  | some p =>
    obtain ⟨d, e, g⟩ := p
    obtain ⟨rfl, rfl, rfl⟩ := (qatIndex_eq_some_iff i j k d e g).mp hq
    show MvPolynomial.coeff _ (coeff d (C (MvPolynomial.X 0) * f)) = _
    rw [PowerSeries.coeff_C_mul, MvPolynomial.coeff_X_mul']
    cases e with
    | zero =>
      have h' : qatIndex (2 * (d : ℤ) - 2 * ((0 : ℕ) : ℤ) - 2 * g + 2) (((0 : ℕ) : ℤ) - 1)
          (2 * g) = none := by
        rw [qatIndex_eq_none_iff]
        intro d' e' g' hc
        omega
      rw [h']
      simp
    | succ e =>
      have h' : qatIndex (2 * (d : ℤ) - 2 * ((e + 1 : ℕ) : ℤ) - 2 * g + 2)
          (((e + 1 : ℕ) : ℤ) - 1) (2 * g) = some (d, e, g) := by
        rw [qatIndex_eq_some_iff]
        refine ⟨by push_cast; omega, by push_cast; omega, rfl⟩
      rw [h']
      have hm : (0 : Fin 2) ∈
          (Finsupp.single (0 : Fin 2) (e + 1) + Finsupp.single 1 g).support := by
        simp
      rw [if_pos hm]
      congr 1
      ext x
      fin_cases x <;> simp

/-- Multiplication by `t` lowers the `Q`-degree by two and raises the `T`-degree by two. -/
theorem qatCoeff_t_mul (f : PowerSeries (MvPolynomial (Fin 2) ℤ)) (i j k : ℤ) :
    qatCoeff (C (MvPolynomial.X 1) * f) i j k = qatCoeff f (i + 2) j (k - 2) := by
  unfold qatCoeff
  cases hq : qatIndex i j k with
  | none =>
    have h' : qatIndex (i + 2) j (k - 2) = none := by
      rw [qatIndex_eq_none_iff] at hq ⊢
      intro d e g hc
      exact hq d e (g + 1) ⟨by push_cast; omega, hc.2.1, by push_cast; omega⟩
    rw [h']
  | some p =>
    obtain ⟨d, e, g⟩ := p
    obtain ⟨rfl, rfl, rfl⟩ := (qatIndex_eq_some_iff i j k d e g).mp hq
    show MvPolynomial.coeff _ (coeff d (C (MvPolynomial.X 1) * f)) = _
    rw [PowerSeries.coeff_C_mul, MvPolynomial.coeff_X_mul']
    cases g with
    | zero =>
      have h' : qatIndex (2 * (d : ℤ) - 2 * e - 2 * ((0 : ℕ) : ℤ) + 2) e
          (2 * ((0 : ℕ) : ℤ) - 2) = none := by
        rw [qatIndex_eq_none_iff]
        intro d' e' g' hc
        omega
      rw [h']
      simp
    | succ g =>
      have h' : qatIndex (2 * (d : ℤ) - 2 * e - 2 * ((g + 1 : ℕ) : ℤ) + 2) e
          (2 * ((g + 1 : ℕ) : ℤ) - 2) = some (d, e, g) := by
        rw [qatIndex_eq_some_iff]
        refine ⟨by push_cast; omega, rfl, by push_cast; omega⟩
      rw [h']
      have hm : (1 : Fin 2) ∈
          (Finsupp.single (0 : Fin 2) e + Finsupp.single 1 (g + 1)).support := by
        simp
      rw [if_pos hm]
      congr 1
      ext x
      fin_cases x <;> simp

/-- The series `q` has coefficient `1` at `Q²`. -/
theorem qatCoeff_q : qatCoeff X 2 0 0 = 1 := by
  rw [qatCoeff, show qatIndex 2 0 0 = some (1, 0, 0) by decide]
  simp

/-- The series `a` has coefficient `1` at `Q⁻²A`. -/
theorem qatCoeff_a : qatCoeff (C (MvPolynomial.X 0)) (-2) 1 0 = 1 := by
  rw [qatCoeff, show qatIndex (-2) 1 0 = some (0, 1, 0) by decide]
  simp

/-- The series `t` has coefficient `1` at `Q⁻²T²`. -/
theorem qatCoeff_t : qatCoeff (C (MvPolynomial.X 1)) (-2) 0 2 = 1 := by
  rw [qatCoeff, show qatIndex (-2) 0 2 = some (0, 0, 1) by decide]
  simp

/-- The series `q² a²` has coefficient `1` at `Q⁰A²`. -/
theorem qatCoeff_q_sq_a_sq :
    qatCoeff (monomial 2 (MvPolynomial.X 0 ^ 2)) 0 2 0 = 1 := by
  rw [qatCoeff, show qatIndex 0 2 0 = some (2, 2, 0) by decide]
  simp [MvPolynomial.coeff_X_pow]

/-- A formula for the coefficients at the exponents `(2d - 2e - 2g, e, 2g)` that vanishes
elsewhere gives all coefficients. -/
theorem qatCoeff_eq_ite_of_lattice (f : PowerSeries (MvPolynomial (Fin 2) ℤ))
    (P : ℤ → ℤ → ℤ → Prop) [∀ i j k, Decidable (P i j k)] (v : ℤ → ℤ → ℤ → ℤ)
    (h1 : ∀ d e g : ℕ, qatCoeff f (2 * d - 2 * e - 2 * g) e (2 * g) =
      if P (2 * d - 2 * e - 2 * g) e (2 * g) then v (2 * d - 2 * e - 2 * g) e (2 * g) else 0)
    (h2 : ∀ i j k, P i j k → ∃ d e g : ℕ, i = 2 * d - 2 * e - 2 * g ∧ j = e ∧ k = 2 * g)
    (i j k : ℤ) : qatCoeff f i j k = if P i j k then v i j k else 0 := by
  cases hq : qatIndex i j k with
  | none =>
    rw [qatCoeff_eq_zero_of_none f i j k hq, if_neg]
    intro hP
    obtain ⟨d, e, g, h⟩ := h2 i j k hP
    exact (qatIndex_eq_none_iff i j k).mp hq d e g h
  | some p =>
    obtain ⟨d, e, g⟩ := p
    obtain ⟨rfl, rfl, rfl⟩ := (qatIndex_eq_some_iff i j k d e g).mp hq
    exact h1 d e g

/-- `qatCoeff` commutes with multiplication by an integer. -/
theorem qatCoeff_zsmul (c : ℤ) (f : PowerSeries (MvPolynomial (Fin 2) ℤ)) (i j k : ℤ) :
    qatCoeff (c • f) i j k = c * qatCoeff f i j k := by
  unfold qatCoeff
  cases qatIndex i j k with
  | none => simp
  | some p => simp only [map_zsmul, MvPolynomial.coeff_smul, smul_eq_mul]

/-- The two ways of the library to read a series in `q`, `a`, `t` agree on polynomials: for a
polynomial `p` in three variables with integer coefficients, the coefficient of
`Q ^ i * A ^ j * T ^ k` that `qatCoeff` reads off `p(q, t, a)`, taken as a power series in `q` over
`ℤ[a, t]`, is the coefficient that `HogancampMellit.expansionCoeff` reads off `p(q, t, a)`, taken
as a rational function in the variables `q`, `t`, `a` of Hogancamp and Mellit. -/
theorem qatCoeff_aeval_eq_expansionCoeff (p : MvPolynomial (Fin 3) ℤ) (i j k : ℤ) :
    (qatCoeff (MvPolynomial.aeval
        ![(X : PowerSeries (MvPolynomial (Fin 2) ℤ)), C (MvPolynomial.X 1), C (MvPolynomial.X 0)]
        p) i j k : ℚ) =
      HogancampMellit.expansionCoeff
        (MvPolynomial.aeval ![HogancampMellit.q, HogancampMellit.t, HogancampMellit.a] p)
        i j k := by
  have hz : ∀ (c : ℤ) (x : FractionRing (MvPolynomial (Fin 3) ℚ)) (i j k : ℤ),
      HogancampMellit.expansionCoeff (c • x) i j k =
        c * HogancampMellit.expansionCoeff x i j k := by
    intro c x i j k
    induction c using Int.induction_on with
    | zero => simp [HogancampMellit.expansionCoeff_zero]
    | succ n ih =>
      rw [add_smul, one_smul, HogancampMellit.expansionCoeff_add, ih]; push_cast; ring
    | pred n ih =>
      rw [sub_smul, one_smul, HogancampMellit.expansionCoeff_sub, ih]; push_cast; ring
  induction p using MvPolynomial.induction_on generalizing i j k with
  | C c =>
    have e₁ : ((c : ℤ) : PowerSeries (MvPolynomial (Fin 2) ℤ)) = c • 1 := (zsmul_one c).symm
    have e₂ : ((c : ℤ) : FractionRing (MvPolynomial (Fin 3) ℚ)) = c • 1 := (zsmul_one c).symm
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, eq_intCast, eq_intCast, e₁, e₂,
      qatCoeff_zsmul, qatCoeff_one, hz, HogancampMellit.expansionCoeff_one]
    by_cases h : i = 0 ∧ j = 0 ∧ k = 0
    · simp [h]
    · simp [h]
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, map_add, qatCoeff_add, HogancampMellit.expansionCoeff_add, Int.cast_add, h₁, h₂]
  | mul_X p n h =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, mul_comm,
      mul_comm (MvPolynomial.aeval _ p)]
    fin_cases n
    · exact (congrArg _ (qatCoeff_X_mul _ i j k)).trans
        ((h _ _ _).trans (HogancampMellit.expansionCoeff_q_mul _ i j k).symm)
    · exact (congrArg _ (qatCoeff_t_mul _ i j k)).trans
        ((h _ _ _).trans (HogancampMellit.expansionCoeff_t_mul _ i j k).symm)
    · exact (congrArg _ (qatCoeff_a_mul _ i j k)).trans
        ((h _ _ _).trans (HogancampMellit.expansionCoeff_a_mul _ i j k).symm)

/-- The coefficients of `1 / (1 - q) ^ n` count the monomials in `n` variables. -/
theorem coeff_geometric_pow (n d : ℕ) :
    coeff d ((PowerSeries.mk 1 : PowerSeries (MvPolynomial (Fin 2) ℤ)) ^ n) =
      (Nat.multichoose n d : MvPolynomial (Fin 2) ℤ) := by
  cases n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    cases d with
    | zero => simp
    | succ d => simp
  | succ m =>
    have h : (m + d).choose m = Nat.multichoose (m + 1) d := by
      rw [Nat.multichoose_eq, show m + 1 + d - 1 = m + d by omega, Nat.choose_symm_add]
    rw [PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk, h]

/-- The coefficients of `(1 + a) ^ n` are binomial coefficients. -/
theorem coeff_one_add_a_pow (n e g : ℕ) :
    MvPolynomial.coeff (Finsupp.single 0 e + Finsupp.single 1 g)
      ((1 + MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ n) =
      if g = 0 then (n.choose e : ℤ) else 0 := by
  rw [add_comm (1 : MvPolynomial (Fin 2) ℤ), add_pow]
  simp only [one_pow, mul_one, MvPolynomial.coeff_sum]
  have key : ∀ m : ℕ, MvPolynomial.coeff (Finsupp.single 0 e + Finsupp.single 1 g)
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ m * (n.choose m : MvPolynomial (Fin 2) ℤ)) =
      if m = e ∧ g = 0 then (n.choose m : ℤ) else 0 := by
    intro m
    rw [mul_comm, ← MvPolynomial.C_eq_coe_nat, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X_pow]
    by_cases h : m = e ∧ g = 0
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · have h1 : ¬ (Finsupp.single (0 : Fin 2) m = Finsupp.single 0 e + Finsupp.single 1 g) := by
        intro h'
        have h0 := congrArg (fun x => x 0) h'
        have h1 := congrArg (fun x => x 1) h'
        simp at h0 h1
        omega
      rw [if_neg h1, if_neg h]
      simp
  simp only [key]
  by_cases hg : g = 0
  · subst hg
    simp only [and_true]
    by_cases he : e ≤ n
    · rw [Finset.sum_ite_eq' (Finset.range (n + 1)) e, if_pos (by simp; omega)]
      simp
    · rw [Finset.sum_eq_zero, Nat.choose_eq_zero_of_lt (by omega)]
      · simp
      · intro m hm
        have : m ≠ e := by
          simp only [Finset.mem_range] at hm
          omega
        rw [if_neg this]
  · simp [hg]

/-- The homogeneous polynomials of degree `d` in `n` variables form a space whose dimension is the
number of monomials of degree `d`. -/
theorem finrank_homogeneousSubmodule (n d : ℕ) :
    Module.finrank ℚ (MvPolynomial.homogeneousSubmodule (Fin n) ℚ d) = Nat.multichoose n d := by
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  have hfin : {m : Fin n →₀ ℕ | m.degree = d} =
      ((Finset.univ : Finset (Fin n)).finsuppAntidiag d : Set (Fin n →₀ ℕ)) := by
    ext m
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [hfin, LinearEquiv.finrank_eq (AddMonoidAlgebra.supportedEquivFinsupp _),
    Module.finrank_finsupp_self]
  simp [Finset.card_finsuppAntidiag_nat_eq_multichoose]

/-- The polynomial ring in `n` variables of degree two has Poincaré series `1 / (1 - q) ^ n`: the
coefficient at `Q ^ i` for even `i ≥ 0` is the dimension of the space of homogeneous polynomials
of degree `i / 2`, and all other coefficients vanish. -/
theorem qatCoeff_polynomialRing (n : ℕ) (i j k : ℤ) :
    qatCoeff (PowerSeries.mk 1 ^ n) i j k =
      if 0 ≤ i ∧ i % 2 = 0 ∧ j = 0 ∧ k = 0 then
        (Module.finrank ℚ (MvPolynomial.homogeneousSubmodule (Fin n) ℚ (i / 2).toNat) : ℤ)
      else 0 := by
  refine qatCoeff_eq_ite_of_lattice _ (fun i j k => 0 ≤ i ∧ i % 2 = 0 ∧ j = 0 ∧ k = 0)
    (fun i _ _ => (Module.finrank ℚ
      (MvPolynomial.homogeneousSubmodule (Fin n) ℚ (i / 2).toNat) : ℤ)) ?_ ?_ i j k
  · intro d e g
    rw [qatCoeff_lattice, coeff_geometric_pow, ← MvPolynomial.C_eq_coe_nat,
      MvPolynomial.coeff_C, finrank_homogeneousSubmodule]
    by_cases hc : e = 0 ∧ g = 0
    · obtain ⟨rfl, rfl⟩ := hc
      have h2 : ((2 * (d : ℤ) - 2 * ((0 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ)) / 2).toNat = d := by
        omega
      rw [if_pos (by simp), if_pos (by refine ⟨by omega, by omega, by simp, by simp⟩), h2]
    · have h1 : ¬ ((0 : Fin 2 →₀ ℕ) = Finsupp.single 0 e + Finsupp.single 1 g) := by
        intro h'
        have h0 := congrArg (fun m => m 0) h'
        have h1 := congrArg (fun m => m 1) h'
        simp at h0 h1
        omega
      rw [if_neg h1, if_neg (by omega)]
  · rintro i j k ⟨h0, h1, rfl, rfl⟩
    exact ⟨(i / 2).toNat, 0, 0, by omega, by simp, by simp⟩

/-- The series `(1 + a) ^ n / (1 - q) ^ n`, which the source gives for the Hochschild cohomology
of the polynomial ring in `n` variables: the coefficient at `Q ^ i * A ^ j` is the number of
`j`-element sets of variables times the number of monomials of degree `i / 2 + j`, and all
coefficients with a power of `T` vanish. -/
theorem qatCoeff_one_add_a_pow_mul_geometric_pow (n : ℕ) (i j k : ℤ) :
    qatCoeff (C ((1 + MvPolynomial.X 0) ^ n) * PowerSeries.mk 1 ^ n) i j k =
      if 0 ≤ j ∧ k = 0 ∧ i % 2 = 0 ∧ 0 ≤ i + 2 * j then
        (n.choose j.toNat : ℤ) * Nat.multichoose n ((i + 2 * j) / 2).toNat else 0 := by
  refine qatCoeff_eq_ite_of_lattice _ (fun i j k => 0 ≤ j ∧ k = 0 ∧ i % 2 = 0 ∧ 0 ≤ i + 2 * j)
    (fun i j _ => (n.choose j.toNat : ℤ) * Nat.multichoose n ((i + 2 * j) / 2).toNat) ?_ ?_ i j k
  · intro d e g
    rw [qatCoeff_lattice, PowerSeries.coeff_C_mul, coeff_geometric_pow,
      ← MvPolynomial.C_eq_coe_nat, mul_comm ((1 + MvPolynomial.X 0) ^ n),
      MvPolynomial.coeff_C_mul, mul_comm, coeff_one_add_a_pow]
    by_cases hg : g = 0
    · subst hg
      have h2 : ((2 * (d : ℤ) - 2 * (e : ℤ) - 2 * ((0 : ℕ) : ℤ) + 2 * (e : ℤ)) / 2).toNat = d := by
        omega
      rw [if_pos rfl, if_pos (by refine ⟨by omega, by simp, by omega, by omega⟩), h2,
        Int.toNat_natCast]
    · rw [if_neg hg, if_neg (by omega)]
      simp
  · rintro i j k ⟨h0, rfl, h1, h2⟩
    exact ⟨((i + 2 * j) / 2).toNat, j.toNat, 0, by omega, by omega, by simp⟩

/-- The second example of the source, for the homology itself: the triply graded homology of the
polynomial ring in `n` variables, that is the Hochschild cohomology of the bimodule `R` with its
three gradings, has Poincaré series `(1 + a) ^ n / (1 - q) ^ n`: the dimension of its part of
degree `(i, j, k)` is the coefficient of `Q ^ i * A ^ j * T ^ k` in that series. -/
theorem finrank_HHH_regular (n : ℕ) (i j k : ℤ) :
    (Module.finrank ℚ (Soergel.HHH (Soergel.regular ℚ n) i j k) : ℤ) =
      qatCoeff (C ((1 + MvPolynomial.X 0) ^ n) * PowerSeries.mk 1 ^ n) i j k := by
  rw [Soergel.HHH.finrank_regular_eq, qatCoeff_one_add_a_pow_mul_geometric_pow]
  by_cases h : k = 0 ∧ 0 ≤ j ∧ 0 ≤ i + 2 * j ∧ Even i
  · rw [if_pos h, if_pos ⟨h.2.1, h.1, Int.even_iff.mp h.2.2.2, h.2.2.1⟩]
    push_cast
    rfl
  · rw [if_neg h, if_neg fun h' => h ⟨h'.2.1, h'.1, h'.2.2.2, Int.even_iff.mpr h'.2.2.1⟩]
    rfl

/-- Theorem 1.6 of the source on at most one strand, where the full twist is the empty braid and
its complex is the polynomial ring in `n ≤ 1` variables: in every degree `(i, j, k)` the dimension
of the triply graded homology is the coefficient of `Q ^ i * A ^ j * T ^ k` in the series of the
zero sequence of length `n`, that is in `f_∅ = 1` or in `f_0 = (1 + a) / (1 - q)`. -/
theorem finrank_HHH_rouquierEH_of_le_one (n : ℕ) (hn : n ≤ 1) (w : List (Fin (n - 1) × Bool))
    (i j k : ℤ) :
    (Module.finrank ℚ (Soergel.HHH (Soergel.rouquierEH ℚ n w) i j k) : ℤ) =
      qatCoeff (C ((1 + MvPolynomial.X 0) ^ n) * PowerSeries.mk 1 ^ n) i j k := by
  have hw : w = [] := by
    cases w with
    | nil => rfl
    | cons x _ => exact absurd x.1.2 (by omega)
  subst hw
  exact finrank_HHH_regular n i j k

/-- The power series in `q` over `ℤ[a, t]` that the three rules of Elias and Hogancamp determine
for the sequence `00` is `q (1 + a)² / (1 - q)² + t (1 + a) / (1 - q) + a (1 + a) / (1 - q)`, the
expansion of their rational function `f_00`. -/
theorem series_false_false :
    series [false, false] =
      X * (C ((1 + MvPolynomial.X 0) ^ 2) * PowerSeries.mk 1 ^ 2) +
        C (MvPolynomial.X 1) * (C ((1 + MvPolynomial.X 0) ^ 1) * PowerSeries.mk 1 ^ 1) +
        C (MvPolynomial.X 0) * (C ((1 + MvPolynomial.X 0) ^ 1) * PowerSeries.mk 1 ^ 1) := by
  have h1 : series [false, false] = mk 1 * series [true, false] :=
    series_append_false_of_not_mem (v := [false]) (by simp)
  have h2 : series [true, false] = X * series [false, true] + series [true, true] :=
    series_append_false [true]
  have h3 : series [false, true] = C (1 + MvPolynomial.X 0) * series [false] := by
    have h := series_append_true [false]
    simpa using h
  have h4 : series [false] = mk 1 * series [true] :=
    series_append_false_of_not_mem (v := []) (by simp)
  have h5 : series [true] = C (1 + MvPolynomial.X 0) := by
    have h := series_append_true []
    simpa [series_nil] using h
  have h6 : series [true, true] = C (MvPolynomial.X 1 + MvPolynomial.X 0) * series [true] := by
    have h := series_append_true [true]
    simpa using h
  rw [h1, h2, h3, h4, h6, h5]
  simp only [map_add, map_pow, map_one, pow_one]
  ring

/-- The series `f_00` in the gradings `Q`, `A`, `T`: its coefficient of `Q ^ i * A ^ j * T ^ k` is
the sum of three dimensions of the Hochschild cohomology of polynomial rings, for the three terms
`q (1 + a)² / (1 - q)²`, `t (1 + a) / (1 - q)` and `a (1 + a) / (1 - q)`. -/
theorem qatCoeff_series_false_false (i j k : ℤ) :
    qatCoeff
        (X * (C ((1 + MvPolynomial.X 0) ^ 2) * PowerSeries.mk 1 ^ 2) +
          C (MvPolynomial.X 1) * (C ((1 + MvPolynomial.X 0) ^ 1) * PowerSeries.mk 1 ^ 1) +
          C (MvPolynomial.X 0) * (C ((1 + MvPolynomial.X 0) ^ 1) * PowerSeries.mk 1 ^ 1))
        i j k =
      (Module.finrank ℚ (Soergel.HHH (Soergel.regular ℚ 2) (i - 2) j k) : ℤ) +
        Module.finrank ℚ (Soergel.HHH (Soergel.regular ℚ 1) (i + 2) j (k - 2)) +
        Module.finrank ℚ (Soergel.HHH (Soergel.regular ℚ 1) (i + 2) (j - 1) k) := by
  rw [qatCoeff_add, qatCoeff_add, qatCoeff_X_mul, qatCoeff_t_mul,
    qatCoeff_a_mul, finrank_HHH_regular, finrank_HHH_regular, finrank_HHH_regular]

/-- The homology of the unknot: the triply graded homology of the polynomial ring in one variable
has dimension one in the tridegrees `Q^a A^j T^0` with `j = 0, 1` and `a + 2 j` even and
nonnegative, and vanishes elsewhere. -/
theorem finrank_HHH_regular_one (a j b : ℤ) :
    Module.finrank ℚ (Soergel.HHH (Soergel.regular ℚ 1) a j b) =
      if b = 0 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ a + 2 * j ∧ Even a then 1 else 0 := by
  rw [Soergel.HHH.finrank_regular_eq]
  by_cases h : b = 0 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ a + 2 * j ∧ Even a
  · obtain ⟨hb, hj, ha, hev⟩ := h
    rw [if_pos ⟨hb, by omega, ha, hev⟩, if_pos ⟨hb, hj, ha, hev⟩, Nat.multichoose_one, mul_one]
    rcases hj with rfl | rfl <;> rfl
  · rw [if_neg h]
    split_ifs with h'
    · obtain ⟨hb, hj, ha, hev⟩ := h'
      have h2 : 2 ≤ j.toNat := by
        by_contra hlt
        exact h ⟨hb, by omega, ha, hev⟩
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    · rfl

/-- **Theorem 1.6 of the source on two strands**, for every braid word `w` of the full twist
`Δ_2² = σ_1²`, whose closure is the Hopf link: the triply graded homology of the Rouquier complex
of `w` over `ℚ[x_1, x_2]` is finite-dimensional in every tridegree, its dimension in the tridegree
`Q ^ i * A ^ j * T ^ k` is the coefficient of that monomial in `f_00(q, a, t)` for `q = Q²`,
`a = Q⁻²A`, `t = T²Q⁻²`, and it vanishes in odd homological degrees. Here `f_00` is written as
the power series `q (1 + a)² / (1 - q)² + t (1 + a) / (1 - q) + a (1 + a) / (1 - q)`. -/
theorem finrank_HHH_rouquierEH_fullTwist_two (w : List (Fin (2 - 1) × Bool))
    (hw : Braid.BraidGroup.mk 2 (FreeGroup.mk w) = Braid.garside 2 ^ 2) :
    (∀ i j k : ℤ, Module.Finite ℚ (Soergel.HHH (Soergel.rouquierEH ℚ 2 w) i j k) ∧
        (Module.finrank ℚ (Soergel.HHH (Soergel.rouquierEH ℚ 2 w) i j k) : ℤ) =
          qatCoeff
            (X * (C ((1 + MvPolynomial.X 0) ^ 2) * PowerSeries.mk 1 ^ 2) +
              C (MvPolynomial.X 1) * (C ((1 + MvPolynomial.X 0) ^ 1) * PowerSeries.mk 1 ^ 1) +
              C (MvPolynomial.X 0) * (C ((1 + MvPolynomial.X 0) ^ 1) * PowerSeries.mk 1 ^ 1))
            i j k) ∧
      ∀ i j k : ℤ, Odd k → Subsingleton (Soergel.HHH (Soergel.rouquierEH ℚ 2 w) i j k) := by
  refine ⟨fun i j k => ⟨Soergel.FullTwistTwo.finite_HHH_rouquierEH ℚ w hw i j k, ?_⟩,
    fun i j k hk => ?_⟩
  · rw [Soergel.FullTwistTwo.finrank_HHH_rouquierEH ℚ w hw, qatCoeff_series_false_false,
      Soergel.Crossing.finrank_HHH_positiveHM, Soergel.Crossing.finrank_HHH_negativeHM,
      finrank_HHH_regular_one, finrank_HHH_regular_one]
    by_cases h0 : k = 0
    · subst h0
      simp only [Int.even_iff, true_and]
      split_ifs <;> push_cast <;> omega
    · rw [Soergel.HHH.finrank_regular_eq ℚ 2 (i - 2) j k]
      simp only [Int.even_iff, true_and]
      split_ifs <;> push_cast <;> omega
  · have := Soergel.FullTwistTwo.finite_HHH_rouquierEH ℚ w hw i j k
    refine (Module.finrank_zero_iff (R := ℚ)).mp ?_
    rw [Soergel.FullTwistTwo.finrank_HHH_rouquierEH ℚ w hw, if_neg, if_neg]
    · rintro rfl
      exact absurd hk (by decide)
    · rintro rfl
      exact absurd hk (by decide)

end VariablesTests

end EliasHogancamp
