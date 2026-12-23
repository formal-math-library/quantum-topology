import Canon.QHolonomic.Specialization
import Canon.QHolonomic.OneVarQWeylAlgebra
import Canon.Lemmas.QHolonomic.Relations
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for the classical specialisation of the `q`-Weyl algebra

Values of `QHolonomic.QWeylAlgebra.specialization` on the generators, the scalars, the ordered
monomials and at the points of the plane; it is onto when the map of the scalars is, it kills the
commutator `E Q - Q E`, which is not zero over `ℤ[q^±1]`, and its kernel is what `q - 1` divides
when that is true of the scalars; the classical limits of the recurrence of the unknot and of the
recurrence of the right-handed trefoil; on `ℤ[q^±1]⟨Q, E⟩/(E Q = q Q E)` it is the one ring map
onto `ℤ[E, Q]` with `Q ↦ Q`, `E ↦ E`, `q ↦ 1`, with kernel the multiples of `q - 1`.
-/

namespace QHolonomic

open MvPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The shift `E` goes to the first variable. -/
theorem specialization_apply_E (φ : R →+* S) (q : R) (hq : φ q = 1) :
    QWeylAlgebra.specialization φ q hq (QWeylAlgebra.E q ()) = X 0 := by
  let _ := φ.toAlgebra
  exact QWeylAlgebra.lift_E _ _ ()

/-- The operator `Q` goes to the second variable. -/
theorem specialization_apply_Q (φ : R →+* S) (q : R) (hq : φ q = 1) :
    QWeylAlgebra.specialization φ q hq (QWeylAlgebra.Q q ()) = X 1 := by
  let _ := φ.toAlgebra
  exact QWeylAlgebra.lift_Q _ _ ()

/-- Scalars are evaluated by `φ`; in particular `q` goes to `1`. -/
theorem specialization_apply_algebraMap (φ : R →+* S) (q : R) (hq : φ q = 1) (r : R) :
    QWeylAlgebra.specialization φ q hq (algebraMap R _ r) = C (φ r) ∧
      QWeylAlgebra.specialization φ q hq (algebraMap R _ q) = 1 := by
  let _ := φ.toAlgebra
  have h : ∀ r : R, QWeylAlgebra.specialization φ q hq (algebraMap R _ r) = C (φ r) :=
    fun r => AlgHom.commutes _ r
  exact ⟨h r, by rw [h, hq, map_one]⟩

/-- An ordered monomial goes to the monomial with the same exponents. -/
theorem specialization_monomial (φ : R →+* S) (q : R) (hq : φ q = 1) (r : R) (a b : ℕ) :
    QWeylAlgebra.specialization φ q hq
        (r • (QWeylAlgebra.Q q () ^ b * QWeylAlgebra.E q () ^ a)) =
      C (φ r) * (X 0 ^ a * X 1 ^ b) := by
  rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_pow, specialization_apply_E,
    specialization_apply_Q, (specialization_apply_algebraMap φ q hq r).1,
    mul_comm (X 1 ^ b : MvPolynomial (Fin 2) S)]

/-- The value at the point `(E, Q) = (x, y)` of the specialisation of an ordered monomial. -/
theorem eval_specialization_monomial (φ : R →+* S) (q : R) (hq : φ q = 1) (r : R) (a b : ℕ)
    (x y : S) :
    eval ![x, y] (QWeylAlgebra.specialization φ q hq
        (r • (QWeylAlgebra.Q q () ^ b * QWeylAlgebra.E q () ^ a))) = φ r * (x ^ a * y ^ b) := by
  rw [specialization_monomial]
  simp

/-- The specialisation is onto the polynomial ring when `φ` is onto. -/
theorem specialization_surjective (φ : R →+* S) (q : R) (hq : φ q = 1)
    (hφ : Function.Surjective φ) :
    Function.Surjective (QWeylAlgebra.specialization φ q hq) := by
  intro f
  induction f using MvPolynomial.induction_on with
  | C s =>
    obtain ⟨r, rfl⟩ := hφ s
    exact ⟨_, (specialization_apply_algebraMap φ q hq r).1⟩
  | add f g hf hg =>
    obtain ⟨P, rfl⟩ := hf
    obtain ⟨P', rfl⟩ := hg
    exact ⟨P + P', map_add _ _ _⟩
  | mul_X f i hf =>
    obtain ⟨P, rfl⟩ := hf
    fin_cases i
    · exact ⟨P * QWeylAlgebra.E q (), by rw [map_mul, specialization_apply_E]; rfl⟩
    · exact ⟨P * QWeylAlgebra.Q q (), by rw [map_mul, specialization_apply_Q]; rfl⟩

/-- The kernel: if the multiples of `p` are the scalars killed by `φ`, the elements killed by the
specialisation are the multiples of `p`. -/
theorem specialization_eq_zero_iff (φ : R →+* S) (q : R) (hq : φ q = 1) (p : R)
    (hker : ∀ r : R, φ r = 0 ↔ p ∣ r) (P : QWeylAlgebra R q Unit) :
    QWeylAlgebra.specialization φ q hq P = 0 ↔ ∃ P', P = p • P' := by
  constructor
  · intro h
    have hP : P ∈ Submodule.span R (Set.range fun k : ℕ × ℕ =>
        QWeylAlgebra.Q q () ^ k.1 * QWeylAlgebra.E q () ^ k.2) := by
      have h1 : P ∈ (⊤ : Submodule R (QWeylAlgebra R q Unit)) := Submodule.mem_top
      rw [← QWeylAlgebra.span_Q_pow_mul_E_pow (ι := Unit)] at h1
      exact h1
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hP
    have hmon : ∀ (r : R) (k : ℕ × ℕ), QWeylAlgebra.specialization φ q hq
        (r • (QWeylAlgebra.Q q () ^ k.1 * QWeylAlgebra.E q () ^ k.2)) =
        monomial (Finsupp.single 0 k.2 + Finsupp.single 1 k.1) (φ r) := by
      intro r k
      rw [specialization_monomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul,
        C_mul_monomial, one_mul, mul_one]
    have hc : ∀ k, p ∣ c k := by
      intro k
      rw [← hker]
      have h1 := congrArg (coeff (Finsupp.single 0 k.2 + Finsupp.single 1 k.1)) h
      rw [Finsupp.sum, map_sum] at h1
      simp only [hmon, coeff_sum, coeff_monomial, coeff_zero] at h1
      rw [Finset.sum_eq_single k] at h1
      · simpa using h1
      · intro k' _ hk'
        rw [if_neg]
        intro h2
        have h3 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h2
        have h4 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h2
        simp only [Finsupp.add_apply, Finsupp.single_apply] at h3 h4
        simp at h3 h4
        exact hk' (Prod.ext h4 h3)
      · intro hk
        simp [Finsupp.notMem_support_iff.1 hk]
    choose d hd using hc
    refine ⟨∑ k ∈ c.support, d k • (QWeylAlgebra.Q q () ^ k.1 * QWeylAlgebra.E q () ^ k.2), ?_⟩
    rw [Finset.smul_sum, Finsupp.sum]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, ← hd]
  · rintro ⟨P', rfl⟩
    rw [Algebra.smul_def, map_mul, (specialization_apply_algebraMap φ q hq p).1,
      (hker p).2 dvd_rfl, map_zero, zero_mul]

/-- After specialisation any two elements commute. -/
theorem specialization_mul_comm (φ : R →+* S) (q : R) (hq : φ q = 1)
    (P P' : QWeylAlgebra R q Unit) :
    QWeylAlgebra.specialization φ q hq (P * P') = QWeylAlgebra.specialization φ q hq (P' * P) := by
  rw [map_mul, map_mul, mul_comm]

/-- The specialisation is not injective: for `q ≠ 1` it kills the commutator
`E Q - Q E = (q - 1) Q E`, which is not zero. -/
theorem specialization_not_injective (φ : R →+* S) (q : R) (hq : φ q = 1) (h1 : q ≠ 1) :
    ¬ Function.Injective (QWeylAlgebra.specialization φ q hq) := by
  intro h
  have h0 : QWeylAlgebra.E q () * QWeylAlgebra.Q q () =
      QWeylAlgebra.Q q () * QWeylAlgebra.E q () :=
    h (specialization_mul_comm φ q hq _ _)
  rw [QWeylAlgebra.E_mul_Q] at h0
  have h2 := linearIndependent_iff'.1 (QWeylAlgebra.linearIndependent_Q_pow_mul_E_pow q ())
    {(1, 1)} (fun _ => q - 1) (by simp [sub_smul, h0]) (1, 1) (Finset.mem_singleton_self _)
  exact h1 (sub_eq_zero.1 h2)

/-- The classical limit of the recurrence of the unknot: the operator
`q (Q² - 1) E - (q² Q² - 1)` specialises to `(Q² - 1) (E - 1)`. -/
theorem specialization_unknot (φ : R →+* S) (q : R) (hq : φ q = 1) :
    QWeylAlgebra.specialization φ q hq
        (algebraMap R _ q * (QWeylAlgebra.Q q () ^ 2 - 1) * QWeylAlgebra.E q () -
          (algebraMap R _ (q ^ 2) * QWeylAlgebra.Q q () ^ 2 - 1)) =
      (X 1 ^ 2 - 1) * (X 0 - 1) := by
  simp only [map_sub, map_mul, map_one, map_pow, specialization_apply_E, specialization_apply_Q,
    (specialization_apply_algebraMap φ q hq q).2]
  ring

/-- The classical limit of the recurrence of the right-handed trefoil: with `u` a unit for `q`,
the operator `(u² Q¹⁰ - Q⁶) E² - (u Q¹⁰ + u⁻⁹ - u⁻⁵ Q⁶ - u⁻⁷ Q⁴) E + (u⁻⁸ - u⁻² Q⁴)` specialises
to `(Q⁴ - 1) (E - 1) (E Q⁶ + 1)`. -/
theorem specialization_trefoil (φ : R →+* S) (u : Rˣ) (hq : φ (u : R) = 1) :
    QWeylAlgebra.specialization φ (u : R) hq
        ((algebraMap R _ ((u ^ (2 : ℤ) : Rˣ) : R) * QWeylAlgebra.Q (u : R) () ^ 10 -
              QWeylAlgebra.Q (u : R) () ^ 6) * QWeylAlgebra.E (u : R) () ^ 2 -
            (algebraMap R _ (u : R) * QWeylAlgebra.Q (u : R) () ^ 10 +
                algebraMap R _ ((u ^ (-9 : ℤ) : Rˣ) : R) -
                algebraMap R _ ((u ^ (-5 : ℤ) : Rˣ) : R) * QWeylAlgebra.Q (u : R) () ^ 6 -
                algebraMap R _ ((u ^ (-7 : ℤ) : Rˣ) : R) * QWeylAlgebra.Q (u : R) () ^ 4) *
              QWeylAlgebra.E (u : R) () +
          (algebraMap R _ ((u ^ (-8 : ℤ) : Rˣ) : R) -
            algebraMap R _ ((u ^ (-2 : ℤ) : Rˣ) : R) * QWeylAlgebra.Q (u : R) () ^ 4)) =
      (X 1 ^ 4 - 1) * (X 0 - 1) * (X 0 * X 1 ^ 6 + 1) := by
  have hu : Units.map φ.toMonoidHom u = 1 := Units.ext hq
  have hk : ∀ k : ℤ, φ ((u ^ k : Rˣ) : R) = 1 := by
    intro k
    have h := congrArg Units.val (map_zpow (Units.map φ.toMonoidHom) u k)
    rw [hu, one_zpow] at h
    exact h
  simp only [map_sub, map_add, map_mul, map_pow, specialization_apply_E, specialization_apply_Q,
    (specialization_apply_algebraMap φ (u : R) hq _).1, hk, hq, map_one]
  ring

open LaurentPolynomial in
/-- The source's notion in its own setting: on `A = ℤ[q^±1]⟨Q, E⟩/(E Q = q Q E)`, with `φ` the
evaluation at `q = 1`, the specialisation is the one ring map to `ℤ[E, Q]` with `Q ↦ Q`, `E ↦ E`
and `q ↦ 1`; it is onto, and its kernel consists of the multiples of `q - 1`. -/
theorem exists_specialization_oneVar :
    ∃ (h : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (T 1 : ℤ[T;T⁻¹]) = 1)
      (ε : OneVarQWeylAlgebra →+* MvPolynomial (Fin 2) ℤ),
      ε = QWeylAlgebra.specialization (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) (T 1) h ∧
      ε OneVarQWeylAlgebra.Q = X 1 ∧ ε OneVarQWeylAlgebra.E = X 0 ∧
      ε (algebraMap ℤ[T;T⁻¹] _ (T 1)) = 1 ∧ Function.Surjective ε ∧
      (∀ P, ε P = 0 ↔ ∃ P', P = (T 1 - 1 : ℤ[T;T⁻¹]) • P') ∧
      ∀ f : OneVarQWeylAlgebra →+* MvPolynomial (Fin 2) ℤ,
        f OneVarQWeylAlgebra.Q = X 1 → f OneVarQWeylAlgebra.E = X 0 →
        f (algebraMap ℤ[T;T⁻¹] _ (T 1)) = 1 → f = ε := by
  have h : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (T 1 : ℤ[T;T⁻¹]) = 1 := by
    rw [eval₂_T, one_zpow, Units.val_one]
  refine ⟨h, _, rfl, specialization_apply_Q _ _ h, specialization_apply_E _ _ h,
    (specialization_apply_algebraMap _ _ h (T 1)).2, specialization_surjective _ _ h
      (fun z => ⟨LaurentPolynomial.C z, by simp⟩),
    specialization_eq_zero_iff _ _ h _ (fun r => ?_), fun f hQ hE hT => ?_⟩
  · constructor
    · intro hr
      obtain ⟨n, g, hg⟩ := LaurentPolynomial.exists_T_pow r
      have h1 : g.IsRoot 1 := by
        have h2 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) hg
        rw [map_mul, hr, zero_mul, LaurentPolynomial.eval₂_toLaurent] at h2
        simpa using h2
      obtain ⟨g', rfl⟩ := Polynomial.dvd_iff_isRoot.mpr h1
      refine ⟨Polynomial.toLaurent g' * T (-(n : ℤ)), ?_⟩
      have h3 : r = Polynomial.toLaurent ((Polynomial.X - Polynomial.C 1) * g') *
          T (-(n : ℤ)) := by
        rw [hg, mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
      rw [h3, map_mul, map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C, map_one,
        mul_assoc]
    · rintro ⟨g', rfl⟩
      rw [map_mul, map_sub, h, map_one, sub_self, zero_mul]
  · let g : ℤ[T;T⁻¹] →+* MvPolynomial (Fin 2) ℤ :=
      f.comp (algebraMap ℤ[T;T⁻¹] OneVarQWeylAlgebra)
    have hpow : ∀ n : ℤ, g (T n) = 1 := by
      let v : (ℤ[T;T⁻¹])ˣ := ⟨T 1, T (-1), by rw [← T_add]; simp, by rw [← T_add]; simp⟩
      have hv : Units.map g.toMonoidHom v = 1 := Units.ext hT
      intro n
      have hvn : ((v ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T n := by
        induction n with
        | zero => simp
        | succ k hk => rw [zpow_add_one, Units.val_mul, hk, T_add]
        | pred k hk =>
          rw [zpow_sub_one, Units.val_mul, hk, sub_eq_add_neg (-(k : ℤ)) 1, T_add]
          rfl
      rw [← hvn]
      have h2 := congrArg Units.val (map_zpow (Units.map g.toMonoidHom) v n)
      rw [hv, one_zpow] at h2
      exact h2
    have hf : ∀ r : ℤ[T;T⁻¹], g r =
        MvPolynomial.C (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 r) := by
      intro r
      induction r using LaurentPolynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | C_mul_T n a =>
        rw [map_mul, hpow, mul_one, map_mul, eval₂_T, one_zpow, Units.val_one, mul_one,
          LaurentPolynomial.eval₂_C, RingHom.id_apply]
        exact (eq_intCast (g.comp LaurentPolynomial.C) a).trans (eq_intCast _ a).symm
    refine RingHom.ext fun P => ?_
    induction P using QWeylAlgebra.induction with
    | h_alg r => exact (hf r).trans (specialization_apply_algebraMap _ _ h r).1.symm
    | hQ i => exact hQ.trans (specialization_apply_Q _ _ h).symm
    | hE i => exact hE.trans (specialization_apply_E _ _ h).symm
    | h_add x y hx hy =>
      exact (map_add f x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
    | h_mul x y hx hy =>
      exact (map_mul f x y).trans ((congrArg₂ (· * ·) hx hy).trans (map_mul _ x y).symm)

end QHolonomic
