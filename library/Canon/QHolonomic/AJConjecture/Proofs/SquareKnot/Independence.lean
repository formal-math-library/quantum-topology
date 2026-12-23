import Canon.Lemmas.QHolonomic.RecurrenceGenerators
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.EuclideanDomain

/-!
# Independence of two mirror sequences with first-order recurrences

Let `F` be a sequence of Laurent polynomials in `t` with
`M ^ 6 F (n + 1) = -t ^ (-6) F n + β` at `M = t ^ (2 * n)`, `β = t ^ 2 M ^ 5 - t ^ (-2) M`, that
satisfies no homogeneous recurrence of order one, and let `G` be the sequence of the images of
`F` under `t ↦ t⁻¹`, so `G (n + 1) = -t ^ 6 M ^ 6 G n - β`. Then no nontrivial relation
`X F G + Y F + Z G + W = 0` with polynomial coefficients in `M` holds for all large `n`.

These are steps of the proof that the square knot violates the AJ conjecture as stated.
-/

open Polynomial
open scoped LaurentPolynomial

namespace ConjectureProofs.AJ

/-- The ground ring, the Laurent polynomials in `t` with rational coefficients. -/
abbrev Scal : Type := ℚ[T;T⁻¹]

/-- The value of a polynomial in `M` at `M = t ^ (2 * n)`. -/
noncomputable def ev (n : ℕ) : Scal[X] →+* Scal :=
  Polynomial.evalRingHom (LaurentPolynomial.T (2 * (n : ℤ)))

/-- The substitution of `t ^ 2 M` for `M`. -/
noncomputable def shift : Scal[X] →+* Scal[X] :=
  Polynomial.compRingHom (Polynomial.C (LaurentPolynomial.T 2) * Polynomial.X)

/-- The inhomogeneous term `t ^ 2 M ^ 5 - t ^ (-2) M`. -/
noncomputable def beta : Scal[X] :=
  Polynomial.C (LaurentPolynomial.T 2) * X ^ 5 - Polynomial.C (LaurentPolynomial.T (-2)) * X

/-- The value of a constant. -/
@[simp] theorem ev_C (n : ℕ) (r : Scal) : ev n (Polynomial.C r) = r := by
  simp [ev]

/-- The value of the variable. -/
@[simp] theorem ev_X (n : ℕ) : ev n X = LaurentPolynomial.T (2 * (n : ℤ)) := by
  simp [ev]

/-- The shift of a constant. -/
@[simp] theorem shift_C (r : Scal) : shift (Polynomial.C r) = Polynomial.C r := by
  simp [shift]

/-- The shift of the variable. -/
@[simp] theorem shift_X : shift X = Polynomial.C (LaurentPolynomial.T 2) * X := by
  simp [shift]

/-- The shift moves the point of evaluation by one. -/
theorem ev_shift (n : ℕ) (p : Scal[X]) : ev n (shift p) = ev (n + 1) p := by
  have h : (ev n).comp shift = ev (n + 1) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp
    · simp only [RingHom.comp_apply, shift_X, map_mul, ev_C, ev_X, ← LaurentPolynomial.T_add]
      congr 1
      push_cast
      ring
  exact congrArg (fun φ : Scal[X] →+* Scal => φ p) h

/-- Powers of `t` with different exponents differ. -/
theorem T_injective : Function.Injective (LaurentPolynomial.T : ℤ → Scal) := fun _ _ h =>
  Finsupp.single_left_injective (one_ne_zero (α := ℚ)) (congrArg AddMonoidAlgebra.coeff h)

/-- A polynomial in `M` that vanishes at all large `n` is zero. -/
theorem eq_zero_of_eventually (p : Scal[X]) (N : ℕ) (h : ∀ n, N ≤ n → ev n p = 0) : p = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ => (LaurentPolynomial.T (2 * ((k + N : ℕ) : ℤ)) : Scal)) ?_ ?_
  · intro a b hab
    have := T_injective hab
    push_cast at this
    omega
  · intro k
    simpa [ev] using h (k + N) (Nat.le_add_left N k)

/-- The substitution does not change the degree. -/
theorem natDegree_shift (p : Scal[X]) : (shift p).natDegree = p.natDegree := by
  have h : (Polynomial.C (LaurentPolynomial.T 2 : Scal) * X).natDegree = 1 :=
    Polynomial.natDegree_C_mul_X _ (LaurentPolynomial.isUnit_T _).ne_zero
  rw [shift, Polynomial.coe_compRingHom_apply, Polynomial.natDegree_comp, h, mul_one]

/-- The substitution is injective. -/
theorem shift_ne_zero {p : Scal[X]} (hp : p ≠ 0) : shift p ≠ 0 := by
  intro h
  apply hp
  have hd : p.natDegree = 0 := by rw [← natDegree_shift p, h, natDegree_zero]
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd, shift_C] at h
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h]

/-- The coefficients after the substitution. -/
theorem coeff_shift (p : Scal[X]) (k : ℕ) :
    (shift p).coeff k = LaurentPolynomial.T (2 * (k : ℤ)) * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, hp, hq, coeff_add, mul_add]
  | monomial i r =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, shift_C, shift_X, mul_pow, ← map_pow,
      LaurentPolynomial.T_pow, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h
      rw [mul_comm r, mul_comm (2 : ℤ)]
    · rw [mul_zero]

/-- The polynomial `β` is not zero. -/
theorem beta_ne_zero : beta ≠ 0 := by
  intro h
  have h5 := congrArg (fun p : Scal[X] => p.coeff 5) h
  simp [beta] at h5
  exact (LaurentPolynomial.isUnit_T 2).ne_zero h5

/-- The two sequences, with their recurrences and the fact that the first satisfies no homogeneous
recurrence of order one. -/
structure MirrorPair (F G : ℕ → Scal) : Prop where
  /-- the recurrence of the first sequence -/
  recF : ∀ n : ℕ, LaurentPolynomial.T (12 * (n : ℤ)) * F (n + 1) =
    -LaurentPolynomial.T (-6) * F n + ev n beta
  /-- the second sequence is the mirror image of the first -/
  mirror : ∀ n, G n = LaurentPolynomial.invert (F n)
  /-- the first sequence satisfies no homogeneous recurrence of order one -/
  noFirstOrder : ∀ (γ₀ γ₁ : Scal[X]) (N : ℕ),
    (∀ n, N ≤ n → ev n γ₀ * F n + ev n γ₁ * F (n + 1) = 0) → γ₀ = 0 ∧ γ₁ = 0

namespace MirrorPair

variable {F G : ℕ → Scal} (h : MirrorPair F G)

include h

/-- The first sequence is not rational in `M`. -/
theorem not_rational {Y W : Scal[X]} (N : ℕ) (hr : ∀ n, N ≤ n → ev n Y * F n + ev n W = 0) :
    Y = 0 ∧ W = 0 := by
  have h2 := h.noFirstOrder (Y * shift W) (-(W * shift Y)) N fun n hn => by
    have a := hr n hn
    have b := hr (n + 1) (by omega)
    simp only [map_mul, map_neg, ev_shift]
    linear_combination ev (n + 1) W * a - ev n W * b
  by_cases hY : Y = 0
  · refine ⟨hY, eq_zero_of_eventually W N fun n hn => ?_⟩
    simpa [hY] using hr n hn
  · exfalso
    have hW : W = 0 := by
      by_contra hW
      exact shift_ne_zero hW ((mul_eq_zero.mp h2.1).resolve_left hY)
    refine hY (h.noFirstOrder Y 0 N fun n hn => ?_).1
    simpa [hW] using hr n hn

/-- The second sequence is not rational in `M`. -/
theorem not_rational' {Z W : Scal[X]} (N : ℕ) (hr : ∀ n, N ≤ n → ev n Z * G n + ev n W = 0) :
    Z = 0 ∧ W = 0 := by
  let ι : Scal →+* Scal := (LaurentPolynomial.invert (R := ℚ)).toAlgHom.toRingHom
  have hι : ∀ x, ι x = LaurentPolynomial.invert x := fun _ => rfl
  obtain ⟨D, hD⟩ : ∃ D, D = max Z.natDegree W.natDegree := ⟨_, rfl⟩
  -- reflect and invert the coefficients
  have key : ∀ (p : Scal[X]), p.natDegree ≤ D → ∀ n : ℕ,
      ev n ((p.map ι).reflect D) =
        LaurentPolynomial.T (2 * (n : ℤ) * D) * LaurentPolynomial.invert (ev n p) := by
    intro p hp n
    conv_lhs => rw [p.as_sum_range' (D + 1) (Nat.lt_succ_of_le hp)]
    conv_rhs => rw [p.as_sum_range' (D + 1) (Nat.lt_succ_of_le hp)]
    rw [Polynomial.map_sum, map_sum, map_sum, Finset.mul_sum]
    rw [show (∑ i ∈ Finset.range (D + 1), (monomial i (p.coeff i)).map ι).reflect D =
        ∑ i ∈ Finset.range (D + 1), ((monomial i (p.coeff i)).map ι).reflect D by
      ext j
      simp only [Polynomial.coeff_reflect, Polynomial.finsetSum_coeff],
      map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X,
      reflect_C_mul_X_pow, revAt_le hiD]
    simp only [map_mul, map_pow, ev_C, ev_X, LaurentPolynomial.T_pow, LaurentPolynomial.invert_T]
    rw [hι, mul_left_comm (LaurentPolynomial.T (2 * (n : ℤ) * D)),
      ← LaurentPolynomial.T_add]
    congr 2
    push_cast [hiD]
    ring
  have hz := h.not_rational (Y := (Z.map ι).reflect D) (W := (W.map ι).reflect D) N fun n hn => by
    have a := congrArg LaurentPolynomial.invert (hr n hn)
    rw [map_add, map_mul, map_zero, h.mirror n] at a
    rw [key Z (by omega), key W (by omega)]
    have e : LaurentPolynomial.invert (LaurentPolynomial.invert (F n)) = F n :=
      LaurentPolynomial.involutive_invert (F n)
    rw [e] at a
    linear_combination LaurentPolynomial.T (2 * (n : ℤ) * D) * a
  have back : ∀ p : Scal[X], (p.map ι).reflect D = 0 → p = 0 := fun p hp => by
    have h0 : p.map ι = 0 := by
      have := congrArg (Polynomial.reflect D) hp
      rwa [Polynomial.reflect_reflect, Polynomial.reflect_zero] at this
    exact Polynomial.map_injective ι (fun a b hab => LaurentPolynomial.invert.injective hab)
      (by rw [h0, Polynomial.map_zero])
  exact ⟨back Z hz.1, back W hz.2⟩

/-- The recurrence of the second sequence. -/
theorem recG (n : ℕ) : G (n + 1) =
    -LaurentPolynomial.T 6 * LaurentPolynomial.T (12 * (n : ℤ)) * G n - ev n beta := by
  have a := congrArg LaurentPolynomial.invert (h.recF n)
  have e : LaurentPolynomial.invert (ev n beta) =
      -LaurentPolynomial.T (-(12 * (n : ℤ))) * ev n beta := by
    simp only [beta, map_sub, map_mul, map_pow, ev_C, ev_X, LaurentPolynomial.T_pow,
      LaurentPolynomial.invert_T, ← LaurentPolynomial.T_add, neg_mul, mul_sub]
    push_cast
    ring_nf
  simp only [map_mul, map_add, map_neg, LaurentPolynomial.invert_T, neg_neg, ← h.mirror, e] at a
  have u : (LaurentPolynomial.T (12 * (n : ℤ)) : Scal) *
      LaurentPolynomial.T (-(12 * (n : ℤ))) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  linear_combination LaurentPolynomial.T (12 * (n : ℤ)) * a - (G (n + 1) + ev n beta) * u

/-- No nontrivial affine relation between the two sequences. -/
theorem indep₃ {Y Z W : Scal[X]} (N : ℕ)
    (hr : ∀ n, N ≤ n → ev n Y * F n + ev n Z * G n + ev n W = 0) : Y = 0 ∧ Z = 0 ∧ W = 0 := by
  -- the shifted relation, and the determinant of the two
  obtain ⟨Y₁, hY₁⟩ : ∃ p : Scal[X], p = -(Polynomial.C (LaurentPolynomial.T (-6)) * shift Y) :=
    ⟨_, rfl⟩
  obtain ⟨Z₁, hZ₁⟩ : ∃ p : Scal[X],
      p = -(Polynomial.C (LaurentPolynomial.T 6) * X ^ 12 * shift Z) := ⟨_, rfl⟩
  obtain ⟨W₁, hW₁⟩ : ∃ p : Scal[X],
      p = shift Y * beta - shift Z * X ^ 6 * beta + shift W * X ^ 6 := ⟨_, rfl⟩
  have hr₁ : ∀ n, N ≤ n → ev n Y₁ * F n + ev n Z₁ * G n + ev n W₁ = 0 := by
    intro n hn
    have a := hr (n + 1) (by omega)
    have x6 : (LaurentPolynomial.T (2 * (n : ℤ)) : Scal) ^ 6 =
        LaurentPolynomial.T (12 * (n : ℤ)) := by
      rw [LaurentPolynomial.T_pow]; congr 1; push_cast; ring
    have x12 : (LaurentPolynomial.T (2 * (n : ℤ)) : Scal) ^ 12 =
        LaurentPolynomial.T (12 * (n : ℤ)) * LaurentPolynomial.T (12 * (n : ℤ)) := by
      rw [← x6]; ring
    simp only [hY₁, hZ₁, hW₁, map_neg, map_mul, map_add, map_sub, map_pow, ev_C, ev_X, ev_shift,
      x6, x12]
    linear_combination LaurentPolynomial.T (12 * (n : ℤ)) * a
      - ev (n + 1) Y * h.recF n - LaurentPolynomial.T (12 * (n : ℤ)) * ev (n + 1) Z * h.recG n
  have hdet : Y * Z₁ - Z * Y₁ = 0 :=
    (h.not_rational (W := W * Z₁ - Z * W₁) N fun n hn => by
      simp only [map_sub, map_mul]
      linear_combination ev n Z₁ * hr n hn - ev n Z * hr₁ n hn).1
  have hYZ : Y = 0 ∨ Z = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨hY, hZ⟩ := hne
    have e : Polynomial.C (LaurentPolynomial.T 6) * (X ^ 12 * (Y * shift Z)) =
        Polynomial.C (LaurentPolynomial.T (-6)) * (Z * shift Y) := by
      rw [hY₁, hZ₁] at hdet
      linear_combination -hdet
    have d := congrArg Polynomial.natDegree e
    rw [natDegree_C_mul (LaurentPolynomial.isUnit_T _).ne_zero,
      natDegree_C_mul (LaurentPolynomial.isUnit_T _).ne_zero,
      natDegree_mul (pow_ne_zero _ X_ne_zero) (mul_ne_zero hY (shift_ne_zero hZ)),
      natDegree_mul hY (shift_ne_zero hZ), natDegree_mul hZ (shift_ne_zero hY), natDegree_X_pow,
      natDegree_shift, natDegree_shift] at d
    omega
  rcases hYZ with hY | hZ
  · obtain ⟨hZ, hW⟩ := h.not_rational' (Z := Z) (W := W) N fun n hn => by
      simpa [hY] using hr n hn
    exact ⟨hY, hZ, hW⟩
  · obtain ⟨hY, hW⟩ := h.not_rational (Y := Y) (W := W) N fun n hn => by
      simpa [hZ] using hr n hn
    exact ⟨hY, hZ, hW⟩

end MirrorPair

/-- The recurrence of `F` has no solution that is rational in `M`: if
`P (β σQ - σP) = t ^ 6 M ^ 6 σQ P` in the cleared form, then `Q = 0`. -/
theorem eq_zero_of_rational_solution {Q P : Scal[X]}
    (hE : Polynomial.C (LaurentPolynomial.T (-6)) * Q * (beta * shift Q - shift P) =
      X ^ 6 * shift Q * P) : Q = 0 := by
  by_contra hQ0
  have : UniqueFactorizationMonoid Scal :=
    UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (X : ℚ[X])) _
  obtain ⟨Q', P', g, hrel, rfl, rfl⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors Q hQ0 P
  rw [map_mul, map_mul] at hE
  have hg : g ≠ 0 := left_ne_zero_of_mul hQ0
  have hQ' : Q' ≠ 0 := right_ne_zero_of_mul hQ0
  have hu : IsUnit (Polynomial.C (LaurentPolynomial.T (-6)) : Scal[X]) :=
    (LaurentPolynomial.isUnit_T _).map Polynomial.C
  have hE' : Polynomial.C (LaurentPolynomial.T (-6)) * Q' * (beta * shift Q' - shift P') =
      X ^ 6 * shift Q' * P' := by
    apply mul_left_cancel₀ (mul_ne_zero hg (shift_ne_zero hg))
    linear_combination hE
  -- the shift is an automorphism, so it respects coprimality
  have hinv : ∀ p : Scal[X], shift
      (p.comp (Polynomial.C (LaurentPolynomial.T (-2)) * X)) = p := fun p => by
    have e : (LaurentPolynomial.T (-2) : Scal) * LaurentPolynomial.T 2 = 1 := by
      rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero
    rw [shift, coe_compRingHom_apply, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
      e, C_1, one_mul, comp_X]
  have hshift : IsRelPrime (shift Q') (shift P') := by
    intro d hd1 hd2
    have a : d.comp (Polynomial.C (LaurentPolynomial.T (-2)) * X) ∣ Q' := by
      obtain ⟨c, hc⟩ := hd1
      refine ⟨c.comp (Polynomial.C (LaurentPolynomial.T (-2)) * X), ?_⟩
      rw [← mul_comp, ← hc, shift, coe_compRingHom_apply, comp_assoc, mul_comp, C_comp, X_comp,
        ← mul_assoc, ← C_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
        C_1, one_mul, comp_X]
    have b : d.comp (Polynomial.C (LaurentPolynomial.T (-2)) * X) ∣ P' := by
      obtain ⟨c, hc⟩ := hd2
      refine ⟨c.comp (Polynomial.C (LaurentPolynomial.T (-2)) * X), ?_⟩
      rw [← mul_comp, ← hc, shift, coe_compRingHom_apply, comp_assoc, mul_comp, C_comp, X_comp,
        ← mul_assoc, ← C_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
        C_1, one_mul, comp_X]
    have c := (hrel a b).map shift
    rwa [hinv] at c
  -- hence the shifted denominator divides the denominator
  have hdvd : shift Q' ∣ Q' := by
    have h1 : shift Q' ∣ Polynomial.C (LaurentPolynomial.T (-6)) * Q' * shift P' :=
      ⟨Polynomial.C (LaurentPolynomial.T (-6)) * Q' * beta - X ^ 6 * P',
        by linear_combination -hE'⟩
    exact hu.dvd_mul_left.mp (hshift.dvd_of_dvd_mul_right h1)
  obtain ⟨c, hc⟩ := hdvd
  have hc0 : c ≠ 0 := fun h0 => hQ' (by rw [hc, h0, mul_zero])
  have hcd : c.natDegree = 0 := by
    have := congrArg natDegree hc
    rw [natDegree_mul (shift_ne_zero hQ') hc0, natDegree_shift] at this
    omega
  obtain ⟨l, rfl⟩ := natDegree_eq_zero.mp hcd
  -- so it is a monomial
  have hmono : ∀ i, i ≠ Q'.natDegree → Q'.coeff i = 0 := by
    intro i hi
    by_contra hne
    have e : ∀ j, Q'.coeff j ≠ 0 → LaurentPolynomial.T (2 * (j : ℤ)) * l = 1 := fun j hj => by
      have := congrArg (fun p => p.coeff j) hc
      simp only [mul_comm (shift Q'), coeff_C_mul, coeff_shift] at this
      apply mul_left_cancel₀ hj
      linear_combination -this
    have h1 := e i hne
    have h2 := e _ (leadingCoeff_ne_zero.mpr hQ')
    have hl : l ≠ 0 := fun h0 => by simp [h0] at h1
    have := T_injective (mul_right_cancel₀ hl (h1.trans h2.symm))
    omega
  obtain ⟨k, r, hr, hQ''⟩ : ∃ k r, r ≠ 0 ∧ Q' = Polynomial.C r * X ^ k := by
    refine ⟨Q'.natDegree, Q'.leadingCoeff, leadingCoeff_ne_zero.mpr hQ', ext fun i => ?_⟩
    rw [coeff_C_mul_X_pow]
    split_ifs with hi
    · rw [hi, leadingCoeff]
    · exact hmono i hi
  subst hQ''
  obtain ⟨e, he, he'⟩ : ∃ e : Scal, IsUnit e ∧
      shift (Polynomial.C r * X ^ k) = Polynomial.C e * (Polynomial.C r * X ^ k) := by
    refine ⟨_, LaurentPolynomial.isUnit_T (2 * (k : ℤ)), ext fun i => ?_⟩
    rw [coeff_shift, coeff_C_mul (n := i)]
    by_cases hi : i = k
    · simp [hi, coeff_C_mul]
    · simp [hi]
  rw [he'] at hE'
  have hE'' : Polynomial.C (LaurentPolynomial.T (-6)) *
      (Polynomial.C e * Polynomial.C r * (X ^ k * beta) - shift P') =
        Polynomial.C e * (X ^ 6 * P') := by
    apply mul_left_cancel₀ hQ'
    linear_combination hE'
  -- no coefficient of the numerator survives
  have hb : ∀ i, i ≤ k → (X ^ k * beta).coeff i = 0 := by
    intro i hi
    rw [coeff_X_pow_mul']
    split_ifs with hki
    · have : i - k = 0 := by omega
      rw [this]
      simp [beta]
    · rfl
  have hlow : ∀ i, i ≤ k → P'.coeff i = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have a := congrArg (fun p => p.coeff i) hE''
      simp only [← map_mul, coeff_C_mul, coeff_sub, hb i hi, mul_zero, coeff_shift,
        coeff_X_pow_mul'] at a
      have z : (if 6 ≤ i then P'.coeff (i - 6) else 0) = 0 := by
        split_ifs
        · exact ih _ (by omega) (by omega)
        · rfl
      rw [z, mul_zero, mul_eq_zero] at a
      have a' := a.resolve_left (LaurentPolynomial.isUnit_T _).ne_zero
      rw [zero_sub, neg_eq_zero, mul_eq_zero] at a'
      exact a'.resolve_left (LaurentPolynomial.isUnit_T _).ne_zero
  have hP : P' = 0 := by
    by_contra hP
    have hgt : k < P'.natDegree := by
      by_contra hle
      exact hP (leadingCoeff_eq_zero.mp (hlow _ (by omega)))
    have hd : (Polynomial.C e * (X ^ 6 * P')).natDegree = 6 + P'.natDegree := by
      rw [natDegree_C_mul he.ne_zero, natDegree_mul (pow_ne_zero _ X_ne_zero) hP, natDegree_X_pow]
    have hb5 : (X ^ k * beta).natDegree ≤ k + 5 := by
      refine natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le k) ?_)
      exact (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ _)
        (((natDegree_C_mul_le _ _).trans natDegree_X_le).trans (by omega)))
    have hl : (Polynomial.C (LaurentPolynomial.T (-6)) *
        (Polynomial.C e * Polynomial.C r * (X ^ k * beta) - shift P')).natDegree ≤
          max (k + 5) P'.natDegree := by
      refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans ?_)
      rw [natDegree_shift]
      refine max_le_max ?_ le_rfl
      rw [← map_mul]
      exact (natDegree_C_mul_le _ _).trans hb5
    rw [hE'', hd] at hl
    omega
  rw [hP, map_zero, sub_zero, mul_zero, mul_zero] at hE''
  simp only [mul_eq_zero, C_eq_zero, (LaurentPolynomial.isUnit_T _).ne_zero, he.ne_zero, hr,
    pow_eq_zero_iff', X_ne_zero, beta_ne_zero, false_and, or_self] at hE''

namespace MirrorPair

variable {F G : ℕ → Scal} (h : MirrorPair F G)

include h

/-- The product of the two sequences, the sequences and `1` satisfy no nontrivial relation. -/
theorem indep₄ {Q Y Z W : Scal[X]} (N : ℕ)
    (hr : ∀ n, N ≤ n → ev n Q * (F n * G n) + ev n Y * F n + ev n Z * G n + ev n W = 0) :
    Q = 0 ∧ Y = 0 ∧ Z = 0 ∧ W = 0 := by
  have hQ : Q = 0 := by
    let u : Scal[X] := Polynomial.C (LaurentPolynomial.T (-6))
    let u' : Scal[X] := Polynomial.C (LaurentPolynomial.T 6)
    let Y₁ : Scal[X] := u * (shift Q * beta - shift Y)
    let Z₁ : Scal[X] := -(u' * X ^ 6 * (shift Q * beta + X ^ 6 * shift Z))
    let W₁ : Scal[X] := -(shift Q * beta * beta) + shift Y * beta - shift Z * X ^ 6 * beta +
      shift W * X ^ 6
    have hr₁ : ∀ n, N ≤ n → ev n (X ^ 6 * shift Q) * (F n * G n) + ev n Y₁ * F n +
        ev n Z₁ * G n + ev n W₁ = 0 := by
      intro n hn
      have a := hr (n + 1) (by omega)
      have x6 : (LaurentPolynomial.T (2 * (n : ℤ)) : Scal) ^ 6 =
          LaurentPolynomial.T (12 * (n : ℤ)) := by
        rw [LaurentPolynomial.T_pow]; congr 1; push_cast; ring
      have e : (LaurentPolynomial.T (-6) : Scal) * LaurentPolynomial.T 6 = 1 := by
        rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero
      simp only [Y₁, Z₁, W₁, u, u', map_neg, map_mul, map_add, map_sub, map_pow, ev_C, ev_X,
        ev_shift, x6]
      linear_combination LaurentPolynomial.T (12 * (n : ℤ)) * a
        - (ev (n + 1) Q * G (n + 1) + ev (n + 1) Y) * h.recF n
        - (ev (n + 1) Q * (-LaurentPolynomial.T (-6) * F n + ev n beta)
          + LaurentPolynomial.T (12 * (n : ℤ)) * ev (n + 1) Z) * h.recG n
        - LaurentPolynomial.T (12 * (n : ℤ)) * ev (n + 1) Q * F n * G n * e
    have h3 := h.indep₃ (Y := Q * Y₁ - X ^ 6 * shift Q * Y) (Z := Q * Z₁ - X ^ 6 * shift Q * Z)
      (W := Q * W₁ - X ^ 6 * shift Q * W) N fun n hn => by
        simp only [map_sub, map_mul]
        have a := hr₁ n hn
        rw [map_mul] at a
        linear_combination ev n Q * a - ev n (X ^ 6) * ev n (shift Q) * hr n hn
    apply eq_zero_of_rational_solution (P := Y)
    simp only [Y₁, u] at h3
    linear_combination h3.1
  subst hQ
  obtain ⟨hY, hZ, hW⟩ := h.indep₃ (Y := Y) (Z := Z) (W := W) N fun n hn => by
    simpa using hr n hn
  exact ⟨rfl, hY, hZ, hW⟩

end MirrorPair

end ConjectureProofs.AJ
