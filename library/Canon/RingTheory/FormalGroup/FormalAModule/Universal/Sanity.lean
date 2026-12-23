import Canon.Lemmas.ComplementaryLemmas.FormalGroup.TwistedLaw
import Canon.RingTheory.FormalGroup.FormalAModule.Universal
import Mathlib.Algebra.Field.Rat
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.Linarith

noncomputable section

open MvPowerSeries TensorProduct

namespace FormalAModule.Sanity

open FormalAModule FormalGroup

/-- The step `g ↦ X − (f − X)(g)` of the iteration defining `compInv f`. -/
def step {R : Type*} [CommRing R] {m : ℕ} (f : Fin m → MvPowerSeries (Fin m) R)
    (g : Fin m → MvPowerSeries (Fin m) R) : Fin m → MvPowerSeries (Fin m) R :=
  fun j ↦ X j - (f j - X j).subst g

theorem coeff_compInv {R : Type*} [CommRing R] {m : ℕ} (f : Fin m → MvPowerSeries (Fin m) R)
    (i : Fin m) (n : Fin m →₀ ℕ) :
    coeff n (compInv f i) = coeff n ((step f)^[n.degree] X i) := rfl

/-- The matrix `V_i` of indeterminates of `K[V]`. -/
def Vmat (K : Type*) [Field K] (m : ℕ) (i : ℕ+) :
    Matrix (Fin m) (Fin m) (MvPolynomial (VIdx m) K) :=
  Matrix.of fun r j ↦ MvPolynomial.X (i, r, j)

theorem two_pow_ne_three (k : ℕ) : 2 ^ k ≠ 3 := by
  intro h
  rcases k with _ | k
  · norm_num at h
  · rw [pow_succ] at h; omega

theorem forall_dvd_ite {m : ℕ} (d k : ℕ) (j : Fin m) :
    (∀ j', d ∣ if j = j' then k else 0) ↔ d ∣ k :=
  ⟨fun h ↦ by simpa using h j, fun h j' ↦ by split_ifs <;> simp [h]⟩

/-- `coeff` of a series written as a function of the multi-index. -/
theorem coeff_fun {σ R : Type*} [CommRing R] (f : (σ →₀ ℕ) → R) (d : σ →₀ ℕ) :
    coeff d (f : MvPowerSeries σ R) = f d := rfl

section functionalEquationSeries

variable {A' K' : Type*} [CommRing A'] [CommRing K'] [Algebra A' K'] {m : ℕ} (σ : K' →+* K')
  (s : ℕ+ → Matrix (Fin m) (Fin m) K') (g : Fin m → MvPowerSeries (Fin m) A') (r j : Fin m)

/-- For `q = 2`, the `X_j²`-coefficient of `f_g` is `g_{j²} + Σ s₁ σ(g_{X_j})`. -/
theorem coeff_single_two_functionalEquationSeries :
    coeff (Finsupp.single j 2) (functionalEquationSeries σ 2 (le_refl 2) s g r) =
      algebraMap A' K' (coeff (Finsupp.single j 2) (g r)) +
        ∑ x, s 1 r x * σ (algebraMap A' K' (coeff (Finsupp.single j 1) (g x))) := by
  rw [coeff_apply, functionalEquationSeries, Finsupp.degree_single]
  simp [functionalEquationSeries.go, Finset.sum_range_succ, Finsupp.single_apply, forall_dvd_ite,
    Finsupp.mapRange_single, Matrix.mulVec, dotProduct, show Nat.succPNat 0 = 1 from rfl]

/-- For `q = 2`, the `X_j³`-coefficient of `f_g` is that of `g` (`3` is not a power). -/
theorem coeff_single_three_functionalEquationSeries :
    coeff (Finsupp.single j 3) (functionalEquationSeries σ 2 (le_refl 2) s g r) =
      algebraMap A' K' (coeff (Finsupp.single j 3) (g r)) := by
  rw [coeff_apply, functionalEquationSeries, Finsupp.degree_single]
  simp [functionalEquationSeries.go, Finset.sum_range_succ, Finsupp.single_apply, forall_dvd_ite]

end functionalEquationSeries

/-- The free part of `g` in `f^#` (`q = 2`) has no `X_j^k` term for `k < 2` or `k` a power
of `2`. -/
theorem sum_free_eq_zero {A : Type*} [CommRing A] {m : ℕ} (r j : Fin m) (k : ℕ)
    (hk : k < 2 ∨ 2 ^ Nat.log 2 k = k) :
    (∑ x, if h : Finsupp.single j k = Finsupp.single x (Finsupp.single j k x) ∧
      2 ≤ Finsupp.single j k x ∧ 2 ^ Nat.log 2 (Finsupp.single j k x) ≠ Finsupp.single j k x then
        (MvPolynomial.X (.inr (⟨Finsupp.single j k x, h.2.1⟩, r, x)) :
          MvPolynomial (SIdx m) A) else 0) = 0 := by
  refine Finset.sum_eq_zero fun x _ ↦ dif_neg ?_
  rintro ⟨-, h2, h3⟩
  by_cases hx : j = x
  · subst hx
    simp only [Finsupp.single_eq_same] at h2 h3
    omega
  · simp [hx] at h2

/-- `compInv X = X`. -/
theorem compInv_X {R : Type*} [CommRing R] {m : ℕ} :
    compInv (fun i ↦ X i : Fin m → MvPowerSeries (Fin m) R) = fun i ↦ X i := by
  have hstep : step (fun i ↦ X i : Fin m → MvPowerSeries (Fin m) R) X = X := by
    funext i
    simp only [step, sub_self]
    rw [← coe_substAlgHom HasSubst.X, map_zero, sub_zero]
  funext i
  ext n
  rw [coeff_compInv, Function.iterate_fixed hstep]

/-- The projection `A[S] → A[V]` is a left inverse of the embedding `A[V] ↪ A[S]`. -/
theorem projSV_comp_embedVS (A : Type*) [CommRing A] {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    (projSV A q m).comp (embedVS A hq m) = AlgHom.id A _ := by
  apply MvPolynomial.algHom_ext
  rintro ⟨n, i, j⟩
  simp [embedVS, projSV, Nat.log_pow (show 1 < q by omega), PNat.coe_toPNat']

/-- For `q = 2` the projection kills the matrix indeterminate `S_3(i, j)` (3 is not a power of
2). -/
theorem projSV_S_three (A : Type*) [CommRing A] (m : ℕ) (i j : Fin m) :
    projSV A 2 m (MvPolynomial.X (.inr (⟨3, by norm_num⟩, i, j))) = 0 := by
  simp [projSV, two_pow_ne_three]

section logs

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (A K : Type*) [CommRing A] [Field K] [Algebra A K] (π : A) (m : ℕ)

/-- For `q = 2` the coefficient of `X_j^q` in `f^V_r` is `π⁻¹ V_1(r, j)`. -/
theorem coeff_logV_single_two (r j : Fin m) :
    coeff (Finsupp.single j 2) (logV A K π (le_refl 2) m r) =
      MvPolynomial.C (algebraMap A K π)⁻¹ * MvPolynomial.X ((1 : ℕ+), r, j) := by
  rw [logV, coeff_apply, functionalEquationSeries, Finsupp.degree_single]
  simp [functionalEquationSeries.go, Finset.sum_range_succ, coeff_X, Finsupp.single_eq_single_iff,
    Finsupp.single_apply, Finsupp.mapRange_single, forall_dvd_ite, Matrix.mulVec, dotProduct,
    show Nat.succPNat 0 = 1 from rfl]

/-- For `q = 2` the coefficient matrix of `X^{(q²)}` in `f^V` is `π⁻¹V₁ σ(π⁻¹V₁) + π⁻¹V₂`. -/
theorem coeffMatrix_logV_four :
    (Matrix.of fun r j ↦ coeff (Finsupp.single j 4) (logV A K π (le_refl 2) m r)) =
      (MvPolynomial.C (algebraMap A K π)⁻¹ : MvPolynomial (VIdx m) K) • Vmat K m 1 *
        (MvPolynomial.expand 2).toRingHom.mapMatrix
          ((MvPolynomial.C (algebraMap A K π)⁻¹ : MvPolynomial (VIdx m) K) • Vmat K m 1) +
      (MvPolynomial.C (algebraMap A K π)⁻¹ : MvPolynomial (VIdx m) K) • Vmat K m 2 := by
  ext r j
  rw [Matrix.of_apply, logV, coeff_apply, functionalEquationSeries, Finsupp.degree_single]
  simp [functionalEquationSeries.go, Finset.sum_range_succ, coeff_X, Finsupp.single_eq_single_iff,
    Finsupp.single_apply, Finsupp.mapRange_single, forall_dvd_ite, Matrix.mulVec, dotProduct,
    show Nat.succPNat 0 = 1 from rfl, show Nat.succPNat 1 = 2 from rfl, Vmat, Matrix.mul_apply]

/-- For `q = 2` the coefficient of `X_j^3` in `f^#_r` is the free indeterminate `S_3(r, j)`. -/
theorem coeff_logSharp_single_three (r j : Fin m) :
    coeff (Finsupp.single j 3) (logSharp A K π (le_refl 2) m r) =
      MvPolynomial.X (.inr (⟨3, by norm_num⟩, r, j)) := by
  refine (coeff_single_three_functionalEquationSeries _ _ _ r j).trans ?_
  rw [coeff_fun]
  simp only [coeff_X, Finsupp.single_eq_single_iff, Finsupp.single_apply, map_add]
  rw [Finset.sum_eq_single j (fun x _ hx ↦ by simp [Ne.symm hx]) (by simp)]
  simp [two_pow_ne_three]

/-- For `q = 2` the coefficient of `X_j^q` in `f^#_r` is `π⁻¹ S_q(r, j)` (no free `S_q`). -/
theorem coeff_logSharp_single_two (r j : Fin m) :
    coeff (Finsupp.single j 2) (logSharp A K π (le_refl 2) m r) =
      MvPolynomial.C (algebraMap A K π)⁻¹ * MvPolynomial.X (.inr (⟨2, le_refl 2⟩, r, j)) := by
  have hlog : 2 ^ Nat.log 2 2 = 2 := by
    rw [show Nat.log 2 2 = 1 by simpa using Nat.log_pow one_lt_two 1]; rfl
  refine (coeff_single_two_functionalEquationSeries _ _ _ r j).trans ?_
  simp only [coeff_fun, sum_free_eq_zero _ _ 2 (Or.inr hlog),
    sum_free_eq_zero _ _ 1 (Or.inl one_lt_two)]
  simp [coeff_X, Finsupp.single_eq_single_iff, Matrix.smul_apply]

/-- The `F^S` side specialises to `F^V`: for `q = 2`, `A[S] → A[V]` carries the `X_j^q`-coefficient
of `f^#_r` to that of `f^V_r`. -/
theorem projSV_coeff_logSharp_single_two (r j : Fin m) :
    projSV K 2 m (coeff (Finsupp.single j 2) (logSharp A K π (le_refl 2) m r)) =
      coeff (Finsupp.single j 2) (logV A K π (le_refl 2) m r) := by
  have hlog : Nat.log 2 2 = 1 := by simpa using Nat.log_pow one_lt_two 1
  rw [coeff_logSharp_single_two, coeff_logV_single_two]
  simp [projSV, hlog, show Nat.toPNat' 1 = 1 from rfl]

end logs

/-- `f^S` has linear part `X`: the coefficient of `X_r` in `f^S_r` is `1`. -/
theorem coeff_logS_single_one (K : Type*) [Field K] {m : ℕ} (r : Fin m) :
    coeff (Finsupp.single r 1) (logS K m r) = 1 := by
  rw [coeff_apply, logS, dif_neg (by simp), if_pos rfl]

/-- `f^S` has no pure powers `X_j^ℓ`, `ℓ ≥ 2`: the coefficient of `X_j²` in `f^S_r` is `0`. -/
theorem coeff_logS_single_two (K : Type*) [Field K] {m : ℕ} (r j : Fin m) :
    coeff (Finsupp.single j 2) (logS K m r) = 0 := by
  rw [coeff_apply, logS, dif_neg (fun h ↦ h.2 j 2 rfl),
    if_neg (by simp [Finsupp.single_eq_single_iff])]

open scoped Classical in
/-- For `m = 2` the coefficient of `X₀X₁` in `f^S_0` is the indeterminate `S(e(0) + e(1), 0)`. -/
theorem coeff_logS_X_mul_X (K : Type*) [Field K] :
    coeff (Finsupp.single 0 1 + Finsupp.single 1 1) (logS K 2 0) =
      MvPolynomial.X (.inl (⟨Finsupp.single 0 1 + Finsupp.single 1 1, by
        refine ⟨by simp [map_add, Finsupp.degree_single], fun j ℓ h ↦ ?_⟩
        have h0 := congrArg (· 0) h
        have h1 := congrArg (· 1) h
        fin_cases j <;> simp at h0 h1⟩, 0)) := by
  rw [coeff_apply, logS, dif_pos]

/-- The compositional inverse of `f(X) = X + X²` has `X²`-coefficient `-1`. -/
theorem coeff_compInv_X_add_X_sq :
    coeff (Finsupp.single 0 2)
      (compInv (fun i ↦ X i + X i ^ 2 : Fin 1 → MvPowerSeries (Fin 1) ℤ) 0) = -1 := by
  have hX : HasSubst (fun i ↦ X i - X i ^ 2 : Fin 1 → MvPowerSeries (Fin 1) ℤ) :=
    hasSubst_of_constantCoeff_zero fun i ↦ by simp
  have h1 : step (fun i ↦ X i + X i ^ 2 : Fin 1 → MvPowerSeries (Fin 1) ℤ) X =
      fun i ↦ X i - X i ^ 2 := by
    funext i
    simp only [step, add_sub_cancel_left, subst_pow HasSubst.X, subst_X HasSubst.X]
  have e : (X 0 - X 0 ^ 2 : MvPowerSeries (Fin 1) ℤ) ^ 2 =
      X 0 ^ 2 - (X 0 ^ 3 + X 0 ^ 3) + X 0 ^ 4 := by
    ring
  rw [coeff_compInv, Finsupp.degree_single, Function.iterate_succ_apply',
    Function.iterate_succ_apply', Function.iterate_zero_apply, h1]
  simp only [step, add_sub_cancel_left, subst_pow hX, subst_X hX, e]
  simp [coeff_X_pow, coeff_X]

/-- The law with logarithm `f(X) = X` is the additive law `X + Y`. -/
theorem lawOfLog_X {R : Type*} [CommRing R] {m : ℕ} :
    lawOfLog (fun i ↦ X i : Fin m → MvPowerSeries (Fin m) R) = fun i ↦ X (0, i) + X (1, i) := by
  have h0 : HasSubst (fun k ↦ (X (0, k) : MvPowerSeries (Fin 2 × Fin m) R)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
  have h1 : HasSubst (fun k ↦ (X (1, k) : MvPowerSeries (Fin 2 × Fin m) R)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
  funext i
  simp only [lawOfLog, compInv_X, subst_X h0, subst_X h1]
  exact subst_X (hasSubst_of_constantCoeff_zero fun _ ↦ by simp) i

/-- The endomorphism with logarithm `f(X) = X` is `ρ(a)(X) = a X`. -/
theorem smulOfLog_X {R : Type*} [CommRing R] {m : ℕ} (a : R) :
    smulOfLog (fun i ↦ X i : Fin m → MvPowerSeries (Fin m) R) a = fun i ↦ a • X i := by
  funext i
  rw [smulOfLog, compInv_X]
  exact subst_X (hasSubst_of_constantCoeff_zero fun _ ↦ by simp) i

/-- `ℤ ⊂ ℚ` with `π = p`, `σ = id`, `q = p` is functional equation data, for every prime `p`. -/
theorem exists_data_int_rat (p : ℕ) (hp : p.Prime) :
    ∃ D : TwistedLubinTate.Data ℤ ℚ, D.π = p ∧ D.p = p ∧ D.q = p ∧ D.σ = RingHom.id ℚ := by
  have := Fact.mk hp
  refine ⟨{ injective := fun x y h ↦ by simpa using h
            π := p
            isUnit_π := by simpa [isUnit_iff_ne_zero] using hp.ne_zero
            σ := RingHom.id ℚ
            p := p
            q := p
            p_prime := hp
            exists_q_eq := ⟨1, one_pos, (pow_one p).symm⟩
            frobenius := fun a ↦ ?_
            p_mem := Ideal.mem_span_singleton_self _ }, rfl, rfl, rfl, rfl⟩
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - a ^ p) p).mp
    (by push_cast; rw [ZMod.pow_card, sub_self])
  exact ⟨b, by simp only [RingHom.id_apply, algebraMap_int_eq, eq_intCast]; exact_mod_cast hb⟩

/-- No functional equation data on `ℤ ⊂ ℚ` has `π = 2` and `p = 3` (condition (vi) fails). -/
theorem not_exists_data_pi_two_p_three :
    ¬ ∃ D : TwistedLubinTate.Data ℤ ℚ, D.π = 2 ∧ D.p = 3 := by
  rintro ⟨D, hπ, hp⟩
  have h := D.p_mem
  rw [hπ, hp, Ideal.mem_span_singleton] at h
  omega

/-- No functional equation data has `p = 2` and `q = 3` (`q` must be a power of `p`). -/
theorem not_exists_data_p_two_q_three :
    ¬ ∃ D : TwistedLubinTate.Data ℤ ℚ, D.p = 2 ∧ D.q = 3 := by
  rintro ⟨D, hp, hq⟩
  obtain ⟨r, hr, h⟩ := D.exists_q_eq
  rw [hp, hq] at h
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [pow_succ] at h
  omega

/-- Data for twisted Lubin–Tate laws are a functional equation type situation, with `𝔞 = πA`,
`s₁ = π⁻¹` and `sᵢ = 0` for `i ≥ 2`. -/
theorem exists_functionalEquationData {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    (D : TwistedLubinTate.Data A K) :
    ∃ E : FunctionalEquationData A K, E.σ = D.σ ∧ E.p = D.p ∧ E.q = D.q ∧
      E.𝔞 = Ideal.span {D.π} ∧
      ∀ i, E.s i = if i = 1 then ((D.isUnit_π.unit⁻¹ : Kˣ) : K) else 0 := by
  refine ⟨{ injective := D.injective
            σ := D.σ
            p := D.p
            p_prime := D.p_prime
            q := D.q
            exists_q_eq := D.exists_q_eq
            𝔞 := Ideal.span {D.π}
            s := fun i ↦ if i = 1 then ((D.isUnit_π.unit⁻¹ : Kˣ) : K) else 0
            frobenius := fun a ↦ ?_
            p_mem := D.p_mem
            s_mul_mem := fun i a ha ↦ ?_
            σ_mul_mem := fun r b hb a ha ↦ ?_ }, rfl, rfl, rfl, rfl, fun _ ↦ rfl⟩
  · obtain ⟨b, hb⟩ := D.frobenius a
    refine ⟨D.π * b, Ideal.mem_span_singleton.2 (dvd_mul_right _ _), ?_⟩
    rw [map_add, map_pow, ← hb, add_sub_cancel]
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
    by_cases hi : i = 1
    · refine ⟨c, ?_⟩
      rw [if_pos hi, map_mul, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
    · rw [if_neg hi, zero_mul]
      exact zero_mem _
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨d, hd⟩ := hb (D.π ^ r) (by
      rw [Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _)
    obtain ⟨e, he⟩ := D.frobenius d
    obtain ⟨u, hu⟩ := D.exists_σ_π_eq
    refine ⟨c * (((u⁻¹ : Aˣ) : A) ^ r * (d ^ D.q + D.π * e)), ?_⟩
    have h : D.σ (algebraMap A K d) = algebraMap A K (u ^ r) * (algebraMap A K (D.π ^ r) * D.σ b) := by
      rw [hd, map_mul, map_pow, map_pow, hu, map_mul, mul_pow, map_pow, mul_assoc]
    have h1 : algebraMap A K (d ^ D.q + D.π * e) = D.σ (algebraMap A K d) := by
      rw [map_add, ← he, map_pow, add_sub_cancel]
    have h2 : algebraMap A K (((u⁻¹ : Aˣ) : A) ^ r) * algebraMap A K (u ^ r) = 1 := by
      rw [← map_mul, ← mul_pow, Units.inv_mul, one_pow, map_one]
    rw [map_mul, map_mul (algebraMap A K) (_ ^ r), h1, h, ← mul_assoc (algebraMap A K (_ ^ r)), h2,
      one_mul, map_mul]
    ring

/-- The twisted Lubin–Tate law `f⁻¹(f(X) + f(Y))`, formed over `K`, has its coefficients in `A`. -/
theorem exists_map_eq_law {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    {D : TwistedLubinTate.Data A K} (F : TwistedLubinTate D) :
    ∃ G : MvPowerSeries (Fin 2) A, MvPowerSeries.map (algebraMap A K) G = F.law := by
  obtain ⟨E, hσ, -, hq, h𝔞, -⟩ := exists_functionalEquationData D
  exact ComplementaryLemmas.FunctionalEquation.exists_map_eq_twistedLaw F E hσ hq h𝔞

/-- The condition on `σ(π)` is the one that the functional equation lemma needs beside (i)–(vi): if
`σ` maps `A` to `A` and `πA` to `πA`, then `σ(π)` is `π` times a unit of `A` exactly when `πʳ b ∈ A`
implies `πʳ σ(b) ∈ A` for all `b ∈ K`. -/
theorem exists_unit_iff {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    (hinj : Function.Injective (algebraMap A K)) {π : A} (hπ : IsUnit (algebraMap A K π))
    {σ : K →+* K} (hσ : ∀ a, σ (algebraMap A K a) ∈ (algebraMap A K).range)
    (hσπ : ∃ c, σ (algebraMap A K π) = algebraMap A K (c * π)) :
    (∃ u : Aˣ, σ (algebraMap A K π) = algebraMap A K (u * π)) ↔
      ∀ (r : ℕ) (b : K), algebraMap A K π ^ r * b ∈ (algebraMap A K).range →
        algebraMap A K π ^ r * σ b ∈ (algebraMap A K).range := by
  constructor
  · rintro ⟨u, hu⟩ r b ⟨d, hd⟩
    obtain ⟨e, he⟩ := hσ d
    refine ⟨((u⁻¹ : Aˣ) : A) ^ r * e, ?_⟩
    have h2 : algebraMap A K ((u⁻¹ : Aˣ) : A) ^ r * algebraMap A K u ^ r = 1 := by
      rw [← mul_pow, ← map_mul, Units.inv_mul, map_one, one_pow]
    rw [map_mul, he, hd, map_mul, map_pow, map_pow, hu, map_mul, mul_pow]
    linear_combination (algebraMap A K π ^ r * σ b) * h2
  · intro h
    obtain ⟨c, hc⟩ := hσπ
    obtain ⟨d, hd⟩ := h 1 ((hπ.unit⁻¹ : Kˣ) : K) (by
      rw [pow_one, IsUnit.mul_val_inv]; exact one_mem _)
    have h1 : σ (algebraMap A K π) * σ ((hπ.unit⁻¹ : Kˣ) : K) = 1 := by
      rw [← map_mul, IsUnit.mul_val_inv, map_one]
    have hcd : c * d = 1 := by
      apply hinj
      rw [map_mul, hd, map_one, ← h1, hc, map_mul, pow_one]
      ring
    exact ⟨⟨c, d, hcd, by rw [mul_comm, hcd]⟩, hc⟩

/-- The condition on `σ(π)` holds of itself when `p` is a unit of `A` times a power of `π`, as in a
discrete valuation ring of characteristic zero. -/
theorem exists_unit_of_associated {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    (hinj : Function.Injective (algebraMap A K)) {π : A} (hπ : IsUnit (algebraMap A K π))
    {σ : K →+* K} (hσ : ∀ a, σ (algebraMap A K a) ∈ (algebraMap A K).range)
    (hσπ : ∃ c, σ (algebraMap A K π) = algebraMap A K (c * π)) {p n : ℕ} (hn : n ≠ 0)
    (hp : Associated (π ^ n) (p : A)) :
    ∃ u : Aˣ, σ (algebraMap A K π) = algebraMap A K (u * π) := by
  obtain ⟨v, hv⟩ := hp
  obtain ⟨c, hc⟩ := hσπ
  obtain ⟨w, hw⟩ := hσ v
  have h1 : σ (algebraMap A K (p : A)) = algebraMap A K (p : A) := by
    rw [map_natCast, map_natCast]
  rw [← hv, map_mul, map_mul, map_pow, map_pow, hc, ← hw, map_mul, mul_pow] at h1
  have h2 : algebraMap A K (c ^ n * w) = algebraMap A K v := by
    rw [map_mul, map_pow]
    exact (hπ.pow n).mul_left_cancel (by linear_combination h1)
  have h3 : IsUnit c := isUnit_of_dvd_unit ((dvd_pow_self c hn).trans (dvd_mul_right _ w))
    ((hinj h2) ▸ v.isUnit)
  exact ⟨h3.unit, hc⟩

/-- A twisted Lubin–Tate law whose logarithm is `X` is the additive law `X + Y`. -/
theorem TwistedLubinTate.law_eq_of_log_eq_X {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    {D : TwistedLubinTate.Data A K} (F : TwistedLubinTate D) (h : F.log = PowerSeries.X) :
    F.law = X 0 + X 1 := by
  have hinv : ∀ hu, (PowerSeries.X : PowerSeries K).substInvOfIsUnit hu = PowerSeries.X := by
    intro hu
    have := PowerSeries.subst_substInvOfIsUnit_right (PowerSeries.X : PowerSeries K)
      PowerSeries.constantCoeff_X hu
    rwa [PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero'
      (PowerSeries.constantCoeff_substInvOfIsUnit _ hu))] at this
  obtain ⟨log, h0, h1, hfe⟩ := F
  dsimp only at h
  subst h
  rw [TwistedLubinTate.law]
  dsimp only
  rw [hinv, PowerSeries.subst_X (PowerSeries.HasSubst.X _),
    PowerSeries.subst_X (PowerSeries.HasSubst.X _)]
  exact PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero (by simp))

/-- Over `ℤ ⊂ ℚ` with `π = q = 2`, `f(X) = X` is not a twisted Lubin–Tate logarithm:
the `X²`-coefficient of `f(X) − π⁻¹ f(X²)` is `−1/2 ∉ ℤ`. -/
theorem TwistedLubinTate.log_ne_X (D : TwistedLubinTate.Data ℤ ℚ) (hπ : D.π = 2)
    (hq : D.q = 2) (F : TwistedLubinTate D) : F.log ≠ PowerSeries.X := by
  intro h
  have hu : ((D.isUnit_π.unit⁻¹ : ℚˣ) : ℚ) = 2⁻¹ := by
    rw [Units.val_inv_eq_inv_val, IsUnit.unit_spec, hπ]; simp
  obtain ⟨a, ha⟩ := F.funEq 2
  rw [h, hq, hu] at ha
  simp [PowerSeries.coeff_X] at ha
  have h2 : ((2 * a + 1 : ℤ) : ℚ) = 0 := by push_cast; linarith
  have h3 : 2 * a + 1 = 0 := by exact_mod_cast h2
  omega

/-- A twisted `m`-dimensional law whose logarithm is `X` is the additive law `X + Y`. -/
theorem TwistedMatrixLog.law_eq_of_log_eq_X {A K : Type*} [CommRing A] [CommRing K]
    [Algebra A K] {D : TwistedLubinTate.Data A K} {B : Type*} [CommRing B] [Algebra A B]
    [Module.IsTorsionFree A B] {m : ℕ} (T : TwistedMatrixLog D B m) (h : T.log = fun i ↦ X i) :
    T.law = fun i ↦ X (0, i) + X (1, i) := by
  rw [TwistedMatrixLog.law, h, lawOfLog_X]

/-- Over `B = A = ℤ ⊂ ℚ` with `π = q = 2`, `m = 1`, `b₁ = 1`, `f(X) = X` is not a solution of the
matrix functional equation: the `X²`-coefficient is `−1 ⊗ 1/2 ∉ ℤ ⊗ 1`. -/
theorem TwistedMatrixLog.log_ne_X (D : TwistedLubinTate.Data ℤ ℚ) (hπ : D.π = 2)
    (hq : D.q = 2) (T : TwistedMatrixLog D ℤ 1) (hb : T.b 1 = 1) : T.log ≠ fun i ↦ X i := by
  intro h
  have hu : ((D.isUnit_π.unit⁻¹ : ℚˣ) : ℚ) = 2⁻¹ := by
    rw [Units.val_inv_eq_inv_val, IsUnit.unit_spec, hπ]; simp
  have hs (n : ℕ) (hn : n ≠ 0) : ((X 0 : MvPowerSeries (Fin 1) (ℤ ⊗[ℤ] ℚ)).subst
      fun l ↦ (X l : MvPowerSeries (Fin 1) (ℤ ⊗[ℤ] ℚ)) ^ n) = X 0 ^ n :=
    subst_X (HasSubst.X_pow hn) 0
  have hI : Finset.Icc 1 2 = {1, 2} := by decide
  obtain ⟨c, hc⟩ := T.funEq 0 (Finsupp.single 0 2)
  rw [h, hq, hu, Finsupp.degree_single, hI, Finset.sum_pair (by norm_num)] at hc
  simp only [Fin.sum_univ_one, hs 2 two_ne_zero, hs 4 four_ne_zero, pow_one,
    show (2 : ℕ) ^ 2 = 4 by norm_num, hb] at hc
  have := congrArg (Algebra.TensorProduct.lid ℤ ℚ) hc
  simp [coeff_X_pow, coeff_X, Algebra.TensorProduct.lid_tmul] at this
  have h2 : ((2 * c + 1 : ℤ) : ℚ) = 0 := by push_cast; linarith
  have h3 : 2 * c + 1 = 0 := by exact_mod_cast h2
  omega

namespace PadicWitness

section prime

variable (p : ℕ) [hp : Fact p.Prime]

/-- `a ≡ aᵖ mod p` in `ℤ_p`. -/
theorem exists_sub_pow_eq_mul (a : ℤ_[p]) : ∃ b : ℤ_[p], a - a ^ p = p * b := by
  have h : a - a ^ p ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at h
  obtain ⟨b, hb⟩ := h
  exact ⟨b, by rw [← hb, mul_comm]⟩

/-- The coefficient `cₙ = 1/n` if `n` is a power of `p`, else `0`, of `Σ X^{pᵏ}/pᵏ`. -/
def logCoeff (n : ℕ) : ℚ_[p] := if p ^ Nat.log p n = n then (n : ℚ_[p])⁻¹ else 0

theorem logCoeff_zero : logCoeff p 0 = 0 := by simp [logCoeff]

theorem logCoeff_one : logCoeff p 1 = 1 := by simp [logCoeff]

/-- The functional equation `f(X) − p⁻¹ f(X^p) = X`, coefficientwise. -/
theorem logCoeff_sub (n : ℕ) :
    logCoeff p n - (p : ℚ_[p])⁻¹ * (if p ∣ n then logCoeff p (n / p) else 0) =
      if n = 1 then 1 else 0 := by
  have hmul : ∀ m : ℕ, p ^ Nat.log p (p * m) = p * m ↔ p ^ Nat.log p m = m := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [mul_comm p m, Nat.log_mul_base hp.out.one_lt hm.ne', pow_succ]
      exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_right hp.out.pos h, fun h ↦ by rw [h]⟩
  by_cases h : p ∣ n
  · obtain ⟨m, rfl⟩ := h
    have hn1 : p * m ≠ 1 := fun h1 ↦ hp.out.one_lt.ne' (Nat.eq_one_of_mul_eq_one_right h1)
    rw [if_pos (dvd_mul_right p m), Nat.mul_div_cancel_left m hp.out.pos, if_neg hn1, logCoeff,
      logCoeff]
    simp only [hmul]
    clear hmul
    split_ifs
    · push_cast
      rw [mul_inv, sub_self]
    · simp
  · have hnd : p ^ Nat.log p n = n ↔ n = 1 := by
      constructor
      · intro hn
        rcases Nat.eq_zero_or_pos (Nat.log p n) with h0 | h0
        · rw [h0, pow_zero] at hn
          exact hn.symm
        · exact absurd (hn ▸ dvd_pow_self p h0.ne') h
      · rintro rfl
        simp
    rw [if_neg h, mul_zero, sub_zero, logCoeff]
    simp only [hnd]
    clear hnd hmul
    split_ifs with h1 <;> simp_all

/-- The `p`-typical logarithm `f(X) = Σ_{k ≥ 0} X^{pᵏ}/pᵏ` over `ℚ_p`. -/
def padicLog : PowerSeries ℚ_[p] := PowerSeries.mk (logCoeff p)

/-- `f(X) = Σ X^{pᵏ}/pᵏ` as a one-variable `MvPowerSeries` over `ℤ_p ⊗ ℚ_p`. -/
def tensorLog : MvPowerSeries (Fin 1) (ℤ_[p] ⊗[ℤ_[p]] ℚ_[p]) :=
  fun n ↦ 1 ⊗ₜ logCoeff p (n 0)

theorem coeff_tensorLog (k : ℕ) :
    coeff (Finsupp.single 0 k) (tensorLog p) = 1 ⊗ₜ logCoeff p k := by
  simp [tensorLog, coeff_apply]

/-- The coefficients of `f(X^p)`. -/
theorem coeff_expand_tensorLog (k : ℕ) :
    coeff (Finsupp.single 0 k) (expand p hp.out.ne_zero (tensorLog p)) =
      1 ⊗ₜ (if p ∣ k then logCoeff p (k / p) else 0) := by
  by_cases h : p ∣ k
  · obtain ⟨m, rfl⟩ := h
    rw [if_pos (dvd_mul_right p m), Nat.mul_div_cancel_left m hp.out.pos,
      show Finsupp.single (0 : Fin 1) (p * m) = p • Finsupp.single 0 m by simp,
      coeff_expand_smul]
    simp [tensorLog, coeff_apply]
  · rw [if_neg h, tmul_zero]
    exact coeff_expand_of_not_dvd p hp.out.ne_zero _ (i := 0) (by simpa using h)

/-- The functional equation data of (25.9.1)(a) on `ℤ_p ⊂ ℚ_p`: `π = p = q`, `σ = id`. -/
def padicData : FormalGroup.TwistedLubinTate.Data ℤ_[p] ℚ_[p] where
  injective x y h := Subtype.ext h
  π := p
  isUnit_π := by
    rw [isUnit_iff_ne_zero, map_natCast]
    exact_mod_cast hp.out.ne_zero
  σ := RingHom.id ℚ_[p]
  p := p
  q := p
  p_prime := hp.out
  exists_q_eq := ⟨1, one_pos, (pow_one p).symm⟩
  frobenius a := by
    obtain ⟨b, hb⟩ := exists_sub_pow_eq_mul p a
    exact ⟨b, by rw [RingHom.id_apply, ← map_pow, ← map_sub, hb]⟩
  p_mem := Ideal.mem_span_singleton_self _

/-- `π⁻¹ = p⁻¹` in `ℚ_p`. -/
theorem inv_unit_padicData :
    (((padicData p).isUnit_π.unit⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) = (p : ℚ_[p])⁻¹ := by
  rw [Units.val_inv_eq_inv_val, IsUnit.unit_spec]
  simp [padicData]

/-- The twisted Lubin–Tate logarithm `f(X) = Σ X^{pᵏ}/pᵏ` over `ℤ_p ⊂ ℚ_p`,
`f(X) − p⁻¹ f(X^p) = X`. -/
def padicTwistedLubinTate : FormalGroup.TwistedLubinTate (padicData p) where
  log := padicLog p
  constantCoeff_log := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, padicLog, PowerSeries.coeff_mk,
      logCoeff_zero]
  coeff_one_log := by rw [padicLog, PowerSeries.coeff_mk, logCoeff_one]
  funEq n := ⟨if n = 1 then 1 else 0, by
    rw [inv_unit_padicData]
    have := logCoeff_sub p n
    simp only [padicData, RingHom.id_apply, padicLog, PowerSeries.coeff_mk] at this ⊢
    rw [this]
    split_ifs <;> simp⟩

/-- The datum of (25.10.3) over `B = ℤ_p`, `m = 1`: `σ_B = id`, `b₁ = 1`, `bᵢ = 0` (`i ≥ 2`),
`f(X) = Σ X^{pᵏ}/pᵏ`. -/
def padicTwistedMatrixLog : FormalGroup.TwistedMatrixLog (padicData p) ℤ_[p] 1 where
  σB := RingHom.id _
  σB_tmul _ := rfl
  σB_frobenius b := by
    obtain ⟨c, hc⟩ := exists_sub_pow_eq_mul p b
    refine ⟨c, ?_⟩
    change b ⊗ₜ 1 - (b ⊗ₜ[ℤ_[p]] (1 : ℚ_[p])) ^ p = ((p : ℤ_[p]) • c) ⊗ₜ 1
    rw [Algebra.TensorProduct.tmul_pow, one_pow, ← sub_tmul, hc, smul_eq_mul]
  b k := if k = 1 then 1 else 0
  log _ := tensorLog p
  log_linear i n hn := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨k, rfl⟩ : ∃ k, n = Finsupp.single 0 k := ⟨n 0, Finsupp.unique_single n⟩
    rw [Finsupp.degree_single] at hn
    interval_cases k
    · simp [tensorLog, coeff_apply, logCoeff_zero]
      intro h
      exact absurd (congrArg (· (0 : Fin 1)) h) (by simp)
    · simp [tensorLog, coeff_apply, logCoeff_one, Algebra.TensorProduct.one_def]
  funEq i n := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨k, rfl⟩ : ∃ k, n = Finsupp.single 0 k := ⟨n 0, Finsupp.unique_single n⟩
    refine ⟨if k = 1 then 1 else 0, ?_⟩
    have hexp : (tensorLog p).subst (fun l ↦ (X l : MvPowerSeries (Fin 1)
        (ℤ_[p] ⊗[ℤ_[p]] ℚ_[p])) ^ p) = expand p hp.out.ne_zero (tensorLog p) := by
      rw [expand, coe_substAlgHom]
    have hq : (padicData p).q = p := rfl
    rw [Finsupp.degree_single, inv_unit_padicData, Finset.sum_eq_single (s := Finset.Icc 1 k) 1]
    · simp only [Fin.sum_univ_one, if_true, Matrix.one_apply_eq, pow_one, MvPowerSeries.map_id,
        RingHom.id_apply, hq, hexp, coeff_expand_tensorLog, mul_one,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, coeff_tensorLog, ← tmul_sub,
        logCoeff_sub]
      split_ifs <;> simp
    · intro x _ hx
      simp [hx]
    · intro h1
      obtain rfl : k = 0 := by simp at h1; omega
      simp only [Fin.sum_univ_one, pow_one, MvPowerSeries.map_id, RingHom.id_apply, hq, hexp,
        coeff_expand_tensorLog, dvd_zero, if_true, Nat.zero_div, logCoeff_zero, tmul_zero,
        mul_zero]

end prime

end PadicWitness

/-- The functional equation data of Hazewinkel (25.9.1)(a) on `ℤ₂ ⊂ ℚ₂`: `π = p = q = 2`,
`σ = id`. Non-degenerate: `ℤ₂ ⊊ ℚ₂`, `π = 2` is a non-unit of `ℤ₂`, and (v) is the genuine
congruence `a ≡ a² mod 2ℤ₂`.
Catalogue: ht-def-functional-equation-data-for-twisted-one-dimensional-lubin-t. -/
def padicDataTwo_prepWitness : FormalGroup.TwistedLubinTate.Data ℤ_[2] ℚ_[2] :=
  PadicWitness.padicData 2

/-- The twisted Lubin–Tate logarithm `f(X) = Σ X^{2ᵏ}/2ᵏ` over `ℤ₂ ⊂ ℚ₂` (25.9.2): the
`2`-typical logarithm, with infinitely many non-integral coefficients (not `f = X`).
Catalogue: ht-con-twisted-lubin-tate-formal-group-law. -/
def twistedLubinTateTwo_prepWitness : FormalGroup.TwistedLubinTate padicDataTwo_prepWitness :=
  PadicWitness.padicTwistedLubinTate 2

/-- The datum of (25.10.3) over `B = ℤ₂`, `m = 1`, `σ_B = id`, `b₁ = 1`, `bᵢ = 0` (`i ≥ 2`),
`f(X) = Σ X^{2ᵏ}/2ᵏ`: a genuine solution of the matrix functional equation (not `f = X`).
Catalogue: ht-con-twisted-m-dimensional-formal-group-law-via-a-matrix-function. -/
def twistedMatrixLogTwo_prepWitness :
    FormalGroup.TwistedMatrixLog padicDataTwo_prepWitness ℤ_[2] 1 :=
  PadicWitness.padicTwistedMatrixLog 2

end FormalAModule.Sanity
