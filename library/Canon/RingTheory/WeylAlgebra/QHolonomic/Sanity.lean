import Canon.RingTheory.WeylAlgebra.QHolonomic
import Canon.Lemmas.RingTheory.WeylAlgebra.QuantumOneVariable
import Canon.Lemmas.RingTheory.WeylAlgebra.QuantumCyclicDimension
import Canon.Lemmas.RingTheory.WeylAlgebra.QuantumCyclicGrowth
import Canon.Lemmas.RingTheory.WeylAlgebra.QuantumGaussianNearMiss
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Tactic.Ring

open QWeylAlgebra

noncomputable section

section Holonomic

variable {K : Type*} [Field K] {p : Kˣ} {M : Type*} [AddCommGroup M] [Module K M]

/-- `d(A_r/A_r) = ⊥`: every `F_m` maps to `0`. -/
private theorem homologicalDimension_top' {ι : Type*} [Finite ι] :
    homologicalDimension (⊤ : Ideal (QWeylAlgebra K p ι)) = ⊥ := by
  refine le_antisymm (iInf₂_le_of_le 0 (Filter.Eventually.of_forall fun m => ?_) (by simp)) bot_le
  have h0 : (degFiltration m).map ((⊤ : Ideal (QWeylAlgebra K p ι)).restrictScalars K).mkQ = ⊥ :=
    eq_bot_iff.2 (by
      rintro _ ⟨x, -, rfl⟩
      rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      trivial)
  rw [h0, finrank_bot, Nat.cast_zero, Polynomial.eval_zero]

/-- With no variables every recursion ideal has homological dimension `≤ 0`: `F_m = K·1`. -/
private theorem homologicalDimension_annihilatorIdeal_empty {V : Type*} [AddCommGroup V]
    [Module K V] (ρ : QWeylAlgebra K p Empty →ₐ[K] Module.End K V) (f : V) :
    homologicalDimension (annihilatorIdeal ρ f) ≤ 0 := by
  have hd : ∀ m, degFiltration (p := p) (ι := Empty) m = 1 := fun m => by
    simp [degFiltration, Set.range_eq_empty]
  set c : ℚ := (Module.finrank K ((1 : Submodule K (QWeylAlgebra K p Empty)).map
    ((annihilatorIdeal ρ f).restrictScalars K).mkQ) : ℚ)
  refine iInf₂_le_of_le (Polynomial.C c)
    (Filter.Eventually.of_forall fun m => by rw [hd, Polynomial.eval_C]) ?_
  by_cases hc : c = 0
  · simp [hc]
  · simp [Polynomial.degree_C hc]

variable {ι : Type*} [Finite ι] [DecidableEq ι]

/-- The zero function `ℕ^r → M` is q-holonomic: `I_0 = A_r`, `M_0 = 0`, `d(M_0) = ⊥ ≤ r`.
Checks: qt-def-q-holonomic-function. -/
theorem isQHolonomic_zero : IsQHolonomic p (0 : (ι → ℕ) → M) := by
  have h : annihilatorIdeal (actNat (q := p) M) (0 : (ι → ℕ) → M) = ⊤ :=
    eq_top_iff.2 fun P _ => show actNat M P 0 = 0 from map_zero _
  unfold IsQHolonomic
  rw [h, homologicalDimension_top']
  exact bot_le

/-- The zero function `ℤ^r → M` is q-holonomic: `I_0 = A_r`, `M_0 = 0`, `d(M_0) = ⊥ ≤ r`.
Checks: qt-def-q-holonomic-function. -/
theorem isQHolonomicInt_zero : IsQHolonomicInt p (0 : (ι → ℤ) → M) := by
  have h : annihilatorIdeal (actInt (q := p) M) (0 : (ι → ℤ) → M) = ⊤ :=
    eq_top_iff.2 fun P _ => show actInt M P 0 = 0 from map_zero _
  unfold IsQHolonomicInt
  rw [h, homologicalDimension_top']
  exact bot_le

/-- With `r = 0` variables every discrete function (in particular every nonzero one, where
`I_f = 0` and `d(M_f) = 0 = r`) is q-holonomic.
Checks: qt-def-q-holonomic-function. -/
theorem isQHolonomic_of_isEmpty (f : (Empty → ℕ) → M) : IsQHolonomic p f := by
  unfold IsQHolonomic
  rw [Nat.card_of_isEmpty, Nat.cast_zero]
  exact homologicalDimension_annihilatorIdeal_empty _ _

/-- With `r = 0` variables every discrete function on `ℤ^0` is q-holonomic.
Checks: qt-def-q-holonomic-function. -/
theorem isQHolonomicInt_of_isEmpty (f : (Empty → ℤ) → M) : IsQHolonomicInt p f := by
  unfold IsQHolonomicInt
  rw [Nat.card_of_isEmpty, Nat.cast_zero]
  exact homologicalDimension_annihilatorIdeal_empty _ _

end Holonomic

section HolonomicExclusion

variable {K : Type*} [Field K] {p : Kˣ}

/-- A function `f : ℕ → M` whose recursion ideal is zero (it satisfies no q-difference equation)
is not q-holonomic: `d(A_1/0) = d(A_1) ≥ 2 > 1`, the monomials `Q^a E^b` being linearly
independent (through the faithful representation on `(ℕ × ℕ) →₀ K`). It holds for every unit
`p`. An `f` with `I_f = ⊥`, for `p` not a root of unity: `f(n) = e_n` in `ℕ →₀ K`
(`OneVariable.annihilatorIdeal_single_eq_bot`).
Checks: qt-def-q-holonomic-function. -/
theorem not_isQHolonomic_of_annihilatorIdeal_eq_bot {M : Type*} [AddCommGroup M] [Module K M]
    {f : (Fin 1 → ℕ) → M} (hf : annihilatorIdeal (actNat (q := p) M) f = ⊥) :
    ¬ IsQHolonomic p f := by
  intro h
  unfold IsQHolonomic at h
  rw [hf, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  have := OneVariable.two_le_homologicalDimension_bot.trans h
  exact absurd this (by decide)

/-- A function `f : ℤ → M` whose recursion ideal (for the action through the q-torus algebra) is
zero is not q-holonomic: `d(A_1/0) = d(A_1) ≥ 2 > 1`, whatever the action. An `f` with
`I_f = ⊥`, for `p` not a root of unity: `f(n) = e_n` in `ℤ →₀ K`
(`OneVariable.annihilatorIdeal_int_single_eq_bot`).
Checks: qt-def-q-holonomic-function. -/
theorem not_isQHolonomicInt_of_annihilatorIdeal_eq_bot {M : Type*} [AddCommGroup M] [Module K M]
    {f : (Fin 1 → ℤ) → M} (hf : annihilatorIdeal (actInt (q := p) M) f = ⊥) :
    ¬ IsQHolonomicInt p f := by
  intro h
  unfold IsQHolonomicInt at h
  rw [hf, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  have := OneVariable.two_le_homologicalDimension_bot.trans h
  exact absurd this (by decide)

/-- A real example with one variable: over `ℚ` with `q = 2` the constant function `1` on `ℕ` is
q-holonomic, and the dimension of its module is exactly `1 = r`: the images of `Q^a`, `a ≤ m`,
are the independent functions `n ↦ 2^{a n}`, so the Hilbert polynomial is `m + 1`. -/
theorem const_one_isQHolonomic_two :
    IsQHolonomic (Units.mk0 (2 : ℚ) two_ne_zero) (fun _ : Fin 1 → ℕ => (1 : ℚ)) ∧
      homologicalDimension (annihilatorIdeal (actNat (q := Units.mk0 (2 : ℚ) two_ne_zero) ℚ)
        (fun _ : Fin 1 → ℕ => (1 : ℚ))) = 1 := by
  have h := ConstantQHolonomic.homologicalDimension_one_nat (K := ℚ)
    ConstantQHolonomic.two_not_isOfFinOrder
  refine ⟨?_, h⟩
  unfold IsQHolonomic
  rw [h]
  simp

/-- For a unit `p` that is not a root of unity, the constant function `1` on `ℤ` is q-holonomic,
and the dimension of its module is exactly `1 = r`. -/
theorem const_one_isQHolonomicInt (hp : ¬ IsOfFinOrder p) :
    IsQHolonomicInt p (fun _ : Fin 1 → ℤ => (1 : K)) ∧
      homologicalDimension (annihilatorIdeal (actInt (q := p) K)
        (fun _ : Fin 1 → ℤ => (1 : K))) = 1 := by
  have h := ConstantQHolonomic.homologicalDimension_one_int (K := K) hp
  refine ⟨?_, h⟩
  unfold IsQHolonomicInt
  rw [h]
  simp

/-- The delta function at `0` on `ℕ` is q-holonomic for every unit `p`, roots of unity included:
`E δ = 0`, the module `A_1 δ` is the line `K δ`, and its dimension is `0 ≤ 1`. -/
theorem delta_isQHolonomic (p : Kˣ) :
    IsQHolonomic p (fun n : Fin 1 → ℕ => if n = 0 then (1 : K) else 0) ∧
      homologicalDimension (annihilatorIdeal (actNat (q := p) K)
        (fun n : Fin 1 → ℕ => if n = 0 then (1 : K) else 0)) = 0 := by
  have h := QHolonomicWidening.homologicalDimension_annihilatorIdeal_delta p
  refine ⟨?_, h⟩
  unfold IsQHolonomic
  rw [h]
  simp

/-- A function that is not q-holonomic: for `p` not a root of unity, `n ↦ e_n` on `ℕ` with values
in `ℕ →₀ K` is annihilated by no nonzero operator of `A_1`. -/
theorem single_not_isQHolonomic (p : Kˣ) (hp : ∀ n : ℕ, 0 < n → p ^ n ≠ 1) :
    ¬ IsQHolonomic p (fun n : Fin 1 → ℕ => Finsupp.single (n 0) (1 : K)) :=
  not_isQHolonomic_of_annihilatorIdeal_eq_bot
    (OneVariable.annihilatorIdeal_single_eq_bot p hp)

/-- The same function on `ℤ`, `n ↦ e_n` with values in `ℤ →₀ K`, is not q-holonomic for `p` not
a root of unity. -/
theorem single_not_isQHolonomicInt (p : Kˣ) (hp : ∀ n : ℕ, 0 < n → p ^ n ≠ 1) :
    ¬ IsQHolonomicInt p (fun n : Fin 1 → ℤ => Finsupp.single (n 0) (1 : K)) :=
  not_isQHolonomicInt_of_annihilatorIdeal_eq_bot
    (OneVariable.annihilatorIdeal_int_single_eq_bot p hp)

/-- The standard example: for a unit `p` that is not a root of unity the Gaussian `n ↦ p^{n²}` on
`ℕ` is q-holonomic, and the dimension of its module is exactly `1 = r`. It satisfies the recursion
`E f = p Q² f`, so the images of the operators of degree at most `m` are spanned by the `2m + 1`
independent functions `n ↦ p^{c n + n²}`, `c ≤ 2m`, and the Hilbert polynomial is `2m + 1`. -/
theorem gaussian_isQHolonomic (hp : ¬ IsOfFinOrder p) :
    IsQHolonomic p (fun n : Fin 1 → ℕ => (p : K) ^ (n 0 ^ 2)) ∧
      homologicalDimension (annihilatorIdeal (actNat (q := p) K)
        (fun n : Fin 1 → ℕ => (p : K) ^ (n 0 ^ 2))) = 1 := by
  have h := CyclicGrowth.homologicalDimension_gaussian (K := K) hp
  refine ⟨?_, h⟩
  unfold IsQHolonomic
  rw [h]
  simp

/-- A near miss: over `ℚ` with `q = 2` the Gaussian `n ↦ 3^{n²}`, to a base that is not a power
of `q`, is not q-holonomic: no nonzero operator of `A_1` annihilates it. -/
theorem gaussian_three_not_isQHolonomic_two :
    ¬ IsQHolonomic (Units.mk0 (2 : ℚ) two_ne_zero) (fun n : Fin 1 → ℕ => (3 : ℚ) ^ (n 0 ^ 2)) :=
  not_isQHolonomic_of_annihilatorIdeal_eq_bot GaussianNearMiss.annihilatorIdeal_gaussian

/-- The delta function at `0` on `ℤ` is q-holonomic for every unit `p`, roots of unity included,
and the dimension of its module is exactly `1 = r` (on `ℕ` it is `0`): `Q δ = δ`, and the shifts
`E^b δ` are the delta functions at the points `-b`, which are independent. -/
theorem delta_isQHolonomicInt (p : Kˣ) :
    IsQHolonomicInt p (fun n : Fin 1 → ℤ => if n = 0 then (1 : K) else 0) ∧
      homologicalDimension (annihilatorIdeal (actInt (q := p) K)
        (fun n : Fin 1 → ℤ => if n = 0 then (1 : K) else 0)) = 1 := by
  have h := CyclicGrowth.homologicalDimension_deltaInt (K := K) p
  refine ⟨?_, h⟩
  unfold IsQHolonomicInt
  rw [h]
  simp

end HolonomicExclusion

section Symbol

open Polynomial

variable {R : Type*} [CommRing R]

/-- The zero operator has order `0` and principal symbol `0`.
Checks: qt-def-principal-symbol-of-a-linear-recurrence-difference-operator. -/
theorem QDifferenceOperator.principalSymbol_zero :
    (⟨0⟩ : QDifferenceOperator R).principalSymbol = 0 :=
  leadingCoeff_zero

/-- The recursion `E - Q` (i.e. `G(n+1) = q^n G(n)`) has principal symbol `1`, not `-Q`.
Checks: qt-def-principal-symbol-of-a-linear-recurrence-difference-operator. -/
theorem QDifferenceOperator.principalSymbol_E_sub_Q :
    (⟨X - C (LaurentPolynomial.T 1)⟩ : QDifferenceOperator R).principalSymbol = 1 :=
  leadingCoeff_X_sub_C _

/-- The recursion `Q E - 1` (i.e. `q^n G(n+1) = G(n)`) has principal symbol `Q`.
Checks: qt-def-principal-symbol-of-a-linear-recurrence-difference-operator. -/
theorem QDifferenceOperator.principalSymbol_QE_sub_one [Nontrivial R] :
    (⟨C (LaurentPolynomial.T 1) * X + C (-1)⟩ : QDifferenceOperator R).principalSymbol =
      LaurentPolynomial.T 1 :=
  leadingCoeff_linear (LaurentPolynomial.isUnit_T 1).ne_zero

/-- The operator `E` (`coeffs = X`) maps to the generator `E` of `T_1`.
Checks: qt-def-principal-symbol-of-a-linear-recurrence-difference-operator. -/
theorem QDifferenceOperator.toQTorusAlgebra_X (q : Rˣ) :
    (⟨X⟩ : QDifferenceOperator R).toQTorusAlgebra q = QWeylAlgebra.toQTorus (E ()) := by
  simp [QDifferenceOperator.toQTorusAlgebra, Polynomial.sum_X_index]

/-- The operator `Q E` (`coeffs = Q·X`) maps to `Q E` in `T_1`: the Laurent coefficient is
evaluated at the generator `Q` (not `E`) and stands to the left of `E`.
Checks: qt-def-principal-symbol-of-a-linear-recurrence-difference-operator. -/
theorem QDifferenceOperator.toQTorusAlgebra_QE (q : Rˣ) :
    (⟨C (LaurentPolynomial.T 1) * X⟩ : QDifferenceOperator R).toQTorusAlgebra q =
      QWeylAlgebra.toQTorus (Q () * E ()) := by
  rw [QDifferenceOperator.toQTorusAlgebra, C_mul_X_eq_monomial, sum_monomial_index _ _ (by simp)]
  simp only [LaurentPolynomial.T, AddMonoidAlgebra.lift_single, pow_one, one_smul, map_mul]
  congr 1
  rw [QWeylAlgebra.toQTorus, Q]
  erw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

/-- `Q E - 1` annihilates `G(n) = q^{-n(n-1)/2}`: `(Q E G)(n) = q^n G(n+1)`, the coefficient of
`E` evaluated at `q^n` (not at `q^{n+1}`, which would be the operator `E Q - 1`).
Checks: qt-def-principal-symbol-of-a-linear-recurrence-difference-operator. -/
theorem QDifferenceOperator.apply_QE_sub_one [Nontrivial R] (q : Rˣ) :
    (⟨C (LaurentPolynomial.T 1) * X + C (-1)⟩ : QDifferenceOperator R).apply q
      (fun n => (((q ^ n.choose 2)⁻¹ : Rˣ) : R)) = 0 := by
  funext n
  have h0 : LaurentPolynomial.eval₂ (RingHom.id R) (q ^ n)
      ((C (LaurentPolynomial.T 1) * X + C (-1) : (LaurentPolynomial R)[X]).coeff 0) = -1 := by simp
  have h1 : LaurentPolynomial.eval₂ (RingHom.id R) (q ^ n)
      ((C (LaurentPolynomial.T 1) * X + C (-1) : (LaurentPolynomial R)[X]).coeff 1) =
        ((q ^ n : Rˣ) : R) := by
    simp [Polynomial.coeff_one]
  have h2 : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
  have hu : q ^ n * (q ^ (n + 1).choose 2)⁻¹ = (q ^ n.choose 2)⁻¹ := by
    rw [h2, pow_add, mul_inv_rev, mul_inv_cancel_left]
  simp only [QDifferenceOperator.apply,
    natDegree_linear (LaurentPolynomial.isUnit_T (R := R) 1).ne_zero, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, h0, h1, add_zero, smul_eq_mul, ← Units.val_mul,
    hu, Pi.zero_apply]
  ring

end Symbol

section Certificate

variable {R : Type*} [CommRing R] {q : Rˣ} {M : Type*} [AddCommGroup M] [Module R M]

/-- `(Q_i f)(n) = q^{n_i} f(n)`. -/
private theorem actNat_Q_apply' {ι : Type*} [DecidableEq ι] (i : ι) (f : (ι → ℕ) → M)
    (n : ι → ℕ) : actNat M (Q i : QWeylAlgebra R q ι) f n = ((q ^ n i : Rˣ) : R) • f n := by
  simp [actNat, actOn, Q, ops]

/-- `(E_i f)(n) = f(n + e_i)`. -/
private theorem actNat_E_apply' {ι : Type*} [DecidableEq ι] (i : ι) (f : (ι → ℕ) → M)
    (n : ι → ℕ) : actNat M (E i : QWeylAlgebra R q ι) f n = f (n + Pi.single i 1) := by
  simp [actNat, actOn, E, ops]

/-- Restriction to the slice `k = j`: `f ↦ (y ↦ f(y with k := j))`. -/
private def setK (j : ℕ) : Module.End R ((Option Unit → ℕ) → M) :=
  LinearMap.funLeft R M (fun y => Function.update y (some ()) j)

/-- Shifting `k` by one moves the slice `k = j` to `k = j + 1`. -/
private theorem update_add_single (x : Option Unit → ℕ) (j : ℕ) :
    Function.update x (some ()) j + Pi.single (some ()) 1 =
      Function.update x (some ()) (j + 1) := by
  funext z; rcases z with _ | ⟨⟩ <;> simp

/-- An operator in `Q = Q_none`, `E = E_none` commutes with restriction to a slice `k = j`. -/
private theorem commute_setK {P : QWeylAlgebra R q (Option Unit)}
    (hP : P ∈ Algebra.adjoin R {Q none, E none}) (j : ℕ) :
    Commute (actNat M P) (setK j) := by
  have hle : Algebra.adjoin R {(Q none : QWeylAlgebra R q (Option Unit)), E none} ≤
      (Subalgebra.centralizer R {setK (R := R) (M := M) j}).comap (actNat M) := by
    rw [Algebra.adjoin_le_iff]
    rintro x (rfl | rfl) <;>
      simp only [Subalgebra.coe_comap, Set.mem_preimage, SetLike.mem_coe,
        Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq] <;>
      refine LinearMap.ext fun f => funext fun y => ?_
    · simp [setK, actNat_Q_apply']
    · simp only [Module.End.mul_apply, setK, LinearMap.funLeft_apply, actNat_E_apply']
      congr 1
      funext z; rcases z with _ | ⟨⟩ <;> simp
  exact ((Subalgebra.mem_centralizer_iff R).1 (hle hP) _ rfl).symm

/-- The data of a Wilf–Zeilberger certificate for `F(n, k)`, spelled out here because the imported
files do not provide it under this name: a nonzero `P` in `Q = Q_none`, `E = E_none` alone and
operators `R_i` with `(P + ∑ i, (E_i - 1) R_i) F = 0`. -/
private structure WZCertificate (q : Rˣ) (σ : Type*) [Fintype σ] [DecidableEq σ]
    (F : (Option σ → ℕ) → M) where
  P : QWeylAlgebra R q (Option σ)
  Rop : σ → QWeylAlgebra R q (Option σ)
  P_mem : P ∈ Algebra.adjoin R {Q none, E none}
  P_ne_zero : P ≠ 0
  annihilates : actNat M (P + ∑ i, (E (some i) - 1) * Rop i) F = 0

/-- A certificate telescopes: for `G_K(n) = ∑_{k < K} F(n, k)` (one summation variable),
`P G_K(n) = (R F)(n, 0) - (R F)(n, K)`, the boundary terms of the source's inhomogeneous
recursion. Uses that `P` involves neither `E_k` nor `Q_k`, and that `E_k - 1` stands on the left.
Checks: qt-def-wilf-zeilberger-certificate. -/
theorem WZCertificate.actNat_P_sum_range {F : (Option Unit → ℕ) → M}
    (c : WZCertificate q Unit F) (K : ℕ) (x : Option Unit → ℕ) :
    actNat M c.P (fun y => ∑ j ∈ Finset.range K, F (Function.update y (some ()) j)) x =
      actNat M (c.Rop ()) F (Function.update x (some ()) 0) -
        actNat M (c.Rop ()) F (Function.update x (some ()) K) := by
  have hsum : (fun y => ∑ j ∈ Finset.range K, F (Function.update y (some ()) j)) =
      ∑ j ∈ Finset.range K, setK (R := R) j F := by
    funext y; simp [setK, Finset.sum_apply]
  have hstep : ∀ j, actNat M c.P F (Function.update x (some ()) j) =
      actNat M (c.Rop ()) F (Function.update x (some ()) j) -
        actNat M (c.Rop ()) F (Function.update x (some ()) (j + 1)) := by
    intro j
    have h := congrFun c.annihilates (Function.update x (some ()) j)
    simp only [Fintype.sum_unique, map_add, map_mul, map_sub, map_one, LinearMap.add_apply,
      Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, Pi.add_apply,
      Pi.sub_apply, Pi.zero_apply, actNat_E_apply'] at h
    rw [show (default : Unit) = () from rfl, update_add_single] at h
    rw [← add_sub_assoc, sub_eq_zero] at h
    exact eq_sub_of_add_eq h
  have hcomm : ∀ j, actNat M c.P (setK (R := R) j F) x =
      actNat M c.P F (Function.update x (some ()) j) := fun j => by
    have := LinearMap.congr_fun (commute_setK c.P_mem j).eq F
    simp only [Module.End.mul_apply] at this
    rw [this]; rfl
  rw [hsum, map_sum, Finset.sum_apply]
  simp only [hcomm, hstep]
  exact Finset.sum_range_sub' (fun i => actNat M (c.Rop ()) F (Function.update x (some ()) i)) K

/-- A property of the operators of the `q`-Weyl algebra that holds for the scalars and the generators
and is kept by sums and products holds for all. -/
private theorem weyl_induction {ι : Type*} {p : QWeylAlgebra R q ι → Prop}
    (halg : ∀ r, p (algebraMap R _ r)) (hQ : ∀ i, p (Q i)) (hE : ∀ i, p (E i))
    (hmul : ∀ a b, p a → p b → p (a * b)) (hadd : ∀ a b, p a → p b → p (a + b))
    (P : QWeylAlgebra R q ι) : p P := by
  obtain ⟨P, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R q ι) P
  induction P using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact halg r
  | grade1 x => rcases x with i | i; exacts [hQ i, hE i]
  | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb

/-- What a certificate says about the whole sum.  If only finitely many `F(n, k)` are not zero for
each `n`, then `G(n) = ∑_k F(n, k)` satisfies `P G(n) = (R F)(n, 0)`: the inhomogeneous recursion of
the source, with the boundary term at `k = 0` as error. -/
theorem WZCertificate.actNat_P_finsum {F : (Option Unit → ℕ) → M} (c : WZCertificate q Unit F)
    (hF : ∀ x, ∀ᶠ k in Filter.atTop, F (Function.update x (some ()) k) = 0)
    (x : Option Unit → ℕ) :
    actNat M c.P (fun y => ∑ᶠ j, F (Function.update y (some ()) j)) x =
      actNat M (c.Rop ()) F (Function.update x (some ()) 0) := by
  have hR : ∀ (P : QWeylAlgebra R q (Option Unit)) (f : (Option Unit → ℕ) → M),
      (∀ y, ∀ᶠ k in Filter.atTop, f (Function.update y (some ()) k) = 0) →
      ∀ y, ∀ᶠ k in Filter.atTop, actNat M P f (Function.update y (some ()) k) = 0 := by
    refine weyl_induction (fun r => ?_) (fun i => ?_) (fun i => ?_) (fun a b ha hb => ?_)
      fun a b ha hb => ?_
    all_goals intro f hf y
    · filter_upwards [hf y] with k hk
      rw [AlgHom.commutes, Module.algebraMap_end_apply, Pi.smul_apply, hk, smul_zero]
    · filter_upwards [hf y] with k hk
      rw [actNat_Q_apply', hk, smul_zero]
    · rcases i with _ | ⟨⟩
      · filter_upwards [hf (y + Pi.single none 1)] with k hk
        rw [actNat_E_apply', ← hk]
        congr 1
        funext z; rcases z with _ | ⟨⟩ <;> simp
      · filter_upwards [(Filter.tendsto_add_atTop_nat 1).eventually (hf y)] with k hk
        rw [actNat_E_apply', update_add_single, hk]
    · rw [map_mul]
      exact ha _ (hb f hf) y
    · filter_upwards [ha f hf y, hb f hf y] with k h1 h2
      rw [map_add, LinearMap.add_apply, Pi.add_apply, h1, h2, add_zero]
  have hP : ∀ (P : QWeylAlgebra R q (Option Unit)) (g : ℕ → (Option Unit → ℕ) → M)
      (f : (Option Unit → ℕ) → M), (∀ y, ∀ᶠ k in Filter.atTop, g k y = f y) →
      ∀ y, ∀ᶠ k in Filter.atTop, actNat M P (g k) y = actNat M P f y := by
    refine weyl_induction (fun r => ?_) (fun i => ?_) (fun i => ?_) (fun a b ha hb => ?_)
      fun a b ha hb => ?_
    all_goals intro g f hf y
    · filter_upwards [hf y] with k hk
      rw [AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply, Pi.smul_apply,
        Pi.smul_apply, hk]
    · filter_upwards [hf y] with k hk
      rw [actNat_Q_apply', actNat_Q_apply', hk]
    · filter_upwards [hf (y + Pi.single i 1)] with k hk
      rw [actNat_E_apply', actNat_E_apply', hk]
    · rw [map_mul]
      exact ha _ _ (hb g f hf) y
    · filter_upwards [ha g f hf y, hb g f hf y] with k h1 h2
      rw [map_add, LinearMap.add_apply, LinearMap.add_apply, Pi.add_apply, Pi.add_apply, h1, h2]
  have h1 := hP c.P (fun K y => ∑ j ∈ Finset.range K, F (Function.update y (some ()) j))
    (fun y => ∑ᶠ j, F (Function.update y (some ()) j)) (fun y => by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hF y)
      filter_upwards [Filter.eventually_ge_atTop N] with K hK
      refine (finsum_eq_sum_of_support_subset _ fun j hj => ?_).symm
      by_contra hj'
      exact hj (hN j (hK.trans (by simpa using hj')))) x
  obtain ⟨K, hK, hK'⟩ := (h1.and (hR (c.Rop ()) F hF x)).exists
  rw [← hK, c.actNat_P_sum_range, hK', sub_zero]

end Certificate

namespace QHolonomicSanity

open Polynomial

/-- The unit `q = T 1` of `ℤ[q^{±1}]`, with inverse `T (-1)`. -/
def qUnit : (LaurentPolynomial ℤ)ˣ :=
  ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
    by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
    by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩

theorem qUnit_val : (qUnit : LaurentPolynomial ℤ) = LaurentPolynomial.T 1 := rfl

/-- The q-Pochhammer symbol `(q;q)_n = ∏_{k=1}^{n} (1 - q^k) ∈ ℤ[q^{±1}]`. -/
def qPochhammer (n : ℕ) : LaurentPolynomial ℤ :=
  ∏ k ∈ Finset.range n, (1 - LaurentPolynomial.T ((k : ℤ) + 1))

theorem qPochhammer_succ (n : ℕ) :
    qPochhammer (n + 1) = (1 - LaurentPolynomial.T ((n : ℤ) + 1)) * qPochhammer n := by
  unfold qPochhammer
  rw [Finset.prod_range_succ, mul_comm]

/-- The recursion operator `E + (qQ - 1)` of the q-Pochhammer symbol, i.e. the recurrence
`G(n+1) = (1 - q^{n+1}) G(n)` satisfied by `(q;q)_n`, as a q-difference operator over the source's
ring `R = ℤ[q^{±1}]`: order `1`, coefficients `a_1 = 1` and `a_0 = qQ - 1 ∈ R[Q^{±1}]`. Its
principal symbol is `1` (`qPochhammerOperator_principalSymbol`) and it annihilates `(q;q)_n`
(`qPochhammerOperator_apply`); a genuine, non-degenerate instance. -/
def qPochhammerOperator : QDifferenceOperator (LaurentPolynomial ℤ) :=
  ⟨X + C (LaurentPolynomial.C (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) *
    LaurentPolynomial.T 1 - 1)⟩

theorem qPochhammerOperator_coeffs : qPochhammerOperator.coeffs =
    X + C (LaurentPolynomial.C (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) *
      LaurentPolynomial.T 1 - 1) := rfl

/-- The order of the q-Pochhammer operator is `1`. -/
theorem qPochhammerOperator_natDegree : qPochhammerOperator.coeffs.natDegree = 1 :=
  natDegree_X_add_C _

/-- Test (source §5.2): the principal symbol of `E + (qQ - 1)` is `1`, so `σ(q, q^n) ≠ 0` for
every `n` and `(q;q)_n` is determined by one initial value. -/
theorem qPochhammerOperator_principalSymbol : qPochhammerOperator.principalSymbol = 1 :=
  leadingCoeff_X_add_C _

/-- The q-Pochhammer operator annihilates `(q;q)_n`:
`(q;q)_{n+1} + (q^{n+1} - 1) (q;q)_n = 0`. -/
theorem qPochhammerOperator_apply : qPochhammerOperator.apply qUnit qPochhammer = 0 := by
  funext n
  have h0 : LaurentPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ)) (qUnit ^ n)
      (qPochhammerOperator.coeffs.coeff 0) = LaurentPolynomial.T (1 + (n : ℤ)) - 1 := by
    rw [qPochhammerOperator_coeffs, coeff_add, coeff_X_zero, coeff_C_zero, zero_add]
    simp only [map_sub, map_one, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
      RingHom.id_apply, zpow_one, Units.val_pow_eq_pow_val, qUnit_val, LaurentPolynomial.T_pow,
      mul_one, ← LaurentPolynomial.T_add]
  have h1 : LaurentPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ)) (qUnit ^ n)
      (qPochhammerOperator.coeffs.coeff 1) = 1 := by
    simp [qPochhammerOperator_coeffs, Polynomial.coeff_one]
  simp only [QDifferenceOperator.apply, qPochhammerOperator_natDegree, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, h0, h1, smul_eq_mul, one_mul, add_zero, Pi.zero_apply,
    qPochhammer_succ, LaurentPolynomial.T_add]
  ring

/-- Test (source §5.2): the q-Pochhammer operator `E + (qQ - 1)` applied to the constant
sequence `G = 1` has value `(q^{n+1} - 1)·1 + 1 = q^3` at `n = 2`; this rules out the zero map
(value `0`), the identity (value `1`) and the coefficient evaluated at `q^{n+1}` (value `q^4`).
Catalogue: qt-def-principal-symbol-of-a-linear-recurrence-difference-operator. -/
theorem qPochhammerOperator_apply_const_one_two :
    QDifferenceOperator.apply qUnit qPochhammerOperator (fun _ => (1 : LaurentPolynomial ℤ)) 2 =
      LaurentPolynomial.T 3 := by
  have h0 : ∀ n : ℕ, LaurentPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ)) (qUnit ^ n)
      (qPochhammerOperator.coeffs.coeff 0) = LaurentPolynomial.T (1 + (n : ℤ)) - 1 := by
    intro n
    rw [qPochhammerOperator_coeffs, coeff_add, coeff_X_zero, coeff_C_zero, zero_add]
    simp only [map_sub, map_one, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
      RingHom.id_apply, zpow_one, Units.val_pow_eq_pow_val, qUnit_val, LaurentPolynomial.T_pow,
      mul_one, ← LaurentPolynomial.T_add]
  have h1 : ∀ n : ℕ, LaurentPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ)) (qUnit ^ n)
      (qPochhammerOperator.coeffs.coeff 1) = 1 := by
    intro n
    simp [qPochhammerOperator_coeffs, Polynomial.coeff_one]
  simp only [QDifferenceOperator.apply, qPochhammerOperator_natDegree, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, h0, h1, smul_eq_mul, mul_one]
  norm_num

/-- The summand `F(n, k) = q^{k_0} [k_0 ≤ n] [k_1 = 0]` on `ℕ × ℕ^2` (`none` is `n`,
`some 0` is `k_0`, `some 1` is `k_1`), whose multisum `G(n) = ∑_{k_0 = 0}^{n} q^{k_0} = [n+1]_q`
is the quantum integer (the unnormalised coloured Jones polynomial of the unknot). -/
def quantumIntegerSummand (y : Option (Fin 2) → ℕ) : LaurentPolynomial ℤ :=
  if y (some 0) ≤ y none ∧ y (some 1) = 0 then LaurentPolynomial.T (y (some 0) : ℤ) else 0

/-- The shadow summand `F(n, k) = [k_0 ≤ n] [k_1 = 0]`, with multisum `G(n) = n + 1`. -/
def indicatorSummand (y : Option (Fin 2) → ℕ) : LaurentPolynomial ℤ :=
  if y (some 0) ≤ y none ∧ y (some 1) = 0 then 1 else 0

local notation "A₃" => QWeylAlgebra (LaurentPolynomial ℤ) qUnit (Option (Fin 2))

/-- `E = E_n ∈ A_{1+2}` over `ℤ[q^{±1}]`. -/
def En : A₃ := E none

/-- The coordinates of a point shifted by `e_n`. -/
theorem shift_none_none (z : Option (Fin 2) → ℕ) :
    (z + Pi.single none 1 : Option (Fin 2) → ℕ) none = z none + 1 := by
  simp

theorem shift_none_some (z : Option (Fin 2) → ℕ) (i : Fin 2) :
    (z + Pi.single none 1 : Option (Fin 2) → ℕ) (some i) = z (some i) := by
  simp [Pi.single_eq_of_ne (Option.some_ne_none i)]

/-- The coordinates of a point shifted by `e_{k_0}`. -/
theorem shift_some_none (z : Option (Fin 2) → ℕ) :
    (z + Pi.single (some 0) 1 : Option (Fin 2) → ℕ) none = z none := by
  simp [Pi.single_eq_of_ne (Option.some_ne_none (0 : Fin 2)).symm]

theorem shift_some_zero (z : Option (Fin 2) → ℕ) :
    (z + Pi.single (some 0) 1 : Option (Fin 2) → ℕ) (some 0) = z (some 0) + 1 := by
  simp

theorem shift_some_one (z : Option (Fin 2) → ℕ) :
    (z + Pi.single (some 0) 1 : Option (Fin 2) → ℕ) (some 1) = z (some 1) := by
  simp [Pi.single_eq_of_ne (show (some 1 : Option (Fin 2)) ≠ some 0 by decide)]

/-- A polynomial in `E = E_none` alone lies in the subalgebra generated by `Q, E`. -/
theorem En_mem :
    En ∈ Algebra.adjoin (LaurentPolynomial ℤ)
      {(Q none : QWeylAlgebra (LaurentPolynomial ℤ) qUnit (Option (Fin 2))), E none} :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)

/-- For each `n` the summands below are supported on finitely many `k`. -/
theorem finite_summation_range (n : ℕ) : {k : Fin 2 → ℕ | k 0 ≤ n ∧ k 1 = 0}.Finite :=
  (Set.Finite.pi' fun _ : Fin 2 => Set.finite_Iic n).subset fun k hk =>
    (Fin.forall_fin_two (p := fun i => k i ∈ Set.Iic n)).2
      ⟨hk.1, hk.2.le.trans (Nat.zero_le n)⟩

/-- A Wilf–Zeilberger certificate for the quantum-integer summand `F(n, k) = q^{k_0} [k_0 ≤ n]
[k_1 = 0]`: `P = E^2 - (1 + q) E + q` (the recursion `G(n+2) - G(n+1) = q (G(n+1) - G(n))` of
`[n+1]_q`), `R_0 = E^2 - E`, `R_1 = 0`; indeed `P F = -(E_0 - 1)(E^2 - E) F`, since
`(E^2 - E) F (n, k) = q^{k_0} [k_0 = n + 2] [k_1 = 0]`. A genuine, non-degenerate instance with a
finite multisum. -/
def quantumIntegerCertificate : WZCertificate qUnit (Fin 2) quantumIntegerSummand := by
  refine' {
    P := En * En - algebraMap (LaurentPolynomial ℤ) A₃ (1 + LaurentPolynomial.T 1) * En +
      algebraMap (LaurentPolynomial ℤ) A₃ (LaurentPolynomial.T 1)
    Rop := ![En * En - En, 0]
    P_mem := add_mem (sub_mem (mul_mem En_mem En_mem)
      (mul_mem (Subalgebra.algebraMap_mem _ _) En_mem)) (Subalgebra.algebraMap_mem _ _)
    P_ne_zero := fun h => by
      have := congrFun (LinearMap.congr_fun (congrArg (actNat (LaurentPolynomial ℤ)) h)
        (fun y : Option (Fin 2) → ℕ => if y none = 2 then (1 : LaurentPolynomial ℤ) else 0)) 0
      simp [En, actNat_E_apply', Module.algebraMap_end_apply] at this
    annihilates := by
      funext y
      simp only [En, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, add_zero, map_add, map_sub, map_mul, map_one, AlgHom.commutes,
        Module.algebraMap_end_apply, LinearMap.add_apply, LinearMap.sub_apply,
        Module.End.mul_apply, Module.End.one_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        Pi.zero_apply, actNat_E_apply', smul_eq_mul]
      simp only [quantumIntegerSummand, shift_none_none, shift_none_some, shift_some_none,
        shift_some_zero, shift_some_one, Nat.cast_add, Nat.cast_one, LaurentPolynomial.T_add]
      split_ifs <;> first | omega | ring
    .. }
  all_goals exact fun n => (finite_summation_range n).subset fun k hk =>
    Classical.byContradiction fun h => hk (if_neg h)

/-- A Wilf–Zeilberger certificate for the shadow summand `F(n, k) = [k_0 ≤ n] [k_1 = 0]`:
`P = E - 1`, `R_0 = E`, `R_1 = 0`; `(E - 1) F (n, k) = [k_0 = n + 1] [k_1 = 0] = -(E_0 - 1) E F`.
A genuine, non-degenerate instance with multisum `G(n) = n + 1`. -/
def indicatorCertificate : WZCertificate qUnit (Fin 2) indicatorSummand := by
  refine' {
    P := En - 1
    Rop := ![En, 0]
    P_mem := sub_mem En_mem (Subalgebra.one_mem _)
    P_ne_zero := fun h => by
      have := congrFun (LinearMap.congr_fun (congrArg (actNat (LaurentPolynomial ℤ)) h)
        (fun y : Option (Fin 2) → ℕ => (y none : LaurentPolynomial ℤ))) 0
      simp [En, actNat_E_apply'] at this
    annihilates := by
      funext y
      simp only [En, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, add_zero, map_add, map_sub, map_mul, map_one, LinearMap.add_apply,
        LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, Pi.add_apply,
        Pi.sub_apply, Pi.zero_apply, actNat_E_apply']
      simp [indicatorSummand]
    .. }
  all_goals exact fun n => (finite_summation_range n).subset fun k hk =>
    Classical.byContradiction fun h => hk (if_neg h)

end QHolonomicSanity
