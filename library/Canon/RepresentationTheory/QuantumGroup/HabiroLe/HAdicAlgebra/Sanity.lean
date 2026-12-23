import Canon.RepresentationTheory.QuantumGroup.HabiroLe.HAdicAlgebra
import Mathlib.Tactic.FinCases

noncomputable section

open FreeAlgebra PowerSeries
open RingQuot (liftAlgHom mkAlgHom mkAlgHom_rel liftAlgHom_mkAlgHom_apply)

namespace QuantumGroup.HAdicAlgebraSanity

/-- `ℂ[[h]]/(hⁿ⁺¹)`. -/
abbrev Q (n : ℕ) : Type := ℂ⟦X⟧ ⧸ Ideal.span {(X : ℂ⟦X⟧) ^ (n + 1)}

theorem algebraMap_X_pow_ne_zero {n m : ℕ} (h : m ≤ n) :
    algebraMap ℂ⟦X⟧ (Q n) (X ^ m) ≠ 0 := by
  rw [Ideal.Quotient.algebraMap_eq, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    X_pow_dvd_iff]
  intro h'
  simpa using h' m (Nat.lt_succ_of_le h)

instance (n : ℕ) : Nontrivial (Q n) :=
  nontrivial_of_ne 1 0 (by simpa using algebraMap_X_pow_ne_zero (m := 0) (Nat.zero_le n))

theorem smul_X_pow_succ_eq_zero (n : ℕ) (M : Matrix (Fin 2) (Fin 2) (Q n)) :
    ((X : ℂ⟦X⟧) ^ (n + 1)) • M = 0 := by
  have h : algebraMap ℂ⟦X⟧ (Q n) ((X : ℂ⟦X⟧) ^ (n + 1)) = 0 := by
    rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.mk_singleton_self]
  rw [← algebraMap_smul (Q n) ((X : ℂ⟦X⟧) ^ (n + 1)) M, h]
  exact zero_smul (Q n) M

theorem aeval_diagonal {n : ℕ} (v : Fin 2 → ℂ) (p : Polynomial ℂ) :
    Polynomial.aeval (Matrix.diagonal fun j => algebraMap ℂ (Q n) (v j)) p =
      Matrix.diagonal fun j => algebraMap ℂ (Q n) (p.eval (v j)) := by
  have h1 : (Matrix.diagonal fun j => algebraMap ℂ (Q n) (v j)) =
      Matrix.diagonalAlgHom ℂ (fun j => algebraMap ℂ (Q n) (v j)) := rfl
  rw [h1, Polynomial.aeval_algHom_apply, Matrix.diagonalAlgHom_apply]
  congr 1
  funext j
  rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  exact (Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℂ (fun _ : Fin 2 => Q n) j) _ p).symm

/-- The Cartan matrix of `sl₂`. -/
def sl2 : Matrix Unit Unit ℤ := Matrix.of fun _ _ => 2

/-- The symmetriser `d = 1`. -/
def dOne : Unit → ℕ := fun _ => 1

/-- `diag(1, -1)`. -/
def hMat (n : ℕ) : Matrix (Fin 2) (Fin 2) (Q n) :=
  Matrix.diagonal fun j => algebraMap ℂ (Q n) (![(1 : ℂ), -1] j)

/-- `E₁₂`. -/
def eMat (n : ℕ) : Matrix (Fin 2) (Fin 2) (Q n) := Matrix.of ![![0, 1], ![0, 0]]

/-- `E₂₁`. -/
def fMat (n : ℕ) : Matrix (Fin 2) (Fin 2) (Q n) := Matrix.of ![![0, 0], ![1, 0]]

/-- The images of the generators. -/
def sl2Gen (n : ℕ) : Uh.Gen Unit → Matrix (Fin 2) (Fin 2) (Q n)
  | .H _ => hMat n
  | .E _ => eMat n
  | .F _ => fMat n

/-- The component at level `n` of `U_h(g)`. -/
def proj {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (n : ℕ) : Uh A d →ₐ[ℂ⟦X⟧] Uh.Level A d n :=
  (Pi.evalAlgHom ℂ⟦X⟧ (fun k => Uh.Level A d k) n).comp (Uh A d).val

/-- `h d_i H_i` at level `n`. -/
def hdH {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (i : I) (n : ℕ) : Uh.Level A d n :=
  (d i : ℂ⟦X⟧) • mkAlgHom ℂ⟦X⟧ (Uh.Rel A d n) (ι ℂ⟦X⟧ (Uh.Gen.H i))

/-- `sinh(h c x)/sinh(h c)` at `x = s` with `s² = 1` is `s`. -/
theorem map_eval_sinhQuotient (c : ℕ) {s : ℂ} (hs : s ^ 2 = 1) :
    map (Polynomial.evalRingHom s) (sinhQuotient c) = C s := by
  have hN : map (Polynomial.evalRingHom s) (mk fun m => if Even m then
      Polynomial.C ((c : ℂ) ^ m / ((m + 1).factorial : ℂ)) * Polynomial.X ^ (m + 1) else 0) =
      C s * mk fun m => if Even m then (c : ℂ) ^ m / ((m + 1).factorial : ℂ) else 0 := by
    ext m
    rw [coeff_map, coeff_mk, coeff_C_mul, coeff_mk]
    split_ifs with hm
    · obtain ⟨k, rfl⟩ := hm
      have hk : s ^ (k + k) = 1 := by rw [← two_mul, pow_mul, hs, one_pow]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, pow_succ, hk, one_mul]
      ring
    · simp
  have hC : ∀ φ : ℂ⟦X⟧, map (Polynomial.evalRingHom s) (map Polynomial.C φ) = φ := fun φ => by
    ext m
    simp [coeff_map]
  rw [sinhQuotient, map_mul, hN, hC, mul_assoc, PowerSeries.mul_inv_cancel, mul_one]
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
  simp

/-- The concrete instance `sinh(-h)/sinh(h) = -1`. -/
theorem sinhQuotient_one_eval_neg_one :
    map (Polynomial.evalRingHom (-1)) (sinhQuotient 1) = C (-1) :=
  map_eval_sinhQuotient 1 (by norm_num)

/-- Modulo `h`, `sinh(h c x)/sinh(h c)` is `x`. -/
theorem coeff_zero_sinhQuotient (c : ℕ) : coeff 0 (sinhQuotient c) = Polynomial.X := by
  rw [sinhQuotient, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_mk,
    coeff_map, coeff_inv, if_pos rfl, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
  simp

/-- `q^2 = e^{2h}` has `h`-coefficient `2`. -/
theorem coeff_one_qPow : coeff 1 (qPow 2 : ℂ⟦X⟧) = 2 := by
  show coeff 1 (rescale ((2 : ℕ) : ℂ) (exp ℂ)) = 2
  rw [coeff_rescale, coeff_exp]
  simp

/-- `hᵐ = 0` in `U_h(g)/hⁿ` for `m ≥ n`. -/
theorem algebraMap_X_pow_eq_zero {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) {n m : ℕ}
    (h : n ≤ m) : algebraMap ℂ⟦X⟧ (Uh.Level A d n) (X ^ m) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, map_mul, Algebra.algebraMap_eq_smul_one (X ^ n),
    ← map_one (mkAlgHom ℂ⟦X⟧ (Uh.Rel A d n)), ← map_smul, mkAlgHom_rel _ Uh.Rel.hPow, map_zero,
    zero_mul]

theorem smul_X_pow_level_eq_zero {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) {n m : ℕ}
    (h : n ≤ m) (y : Uh.Level A d n) : (X ^ m : ℂ⟦X⟧) • y = 0 := by
  rw [Algebra.smul_def, algebraMap_X_pow_eq_zero A d h, zero_mul]

/-- Modulo `h`, `[E_i, F_i] = H_i`: level `1` is `U(g)`'s presentation. -/
theorem level_one_E_F {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (i : I) :
    mkAlgHom ℂ⟦X⟧ (Uh.Rel A d 1) (ι ℂ⟦X⟧ (Uh.Gen.E i)) *
        mkAlgHom ℂ⟦X⟧ (Uh.Rel A d 1) (ι ℂ⟦X⟧ (Uh.Gen.F i)) -
      mkAlgHom ℂ⟦X⟧ (Uh.Rel A d 1) (ι ℂ⟦X⟧ (Uh.Gen.F i)) *
        mkAlgHom ℂ⟦X⟧ (Uh.Rel A d 1) (ι ℂ⟦X⟧ (Uh.Gen.E i)) =
      mkAlgHom ℂ⟦X⟧ (Uh.Rel A d 1) (ι ℂ⟦X⟧ (Uh.Gen.H i)) := by
  rw [← map_mul, ← map_mul, ← map_sub (mkAlgHom ℂ⟦X⟧ (Uh.Rel A d 1)), mkAlgHom_rel _ (Uh.Rel.E_F i), Finset.sum_range_one,
    pow_zero, one_smul, coeff_zero_sinhQuotient, Polynomial.aeval_X]

/-- Example (`sl₂`): `H ↦ diag(1, -1)`, `E ↦ E₁₂`, `F ↦ E₂₁` respects every relation of
level `n + 1`. -/
theorem sl2_rel (n : ℕ) ⦃x y : FreeAlgebra ℂ⟦X⟧ (Uh.Gen Unit)⦄ (h : Uh.Rel sl2 dOne (n + 1) x y) :
    FreeAlgebra.lift ℂ⟦X⟧ (sl2Gen n) x = FreeAlgebra.lift ℂ⟦X⟧ (sl2Gen n) y := by
  cases h with
  | hPow => rw [map_smul, map_zero, smul_X_pow_succ_eq_zero]
  | H_H i j => rfl
  | H_E i j =>
    simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, sl2Gen]
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hMat]
    fin_cases a <;> fin_cases b <;> simp [eMat, sl2, two_smul]
  | H_F i j =>
    simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, sl2Gen]
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hMat]
    fin_cases a <;> fin_cases b <;> simp [fMat, sl2, two_smul, sub_eq_add_neg]
  | E_F i =>
    have key : ∀ m, FreeAlgebra.lift ℂ⟦X⟧ (sl2Gen n)
        (Polynomial.aeval (ι ℂ⟦X⟧ (Uh.Gen.H i)) (coeff m (sinhQuotient (dOne i)))) =
        Matrix.diagonal fun j => algebraMap ℂ (Q n) (if m = 0 then ![(1 : ℂ), -1] j else 0) := by
      intro m
      have := Polynomial.aeval_algHom_apply
        ((FreeAlgebra.lift ℂ⟦X⟧ (sl2Gen n)).restrictScalars ℂ) (ι ℂ⟦X⟧ (Uh.Gen.H i))
        (coeff m (sinhQuotient (dOne i)))
      rw [AlgHom.restrictScalars_apply, AlgHom.restrictScalars_apply,
        FreeAlgebra.lift_ι_apply] at this
      rw [← this]
      show Polynomial.aeval (hMat n) _ = _
      rw [hMat, aeval_diagonal]
      congr 1
      funext j
      rw [← Polynomial.coe_evalRingHom, ← coeff_map,
        map_eval_sinhQuotient _ (by fin_cases j <;> norm_num), coeff_C]
    simp only [map_sub, map_mul, map_sum, map_smul, FreeAlgebra.lift_ι_apply, key]
    rw [Finset.sum_range_succ']
    simp only [Nat.add_one_ne_zero, if_false, map_zero, Matrix.diagonal_zero, smul_zero,
      Finset.sum_const_zero, zero_add, pow_zero, one_smul, if_true]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [sl2Gen, eMat, fMat]
  | E_F_ne i j h => exact absurd (Subsingleton.elim i j) h
  | serre_E i j h => exact absurd (Subsingleton.elim i j) h
  | serre_F i j h => exact absurd (Subsingleton.elim i j) h

/-- The `sl₂` representation of level `n + 1` on `(ℂ[[h]]/hⁿ⁺¹)²`. -/
def sl2Rep (n : ℕ) : Uh.Level sl2 dOne (n + 1) →ₐ[ℂ⟦X⟧] Matrix (Fin 2) (Fin 2) (Q n) :=
  liftAlgHom ℂ⟦X⟧ ⟨FreeAlgebra.lift ℂ⟦X⟧ (sl2Gen n), sl2_rel n⟩

theorem sl2Rep_gen (n : ℕ) (g : Uh.Gen Unit) :
    sl2Rep n (mkAlgHom ℂ⟦X⟧ (Uh.Rel sl2 dOne (n + 1)) (ι ℂ⟦X⟧ g)) = sl2Gen n g := by
  rw [sl2Rep, liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- Non-collapse: `H ≠ 0` in `U_h(sl₂)/hⁿ⁺¹`. -/
theorem level_H_ne_zero (n : ℕ) :
    mkAlgHom ℂ⟦X⟧ (Uh.Rel sl2 dOne (n + 1)) (ι ℂ⟦X⟧ (Uh.Gen.H ())) ≠ 0 := by
  intro h
  have h1 := congrArg (sl2Rep n) h
  rw [sl2Rep_gen, map_zero] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp [sl2Gen, hMat] at h2

/-- Non-collapse: `hⁿ ≠ 0` in `U_h(sl₂)/hⁿ⁺¹`. -/
theorem level_X_pow_ne_zero (n : ℕ) :
    algebraMap ℂ⟦X⟧ (Uh.Level sl2 dOne (n + 1)) (X ^ n) ≠ 0 := by
  intro h
  have h1 := congrArg (sl2Rep n) h
  rw [AlgHom.commutes, map_zero] at h1
  have h2 := congrFun (congrFun h1 0) 0
  rw [Matrix.algebraMap_matrix_apply, if_pos rfl, Matrix.zero_apply] at h2
  exact algebraMap_X_pow_ne_zero le_rfl h2

/-- The reduction map is the identity on generators, and does not collapse them. -/
theorem level_map_H_ne_zero (n : ℕ) :
    Uh.Level.map sl2 dOne (n + 1)
      (mkAlgHom ℂ⟦X⟧ (Uh.Rel sl2 dOne (n + 2)) (ι ℂ⟦X⟧ (Uh.Gen.H ()))) ≠ 0 := by
  rw [Uh.Level.map, liftAlgHom_mkAlgHom_apply]
  exact level_H_ne_zero n

/-- A sequence supported at level `1` with value `H` is not compatible, so not in `U_h(sl₂)`. -/
theorem not_mem_Uh :
    Pi.single (M := fun k => Uh.Level sl2 dOne k) 1
      (mkAlgHom ℂ⟦X⟧ (Uh.Rel sl2 dOne 1) (ι ℂ⟦X⟧ (Uh.Gen.H ()))) ∉ Uh sl2 dOne := by
  intro hx
  have h1 : Uh.Level.map sl2 dOne 1 (Pi.single (M := fun k => Uh.Level sl2 dOne k) 1
      (mkAlgHom ℂ⟦X⟧ (Uh.Rel sl2 dOne 1) (ι ℂ⟦X⟧ (Uh.Gen.H ()))) 2) =
      Pi.single (M := fun k => Uh.Level sl2 dOne k) 1
        (mkAlgHom ℂ⟦X⟧ (Uh.Rel sl2 dOne 1) (ι ℂ⟦X⟧ (Uh.Gen.H ()))) 1 := hx 1
  rw [Pi.single_eq_of_ne (by decide), map_zero, Pi.single_eq_same] at h1
  exact level_H_ne_zero 0 h1.symm

/-- The `sl₂` representation of `U_h(sl₂)` through level `n + 1`. -/
def sl2UhRep (n : ℕ) : Uh sl2 dOne →ₐ[ℂ⟦X⟧] Matrix (Fin 2) (Fin 2) (Q n) :=
  (sl2Rep n).comp (proj sl2 dOne (n + 1))

theorem sl2UhRep_H (n : ℕ) : sl2UhRep n (Uh.H sl2 dOne ()) = hMat n := sl2Rep_gen n (.H ())

theorem sl2UhRep_E (n : ℕ) : sl2UhRep n (Uh.E sl2 dOne ()) = eMat n := sl2Rep_gen n (.E ())

theorem sl2UhRep_F (n : ℕ) : sl2UhRep n (Uh.F sl2 dOne ()) = fMat n := sl2Rep_gen n (.F ())

/-- `K_i = e^{h d_i H_i}` in `U_h(g)`, in the sense `IsHAdicExp`. -/
theorem isHAdicExp_K {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (i : I) :
    IsHAdicExp (k := ℂ) ((d i : ℂ⟦X⟧) • Uh.H A d i) (Uh.K A d i) := by
  have hy : ∀ n, Uh.Level.map A d n (hdH A d i (n + 1)) = hdH A d i n := fun n => by
    rw [hdH, hdH, map_smul, Uh.Level.map, liftAlgHom_mkAlgHom_apply]
  unfold IsHAdicExp
  intro N
  refine ⟨⟨fun n => ∑ k ∈ Finset.range n,
      (C (((N + k).factorial : ℂ)⁻¹) * X ^ k) • hdH A d i n ^ (N + k), fun n => ?_⟩, ?_⟩
  · simp only [Finset.sum_range_succ, map_add, map_sum, map_smul, map_pow, hy]
    rw [mul_smul, smul_X_pow_level_eq_zero A d le_rfl, smul_zero, add_zero]
  apply Subtype.ext
  funext n
  change proj A d n (Uh.K A d i - ∑ j ∈ Finset.range N,
      (C ((j.factorial : ℂ)⁻¹) * X ^ j) • ((d i : ℂ⟦X⟧) • Uh.H A d i) ^ j) =
    (X ^ N : ℂ⟦X⟧) • ∑ k ∈ Finset.range n,
      (C (((N + k).factorial : ℂ)⁻¹) * X ^ k) • hdH A d i n ^ (N + k)
  have hK : proj A d n (Uh.K A d i) = ∑ m ∈ Finset.range n,
      (C ((m.factorial : ℂ)⁻¹) * X ^ m) • hdH A d i n ^ m := rfl
  have hH : proj A d n (Uh.H A d i) = mkAlgHom ℂ⟦X⟧ (Uh.Rel A d n) (ι ℂ⟦X⟧ (Uh.Gen.H i)) := rfl
  have hL : ∀ f : ℕ → Uh.Level A d n, (∀ k, f (n + k) = 0) →
      ∑ m ∈ Finset.range n, f m = ∑ m ∈ Finset.range (N + n), f m := fun f hf => by
    rw [add_comm N n, Finset.sum_range_add, Finset.sum_congr rfl (fun k _ => hf k),
      Finset.sum_const_zero, add_zero]
  rw [map_sub, map_sum, hK]
  simp only [map_smul, map_pow, hH, hdH]
  rw [hL (fun m => (C ((m.factorial : ℂ)⁻¹) * X ^ m) •
      ((d i : ℂ⟦X⟧) • mkAlgHom ℂ⟦X⟧ (Uh.Rel A d n) (ι ℂ⟦X⟧ (Uh.Gen.H i))) ^ m),
    Finset.sum_range_add]
  · refine (add_sub_cancel_left _ _).trans (Eq.trans ?_ (Finset.smul_sum (r := (X ^ N : ℂ⟦X⟧))
      (f := fun k => (C (((N + k).factorial : ℂ)⁻¹) * X ^ k) •
        ((d i : ℂ⟦X⟧) • mkAlgHom ℂ⟦X⟧ (Uh.Rel A d n) (ι ℂ⟦X⟧ (Uh.Gen.H i))) ^ (N + k))
      (s := Finset.range n)).symm)
    refine Finset.sum_congr rfl fun k _ => ?_
    try dsimp only
    rw [smul_smul]
    congr 1
    ring
  · intro k
    show (C (((n + k).factorial : ℂ)⁻¹) * X ^ (n + k) : ℂ⟦X⟧) • _ = 0
    rw [mul_smul, smul_X_pow_level_eq_zero A d (Nat.le_add_right n k), smul_zero]

/-- The concrete instance: `K = e^{hH}` in `U_h(sl₂)`. -/
theorem isHAdicExp_K_sl2 :
    IsHAdicExp (k := ℂ) ((dOne () : ℂ⟦X⟧) • Uh.H sl2 dOne ()) (Uh.K sl2 dOne ()) :=
  isHAdicExp_K sl2 dOne ()

/-- `H ≠ 0` in `U_h(sl₂)/h`, the Cartan matrix `(2)` and `d = 1` written out. Catches a sign flip
in `[H_i, E_j] = a_ij E_j` (then `[H, [E, F]] = -4 [E, F]` with `[E, F] = H`, so `H = 0`).
Catalogue: qt-con-h-adic-drinfeld-jimbo-algebra. -/
theorem level_one_H_ne_zero_sl2 :
    mkAlgHom ℂ⟦X⟧ (Uh.Rel (Matrix.of fun _ _ => (2 : ℤ) : Matrix Unit Unit ℤ) (fun _ => 1) 1)
      (ι ℂ⟦X⟧ (Uh.Gen.H ())) ≠ 0 :=
  level_H_ne_zero 0

/-- `H ≠ E` in `U_h(sl₂)`: catches a generator built from the wrong letter.
Catalogue: qt-con-h-adic-drinfeld-jimbo-algebra. -/
theorem H_ne_E_sl2 :
    Uh.H (Matrix.of fun _ _ => (2 : ℤ) : Matrix Unit Unit ℤ) (fun _ => 1) () ≠
      Uh.E (Matrix.of fun _ _ => (2 : ℤ) : Matrix Unit Unit ℤ) (fun _ => 1) () := by
  change Uh.H sl2 dOne () ≠ Uh.E sl2 dOne ()
  intro h
  have h1 := congrFun (congrFun (congrArg (sl2UhRep 0) h) 0) 0
  rw [sl2UhRep_H, sl2UhRep_E] at h1
  simp [hMat, eMat] at h1

/-- Modulo `h³`, `K = e^{hH}` is not the geometric series `1 + hH + h²H²` in `U_h(sl₂)`: catches
a `K` that drops the `1/m!`.
Catalogue: qt-con-h-adic-drinfeld-jimbo-algebra. -/
theorem level_three_K_ne_geometric_sl2 :
    (Uh.K (Matrix.of fun _ _ => (2 : ℤ) : Matrix Unit Unit ℤ) (fun _ => 1) ()).1 3 ≠
      ∑ m ∈ Finset.range 3, (X ^ m : ℂ⟦X⟧) •
        mkAlgHom ℂ⟦X⟧ (Uh.Rel (Matrix.of fun _ _ => (2 : ℤ) : Matrix Unit Unit ℤ) (fun _ => 1) 3)
          (ι ℂ⟦X⟧ (Uh.Gen.H ())) ^ m := by
  change ∑ m ∈ Finset.range 3, (C ((m.factorial : ℂ)⁻¹) * X ^ m) •
      (((1 : ℕ) : ℂ⟦X⟧) • mkAlgHom ℂ⟦X⟧ (Uh.Rel sl2 dOne (2 + 1)) (ι ℂ⟦X⟧ (Uh.Gen.H ()))) ^ m ≠
    ∑ m ∈ Finset.range 3, (X ^ m : ℂ⟦X⟧) •
      mkAlgHom ℂ⟦X⟧ (Uh.Rel sl2 dOne (2 + 1)) (ι ℂ⟦X⟧ (Uh.Gen.H ())) ^ m
  intro h
  have h1 := congrFun (congrFun (congrArg (sl2Rep 2) h) 0) 0
  rw [map_sum, map_sum] at h1
  simp only [map_smul, map_pow, sl2Rep_gen, Nat.cast_one, one_smul, sl2Gen, hMat,
    Matrix.diagonal_pow, Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
    Pi.pow_apply, Finset.sum_range_succ, Finset.sum_range_zero] at h1
  simp only [Matrix.cons_val_zero, map_one, one_pow, ← Algebra.algebraMap_eq_smul_one, zero_add,
    ← map_add] at h1
  rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq, Ideal.mem_span_singleton,
    X_pow_dvd_iff] at h1
  have h2 := h1 2 (by norm_num)
  simp [coeff_X_pow, coeff_C_mul, Nat.factorial] at h2
  norm_num at h2

end QuantumGroup.HAdicAlgebraSanity

namespace QuantumGroup.HAdicAlgebraSanity

/-- `hⁿ⁺¹` kills every square matrix over `ℂ[[h]]/(hⁿ⁺¹)`. -/
theorem smul_X_pow_succ_matrix_eq_zero (n : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Q n)) : ((X : ℂ⟦X⟧) ^ (n + 1)) • M = 0 := by
  have h : algebraMap ℂ⟦X⟧ (Q n) ((X : ℂ⟦X⟧) ^ (n + 1)) = 0 := by
    rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.mk_singleton_self]
  rw [← algebraMap_smul (Q n) ((X : ℂ⟦X⟧) ^ (n + 1)) M, h]
  exact zero_smul (Q n) M

/-- A polynomial at a diagonal `3 × 3` matrix with scalar entries. -/
theorem aeval_diagonal_fin_three {n : ℕ} (v : Fin 3 → ℂ) (p : Polynomial ℂ) :
    Polynomial.aeval (Matrix.diagonal fun j => algebraMap ℂ (Q n) (v j)) p =
      Matrix.diagonal fun j => algebraMap ℂ (Q n) (p.eval (v j)) := by
  have h1 : (Matrix.diagonal fun j => algebraMap ℂ (Q n) (v j)) =
      Matrix.diagonalAlgHom ℂ (fun j => algebraMap ℂ (Q n) (v j)) := rfl
  rw [h1, Polynomial.aeval_algHom_apply, Matrix.diagonalAlgHom_apply]
  congr 1
  funext j
  rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  exact (Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℂ (fun _ : Fin 3 => Q n) j) _ p).symm

/-- The inverse of the denominator `∑_{m even} (c^m/(m+1)!) h^m` of `sinhQuotient c` is
`1 - (c²/6) h² + O(h³)`. -/
theorem sinhDen_inv_coeffs (c : ℕ) :
    coeff 0 ((mk fun m => if Even m then (c : ℂ) ^ m / ((m + 1).factorial : ℂ) else 0)⁻¹) = 1 ∧
    coeff 1 ((mk fun m => if Even m then (c : ℂ) ^ m / ((m + 1).factorial : ℂ) else 0)⁻¹) = 0 ∧
    coeff 2 ((mk fun m => if Even m then (c : ℂ) ^ m / ((m + 1).factorial : ℂ) else 0)⁻¹) =
      -((c : ℂ) ^ 2 / 6) := by
  generalize hD : (mk fun m => if Even m then (c : ℂ) ^ m / ((m + 1).factorial : ℂ) else 0) = D
  have d0 : coeff 0 D = 1 := by rw [← hD, coeff_mk]; simp
  have d1 : coeff 1 D = 0 := by rw [← hD, coeff_mk]; simp
  have d2 : coeff 2 D = (c : ℂ) ^ 2 / 6 := by
    rw [← hD, coeff_mk]
    norm_num [Nat.factorial]
  have hc : constantCoeff D ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, d0]
    exact one_ne_zero
  have hcc : constantCoeff D = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, d0]
  have e := PowerSeries.mul_inv_cancel D hc
  have e1 := congrArg (coeff 1) e
  have e2 := congrArg (coeff 2) e
  rw [coeff_mul] at e1 e2
  simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_cons,
    Finset.sum_map, Finset.sum_singleton, d0, coeff_one] at e1 e2
  norm_num [hcc] at e1 e2
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, hcc, inv_one]
  · linear_combination e1 - d1
  · linear_combination e2 - d2 - coeff 1 D⁻¹ * d1

/-- The `h`-coefficient of `sinh(h c x)/sinh(h c)` vanishes. -/
theorem coeff_one_sinhQuotient (c : ℕ) : coeff 1 (sinhQuotient c) = 0 := by
  obtain ⟨-, h1, -⟩ := sinhDen_inv_coeffs c
  rw [sinhQuotient, coeff_mul]
  simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_cons,
    Finset.sum_map, Finset.sum_singleton, coeff_mk, coeff_map, h1]
  simp

/-- The `h²`-coefficient of `sinh(h c x)/sinh(h c)` is `(c²/6)(x³ - x)`. -/
theorem coeff_two_sinhQuotient (c : ℕ) : coeff 2 (sinhQuotient c) =
    Polynomial.C ((c : ℂ) ^ 2 / 6) * (Polynomial.X ^ 3 - Polynomial.X) := by
  obtain ⟨-, -, h2⟩ := sinhDen_inv_coeffs c
  rw [sinhQuotient, coeff_mul]
  simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_cons,
    Finset.sum_map, Finset.sum_singleton, coeff_mk, coeff_map, h2]
  simp [Nat.factorial]
  ring

/-- The Cartan matrix of type `B₂ = C₂`, `α₀` short and `α₁` long: `a₀₁ = -2`, `a₁₀ = -1`. -/
def B2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -2; -1, 2]

/-- The diagonals of `H₀ = diag(1, -1, 1, -1)` and `H₁ = diag(0, 1, -1, 0)` on the vector
representation of `sp₄`. -/
def sp4HDiag : Fin 2 → Fin 4 → Q 0 := ![![1, -1, 1, -1], ![0, 1, -1, 0]]

/-- `E₀ = E₁₂ + E₃₄`. -/
def sp4E0 : Matrix (Fin 4) (Fin 4) (Q 0) := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]

/-- `E₁ = E₂₃`. -/
def sp4E1 : Matrix (Fin 4) (Fin 4) (Q 0) := !![0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- `F₀ = E₂₁ + E₄₃`. -/
def sp4F0 : Matrix (Fin 4) (Fin 4) (Q 0) := !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0]

/-- `F₁ = E₃₂`. -/
def sp4F1 : Matrix (Fin 4) (Fin 4) (Q 0) := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0]

/-- The images of the generators in the vector representation of `sp₄`. -/
def sp4Gen : Uh.Gen (Fin 2) → Matrix (Fin 4) (Fin 4) (Q 0)
  | .H i => Matrix.diagonal (sp4HDiag i)
  | .E i => ![sp4E0, sp4E1] i
  | .F i => ![sp4F0, sp4F1] i

theorem sp4E0_mul_sp4E0 : sp4E0 * sp4E0 = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [sp4E0, Matrix.mul_apply, Fin.sum_univ_four]

theorem sp4E1_mul_sp4E1 : sp4E1 * sp4E1 = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [sp4E1, Matrix.mul_apply, Fin.sum_univ_four]

theorem sp4F0_mul_sp4F0 : sp4F0 * sp4F0 = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [sp4F0, Matrix.mul_apply, Fin.sum_univ_four]

theorem sp4F1_mul_sp4F1 : sp4F1 * sp4F1 = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [sp4F1, Matrix.mul_apply, Fin.sum_univ_four]

theorem sp4E1_mul_sp4E0_mul_sp4E1 : sp4E1 * (sp4E0 * sp4E1) = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [sp4E0, sp4E1, Matrix.mul_apply, Fin.sum_univ_four]

theorem sp4F1_mul_sp4F0_mul_sp4F1 : sp4F1 * (sp4F0 * sp4F1) = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [sp4F0, sp4F1, Matrix.mul_apply, Fin.sum_univ_four]

theorem sp4_H_H (i j : Fin 2) :
    sp4Gen (.H i) * sp4Gen (.H j) = sp4Gen (.H j) * sp4Gen (.H i) := by
  simp only [sp4Gen, Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  exact mul_comm _ _

theorem sp4_H_E (i j : Fin 2) :
    sp4Gen (.H i) * sp4Gen (.E j) - sp4Gen (.E j) * sp4Gen (.H i) =
      ((B2 i j : ℤ) : ℂ⟦X⟧) • sp4Gen (.E j) := by
  ext a b
  simp only [sp4Gen, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [sp4HDiag, sp4E0, sp4E1, B2, two_smul, one_add_one_eq_two]
  all_goals ring

theorem sp4_H_F (i j : Fin 2) :
    sp4Gen (.H i) * sp4Gen (.F j) - sp4Gen (.F j) * sp4Gen (.H i) =
      (-(B2 i j : ℤ) : ℂ⟦X⟧) • sp4Gen (.F j) := by
  ext a b
  simp only [sp4Gen, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [sp4HDiag, sp4F0, sp4F1, B2, two_smul, one_add_one_eq_two]
  all_goals ring

theorem sp4_E_F (i : Fin 2) :
    sp4Gen (.E i) * sp4Gen (.F i) - sp4Gen (.F i) * sp4Gen (.E i) = sp4Gen (.H i) := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [sp4Gen, sp4HDiag, sp4E0, sp4E1, sp4F0, sp4F1]

theorem sp4_E_F_ne (i j : Fin 2) (h : i ≠ j) :
    sp4Gen (.E i) * sp4Gen (.F j) = sp4Gen (.F j) * sp4Gen (.E i) := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl h
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [sp4Gen, sp4E0, sp4F1, Matrix.mul_apply, Fin.sum_univ_four]
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [sp4Gen, sp4E1, sp4F0, Matrix.mul_apply, Fin.sum_univ_four]
  · exact absurd rfl h

theorem sp4_serre_E (d : Fin 2 → ℕ) (i j : Fin 2) (h : i ≠ j) :
    serreSum (qPow (d i)) (B2 i j) (sp4Gen (.E i)) (sp4Gen (.E j)) = 0 := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl h
  · have h3 : (1 - B2 0 1).toNat = 3 := by decide
    simp only [serreSum, Fin.zero_eta, Fin.mk_one, h3, Finset.sum_range_succ,
      Finset.sum_range_zero]
    simp [sp4Gen, pow_succ, sp4E0_mul_sp4E0]
  · have h2 : (1 - B2 1 0).toNat = 2 := by decide
    simp only [serreSum, Fin.zero_eta, Fin.mk_one, h2, Finset.sum_range_succ,
      Finset.sum_range_zero]
    simp [sp4Gen, pow_succ, mul_assoc, sp4E1_mul_sp4E1, sp4E1_mul_sp4E0_mul_sp4E1]
  · exact absurd rfl h

theorem sp4_serre_F (d : Fin 2 → ℕ) (i j : Fin 2) (h : i ≠ j) :
    serreSum (qPow (d i)) (B2 i j) (sp4Gen (.F i)) (sp4Gen (.F j)) = 0 := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl h
  · have h3 : (1 - B2 0 1).toNat = 3 := by decide
    simp only [serreSum, Fin.zero_eta, Fin.mk_one, h3, Finset.sum_range_succ,
      Finset.sum_range_zero]
    simp [sp4Gen, pow_succ, sp4F0_mul_sp4F0]
  · have h2 : (1 - B2 1 0).toNat = 2 := by decide
    simp only [serreSum, Fin.zero_eta, Fin.mk_one, h2, Finset.sum_range_succ,
      Finset.sum_range_zero]
    simp [sp4Gen, pow_succ, mul_assoc, sp4F1_mul_sp4F1, sp4F1_mul_sp4F0_mul_sp4F1]
  · exact absurd rfl h

/-- The vector representation of `sp₄` respects every relation of level `1` at `B₂`, for every
`d`: modulo `h`, `q_i ↦ 1` and `[E_i, F_i] = H_i`. -/
theorem sp4_rel (d : Fin 2 → ℕ) ⦃x y : FreeAlgebra ℂ⟦X⟧ (Uh.Gen (Fin 2))⦄
    (h : Uh.Rel B2 d 1 x y) :
    FreeAlgebra.lift ℂ⟦X⟧ sp4Gen x = FreeAlgebra.lift ℂ⟦X⟧ sp4Gen y := by
  cases h with
  | hPow => rw [map_smul, map_zero]; exact smul_X_pow_succ_matrix_eq_zero 0 _
  | H_H i j =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    exact sp4_H_H i j
  | H_E i j =>
    simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply]
    exact sp4_H_E i j
  | H_F i j =>
    simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply]
    exact sp4_H_F i j
  | E_F i =>
    rw [Finset.sum_range_one, pow_zero, one_smul, coeff_zero_sinhQuotient, Polynomial.aeval_X]
    simp only [map_sub, map_mul, FreeAlgebra.lift_ι_apply]
    exact sp4_E_F i
  | E_F_ne i j h =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    exact sp4_E_F_ne i j h
  | serre_E i j h =>
    rw [map_zero, ← sp4_serre_E d i j h, serreSum, serreSum, map_sum]
    simp only [map_smul, map_mul, map_pow, FreeAlgebra.lift_ι_apply]
  | serre_F i j h =>
    rw [map_zero, ← sp4_serre_F d i j h, serreSum, serreSum, map_sum]
    simp only [map_smul, map_mul, map_pow, FreeAlgebra.lift_ι_apply]

/-- The vector representation of `U_h(sp₄)/h` on `(ℂ[[h]]/h)⁴`, for every `d`. -/
def sp4Rep (d : Fin 2 → ℕ) : Uh.Level B2 d 1 →ₐ[ℂ⟦X⟧] Matrix (Fin 4) (Fin 4) (Q 0) :=
  liftAlgHom ℂ⟦X⟧ ⟨FreeAlgebra.lift ℂ⟦X⟧ sp4Gen, sp4_rel d⟩

/-- `2 + 4h²` in `ℂ[[h]]/(h³)`. -/
def spin1Coeff : Q 2 := algebraMap ℂ (Q 2) 2 + ((X : ℂ⟦X⟧) ^ 2) • algebraMap ℂ (Q 2) 4

/-- `H = diag(2, 0, -2)` on the spin-`1` representation. -/
def spin1H : Matrix (Fin 3) (Fin 3) (Q 2) :=
  Matrix.diagonal fun j => algebraMap ℂ (Q 2) (![(2 : ℂ), 0, -2] j)

/-- `E v₁ = (2 + 4h²) v₀`, `E v₂ = (2 + 4h²) v₁`. -/
def spin1E : Matrix (Fin 3) (Fin 3) (Q 2) :=
  !![0, spin1Coeff, 0; 0, 0, spin1Coeff; 0, 0, 0]

/-- `F v₀ = v₁`, `F v₁ = v₂`. -/
def spin1F : Matrix (Fin 3) (Fin 3) (Q 2) := !![0, 0, 0; 1, 0, 0; 0, 1, 0]

/-- The images of the generators in the spin-`1` representation. -/
def spin1Gen : Uh.Gen Unit → Matrix (Fin 3) (Fin 3) (Q 2)
  | .H _ => spin1H
  | .E _ => spin1E
  | .F _ => spin1F

theorem spin1_H_E :
    spin1H * spin1E - spin1E * spin1H = ((2 : ℤ) : ℂ⟦X⟧) • spin1E := by
  ext a b
  simp only [spin1H, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  fin_cases a <;> fin_cases b <;>
    simp [spin1E, two_smul, map_ofNat]
  all_goals ring

theorem spin1_H_F :
    spin1H * spin1F - spin1F * spin1H = (-((2 : ℤ) : ℂ⟦X⟧)) • spin1F := by
  ext a b
  simp only [spin1H, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  fin_cases a <;> fin_cases b <;>
    simp [spin1F, two_smul, map_ofNat]
  all_goals ring

theorem spin1_aeval (p : Polynomial ℂ) :
    FreeAlgebra.lift ℂ⟦X⟧ spin1Gen (Polynomial.aeval (ι ℂ⟦X⟧ (Uh.Gen.H ())) p) =
      Matrix.diagonal fun j => algebraMap ℂ (Q 2) (p.eval (![(2 : ℂ), 0, -2] j)) := by
  have := Polynomial.aeval_algHom_apply
    ((FreeAlgebra.lift ℂ⟦X⟧ spin1Gen).restrictScalars ℂ) (ι ℂ⟦X⟧ (Uh.Gen.H ())) p
  rw [AlgHom.restrictScalars_apply, AlgHom.restrictScalars_apply,
    FreeAlgebra.lift_ι_apply] at this
  rw [← this]
  exact aeval_diagonal_fin_three _ p

theorem spin1_E_F :
    spin1E * spin1F - spin1F * spin1E =
      Matrix.diagonal (fun j => algebraMap ℂ (Q 2) (![(2 : ℂ), 0, -2] j)) +
        ((X : ℂ⟦X⟧) ^ 2) • Matrix.diagonal (fun j => algebraMap ℂ (Q 2) (![(4 : ℂ), 0, -4] j)) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [spin1E, spin1F, spin1Coeff]
  all_goals ring

/-- The spin-`1` representation respects every relation of level `3` at `A = (2)`, `d = 2`: the
level-`3` relation `[E, F] = H + (d²h²/6)(H³ - H)` gives `2 + 4h²` on `v₀`. -/
theorem spin1_rel ⦃x y : FreeAlgebra ℂ⟦X⟧ (Uh.Gen Unit)⦄
    (h : Uh.Rel (fun _ _ : Unit => (2 : ℤ)) (fun _ => 2) 3 x y) :
    FreeAlgebra.lift ℂ⟦X⟧ spin1Gen x = FreeAlgebra.lift ℂ⟦X⟧ spin1Gen y := by
  cases h with
  | hPow => rw [map_smul, map_zero]; exact smul_X_pow_succ_matrix_eq_zero 2 _
  | H_H i j => cases i; cases j; rfl
  | H_E i j =>
    cases i; cases j
    simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply]
    exact spin1_H_E
  | H_F i j =>
    cases i; cases j
    simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply]
    exact spin1_H_F
  | E_F i =>
    cases i
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_zero_sinhQuotient,
      coeff_one_sinhQuotient, coeff_two_sinhQuotient]
    simp only [map_add, map_smul, spin1_aeval]
    simp only [map_sub, map_mul, FreeAlgebra.lift_ι_apply, spin1Gen]
    rw [spin1_E_F]
    have h4 : (Matrix.diagonal fun j => algebraMap ℂ (Q 2)
        (Polynomial.eval (![(2 : ℂ), 0, -2] j)
          (Polynomial.C (((2 : ℕ) : ℂ) ^ 2 / 6) * (Polynomial.X ^ 3 - Polynomial.X)))) =
        Matrix.diagonal (fun j => algebraMap ℂ (Q 2) (![(4 : ℂ), 0, -4] j)) := by
      congr 1
      funext j
      fin_cases j <;> norm_num
    rw [h4]
    simp
  | E_F_ne i j h => exact absurd (Subsingleton.elim i j) h
  | serre_E i j h => exact absurd (Subsingleton.elim i j) h
  | serre_F i j h => exact absurd (Subsingleton.elim i j) h

/-- The spin-`1` representation of `U_h(sl₂)/h³` at `d = 2` on `(ℂ[[h]]/h³)³`. -/
def sl2Spin1 :
    Uh.Level (fun _ _ : Unit => (2 : ℤ)) (fun _ => 2) 3 →ₐ[ℂ⟦X⟧] Matrix (Fin 3) (Fin 3) (Q 2) :=
  liftAlgHom ℂ⟦X⟧ ⟨FreeAlgebra.lift ℂ⟦X⟧ spin1Gen, spin1_rel⟩

/-- At `c = 0`, `sinh(h c x)/sinh(h c)` is its limit `x`: with `d i = 0` the relation
`[E_i, F_i]` is `H_i` at every level.
Catalogue: qt-con-h-adic-drinfeld-jimbo-algebra. -/
theorem sinhQuotient_zero_eq_C_X : sinhQuotient 0 = C Polynomial.X := by
  have hD : (mk fun m => if Even m then ((0 : ℕ) : ℂ) ^ m / ((m + 1).factorial : ℂ) else 0) =
      1 := by
    ext k
    rcases k with _ | k
    · simp
    · simp
  rw [sinhQuotient, hD, inv_one, map_one, mul_one]
  ext m : 1
  rw [coeff_mk, coeff_C]
  rcases m with _ | m
  · simp
  · simp

/-- At `d i = 0`, `K_i = e^{h d_i H_i}` is `1`.
Catalogue: qt-con-h-adic-drinfeld-jimbo-algebra. -/
theorem K_eq_one_of_d_eq_zero {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (i : I) (h : d i = 0) :
    Uh.K A d i = 1 := by
  apply Subtype.ext
  funext n
  change ∑ m ∈ Finset.range n, (C ((m.factorial : ℂ)⁻¹) * X ^ m) •
      ((d i : ℂ⟦X⟧) • mkAlgHom ℂ⟦X⟧ (Uh.Rel A d n) (ι ℂ⟦X⟧ (Uh.Gen.H i))) ^ m =
    (1 : Uh A d).1 n
  rw [h, Nat.cast_zero, zero_smul]
  rcases n with _ | n
  · have h0 : (1 : Uh.Level A d 0) = 0 := by
      simpa using algebraMap_X_pow_eq_zero A d (n := 0) (m := 0) le_rfl
    rw [Finset.sum_range_zero]
    exact h0.symm
  · rw [Finset.sum_range_succ']
    simp

/-- The `h²`-coefficient of `sinh(2hx)/sinh(2h)` is `(2/3)(x³ - x)` (`c²/6` at `c = 2`): pins
the `c`-dependence of `sinhQuotient`.
Catalogue: qt-con-h-adic-drinfeld-jimbo-algebra. -/
theorem coeff_two_sinhQuotient_two : coeff 2 (sinhQuotient 2) =
    Polynomial.C (2 / 3 : ℂ) * (Polynomial.X ^ 3 - Polynomial.X) := by
  rw [coeff_two_sinhQuotient]
  norm_num

/-- `H₀ ≠ 0` in `U_h(sp₄)/h`, for every `d`: the vector representation of `sp₄` (`α₀` short, `α₁`
long, `B₂ = ((2, -2), (-1, 2))`) respects the relations of level `1`. Under a transposition
`a_ij ↔ a_ji` in `[H_i, E_j]`, `[H₀, E₁]` would have to be `-E₁`; here it is `-2 E₁`.
Catalogue: qt-con-h-adic-drinfeld-jimbo-algebra. -/
theorem sp4Rep_H_ne (d : Fin 2 → ℕ) :
    sp4Rep d (mkAlgHom ℂ⟦X⟧ (Uh.Rel B2 d 1) (ι ℂ⟦X⟧ (Uh.Gen.H 0))) ≠ 0 := by
  rw [sp4Rep, liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  intro h
  have h1 := congrFun (congrFun h 0) 0
  simp [sp4Gen, sp4HDiag] at h1

/-- The presentation is not degenerate at a `d` that does not symmetrise `A`: `H₀ ≠ 0` in
`U_h(sp₄)/h` at `d = (1, 1)`, which does not symmetrise `B₂` (`1 · (-2) ≠ 1 · (-1)`).
Catalogue: qt-con-h-adic-drinfeld-jimbo-algebra. -/
theorem sp4Rep_H_ne_one_one :
    sp4Rep ![1, 1] (mkAlgHom ℂ⟦X⟧ (Uh.Rel B2 ![1, 1] 1) (ι ℂ⟦X⟧ (Uh.Gen.H 0))) ≠ 0 :=
  sp4Rep_H_ne ![1, 1]

/-- `H ≠ 0` in `U_h(sl₂)/h³` at `d = 2`: the spin-`1` representation with `E v₁ = (2 + 4h²) v₀`
respects the relations of level `3`. With `sinhQuotient 1` in place of `sinhQuotient (d i)`,
`[E, F] v₀` would have to be `(2 + h²) v₀`; here it is `(2 + 4h²) v₀`.
Catalogue: qt-con-h-adic-drinfeld-jimbo-algebra. -/
theorem sl2Spin1_H_ne :
    sl2Spin1 (mkAlgHom ℂ⟦X⟧ (Uh.Rel (fun _ _ : Unit => (2 : ℤ)) (fun _ => 2) 3)
      (ι ℂ⟦X⟧ (Uh.Gen.H ()))) ≠ 0 := by
  rw [sl2Spin1, liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  intro h
  have h1 := congrFun (congrFun h 0) 0
  have h2 : algebraMap ℂ (Q 2) 2 = 0 := by
    simp only [spin1Gen, spin1H, Matrix.zero_apply, Matrix.diagonal_apply_eq] at h1
    exact h1
  exact two_ne_zero ((map_eq_zero_iff _ (algebraMap ℂ (Q 2)).injective).mp h2)

end QuantumGroup.HAdicAlgebraSanity
