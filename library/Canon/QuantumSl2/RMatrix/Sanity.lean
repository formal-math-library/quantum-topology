/-
Tests for `Canon.QuantumSl2.RMatrix`: the universal R-matrix of quantum `sl₂` on weight modules.
-/
import Canon.QuantumSl2.RMatrix
import Canon.Lemmas.QuantumSl2.Fundamental
import Canon.Lemmas.QuantumSl2.HighestWeight

/-!
# Tests: the R-matrix of quantum `sl₂`

Let `q = s ^ 2`, let `V` be the fundamental module with basis `v₀`, `v₁`, and let `V_n` be the
module of highest weight `n` with basis `v₀, …, vₙ`.

* The R-matrix on `V ⊗ V` in the basis `vᵢ ⊗ vⱼ`: diagonal entries `s`, `s⁻¹`, `s⁻¹`, `s`, and
  one more entry, `s⁻¹ (q - q⁻¹)`, the coefficient of `v₀ ⊗ v₁` in the image of `v₁ ⊗ v₀`.
* A vector `v ⊗ w` with `E v = 0` is multiplied by `s ^ (wt v * wt w)`; on the highest weight
  vector `v₀` of `V_m` tensor a basis vector of `V_n` this is `s ^ (m (n - 2 j))`.
* The image of `v₂ ⊗ v₀` in `V₂ ⊗ V₂`, with its terms of order `0`, `1` and `2` in `E ⊗ F`.
* The R-matrix is the identity when one of the modules is the unit module, and when `s = 1`.
* It intertwines the coproduct with the opposite coproduct, on modules on which `E ^ n` and
  `F ^ n` vanish whenever `[n]_q! = 0`; when no quantum factorial vanishes, that is, when `q` is
  not a root of unity, these are all weight modules.
* The two hexagon identities `(id ⊗ Δ) R = R₁₃ R₁₂` and `(Δ ⊗ id) R = R₁₃ R₂₃`.
* It is invertible, natural in the two modules, and preserves the total weight.
* It is not triangular: on `V ⊗ V` the product `R₂₁ R` is the identity exactly when `s ^ 2 = 1`.
* The sum may be extended by any number of terms beyond the dimension of the first module
  (`cartan_mul_qExp_eq_rMatrix`), so that when `q` is not a root of unity it is the whole series
  of the source; when `[ℓ]_q = 0` it stops at `ℓ - 1`, as for the small quantum group
  (`rMatrix_eq_of_qInt_eq_zero`).
-/

namespace QuantumSl2.RMatrix.Sanity

open CategoryTheory MonoidalCategory WeightModuleB QuantumGroup

open scoped Kronecker

universe u

variable {k : Type u} [Field k]

/-- The entries of the R-matrix on `V ⊗ V` in the basis `vᵢ ⊗ vⱼ`: it multiplies `v₀ ⊗ v₀` and
`v₁ ⊗ v₁` by `s`, multiplies `v₀ ⊗ v₁` by `s⁻¹`, and sends `v₁ ⊗ v₀` to
`s⁻¹ v₁ ⊗ v₀ + s⁻¹ (q - q⁻¹) v₀ ⊗ v₁`, where `q = s ^ 2`. -/
theorem rMatrix_stdModule_apply (s : kˣ) (i j a b : Fin 2) :
    rMatrix (stdModule (s ^ 2)) (stdModule (s ^ 2)) (i, j) (a, b) =
      if i = a ∧ j = b then (if i = j then (s : k) else (s : k)⁻¹)
      else if i = 0 ∧ j = 1 ∧ a = 1 ∧ b = 0 then (s : k)⁻¹ * ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹)
      else 0 := by
  rw [← braidingMatrix_apply (stdModule (s ^ 2)) (stdModule (s ^ 2)) i a j b,
    braidingMatrix_stdModule_apply]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [lam]

/-- The R-matrix multiplies `v ⊗ w` by `s ^ (wt v * wt w)` when `E` kills the basis vector `v`:
only the term of order `0` of the sum survives. -/
theorem rMatrix_apply_of_E_eq_zero (s : kˣ) (X Y : WeightModuleB (s ^ 2)) (a : X.ι)
    (h : ∀ i, X.E i a = 0) (i : X.ι) (j j' : Y.ι) :
    rMatrix X Y (i, j) (a, j') =
      if i = a ∧ j = j' then ((s ^ (X.wt a * Y.wt j') : kˣ) : k) else 0 := by
  rw [rMatrix_apply, theta_apply_of_E_eq_zero X Y a h]
  by_cases hi : i = a ∧ j = j'
  · obtain ⟨rfl, rfl⟩ := hi
    simp
  · simp [hi]

/-- On the highest weight vector `v₀` of `V_m` tensor the basis vector `wⱼ` of `V_n`, of weights
`m` and `n - 2 j`, the R-matrix is the scalar `s ^ (m (n - 2 j))`. -/
theorem rMatrix_weylModule_apply_zero (s : kˣ) (m n : ℕ) (i : Fin (m + 1)) (j j' : Fin (n + 1)) :
    rMatrix (weylModule (s ^ 2) m) (weylModule (s ^ 2) n) (i, j) ((0 : Fin (m + 1)), j') =
      if i = 0 ∧ j = j' then ((s ^ ((m : ℤ) * ((n : ℤ) - 2 * (j' : ℕ))) : kˣ) : k) else 0 := by
  have h := rMatrix_apply_of_E_eq_zero s (weylModule (s ^ 2) m) (weylModule (s ^ 2) n)
    (0 : Fin (m + 1)) (weylModule_E_apply_zero (s ^ 2) m) i j j'
  have hw : (weylModule (s ^ 2) m).wt (0 : Fin (m + 1)) * (weylModule (s ^ 2) n).wt j' =
      (m : ℤ) * ((n : ℤ) - 2 * (j' : ℕ)) := by
    simp [weylModule]
  rw [hw] at h
  exact h

/-- The image of `v₂ ⊗ v₀` under the R-matrix of `V₂ ⊗ V₂`, with `q = s ^ 2`:
`s⁻⁴ v₂ ⊗ v₀ + (q - q⁻¹) v₁ ⊗ v₁ + q⁻¹ (q - q⁻¹) ^ 2 (q + q⁻¹) v₀ ⊗ v₂`, the terms of order
`0`, `1` and `2` in `E ⊗ F`. -/
theorem rMatrix_weylModule_two_apply (s : kˣ) (i j : Fin 3) :
    rMatrix (weylModule (s ^ 2) 2) (weylModule (s ^ 2) 2) (i, j) ((2 : Fin 3), (0 : Fin 3)) =
      if i = 2 ∧ j = 0 then ((s : k) ^ 4)⁻¹
      else if i = 1 ∧ j = 1 then (s : k) ^ 2 - ((s : k) ^ 2)⁻¹
      else if i = 0 ∧ j = 2 then
        ((s : k) ^ 2)⁻¹ * ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) ^ 2 * ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹)
      else 0 := by
  have hs : (s : k) ≠ 0 := s.ne_zero
  set a : k := (s : k) ^ 2 + ((s : k) ^ 2)⁻¹ with ha
  have h2 : qInt (s ^ 2) 2 = a := by
    rw [qInt_two, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  have hE : (weylModule (s ^ 2) 2).E = !![0, a, 0; 0, 0, 1; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [weylModule, h2, qInt_one]
  have hF : (weylModule (s ^ 2) 2).F = !![0, 0, 0; 1, 0, 0; 0, a, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [weylModule, h2]
  have hc : Fintype.card (weylModule (s ^ 2) 2).ι = 3 := Fintype.card_fin 3
  have hc1 : qExpCoeff (s ^ 2) 1 = (1 : k) := by
    rw [qExpCoeff, qFactorial_one]
    simp
  have hc2 : qExpCoeff (s ^ 2) 2 = (s : k) ^ 2 / a := by
    rw [qExpCoeff, qFactorial_two, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    simp [ha]
  have hθ : theta (weylModule (s ^ 2) 2) (weylModule (s ^ 2) 2) =
      1 + lam (s ^ 2) • ((weylModule (s ^ 2) 2).E ⊗ₖ (weylModule (s ^ 2) 2).F) +
        ((s : k) ^ 2 / a * lam (s ^ 2) ^ 2) •
          (((weylModule (s ^ 2) 2).E ^ 2) ⊗ₖ ((weylModule (s ^ 2) 2).F ^ 2)) := by
    rw [theta_def, hc, qExp_succ, qExp_succ, qExp_one, pow_one, hc1, one_smul, hc2, smul_pow,
      kronecker_pow, smul_smul]
  have hl : lam (s ^ 2) = (s : k) ^ 2 - ((s : k) ^ 2)⁻¹ := by
    rw [lam, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  have hA : (!![0, a, 0; 0, 0, 1; 0, 0, 0] : Matrix (Fin 3) (Fin 3) k) ^ 2 =
      !![0, 0, a; 0, 0, 0; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_three]
  have hB : (!![0, 0, 0; 1, 0, 0; 0, a, 0] : Matrix (Fin 3) (Fin 3) k) ^ 2 =
      !![0, 0, 0; 0, 0, 0; a, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_three]
  have key : rMatrix (weylModule (s ^ 2) 2) (weylModule (s ^ 2) 2) (i, j)
        ((2 : Fin 3), (0 : Fin 3)) =
      ((s ^ (((2 : ℤ) - 2 * ((i : ℕ) : ℤ)) * ((2 : ℤ) - 2 * ((j : ℕ) : ℤ))) : kˣ) : k) *
        (((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) k) +
          lam (s ^ 2) • ((!![0, a, 0; 0, 0, 1; 0, 0, 0] : Matrix (Fin 3) (Fin 3) k) ⊗ₖ
            (!![0, 0, 0; 1, 0, 0; 0, a, 0] : Matrix (Fin 3) (Fin 3) k)) +
          ((s : k) ^ 2 / a * lam (s ^ 2) ^ 2) •
            (((!![0, a, 0; 0, 0, 1; 0, 0, 0] : Matrix (Fin 3) (Fin 3) k) ^ 2) ⊗ₖ
              ((!![0, 0, 0; 1, 0, 0; 0, a, 0] : Matrix (Fin 3) (Fin 3) k) ^ 2)) :
            Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) k) (i, j) ((2 : Fin 3), (0 : Fin 3))) := by
    rw [rMatrix_apply, hθ, hE, hF]
    rfl
  rw [key, hA, hB, hl]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    smul_eq_mul, Prod.mk.injEq]
  fin_cases i <;> fin_cases j <;> simp [zpow_neg]
  field_simp

/-- The R-matrix of the unit module with any weight module is the identity. -/
theorem rMatrix_unit_left (s : kˣ) (Y : WeightModuleB (s ^ 2)) :
    rMatrix (WeightModuleB.unit : WeightModuleB (s ^ 2)) Y = 1 := by
  have hc : Fintype.card (WeightModuleB.unit : WeightModuleB (s ^ 2)).ι = 1 := Fintype.card_unit
  have h1 : cartan (WeightModuleB.unit : WeightModuleB (s ^ 2)) Y = 1 := by
    rw [cartan, ← Matrix.diagonal_one]
    congr 1
    funext p
    change ((s ^ ((0 : ℤ) * Y.wt p.2) : kˣ) : k) = 1
    rw [zero_mul, zpow_zero, Units.val_one]
  rw [rMatrix, h1, one_mul, theta_def, hc, qExp_one]

/-- The R-matrix of any weight module with the unit module is the identity. -/
theorem rMatrix_unit_right (s : kˣ) (X : WeightModuleB (s ^ 2)) :
    rMatrix X (WeightModuleB.unit : WeightModuleB (s ^ 2)) = 1 := by
  have h1 : cartan X (WeightModuleB.unit : WeightModuleB (s ^ 2)) = 1 := by
    rw [cartan, ← Matrix.diagonal_one]
    congr 1
    funext p
    change ((s ^ (X.wt p.1 * (0 : ℤ)) : kˣ) : k) = 1
    rw [mul_zero, zpow_zero, Units.val_one]
  rw [rMatrix, h1, one_mul, theta_def]
  have hz : lam (s ^ 2) • (X.E ⊗ₖ (WeightModuleB.unit : WeightModuleB (s ^ 2)).F) = 0 := by
    change lam (s ^ 2) • (X.E ⊗ₖ (0 : Matrix Unit Unit k)) = 0
    rw [Matrix.kronecker_zero, smul_zero]
  rw [hz]
  rcases Nat.eq_zero_or_pos (Fintype.card X.ι) with h0 | hpos
  · have : IsEmpty X.ι := Fintype.card_eq_zero_iff.mp h0
    exact Subsingleton.elim _ _
  · rw [qExp_eq_of_pow_eq_zero (N := 1) hpos (pow_one _), qExp_one]

/-- **The R-matrix intertwines the coproduct with the opposite coproduct**, for `E`:
`R Δ(E) = Δᵒᵖ(E) R` on `X ⊗ Y`, where `Δᵒᵖ(E)` is the matrix of `E` on `Y ⊗ X` with the two
factors exchanged; here `E ^ n` and `F ^ n` vanish on `X` whenever `[n]_q! = 0`. -/
theorem rMatrix_mul_tensorObj_E (s : kˣ) (X Y : WeightModuleB (s ^ 2)) (hX : IsRestricted X) :
    rMatrix X Y * (X ⊗ Y).E = (Y ⊗ X).E.submatrix Prod.swap Prod.swap * rMatrix X Y := by
  have h : (Y ⊗ X).E.submatrix Prod.swap Prod.swap =
      X.E ⊗ₖ (1 : Matrix Y.ι Y.ι k) + X.K ⊗ₖ Y.E := by
    change (Y.E ⊗ₖ X.K + (1 : Matrix Y.ι Y.ι k) ⊗ₖ X.E).submatrix Prod.swap Prod.swap = _
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Prod.swap]
    ring
  rw [h]
  exact rMatrix_mul_E X Y hX

/-- The R-matrix intertwines the coproduct with the opposite coproduct, for `F`:
`R Δ(F) = Δᵒᵖ(F) R` on `X ⊗ Y`, when `E ^ n` and `F ^ n` vanish on `Y` whenever `[n]_q! = 0`. -/
theorem rMatrix_mul_tensorObj_F (s : kˣ) (X Y : WeightModuleB (s ^ 2)) (hY : IsRestricted Y) :
    rMatrix X Y * (X ⊗ Y).F = (Y ⊗ X).F.submatrix Prod.swap Prod.swap * rMatrix X Y := by
  have h : (Y ⊗ X).F.submatrix Prod.swap Prod.swap =
      X.F ⊗ₖ Y.Kinv + (1 : Matrix X.ι X.ι k) ⊗ₖ Y.F := by
    change (Y.F ⊗ₖ (1 : Matrix X.ι X.ι k) + Y.Kinv ⊗ₖ X.F).submatrix Prod.swap Prod.swap = _
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Prod.swap]
    ring
  rw [h]
  exact rMatrix_mul_F X Y hY

/-- When no quantum factorial vanishes, that is, when `q` is not a root of unity, the R-matrix
intertwines the coproduct and its opposite on all weight modules. -/
theorem rMatrix_mul_tensorObj_of_forall_qFactorial_ne_zero (s : kˣ)
    (hq : ∀ n : ℕ, qFactorial (s ^ 2) n ≠ (0 : k)) (X Y : WeightModuleB (s ^ 2)) :
    rMatrix X Y * (X ⊗ Y).E = (Y ⊗ X).E.submatrix Prod.swap Prod.swap * rMatrix X Y ∧
      rMatrix X Y * (X ⊗ Y).F = (Y ⊗ X).F.submatrix Prod.swap Prod.swap * rMatrix X Y :=
  ⟨rMatrix_mul_tensorObj_E s X Y fun n hn => absurd hn (hq n),
    rMatrix_mul_tensorObj_F s X Y fun n hn => absurd hn (hq n)⟩

/-- The first hexagon identity `(id ⊗ Δ) R = R₁₃ R₁₂`, in matrix entries. -/
theorem rMatrix_tensorObj_right_apply (s : kˣ) (X Y Z : WeightModuleB (s ^ 2))
    (hX : IsRestricted X) (x x' : X.ι) (y y' : Y.ι) (z z' : Z.ι) :
    rMatrix X (Y ⊗ Z) (x, (y, z)) (x', (y', z')) =
      ∑ x₁, rMatrix X Z (x, z) (x₁, z') * rMatrix X Y (x₁, y) (x', y') :=
  rMatrix_tensor_right_apply X Y Z hX x x' y y' z z'

/-- The second hexagon identity `(Δ ⊗ id) R = R₁₃ R₂₃`, in matrix entries. -/
theorem rMatrix_tensorObj_left_apply (s : kˣ) (X Y Z : WeightModuleB (s ^ 2))
    (hZ : IsRestricted Z) (x x' : X.ι) (y y' : Y.ι) (z z' : Z.ι) :
    rMatrix (X ⊗ Y) Z ((x, y), z) ((x', y'), z') =
      ∑ z₁, rMatrix X Z (x, z) (x', z₁) * rMatrix Y Z (y, z₁) (y', z') :=
  rMatrix_tensor_left_apply X Y Z hZ x x' y y' z z'

/-- The R-matrix is invertible. -/
theorem isUnit_rMatrix (s : kˣ) (X Y : WeightModuleB (s ^ 2)) : IsUnit (rMatrix X Y) :=
  WeightModuleB.isUnit_rMatrix X Y

/-- The R-matrix is natural: it commutes with the tensor product of two morphisms. -/
theorem kronecker_mul_rMatrix (s : kˣ) {X X' Y Y' : WeightModuleB (s ^ 2)} (f : X ⟶ X')
    (g : Y ⟶ Y') : (f.1 ⊗ₖ g.1) * rMatrix X Y = rMatrix X' Y' * (f.1 ⊗ₖ g.1) :=
  hom_kronecker_mul_rMatrix f g

/-- The R-matrix preserves the total weight. -/
theorem wt_eq_of_rMatrix_apply_ne_zero (s : kˣ) (X Y : WeightModuleB (s ^ 2)) (p p' : X.ι × Y.ι)
    (h : rMatrix X Y p p' ≠ 0) : X.wt p.1 + Y.wt p.2 = X.wt p'.1 + Y.wt p'.2 := by
  have := wtShift_rMatrix X Y p p' h
  rw [add_zero] at this
  exact this

/-- At `s = 1` the R-matrix is the identity, on all weight modules. -/
theorem rMatrix_eq_one_of_one (X Y : WeightModuleB ((1 : kˣ) ^ 2)) : rMatrix X Y = 1 := by
  have h1 : cartan X Y = 1 := by
    rw [cartan, ← Matrix.diagonal_one]
    congr 1
    funext p
    rw [one_zpow, Units.val_one]
  have hz : lam ((1 : kˣ) ^ 2) • (X.E ⊗ₖ Y.F) = 0 := by
    have : lam ((1 : kˣ) ^ 2) = (0 : k) := by
      simp [lam]
    rw [this, zero_smul]
  rw [rMatrix, h1, one_mul, theta_def, hz]
  rcases Nat.eq_zero_or_pos (Fintype.card X.ι) with h0 | hpos
  · have : IsEmpty X.ι := Fintype.card_eq_zero_iff.mp h0
    exact Subsingleton.elim _ _
  · rw [qExp_eq_of_pow_eq_zero (N := 1) hpos (pow_one _), qExp_one]

/-- The R-matrix is not triangular: on `V ⊗ V` the product `R₂₁ R` is the identity exactly when
`s ^ 2 = 1`. -/
theorem rMatrix_stdModule_swap_mul_eq_one_iff (s : kˣ) :
    (rMatrix (stdModule (s ^ 2)) (stdModule (s ^ 2))).submatrix Prod.swap Prod.swap *
        rMatrix (stdModule (s ^ 2)) (stdModule (s ^ 2)) = 1 ↔ (s : k) ^ 2 = 1 := by
  have hs : (s : k) ≠ 0 := s.ne_zero
  have hR := rMatrix_stdModule_apply s
  have key : ∀ i j a b : Fin 2,
      ((rMatrix (stdModule (s ^ 2)) (stdModule (s ^ 2))).submatrix Prod.swap Prod.swap *
        rMatrix (stdModule (s ^ 2)) (stdModule (s ^ 2))) (i, j) (a, b) =
      ∑ x : Fin 2, ∑ y : Fin 2,
        rMatrix (stdModule (s ^ 2)) (stdModule (s ^ 2)) (j, i) (y, x) *
          rMatrix (stdModule (s ^ 2)) (stdModule (s ^ 2)) (x, y) (a, b) := by
    intro i j a b
    rw [Matrix.mul_apply]
    exact Fintype.sum_prod_type _
  constructor
  · intro h
    have h00 := congrFun (congrFun h ((0 : Fin 2), (0 : Fin 2))) ((0 : Fin 2), (0 : Fin 2))
    rw [key] at h00
    simp only [hR, Fin.sum_univ_two] at h00
    simpa [sq] using h00
  · intro h
    have hi : (s : k)⁻¹ = s := by
      rw [sq] at h
      exact inv_eq_of_mul_eq_one_left h
    refine Matrix.ext ?_
    rintro ⟨(i : Fin 2), (j : Fin 2)⟩ ⟨(a : Fin 2), (b : Fin 2)⟩
    refine (key i j a b).trans ?_
    change _ = (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k) (i, j) (a, b)
    rw [Matrix.one_apply]
    simp only [hR, Fin.sum_univ_two, h, hi, Prod.mk.injEq]
    rw [sq] at h
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [h]

/-- The sum in the R-matrix may be extended to any number `N` of terms that is at least the
dimension of the first module: the further terms vanish. -/
theorem cartan_mul_qExp_eq_rMatrix (s : kˣ) (X Y : WeightModuleB (s ^ 2)) {N : ℕ}
    (hN : Fintype.card X.ι ≤ N) :
    cartan X Y * qExp (s ^ 2) N
        ((((s ^ 2 : kˣ) : k) - (((s ^ 2)⁻¹ : kˣ) : k)) • (X.E ⊗ₖ Y.F)) = rMatrix X Y := by
  have hz : (lam (s ^ 2) • (X.E ⊗ₖ Y.F)) ^ Fintype.card X.ι = 0 := by
    rw [smul_pow, kronecker_pow, E_pow_eq_zero X le_rfl, Matrix.zero_kronecker, smul_zero]
  rw [rMatrix, theta_def]
  exact congrArg (cartan X Y * ·) (qExp_eq_of_pow_eq_zero hN hz)

/-- When `[ℓ]_q = 0`, at a root of unity, the sum in the R-matrix stops at `ℓ - 1`, on all weight
modules: the form of the R-matrix of the small quantum group. -/
theorem rMatrix_eq_of_qInt_eq_zero (s : kˣ) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (h : qInt (s ^ 2) (ℓ : ℤ) = (0 : k)) (X Y : WeightModuleB (s ^ 2)) :
    rMatrix X Y = cartan X Y * qExp (s ^ 2) ℓ
        ((((s ^ 2 : kˣ) : k) - (((s ^ 2)⁻¹ : kˣ) : k)) • (X.E ⊗ₖ Y.F)) := by
  have hf : ∀ n, ℓ ≤ n → qFactorial (s ^ 2) n = (0 : k) := by
    intro n hn
    by_contra hne
    have := qFactorial_ne_zero_of_le (s ^ 2) hn hne
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ.ne'
    rw [qFactorial_succ] at this
    exact this (by rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; rfl, h, mul_zero])
  have hstep : ∀ N, ℓ ≤ N → qExp (s ^ 2) N (lam (s ^ 2) • (X.E ⊗ₖ Y.F)) =
      qExp (s ^ 2) ℓ (lam (s ^ 2) • (X.E ⊗ₖ Y.F)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ N hN ih =>
      rw [qExp_succ, ih, qExpCoeff_of_eq_zero (s ^ 2) (hf N hN), zero_smul, add_zero]
  rcases le_total (Fintype.card X.ι) ℓ with hle | hle
  · exact (cartan_mul_qExp_eq_rMatrix s X Y hle).symm
  · rw [rMatrix, theta_def]
    exact congrArg (cartan X Y * ·) (hstep _ hle)

end QuantumSl2.RMatrix.Sanity
