/-
The cup and the cap of the fundamental tilting module of quantum `sl₂`.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Canon.Published.QuantumGroup.FundamentalTilting

/-!
# The cup and the cap of the fundamental tilting module

The fundamental tilting module `V` of quantum `sl₂` is its own dual: the cup sends `1` to the
invariant vector `q⁻¹ v₁ ⊗ v₀ - v₀ ⊗ v₁` of `V ⊗ V`, the cap is the invariant functional on `V ⊗ V`
with the values `q` at `v₀ ⊗ v₁` and `-1` at `v₁ ⊗ v₀`, and the two satisfy the zigzag identities.

## Main definitions

* `Published.QuantumGroup.fundamentalTilting.cup q`: the cup, a morphism from the unit to `V ⊗ V`.
* `Published.QuantumGroup.fundamentalTilting.cap q`: the cap, a morphism from `V ⊗ V` to the unit.
* `Published.QuantumGroup.fundamentalTilting.exactPairing q`: the cup and the cap as the
  coevaluation and the evaluation that make `V` its own dual.
-/

namespace Published.QuantumGroup

open CategoryTheory MonoidalCategory QuantumSl2

open scoped Kronecker

universe u

variable {k : Type u} [Field k] (q : kˣ)

namespace fundamentalTilting

/-- The matrix of `E` on the fundamental module. -/
abbrev matE (k : Type u) [Field k] : Matrix (Fin 2) (Fin 2) k :=
  !![0, 1; 0, 0]

/-- The matrix of `F` on the fundamental module. -/
abbrev matF (k : Type u) [Field k] : Matrix (Fin 2) (Fin 2) k :=
  !![0, 0; 1, 0]

/-- The matrix of `K` on the fundamental module. -/
abbrev matK : Matrix (Fin 2) (Fin 2) k :=
  Matrix.diagonal fun i => ((q ^ (![1, -1] i : ℤ) : kˣ) : k)

/-- The matrix of `K⁻¹` on the fundamental module. -/
abbrev matKinv : Matrix (Fin 2) (Fin 2) k :=
  Matrix.diagonal fun i => ((q ^ (-(![1, -1] i) : ℤ) : kˣ) : k)

/-- The coordinates of the vector `q⁻¹ v₁ ⊗ v₀ - v₀ ⊗ v₁`, as a matrix with one column. -/
def cupMatrix : Matrix (Fin 2 × Fin 2) Unit k :=
  Matrix.of fun p _ => !![0, -1; (q : k)⁻¹, 0] p.1 p.2

/-- The values `q` at `v₀ ⊗ v₁`, `-1` at `v₁ ⊗ v₀` and `0` at `v₀ ⊗ v₀` and `v₁ ⊗ v₁`, as a matrix
with one row. -/
def capMatrix : Matrix Unit (Fin 2 × Fin 2) k :=
  Matrix.of fun _ p => !![0, (q : k); -1, 0] p.1 p.2

/-- The vector `q⁻¹ v₁ ⊗ v₀ - v₀ ⊗ v₁` is invariant: it has weight `0`, and `E` and `F` send it
to `0`. -/
theorem cupMatrix_mem :
    cupMatrix q ∈ WeightModuleB.homSubmodule (𝟙_ (WeightModuleB q))
      (stdModule q ⊗ stdModule q) := by
  refine ⟨?_, ?_, ?_⟩
  · change cupMatrix q * (0 : Matrix Unit Unit k) =
      (matE k ⊗ₖ matK q + (1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ matE k) * cupMatrix q
    ext ⟨i, j⟩ ⟨⟩
    fin_cases i <;> fin_cases j <;>
      simp [cupMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.diagonal]
  · change cupMatrix q * (0 : Matrix Unit Unit k) =
      (matF k ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k) + matKinv q ⊗ₖ matF k) * cupMatrix q
    ext ⟨i, j⟩ ⟨⟩
    fin_cases i <;> fin_cases j <;>
      simp [cupMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.diagonal]
  · rintro ⟨i, j⟩ ⟨⟩ h
    change (![1, -1] : Fin 2 → ℤ) i + (![1, -1] : Fin 2 → ℤ) j = 0
    fin_cases i <;> fin_cases j
    exacts [absurd rfl h, rfl, rfl, absurd rfl h]

/-- The functional `v₀ ⊗ v₁ ↦ q`, `v₁ ⊗ v₀ ↦ -1` is invariant: it vanishes outside the weight `0`
and on the images of `E` and `F`. -/
theorem capMatrix_mem :
    capMatrix q ∈ WeightModuleB.homSubmodule (stdModule q ⊗ stdModule q)
      (𝟙_ (WeightModuleB q)) := by
  refine ⟨?_, ?_, ?_⟩
  · change capMatrix q * (matE k ⊗ₖ matK q + (1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ matE k) =
      (0 : Matrix Unit Unit k) * capMatrix q
    ext ⟨⟩ ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [capMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.diagonal]
  · change capMatrix q * (matF k ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k) + matKinv q ⊗ₖ matF k) =
      (0 : Matrix Unit Unit k) * capMatrix q
    ext ⟨⟩ ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [capMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.diagonal]
  · rintro ⟨⟩ ⟨i, j⟩ h
    change 0 = (![1, -1] : Fin 2 → ℤ) i + (![1, -1] : Fin 2 → ℤ) j
    fin_cases i <;> fin_cases j
    exacts [absurd rfl h, rfl, rfl, absurd rfl h]

/-- The divided powers of a matrix of square zero: `M^(0) = 1`, `M^(1) = M`, and `M^(r) = 0` for
`r ≥ 2`. -/
def divPow (M : Matrix (Fin 2) (Fin 2) k) (r : ℕ) : Matrix (Fin 2) (Fin 2) k :=
  if r = 0 then 1 else if r = 1 then M else 0

theorem divPow_of_two_le (M : Matrix (Fin 2) (Fin 2) k) {r : ℕ} (hr : 2 ≤ r) :
    divPow M r = 0 := by
  rw [divPow, if_neg (by omega), if_neg (by omega)]

/-- A coproduct of divided powers of matrices of square zero vanishes from the third on. -/
theorem sum_divPow_eq_zero (M : Matrix (Fin 2) (Fin 2) k) (c : ℕ × ℕ → k)
    (A B : ℕ × ℕ → Matrix (Fin 2) (Fin 2) k) (r : ℕ) :
    ∑ p ∈ Finset.antidiagonal (r + 3),
      c p • ((divPow M p.1 * A p) ⊗ₖ (divPow M p.2 * B p)) = 0 := by
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rcases (by omega : 2 ≤ p.1 ∨ 2 ≤ p.2) with h | h
  · rw [divPow_of_two_le M h, Matrix.zero_mul, Matrix.zero_kronecker, smul_zero]
  · rw [divPow_of_two_le M h, Matrix.zero_mul, Matrix.kronecker_zero, smul_zero]

/-- The vector `q⁻¹ v₁ ⊗ v₀ - v₀ ⊗ v₁` is invariant under the divided powers of `E`. -/
theorem cupMatrix_mul_divE (r : ℕ) :
    cupMatrix q * (if r = 0 then (1 : Matrix Unit Unit k) else 0) =
      (∑ p ∈ Finset.antidiagonal r, (q : k) ^ (p.1 * p.2) •
        (divPow (matE k) p.1 ⊗ₖ (divPow (matE k) p.2 * matK q ^ p.1))) * cupMatrix q := by
  match r with
  | 0 => simp [divPow]
  | 1 | 2 =>
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero]
    ext ⟨i, j⟩ ⟨⟩
    fin_cases i <;> fin_cases j <;>
      simp [divPow, cupMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.diagonal_apply,
        Matrix.vecMul_diagonal]
  | r + 3 =>
    have h := sum_divPow_eq_zero (matE k) (fun p => (q : k) ^ (p.1 * p.2)) (fun _ => 1)
      (fun p => matK q ^ p.1) r
    simp only [Matrix.mul_one] at h
    rw [h, if_neg (by omega), Matrix.mul_zero, Matrix.zero_mul]

/-- The vector `q⁻¹ v₁ ⊗ v₀ - v₀ ⊗ v₁` is invariant under the divided powers of `F`. -/
theorem cupMatrix_mul_divF (r : ℕ) :
    cupMatrix q * (if r = 0 then (1 : Matrix Unit Unit k) else 0) =
      (∑ p ∈ Finset.antidiagonal r, (q : k) ^ (p.1 * p.2) •
        ((divPow (matF k) p.1 * matKinv q ^ p.2) ⊗ₖ divPow (matF k) p.2)) * cupMatrix q := by
  match r with
  | 0 => simp [divPow]
  | 1 | 2 =>
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero]
    ext ⟨i, j⟩ ⟨⟩
    fin_cases i <;> fin_cases j <;>
      simp [divPow, cupMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.diagonal_apply,
        Matrix.vecMul_diagonal]
  | r + 3 =>
    have h := sum_divPow_eq_zero (matF k) (fun p => (q : k) ^ (p.1 * p.2))
      (fun p => matKinv q ^ p.2) (fun _ => 1) r
    simp only [Matrix.mul_one] at h
    rw [h, if_neg (by omega), Matrix.mul_zero, Matrix.zero_mul]

/-- The functional `v₀ ⊗ v₁ ↦ q`, `v₁ ⊗ v₀ ↦ -1` is invariant under the divided powers of `E`. -/
theorem capMatrix_mul_divE (r : ℕ) :
    capMatrix q * (∑ p ∈ Finset.antidiagonal r, (q : k) ^ (p.1 * p.2) •
        (divPow (matE k) p.1 ⊗ₖ (divPow (matE k) p.2 * matK q ^ p.1))) =
      (if r = 0 then (1 : Matrix Unit Unit k) else 0) * capMatrix q := by
  match r with
  | 0 => simp [divPow]
  | 1 | 2 =>
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero]
    ext ⟨⟩ ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [divPow, capMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.diagonal_apply,
        Matrix.vecMul_diagonal]
  | r + 3 =>
    have h := sum_divPow_eq_zero (matE k) (fun p => (q : k) ^ (p.1 * p.2)) (fun _ => 1)
      (fun p => matK q ^ p.1) r
    simp only [Matrix.mul_one] at h
    rw [h, if_neg (by omega), Matrix.mul_zero, Matrix.zero_mul]

/-- The functional `v₀ ⊗ v₁ ↦ q`, `v₁ ⊗ v₀ ↦ -1` is invariant under the divided powers of `F`. -/
theorem capMatrix_mul_divF (r : ℕ) :
    capMatrix q * (∑ p ∈ Finset.antidiagonal r, (q : k) ^ (p.1 * p.2) •
        ((divPow (matF k) p.1 * matKinv q ^ p.2) ⊗ₖ divPow (matF k) p.2)) =
      (if r = 0 then (1 : Matrix Unit Unit k) else 0) * capMatrix q := by
  match r with
  | 0 => simp [divPow]
  | 1 | 2 =>
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero]
    ext ⟨⟩ ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [divPow, capMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.diagonal_apply,
        Matrix.vecMul_diagonal]
  | r + 3 =>
    have h := sum_divPow_eq_zero (matF k) (fun p => (q : k) ^ (p.1 * p.2))
      (fun p => matKinv q ^ p.2) (fun _ => 1) r
    simp only [Matrix.mul_one] at h
    rw [h, if_neg (by omega), Matrix.mul_zero, Matrix.zero_mul]

/-- The cup of the fundamental tilting module `V` of quantum `sl₂`: the morphism from the unit to
`V ⊗ V` that sends `1` to `q⁻¹ v₁ ⊗ v₀ - v₀ ⊗ v₁`.

See more: cautis-kamnitzer-knot-homology-derived p.35
Convention: over any field `k`, for any unit `q`; the invariant vector is the one for the coproduct `Δ E = E ⊗ K + 1 ⊗ E`, `Δ F = F ⊗ 1 + K⁻¹ ⊗ F`, which the source does not write out, and it is invariant under the divided powers as well. -/
def cup : 𝟙_ (TiltingCat q) ⟶ fundamentalTilting q ⊗ fundamentalTilting q :=
  ObjectProperty.homMk
    ⟨⟨cupMatrix q, cupMatrix_mem q⟩, fun r => ⟨cupMatrix_mul_divE q r, cupMatrix_mul_divF q r⟩⟩

/-- The cap of the fundamental tilting module `V` of quantum `sl₂`: the morphism from `V ⊗ V` to the
unit with `v₀ ⊗ v₁ ↦ q`, `v₁ ⊗ v₀ ↦ -1`, `v₀ ⊗ v₀ ↦ 0` and `v₁ ⊗ v₁ ↦ 0`.

See more: cautis-kamnitzer-knot-homology-derived p.35
Convention: over any field `k`, for any unit `q`; the functional is invariant for the coproduct `Δ E = E ⊗ K + 1 ⊗ E`, `Δ F = F ⊗ 1 + K⁻¹ ⊗ F`, which the source does not write out, and under the divided powers as well. -/
def cap : fundamentalTilting q ⊗ fundamentalTilting q ⟶ 𝟙_ (TiltingCat q) :=
  ObjectProperty.homMk
    ⟨⟨capMatrix q, capMatrix_mem q⟩, fun r => ⟨capMatrix_mul_divE q r, capMatrix_mul_divF q r⟩⟩

/-- The first zigzag identity: the cup in the last two factors of `V ⊗ V ⊗ V`, followed by the cap
in the first two. -/
theorem whiskerLeft_cup_comp_cap_whiskerRight :
    fundamentalTilting q ◁ cup q ≫ (α_ _ _ _).inv ≫ cap q ▷ fundamentalTilting q =
      (ρ_ (fundamentalTilting q)).hom ≫ (λ_ (fundamentalTilting q)).inv := by
  apply ObjectProperty.hom_ext
  apply LusztigModule.hom_ext
  apply WeightModuleB.hom_ext
  change (capMatrix q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k)) *
      ((1 : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) k).submatrix id
        (Equiv.prodAssoc _ _ _).symm) * ((1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ cupMatrix q) =
    (1 : Matrix (Unit × Fin 2) (Unit × Fin 2) k).submatrix id (Equiv.punitProd _).symm *
      (1 : Matrix (Fin 2) (Fin 2) k).submatrix id (Equiv.prodPUnit _)
  ext ⟨⟨⟩, i⟩ ⟨j, ⟨⟩⟩
  fin_cases i <;> fin_cases j <;>
    simp [cupMatrix, capMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

/-- The second zigzag identity: the cup in the first two factors of `V ⊗ V ⊗ V`, followed by the cap
in the last two. -/
theorem cup_whiskerRight_comp_whiskerLeft_cap :
    cup q ▷ fundamentalTilting q ≫ (α_ _ _ _).hom ≫ fundamentalTilting q ◁ cap q =
      (λ_ (fundamentalTilting q)).hom ≫ (ρ_ (fundamentalTilting q)).inv := by
  apply ObjectProperty.hom_ext
  apply LusztigModule.hom_ext
  apply WeightModuleB.hom_ext
  change ((1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ capMatrix q) *
      ((1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) k).submatrix id
        (Equiv.prodAssoc _ _ _)) * (cupMatrix q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k)) =
    (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) k).submatrix id (Equiv.prodPUnit _).symm *
      (1 : Matrix (Fin 2) (Fin 2) k).submatrix id (Equiv.punitProd _)
  ext ⟨i, ⟨⟩⟩ ⟨⟨⟩, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [cupMatrix, capMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

/-- The fundamental tilting module `V` of quantum `sl₂` is its own dual: the cup
`1 ↦ q⁻¹ v₁ ⊗ v₀ - v₀ ⊗ v₁` is the coevaluation and the cap `v₀ ⊗ v₁ ↦ q`, `v₁ ⊗ v₀ ↦ -1` is the
evaluation.

See more: cautis-kamnitzer-knot-homology-derived p.35
Convention: the dual of `V` is `V` itself; the source identifies the dual module with `V` by `v⁰ ↦ -v₁`, `v¹ ↦ q⁻¹ v₀`, which carries the standard coevaluation and evaluation to these. -/
@[instance_reducible]
def exactPairing : ExactPairing (fundamentalTilting q) (fundamentalTilting q) where
  coevaluation' := cup q
  evaluation' := cap q
  coevaluation_evaluation' := whiskerLeft_cup_comp_cap_whiskerRight q
  evaluation_coevaluation' := cup_whiskerRight_comp_whiskerLeft_cap q

end fundamentalTilting

end Published.QuantumGroup
