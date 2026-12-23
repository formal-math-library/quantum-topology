/-
Tests for the morphisms between the tensor powers of the vector comodule.
-/
import Canon.Lemmas.Bimod.Basic
import Canon.Lemmas.Hecke.PermSum
import Canon.Lemmas.Links3.Hecke.AntisymmetriserUnique
import Canon.Lemmas.Links3.QuantumGroup.VectorExchange
import Canon.Published3.Hecke.Antisymmetriser
import Canon.Published3.QuantumGroup.VectorComodule

/-!
# Tests for the morphisms between the tensor powers of the vector comodule

The values on basis vectors, the relation of Kazhdan and Wenzl for the antisymmetriser, from which
the representation of the Hecke algebra comes back, and the antisymmetry of the quantum determinant.
-/

namespace Published3.VectorComoduleSanity

universe u

open scoped TensorProduct

open CategoryTheory MonoidalCategory BraidRep QuantumGroup QuantumGroup.OqSL KazhdanWenzl
  VectorComodule

variable {k : Type u} [Field k] (q : kˣ) {n : ℕ}

/-- The tensor `e_a ⊗ e_b` of two standard basis vectors. -/
abbrev pair (k : Type u) [Field k] {n : ℕ} (a b : Fin n) : (Fin n → k) ⊗[k] (Fin n → k) :=
  Pi.single a 1 ⊗ₜ[k] Pi.single b 1

/-- The exchange operator on two basis vectors in increasing order. -/
theorem exchange_lt {a b : Fin n} (h : a < b) :
    FDComod.Hom.toLinearMap (exchange q n) (pair k a b) = (q : k) • pair k b a := by
  rw [toLinearMap_exchange, LinearMap.smul_apply, VectorRMatrix.jimboRMatrix_single]
  simp [VectorRMatrix.diagCoeff, VectorRMatrix.flipCoeff, h.ne, not_lt.2 h.le]

/-- The exchange operator on two basis vectors in decreasing order. -/
theorem exchange_gt {a b : Fin n} (h : a < b) :
    FDComod.Hom.toLinearMap (exchange q n) (pair k b a) =
      (q : k) • pair k a b + ((q : k) ^ 2 - 1) • pair k b a := by
  have hq : (q : k) * (q : k)⁻¹ = 1 := mul_inv_cancel₀ q.ne_zero
  rw [toLinearMap_exchange, LinearMap.smul_apply, VectorRMatrix.jimboRMatrix_single]
  simp only [VectorRMatrix.diagCoeff, VectorRMatrix.flipCoeff, h.ne', h, if_true, if_false,
    Units.val_inv_eq_inv_val]
  match_scalars
  · linear_combination -hq
  · ring

/-- The exchange operator on the square of a basis vector. -/
theorem exchange_self (a : Fin n) :
    FDComod.Hom.toLinearMap (exchange q n) (pair k a a) = (q : k) ^ 2 • pair k a a := by
  rw [toLinearMap_exchange, LinearMap.smul_apply, VectorRMatrix.jimboRMatrix_single]
  simp [VectorRMatrix.diagCoeff, VectorRMatrix.flipCoeff, smul_smul, sq]

/-- The exchange operator is Jimbo's R-matrix, multiplied by `q`. -/
theorem exchange_jimboRMatrix :
    FDComod.Hom.toLinearMap (exchange q n) = (q : k) • jimboRMatrix q n :=
  toLinearMap_exchange q n

/-- For `q = 1` the exchange operator exchanges the two factors. -/
theorem exchange_one (x y : Fin n → k) :
    FDComod.Hom.toLinearMap (exchange (1 : kˣ) n) (x ⊗ₜ[k] y) = y ⊗ₜ[k] x := by
  refine LinearMap.congr_fun (f := FDComod.Hom.toLinearMap (exchange (1 : kˣ) n))
    (g := (TensorProduct.comm k (Fin n → k) (Fin n → k)).toLinearMap)
    (VectorRMatrix.ext_two fun a b => ?_) (x ⊗ₜ[k] y)
  rcases lt_trichotomy a b with h | rfl | h
  · simpa using exchange_lt (1 : kˣ) h
  · simpa using exchange_self (1 : kˣ) a
  · simpa using exchange_gt (1 : kˣ) h

/-- The generators of the Hecke algebra act by the exchange operator on neighbouring factors. -/
theorem heckeEnd_T (m : ℕ) (i : Fin (m - 1)) :
    heckeEnd q n m (HeckeAlgebraB.T _ _ i) = adjacent (exchange q n) m i := by
  rw [heckeEnd, heckeRep, HeckeAlgebraB.lift_T]

/-- The first generator on a word of three letters. -/
theorem heckeEnd_three {a b c : Fin n} (h : a < b) :
    FDComod.Hom.toLinearMap (heckeEnd q n 3 (HeckeAlgebraB.T _ _ 0))
        (VectorRMatrix.word q 3 ![a, b, c]) = (q : k) • VectorRMatrix.word q 3 ![b, a, c] := by
  rw [heckeEnd_T, adjacent_word q 3 0 _ 0 1 rfl rfl]
  have hw : (![a, b, c] : Fin 3 → Fin n) ∘ Equiv.swap 0 1 = ![b, a, c] := by
    funext i
    fin_cases i <;> rfl
  rw [hw]
  simp [VectorRMatrix.diagCoeff, VectorRMatrix.flipCoeff, h.ne, not_lt.2 h.le]

section Antisymmetriser

variable (hq : 1 + (q : k) ^ 2 ≠ 0)

include hq

/-- The exchange operator in terms of the antisymmetriser. -/
theorem exchange_eq : (q : k) ^ 2 • 𝟙 (vectorComodule q n ⊗ vectorComodule q n) -
    (1 + (q : k) ^ 2) • antisymmetriser q n = exchange q n := by
  rw [antisymmetriser, smul_smul, mul_inv_cancel₀ hq, one_smul, sub_sub_cancel]

/-- The antisymmetriser is an idempotent. -/
theorem antisymmetriser_idem :
    antisymmetriser q n ≫ antisymmetriser q n = antisymmetriser q n := by
  have h := exchange_quadratic q n
  simp only [antisymmetriser, Linear.smul_comp, Linear.comp_smul, Preadditive.sub_comp,
    Preadditive.comp_sub, Category.id_comp, Category.comp_id, h]
  match_scalars <;> field_simp <;> ring

omit hq in
/-- The exchange operator is `-1` on the image of the antisymmetriser. -/
theorem antisymmetriser_exchange :
    antisymmetriser q n ≫ exchange q n = -antisymmetriser q n := by
  have h := exchange_quadratic q n
  simp only [antisymmetriser, Linear.smul_comp, Preadditive.sub_comp, Category.id_comp, h]
  module

/-- The antisymmetriser satisfies the relation of Kazhdan and Wenzl. -/
theorem antisymmetriser_relation :
    BraidRelation ((q : k) ^ 2 / (1 + (q : k) ^ 2) ^ 2) (antisymmetriser q n) :=
  relation_of_braid (q := (q : k) ^ 2) (div_mul_cancel₀ _ (pow_ne_zero 2 hq)) hq
    (antisymmetriser_idem q hq) (by rw [exchange_eq q hq]; exact exchange_braid q n)

/-- The representation of the Hecke algebra is the one that Kazhdan and Wenzl make of the
antisymmetriser. -/
theorem idempotentRep_antisymmetriser (m : ℕ) :
    idempotentRep ((q : k) ^ 2) _ (div_mul_cancel₀ _ (pow_ne_zero 2 hq)) (antisymmetriser q n)
      (antisymmetriser_idem q hq) (antisymmetriser_relation q hq) m = heckeEnd q n m :=
  HeckeAlgebraB.algHom_ext _ _ fun i => by
    rw [heckeEnd_T, idempotentRep, heckeRep, HeckeAlgebraB.lift_T, exchange_eq q hq]

end Antisymmetriser

/-- The square of a basis vector is symmetric. -/
theorem antisymmetriser_self (a : Fin n) :
    FDComod.Hom.toLinearMap (antisymmetriser q n) (pair k a a) = 0 := by
  change (1 + (q : k) ^ 2)⁻¹ • ((q : k) ^ 2 • pair k a a -
    FDComod.Hom.toLinearMap (exchange q n) (pair k a a)) = 0
  rw [exchange_self, sub_self, smul_zero]

/-- The antisymmetric part of two basis vectors in increasing order. -/
theorem antisymmetriser_lt {a b : Fin n} (h : a < b) :
    FDComod.Hom.toLinearMap (antisymmetriser q n) (pair k a b) =
      (1 + (q : k) ^ 2)⁻¹ • ((q : k) ^ 2 • pair k a b - (q : k) • pair k b a) := by
  change (1 + (q : k) ^ 2)⁻¹ • ((q : k) ^ 2 • pair k a b -
    FDComod.Hom.toLinearMap (exchange q n) (pair k a b)) = _
  rw [exchange_lt q h]

/-- The antisymmetric part of two vectors of the basis `ψ` in increasing order. -/
theorem antisymmetriser_psi {i j : Fin n} (h : i < j) :
    FDComod.Hom.toLinearMap (antisymmetriser q n) (psi k n i ⊗ₜ[k] psi k n j) =
      (1 + (q : k) ^ 2)⁻¹ • (psi k n i ⊗ₜ[k] psi k n j - (q : k) • psi k n j ⊗ₜ[k] psi k n i) := by
  simp only [psi_apply]
  change (1 + (q : k) ^ 2)⁻¹ • ((q : k) ^ 2 • pair k i.rev j.rev -
    FDComod.Hom.toLinearMap (exchange q n) (pair k i.rev j.rev)) = _
  rw [exchange_gt q (Fin.rev_lt_rev.2 h)]
  module

/-- The image of the antisymmetriser is spanned by the vectors `ψ_i ⊗ ψ_j - q ψ_j ⊗ ψ_i`. -/
theorem antisymmetriser_wedge (hq : 1 + (q : k) ^ 2 ≠ 0) {i j : Fin n} (h : i < j) :
    FDComod.Hom.toLinearMap (antisymmetriser q n)
        (psi k n i ⊗ₜ[k] psi k n j - (q : k) • psi k n j ⊗ₜ[k] psi k n i) =
      psi k n i ⊗ₜ[k] psi k n j - (q : k) • psi k n j ⊗ₜ[k] psi k n i := by
  have h₁ := antisymmetriser_lt q (Fin.rev_lt_rev.2 h)
  rw [map_sub, map_smul, antisymmetriser_psi q h]
  simp only [psi_apply]
  rw [h₁]
  match_scalars <;> field_simp <;> ring

/-- The vectors `ψ_i ⊗ ψ_j + q⁻¹ ψ_j ⊗ ψ_i` are symmetric. -/
theorem antisymmetriser_symmetric {i j : Fin n} (h : i < j) :
    FDComod.Hom.toLinearMap (antisymmetriser q n)
        (psi k n i ⊗ₜ[k] psi k n j + (q : k)⁻¹ • psi k n j ⊗ₜ[k] psi k n i) = 0 := by
  have hq : (q : k) ≠ 0 := q.ne_zero
  have h₁ := antisymmetriser_lt q (Fin.rev_lt_rev.2 h)
  rw [map_add, map_smul, antisymmetriser_psi q h]
  simp only [psi_apply]
  rw [h₁]
  match_scalars <;> field_simp <;> ring

/-- The antisymmetriser of the Hecke algebra on two strands acts as the antisymmetriser of the
square of the vector comodule. -/
theorem heckeEnd_antisymmetriser :
    heckeEnd q n 2 (Hecke.antisymmetriser (q ^ 2) 2) = adjacent (antisymmetriser q n) 2 0 := by
  have hq : (q : k) ≠ 0 := q.ne_zero
  have h₁ : (qFactorial (q ^ 2)⁻¹ 2 : k) = ((q : k) ^ 2)⁻¹ * (1 + (q : k) ^ 2) := by
    simp [qFactorial, qInt, Finset.prod_range_succ, Finset.sum_range_succ]
    field_simp
    ring
  have h₂ : Garside.Perm.invCount (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) = 1 := by decide
  have h₃ : Published2.HeckeA.standardBasis ((q : k) ^ 2 - 1) ((q : k) ^ 2) 2
      (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) = HeckeAlgebraB.T (n := 2) _ _ 0 :=
    Published2.HeckeA.standardBasis_adjSwap _ _ (m := 1) 0
  have h₄ : (Hecke.antisymmetriser (q ^ 2) 2 : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) 2) =
      (1 + (q : k) ^ 2)⁻¹ • ((q : k) ^ 2 • 1 - HeckeAlgebraB.T (n := 2) _ _ 0) := by
    refine (Hecke.antisymmetriser_eq_sum (q ^ 2)).trans ?_
    rw [Garside.Perm.sum_perm_fin_two, h₁, h₂, mul_inv, inv_inv]
    change _ • (_ • Published2.HeckeA.standardBasis ((q : k) ^ 2 - 1) ((q : k) ^ 2) 2 _ +
      _ • Published2.HeckeA.standardBasis ((q : k) ^ 2 - 1) ((q : k) ^ 2) 2 _) = _
    rw [h₃, Published2.HeckeA.standardBasis_one, Garside.Perm.invCount_one]
    match_scalars <;> simp <;> field_simp
  have h₅ : onFirst (antisymmetriser q n) (tensorPow (vectorComodule q n) 0) =
      (1 + (q : k) ^ 2)⁻¹ • ((q : k) ^ 2 • 𝟙 _ - onFirst (exchange q n) _) := by
    simp [onFirst, antisymmetriser, Bimod.sub_whiskerRight', Preadditive.comp_sub,
      Preadditive.sub_comp]
  rw [h₄, map_smul, map_sub, map_smul, map_one, heckeEnd_T]
  exact h₅.symm

/-- For `n = 1` the quantum determinant is the basis vector. -/
theorem determinant_one : FDComod.Hom.toLinearMap (determinant q 1) (1 : k) =
    VectorRMatrix.word q 1 ![0] := by
  rw [toLinearMap_determinant, Fintype.sum_unique]
  have h : ((default : Equiv.Perm (Fin 1)) : Fin 1 → Fin 1) = ![0] := Subsingleton.elim _ _
  have h₀ : inversions ![(0 : Fin 1)] = 0 := by decide
  rw [h, h₀, pow_zero, one_smul]

/-- For `n = 2` the quantum determinant is `e_0 ⊗ e_1 - q⁻¹ e_1 ⊗ e_0`. -/
theorem determinant_two : FDComod.Hom.toLinearMap (determinant q 2) (1 : k) =
    VectorRMatrix.word q 2 ![0, 1] - (q : k)⁻¹ • VectorRMatrix.word q 2 ![1, 0] := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have h₁ : ((1 : Equiv.Perm (Fin 2)) : Fin 2 → Fin 2) = ![0, 1] := by decide
  have h₂ : (Equiv.swap 0 1 : Fin 2 → Fin 2) = ![1, 0] := by decide
  have h₃ : inversions ![(0 : Fin 2), 1] = 0 := by decide
  have h₄ : inversions ![(1 : Fin 2), 0] = 1 := by decide
  rw [toLinearMap_determinant, h, Finset.sum_pair (by decide), h₁, h₂, h₃, h₄, pow_zero, one_smul,
    pow_one, Units.val_inv_eq_inv_val, neg_smul, sub_eq_add_neg]

/-- For `n = 2` the quantum determinant is `ψ_1 ⊗ ψ_0 - q⁻¹ ψ_0 ⊗ ψ_1`. -/
theorem determinant_psi : FDComod.Hom.toLinearMap (determinant q 2) (1 : k) =
    VectorRMatrix.pureTensor q 2 ![psi k 2 1, psi k 2 0] -
      (q : k)⁻¹ • VectorRMatrix.pureTensor q 2 ![psi k 2 0, psi k 2 1] := by
  rw [determinant_two]
  simp [VectorRMatrix.word, VectorRMatrix.pureTensor, psi_apply]

/-- The generators of the Hecke algebra act on the quantum determinant by `-1`. -/
theorem determinant_heckeEnd (i : Fin (n - 1)) :
    determinant q n ≫ heckeEnd q n n (HeckeAlgebraB.T _ _ i) = -determinant q n := by
  rw [heckeEnd_T]
  exact determinant_exchange q i

end Published3.VectorComoduleSanity
