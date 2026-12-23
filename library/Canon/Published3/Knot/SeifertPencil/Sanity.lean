import Canon.Published3.Knot.SeifertPencil
import Canon.Knot.SeifertAlexander
import Canon.LinearAlgebra.Matrix.SeifertForm
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Tests of the two Laurent polynomial matrices of a Seifert matrix

* The quotient by the columns of `T V - Vᵀ` is the library's module of `V`, and the values of the
  library's Blanchfield form are `xᵀ (T - 1) (V - T Vᵀ)⁻¹ ȳ`.
* Each matrix is the negative of the transpose of the other; both become `V - Vᵀ` at `T = 1`.
* The determinant of each is the Alexander polynomial of `V`, up to sign.
* A relation of the module pairs with every vector to a Laurent polynomial. With `T V - Vᵀ` in the
  place of `V - T Vᵀ` this fails for the trefoil.
* The matrices of the trefoil, of a Hopf band and of the empty matrix.
-/

noncomputable section

open LaurentPolynomial Matrix

namespace Published3

variable {ι : Type*} {n : ℕ}

/-- Property. The library's module of `V` is the quotient of the column vectors by the columns of
the Alexander matrix. -/
theorem seifertModule_eq (V : Matrix (Fin n) (Fin n) ℤ) :
    V.seifertModule =
      ((Fin n → ℤ[T;T⁻¹]) ⧸ LinearMap.range (alexanderMatrix V).mulVecLin) :=
  rfl

/-- Property. The values of the library's Blanchfield form, by the inverse of `V - T Vᵀ` over the
field of fractions. -/
theorem blanchfieldValue_eq (V : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ[T;T⁻¹]) :
    V.blanchfieldValue x y =
      Submodule.Quotient.mk
        (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1 - 1) *
          ((fun i => algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (x i)) ⬝ᵥ
            (seifertPencil (FractionRing ℤ[T;T⁻¹]) V)⁻¹ *ᵥ
              fun i => algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (invert (y i)))) :=
  rfl

/-- Property. The entries of both matrices. -/
theorem alexanderMatrix_apply (V : Matrix ι ι ℤ) (i j : ι) :
    alexanderMatrix V i j = T 1 * C (V i j) - C (V j i) ∧
      seifertPencil ℤ[T;T⁻¹] V i j = C (V i j) - T 1 * C (V j i) :=
  ⟨rfl, rfl⟩

/-- Property. The matrix `V - T Vᵀ` is the negative of the transpose of the Alexander matrix. -/
theorem seifertPencil_eq (F : Type*) [CommRing F] [Algebra ℤ[T;T⁻¹] F] (V : Matrix ι ι ℤ) :
    seifertPencil F V = -((alexanderMatrix V).map (algebraMap ℤ[T;T⁻¹] F)).transpose := by
  refine Matrix.ext fun i j => ?_
  change algebraMap ℤ[T;T⁻¹] F (C (V i j) - T 1 * C (V j i)) =
    -algebraMap ℤ[T;T⁻¹] F (T 1 * C (V j i) - C (V i j))
  rw [← map_neg, neg_sub]

/-- Property. At `T = 1` both matrices become `V - Vᵀ`. -/
theorem map_eval_one (V : Matrix ι ι ℤ) :
    (alexanderMatrix V).map (eval₂ (RingHom.id ℤ) 1) = V - V.transpose ∧
      (seifertPencil ℤ[T;T⁻¹] V).map (eval₂ (RingHom.id ℤ) 1) = V - V.transpose := by
  constructor
  all_goals
    refine Matrix.ext fun i j => ?_
    simp [alexanderMatrix, seifertPencil]

/-- Property. The determinant of `V - T Vᵀ` is the Alexander polynomial of `V`, and that of the
Alexander matrix is the same up to sign. -/
theorem det_eq_seifertAlexander [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℤ) :
    (seifertPencil ℤ[T;T⁻¹] V).det = V.seifertAlexander ∧
      (alexanderMatrix V).det = (-1) ^ Fintype.card ι * V.seifertAlexander := by
  have h : (seifertPencil ℤ[T;T⁻¹] V).det = V.seifertAlexander := rfl
  refine ⟨h, ?_⟩
  have e : alexanderMatrix V = -(seifertPencil ℤ[T;T⁻¹] V).transpose := by
    rw [seifertPencil_eq, transpose_neg, neg_neg, transpose_transpose]
    rfl
  rw [e, det_neg, det_transpose, h]

/-- Property. A congruence of the Seifert matrix is a congruence of the Alexander matrix. -/
theorem alexanderMatrix_congr [Fintype ι] (V P : Matrix ι ι ℤ) :
    alexanderMatrix (P.transpose * V * P) = (P.map C).transpose * alexanderMatrix V * P.map C := by
  simp only [alexanderMatrix, transpose_mul, transpose_transpose, Matrix.map_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, transpose_map, Matrix.mul_assoc]

/-- Property. The pairing is well defined: a relation of the module, a combination `u` of the
columns of the Alexander matrix, pairs with a vector `y` to the Laurent polynomial `-uᵀ y`, provided
that `V - T Vᵀ` is invertible. -/
theorem relation_dotProduct (F : Type*) [CommRing F] [Algebra ℤ[T;T⁻¹] F]
    (V : Matrix (Fin n) (Fin n) ℤ) (h : IsUnit (seifertPencil F V).det) (u y : Fin n → ℤ[T;T⁻¹]) :
    (fun i => algebraMap ℤ[T;T⁻¹] F ((alexanderMatrix V *ᵥ u) i)) ⬝ᵥ
        (seifertPencil F V)⁻¹ *ᵥ (fun i => algebraMap ℤ[T;T⁻¹] F (y i)) =
      algebraMap ℤ[T;T⁻¹] F (-(u ⬝ᵥ y)) := by
  have e : (fun i => algebraMap ℤ[T;T⁻¹] F ((alexanderMatrix V *ᵥ u) i)) =
      (fun i => algebraMap ℤ[T;T⁻¹] F (u i)) ᵥ* -seifertPencil F V := by
    rw [seifertPencil_eq, neg_neg, vecMul_transpose]
    exact funext fun i => RingHom.map_mulVec _ _ _ i
  rw [e, ← dotProduct_mulVec, mulVec_mulVec, Matrix.neg_mul, mul_nonsing_inv _ h, neg_mulVec,
    one_mulVec, dotProduct_neg, map_neg, RingHom.map_dotProduct]
  rfl

/-- Value. The matrices of the trefoil, for the Seifert matrix `(-1, 1; 0, -1)`. -/
theorem trefoil :
    alexanderMatrix !![-1, 1; 0, -1] = !![1 - T 1, T 1; -1, 1 - T 1] ∧
      seifertPencil ℤ[T;T⁻¹] !![-1, 1; 0, -1] = !![T 1 - 1, 1; -T 1, T 1 - 1] := by
  constructor
  all_goals
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [alexanderMatrix, seifertPencil] <;> ring

/-- Value. The matrix `(-1)` of a Hopf band has the Alexander matrix `(1 - T)`, and the Alexander
matrix of the empty matrix is empty. -/
theorem hopfBand :
    alexanderMatrix !![-1] = !![1 - T 1] ∧
      alexanderMatrix (0 : Matrix (Fin 0) (Fin 0) ℤ) = 0 := by
  refine ⟨Matrix.ext fun i j => ?_, Matrix.ext fun i => i.elim0⟩
  fin_cases i
  fin_cases j
  simp [alexanderMatrix]
  ring

/-- Non-example. The transposition matters: for the trefoil the inverse of `T V - Vᵀ` itself pairs
the first relation of the module with the first vector to a fraction that is not a Laurent
polynomial. -/
theorem relation_dotProduct_inv_alexanderMatrix :
    ¬ ∃ s : ℤ[T;T⁻¹],
      (fun i => algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
          ((alexanderMatrix !![-1, 1; 0, -1] *ᵥ ![1, 0]) i)) ⬝ᵥ
        ((alexanderMatrix !![-1, 1; 0, -1]).map
            (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])))⁻¹ *ᵥ ![1, 0] =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) s := by
  rintro ⟨s, hs⟩
  have hD : (T 1 * T 1 - T 1 + 1 : ℤ[T;T⁻¹]) ≠ 0 := fun h => by
    have h' := congrArg (eval₂ (RingHom.id ℤ) 1) h
    simp at h'
  have hne := (map_ne_zero_iff _
    (IsFractionRing.injective ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))).2 hD
  have key : (T 1 * T 1 - (T 1 + T 1) : ℤ[T;T⁻¹]) = s * (T 1 * T 1 - T 1 + 1) := by
    refine IsFractionRing.injective ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) ?_
    rw [map_mul, ← hs, trefoil.1]
    simp only [inv_def, adjugate_fin_two, det_fin_two, mulVec, dotProduct, Fin.sum_univ_two]
    simp at hne ⊢
    generalize algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1) = t at hne ⊢
    rw [show (1 - t) * (1 - t) + t = t * t - t + 1 by ring]
    generalize t * t - t + 1 = E at hne ⊢
    field_simp
    ring
  have h7 := congrArg (eval₂ (Int.castRingHom (ZMod 7)) (ZMod.unitOfCoprime 3 (by decide))) key
  simp only [map_sub, map_add, map_mul, map_one, eval₂_T, zpow_one, ZMod.coe_unitOfCoprime] at h7
  generalize eval₂ (Int.castRingHom (ZMod 7)) (ZMod.unitOfCoprime 3 (by decide)) s = r at h7
  revert r
  decide

/-- Non-example. For the trefoil the two matrices differ. -/
theorem alexanderMatrix_ne_seifertPencil :
    alexanderMatrix !![-1, 1; 0, -1] ≠ seifertPencil ℤ[T;T⁻¹] !![-1, 1; 0, -1] := by
  rw [trefoil.1, trefoil.2]
  intro h
  have h' := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] =>
    eval₂ (RingHom.id ℤ) (-1) (A 0 0)) h
  simp at h'

end Published3

end
