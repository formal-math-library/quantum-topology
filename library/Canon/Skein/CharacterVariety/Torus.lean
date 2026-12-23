import Canon.Skein.CharacterVariety.Reduced
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open scoped MatrixGroups

noncomputable section

namespace Skein

def diagonalSL2 : ℂˣ →* SL(2, ℂ) where
  toFun l := Matrix.SpecialLinearGroup.diag2 (l : ℂ) l.ne_zero
  map_one' := Subtype.ext <| by
    simp only [Units.val_one, inv_one, Matrix.SpecialLinearGroup.diag2_coe,
      Matrix.SpecialLinearGroup.coe_one]
    rw [← Matrix.diagonal_one]; congr 1; funext i; fin_cases i <;> rfl
  map_mul' a b := Subtype.ext <| by
    simp only [Units.val_mul, mul_inv, Matrix.SpecialLinearGroup.diag2_coe,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i <;> rfl

abbrev TorusCoverRing : Type := AddMonoidAlgebra ℂ (ℤ × ℤ)

def TorusCoverRing.monomial (a b : ℤ) : TorusCoverRing := AddMonoidAlgebra.single (a, b) 1

def TorusCoverRing.eval (q : ℂˣ × ℂˣ) : TorusCoverRing →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (ℤ × ℤ)
    { toFun := fun a => ((q.1 ^ a.toAdd.1 * q.2 ^ a.toAdd.2 : ℂˣ) : ℂ)
      map_one' := by
        simp only [toAdd_one, Prod.fst_zero, zpow_zero, Prod.snd_zero, mul_one, Units.val_one]
      map_mul' := fun a b => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, Units.val_mul]; ring }

def torusRels : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹}

def torusCharPoly : MvPolynomial (Fin 3) ℂ :=
  .X 0 ^ 2 + .X 1 ^ 2 + .X 2 ^ 2 - .X 0 * .X 1 * .X 2 - 4

def torusCharacterVariety : Set (Fin 3 → ℂ) := {v | MvPolynomial.eval v torusCharPoly = 0}

abbrev TorusCharacterRing : Type := MvPolynomial (Fin 3) ℂ ⧸ Ideal.span {torusCharPoly}

def torusTraceCoords (A B : SL(2, ℂ)) : Fin 3 → ℂ :=
  ![Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ), Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℂ),
    Matrix.trace ((A * B : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)]

def torusCover (q : ℂˣ × ℂˣ) : torusCharacterVariety :=
  ⟨torusTraceCoords (diagonalSL2 q.1) (diagonalSL2 q.2), by
    have h1 := q.1.ne_zero
    have h2 := q.2.ne_zero
    change MvPolynomial.eval (torusTraceCoords (Matrix.SpecialLinearGroup.diag2 (q.1 : ℂ) h1)
      (Matrix.SpecialLinearGroup.diag2 (q.2 : ℂ) h2)) torusCharPoly = 0
    simp only [torusCharPoly, torusTraceCoords]
    simp only [Fin.isValue, map_sub, map_add, map_pow, MvPolynomial.eval_X, map_mul,
      MvPolynomial.eval_ofNat, Matrix.SpecialLinearGroup.diag2_coe, Matrix.trace_diagonal,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.diagonal_mul_diagonal, Matrix.cons_val]
    field_simp
    ring⟩

def torusDeck (q : ℂˣ × ℂˣ) : ℂˣ × ℂˣ := (q.1⁻¹, q.2⁻¹)

open TorusCoverRing in
def torusCoverDual : TorusCharacterRing →ₐ[ℂ] TorusCoverRing :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![monomial 1 0 + monomial (-1) 0,
      monomial 0 1 + monomial 0 (-1), monomial 1 1 + monomial (-1) (-1)]) fun f hf => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    have hmul (a b c d : ℤ) : monomial a b * monomial c d = monomial (a + c) (b + d) := by
      simp only [monomial, AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, mul_one]
    have hu : monomial 1 0 * monomial (-1) 0 = 1 := by
      rw [hmul]; simp only [monomial, add_neg_cancel, add_zero, AddMonoidAlgebra.one_def]; rfl
    have hv : monomial 0 1 * monomial 0 (-1) = 1 := by
      rw [hmul]; simp only [monomial, add_neg_cancel, add_zero, AddMonoidAlgebra.one_def]; rfl
    have h11 : monomial 1 1 = monomial 1 0 * monomial 0 1 := by
      rw [hmul]; simp only [add_zero, zero_add]
    have h22 : monomial (-1) (-1) = monomial (-1) 0 * monomial 0 (-1) := by
      rw [hmul]; simp only [add_zero, zero_add]
    rw [map_mul]
    refine mul_eq_zero_of_right _ ?_
    simp only [torusCharPoly, map_mul, map_sub, map_add, map_pow, MvPolynomial.aeval_X, map_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, h11, h22]
    linear_combination (2 - monomial 0 1 ^ 2 - monomial 0 (-1) ^ 2) * hu +
      (2 - monomial 1 0 ^ 2 - monomial (-1) 0 ^ 2) * hv

def torusDeckDual : TorusCoverRing →ₐ[ℂ] TorusCoverRing :=
  (AddMonoidAlgebra.domCongr ℂ ℂ (AddEquiv.neg (ℤ × ℤ))).toAlgHom

end Skein
