/-
Agreement of the forms of equivalence of matrix representations.
-/
import Canon.RingTheory.Representation.CentralCharacter.Sanity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Forms of equivalence of matrix representations

Equivalence of two matrix representations is stated in the library by a rectangular matrix with a
two-sided inverse (`Algebra.MatrixRepresentation.Equivalent`) and, for two homomorphisms into the
same matrix algebra, by a unit of that algebra (`AlgHom.MatrixEquivalent`).  This file compares
them with two further forms: conjugacy by a matrix `x` that is invertible, written with the
inverse matrix `x⁻¹` (`CentralCharacterAgreement.PrintedEquivalent`), and conjugacy after
reindexing along a bijection of the index sets.
-/

namespace CentralCharacterAgreement

open Algebra Matrix

variable {k : Type*} [Field k] {R : Type*} [Ring R] [Algebra k R]

/-- Reindexing square matrices along a permutation of the indices is conjugation by an invertible
matrix, the permutation matrix. -/
theorem reindexAlgEquiv_eq_conj {n : ℕ} (e : Fin n ≃ Fin n) :
    ∃ u : GL (Fin n) k, ∀ M : Matrix (Fin n) (Fin n) k,
      reindexAlgEquiv k k e M = (u : Matrix (Fin n) (Fin n) k) * M *
        ((u⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) := by
  have h₁ : (e.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) k) * e.toPEquiv.toMatrix = 1 := by
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self,
      Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]
  have h₂ : (e.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) k) * e.symm.toPEquiv.toMatrix = 1 := by
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm,
      Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]
  refine ⟨⟨_, _, h₁, h₂⟩, fun M => ?_⟩
  ext i j
  simp [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]

/-- Equivalence in the printed form: conjugacy by an invertible matrix `x`, written with the
inverse matrix `x⁻¹`. -/
def PrintedEquivalent {n : ℕ} (ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k) : Prop :=
  ∃ x : Matrix (Fin n) (Fin n) k, IsUnit x ∧ ∀ r : R, ρ₁ r = x * ρ₂ r * x⁻¹

/-- `AlgHom.MatrixEquivalent` is equivalence in the printed form. -/
theorem matrixEquivalent_iff_printedEquivalent {n : ℕ}
    (ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k) :
    ρ₁.MatrixEquivalent ρ₂ ↔ PrintedEquivalent ρ₁ ρ₂ := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, x.isUnit, fun r => by rw [hx r, coe_units_inv]⟩
  · rintro ⟨x, ⟨u, rfl⟩, hx⟩
    exact ⟨u, fun r => by rw [hx r, coe_units_inv]⟩

/-- For two homomorphisms into the same matrix algebra, equivalence of the matrix
representations is `AlgHom.MatrixEquivalent`. -/
theorem equivalent_iff_matrixEquivalent {n : ℕ} (hn₁ hn₂ : 0 < n)
    (ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k) :
    (⟨n, hn₁, ρ₁⟩ : MatrixRepresentation k R).Equivalent ⟨n, hn₂, ρ₂⟩ ↔
      ρ₁.MatrixEquivalent ρ₂ :=
  MatrixRepresentationSanity.equivalent_iff_matrixEquivalent hn₁ hn₂ ρ₁ ρ₂

/-- For two homomorphisms into the same matrix algebra, equivalence of the matrix
representations is equivalence in the printed form. -/
theorem equivalent_iff_printedEquivalent {n : ℕ} (hn₁ hn₂ : 0 < n)
    (ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k) :
    (⟨n, hn₁, ρ₁⟩ : MatrixRepresentation k R).Equivalent ⟨n, hn₂, ρ₂⟩ ↔
      PrintedEquivalent ρ₁ ρ₂ :=
  (equivalent_iff_matrixEquivalent hn₁ hn₂ ρ₁ ρ₂).trans
    (matrixEquivalent_iff_printedEquivalent ρ₁ ρ₂)

/-- Equivalent matrix representations have the same dimension. -/
theorem dim_eq_of_equivalent {ρ σ : MatrixRepresentation k R} (h : ρ.Equivalent σ) :
    ρ.dim = σ.dim :=
  MatrixRepresentationSanity.Equivalent.dim_eq h

/-- Matrix representations of different dimensions are not equivalent. -/
theorem not_equivalent_of_dim_ne {ρ σ : MatrixRepresentation k R} (h : ρ.dim ≠ σ.dim) :
    ¬ ρ.Equivalent σ :=
  fun hE => h (dim_eq_of_equivalent hE)

/-- Equivalence of matrix representations is an equivalence relation. -/
theorem equivalent_equivalence :
    Equivalence (MatrixRepresentation.Equivalent (k := k) (R := R)) :=
  MatrixRepresentationSanity.equivalent_equivalence

/-- Two matrix representations are equivalent exactly when, after reindexing the second along
some bijection of the index sets, they are conjugate by an invertible matrix. -/
theorem equivalent_iff_exists_reindex (ρ σ : MatrixRepresentation k R) :
    ρ.Equivalent σ ↔ ∃ (e : Fin σ.dim ≃ Fin ρ.dim) (x : GL (Fin ρ.dim) k), ∀ r : R,
      ρ.toAlgHom r = (x : Matrix (Fin ρ.dim) (Fin ρ.dim) k) *
        reindexAlgEquiv k k e (σ.toAlgHom r) *
          ((x⁻¹ : GL (Fin ρ.dim) k) : Matrix (Fin ρ.dim) (Fin ρ.dim) k) := by
  obtain ⟨n, hn, f⟩ := ρ
  obtain ⟨m, hm, g⟩ := σ
  constructor
  · intro h
    obtain rfl : n = m := dim_eq_of_equivalent h
    obtain ⟨x, hx⟩ := (equivalent_iff_matrixEquivalent hn hm f g).mp h
    exact ⟨Equiv.refl _, x, fun r => by
      simpa only [reindexAlgEquiv_refl, AlgEquiv.coe_refl, id_eq] using hx r⟩
  · rintro ⟨e, x, hx⟩
    obtain rfl : n = m := (Fin.equiv_iff_eq.mp ⟨e⟩).symm
    obtain ⟨u, hu⟩ := reindexAlgEquiv_eq_conj (k := k) e
    refine (equivalent_iff_matrixEquivalent hn hm f g).mpr ⟨x * u, fun r => ?_⟩
    have h := hx r
    simp only at h
    rw [h, hu]
    simp only [Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc]

end CentralCharacterAgreement
