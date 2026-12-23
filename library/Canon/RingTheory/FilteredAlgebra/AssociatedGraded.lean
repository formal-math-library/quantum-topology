import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations

open Polynomial

universe u v

structure AlgebraFiltration (C : Type u) (A : Type v) [CommRing C] [Ring A] [Algebra C A] where
  piece : ℕ → Submodule C A
  mono : Monotone piece
  one_mem : (1 : A) ∈ piece 0
  mul_mem : ∀ {n k : ℕ} {x y : A}, x ∈ piece n → y ∈ piece k → x * y ∈ piece (n + k)
  exhaustive : ∀ x : A, ∃ n, x ∈ piece n

namespace AlgebraFiltration

variable {C : Type u} {A : Type v} [CommRing C] [Ring A] [Algebra C A]
  (F : AlgebraFiltration C A)

noncomputable def degree (x : A) : ℕ :=
  sInf {n | x ∈ F.piece n}

def rees : Subalgebra C A[X] where
  carrier := {p | ∀ n, p.coeff n ∈ F.piece n}
  mul_mem' {p q} hp hq n := by
    rw [coeff_mul]
    refine Submodule.sum_mem _ fun ij hij => ?_
    rw [← Finset.mem_antidiagonal.mp hij]
    exact F.mul_mem (hp _) (hq _)
  add_mem' {p q} hp hq n := by
    rw [coeff_add]
    exact Submodule.add_mem _ (hp n) (hq n)
  algebraMap_mem' c n := by
    rw [Polynomial.algebraMap_apply, coeff_C, Algebra.algebraMap_eq_smul_one]
    split_ifs with h
    · subst h; exact Submodule.smul_mem _ c F.one_mem
    · exact Submodule.zero_mem _

noncomputable def reesX : F.rees :=
  ⟨X, fun n => by
    rw [coeff_X]
    split_ifs with h
    · subst h; exact F.mono (Nat.zero_le 1) F.one_mem
    · exact Submodule.zero_mem _⟩

abbrev AssociatedGraded : Type v :=
  (TwoSidedIdeal.span {F.reesX}).ringCon.Quotient

noncomputable def reesMk : F.rees →ₐ[C] F.AssociatedGraded :=
  RingCon.mkₐ C _

noncomputable def gradedProj (n : ℕ) : F.piece n →ₗ[C] F.AssociatedGraded where
  toFun x := F.reesMk ⟨monomial n (x : A), fun k => by
    rw [coeff_monomial]
    split_ifs with h
    · subst h; exact x.2
    · exact Submodule.zero_mem _⟩
  map_add' x y := by
    rw [← map_add]
    congr 1
    exact Subtype.ext (by simp only [map_add, AddMemClass.coe_add])
  map_smul' c x := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    exact Subtype.ext (smul_monomial c n (x : A)).symm

noncomputable def gradedPiece (n : ℕ) : Submodule C F.AssociatedGraded :=
  LinearMap.range (F.gradedProj n)

end AlgebraFiltration
