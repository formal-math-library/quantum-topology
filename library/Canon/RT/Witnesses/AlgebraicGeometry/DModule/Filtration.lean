import Canon.AlgebraicGeometry.DModule.Filtration
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

noncomputable section

open Algebra Polynomial

namespace RT.Witnesses.AlgebraicGeometry.DModule.Filtration

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- The orders increase: an operator of order `< n` has order `< m` for `n ≤ m`. -/
theorem diffOpOrderLT_mono : Monotone (diffOpOrderLT (AlgHom.id k A)) :=
  monotone_nat_of_le_succ fun n => by
    induction n with
    | zero =>
      intro P hP
      rw [diffOpOrderLT_zero, Submodule.mem_bot] at hP
      rw [hP]
      exact zero_mem _
    | succ n ih => exact fun P hP b => ih (hP b)

/-- `[P Q, c] = P [Q, c] + [P, c] Q`. -/
theorem diffOpCommutator_comp (P Q : Module.End k A) (c : A) :
    diffOpCommutator (AlgHom.id k A) (P ∘ₗ Q) c =
      P ∘ₗ diffOpCommutator (AlgHom.id k A) Q c + diffOpCommutator (AlgHom.id k A) P c ∘ₗ Q :=
  LinearMap.ext fun x => by
    simp only [diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.add_apply, LinearMap.sub_apply, map_sub]
    abel

/-- Orders add: `D^m D^n ⊆ D^{m+n}`. -/
theorem comp_mem_diffOpOrderLT (m : ℕ) : ∀ (n : ℕ) (P Q : Module.End k A),
    P ∈ diffOpOrderLT (AlgHom.id k A) (m + 1) → Q ∈ diffOpOrderLT (AlgHom.id k A) (n + 1) →
      P ∘ₗ Q ∈ diffOpOrderLT (AlgHom.id k A) (m + n + 1) := by
  induction m with
  | zero =>
    intro n
    induction n with
    | zero =>
      intro P Q hP hQ
      simp only [mem_diffOpOrderLT_succ, diffOpOrderLT_zero, Submodule.mem_bot] at hP hQ ⊢
      intro c
      rw [diffOpCommutator_comp, hQ, hP, LinearMap.comp_zero, LinearMap.zero_comp, add_zero]
    | succ n ihn =>
      intro P Q hP hQ c
      rw [mem_diffOpOrderLT_succ, diffOpOrderLT_zero] at hP
      rw [diffOpCommutator_comp, (Submodule.mem_bot _).1 (hP c), LinearMap.zero_comp, add_zero]
      exact ihn P _ hP ((mem_diffOpOrderLT_succ _ _ _).1 hQ c)
  | succ m ihm =>
    intro n
    induction n with
    | zero =>
      intro P Q hP hQ c
      rw [mem_diffOpOrderLT_succ, diffOpOrderLT_zero] at hQ
      rw [diffOpCommutator_comp, (Submodule.mem_bot _).1 (hQ c), LinearMap.comp_zero, zero_add]
      exact ihm 0 _ Q ((mem_diffOpOrderLT_succ _ _ _).1 hP c) hQ
    | succ n ihn =>
      intro P Q hP hQ c
      have h2 := ihm (n + 1) _ Q ((mem_diffOpOrderLT_succ _ _ _).1 hP c) hQ
      rw [show m + (n + 1) + 1 = m + 1 + (n + 1) by omega] at h2
      rw [diffOpCommutator_comp]
      exact add_mem (ihn P _ hP ((mem_diffOpOrderLT_succ _ _ _).1 hQ c)) h2

variable (k A) in
/-- The order filtration of the regular module `D_X`: `F^j = D^j`, the operators of order `≤ j`.
Catalogue: rt-def-filtration-d-x-module. -/
def orderFiltration : DModuleFiltration k A (diffOp k A) where
  piece j := (diffOpOrderLT (AlgHom.id k A) (j + 1)).toAddSubgroup.comap
    (diffOp k A).val.toLinearMap.toAddMonoidHom
  smul_mem {i j} P hP m hm := by
    show ((P * m : diffOp k A) : Module.End k A) ∈ diffOpOrderLT (AlgHom.id k A) (i + j + 1)
    exact comp_mem_diffOpOrderLT i j _ _ hP hm
  exhaustive m := by
    have hm : (m : Module.End k A) ∈ ⨆ n, diffOpOrderLT (AlgHom.id k A) n := m.2
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ diffOpOrderLT_mono.directed_le).1 hm
    exact ⟨n, diffOpOrderLT_mono (Nat.le_succ n) hn⟩

/-- The derivative `d/dX` on `ℚ[X]`, a differential operator of order `1`. -/
theorem derivative_mem_diffOpOrderLT_two :
    (derivative : Module.End ℚ ℚ[X]) ∈ diffOpOrderLT (AlgHom.id ℚ ℚ[X]) 2 := by
  intro b c
  rw [diffOpOrderLT_zero, Submodule.mem_bot]
  ext x
  simp only [diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.mulLeft_apply, derivative_mul, LinearMap.zero_apply]
  ring_nf

/-- `d/dX` as an element of `D_X`, `X = 𝔸¹_ℚ`. -/
def derivativeOp : diffOp ℚ ℚ[X] :=
  ⟨derivative, Submodule.mem_iSup_of_mem 2 derivative_mem_diffOpOrderLT_two⟩

/-- The order filtration of `D_{𝔸¹}` on the regular module `D_{𝔸¹}` (`X = 𝔸¹_ℚ`, `A = ℚ[X]`):
`F^j = D^j`, the operators of order `≤ j`; Bernstein, *Algebraic theory of D-modules*, §8 (the
filtration of `D_X` by the order of operators).
Catalogue: rt-def-filtration-d-x-module. -/
def orderFiltrationAffineLine : DModuleFiltration ℚ ℚ[X] (diffOp ℚ ℚ[X]) :=
  orderFiltration ℚ ℚ[X]

/-- The order filtration of `D_{𝔸¹}` is not constant: `d/dX ∈ F^1 ∖ F^0`.
Catalogue: rt-def-filtration-d-x-module. -/
theorem derivativeOp_mem_piece_one_not_mem_piece_zero :
    derivativeOp ∈ orderFiltrationAffineLine.piece 1 ∧
      derivativeOp ∉ orderFiltrationAffineLine.piece 0 := by
  refine ⟨derivative_mem_diffOpOrderLT_two, fun h => ?_⟩
  have h' := congrArg (fun P : Module.End ℚ ℚ[X] => P 1) ((Submodule.mem_bot _).1 (h X))
  simp [diffOpCommutator, derivativeOp] at h'

end RT.Witnesses.AlgebraicGeometry.DModule.Filtration
