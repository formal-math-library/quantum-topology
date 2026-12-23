import Canon.Published2.FrobeniusExtension.Duality
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Tests for the self-duality of a Frobenius extension
-/

namespace Published2.FrobeniusDualityTests

open CategoryTheory MonoidalCategory ModuleCat.Algebra Subfactor FrobeniusSystem

universe w u

variable {k : Type w} [CommRing k] {S A : Type u} [Ring S] [Ring A] [Algebra k S] [Algebra k A]
  {f : S →ₐ[k] A} (F : FrobeniusSystem f)

/-- The evaluation of the duality sends `a ⊗ b` to `E (a b)`. -/
theorem exactPairing_evaluation_tmul (a b : A) :
    (F.exactPairing.evaluation').hom
      (bimodTensor.tmul (algBimod.equiv f f a) (algBimod.equiv f f b)) =
      regularBimod.equiv k S (F.E (a * b)) :=
  (evaluation_tmul f F.hom a b).trans (F.hom_equiv _)

/-- The coevaluation of the duality sends `1` to `∑ x i ⊗ y i`. -/
theorem exactPairing_coevaluation_one :
    (F.exactPairing.coevaluation').hom (regularBimod.equiv k S 1) =
      ∑ i, bimodTensor.tmul (algBimod.equiv f f (F.x i)) (algBimod.equiv f f (F.y i)) := by
  refine (F.coevaluation_apply 1).trans ?_
  simp

/-- The dimension of the `S`-`S`-bimodule `A` that the duality gives, the value at `1` of the
coevaluation followed by the evaluation, is the value of `E` at the index `∑ x i y i`. -/
theorem exactPairing_dimension :
    (F.exactPairing.coevaluation' ≫ F.exactPairing.evaluation').hom (regularBimod.equiv k S 1) =
      regularBimod.equiv k S (F.E (∑ i, F.x i * F.y i)) := by
  refine (congrArg (F.exactPairing.evaluation').hom (exactPairing_coevaluation_one F)).trans ?_
  rw [map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => exactPairing_evaluation_tmul F _ _

/-- The `m` by `m` matrices over `S` have a Frobenius system whose map is the trace and whose dual
bases are the matrix units. The dimension that its duality gives is `m ^ 2`. -/
theorem exists_exactPairing_dimension_matrix (m : Type u) [Fintype m] [DecidableEq m] :
    ∃ F : FrobeniusSystem (Matrix.scalarAlgHom m k : S →ₐ[k] Matrix m m S),
      (∀ a, F.E a = Matrix.trace a) ∧
        (F.exactPairing.coevaluation' ≫ F.exactPairing.evaluation').hom (regularBimod.equiv k S 1) =
          regularBimod.equiv k S ((Fintype.card m : S) ^ 2) := by
  let e := (Fintype.equivFin (m × m)).symm
  let F : FrobeniusSystem (Matrix.scalarAlgHom m k : S →ₐ[k] Matrix m m S) :=
    { E := Matrix.traceLinearMap m k S
      map_mul_mul := fun s a t => by simp [Matrix.trace, Finset.mul_sum, Finset.sum_mul]
      n := Fintype.card (m × m)
      x := fun i => Matrix.single (e i).1 (e i).2 1
      y := fun i => Matrix.single (e i).2 (e i).1 1
      sum_mul_map := fun a => by
        refine (e.sum_comp fun p => Matrix.single p.1 p.2 1 * Matrix.scalarAlgHom m k
          (Matrix.traceLinearMap m k S (Matrix.single p.2 p.1 1 * a))).trans ?_
        conv_rhs => rw [Matrix.matrix_eq_sum_single a]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ext
        simp [Matrix.trace_single_mul, Matrix.mul_diagonal, Matrix.single_apply]
      sum_map_mul := fun a => by
        refine (e.sum_comp fun p => Matrix.scalarAlgHom m k (Matrix.traceLinearMap m k S
          (a * Matrix.single p.1 p.2 1)) * Matrix.single p.2 p.1 1).trans ?_
        conv_rhs => rw [Matrix.matrix_eq_sum_single a, Finset.sum_comm]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ext
        simp [Matrix.trace_mul_single, Matrix.diagonal_mul, Matrix.single_apply] }
  refine ⟨F, fun _ => rfl, (exactPairing_dimension F).trans (congrArg _ ?_)⟩
  have h : ∑ i, F.x i * F.y i = ∑ p : m × m, Matrix.single p.1 p.2 1 * Matrix.single p.2 p.1 1 :=
    e.sum_comp fun p => (Matrix.single p.1 p.2 1 * Matrix.single p.2 p.1 1 : Matrix m m S)
  rw [h]
  change Matrix.trace _ = _
  simp [Matrix.trace_sum, Fintype.sum_prod_type, sq]

/-- A Frobenius extension `A/S` has a dual in the tensor category of `S`-`S`-bimodules. -/
theorem nonempty_hasRightDual (h : IsFrobeniusExtension f) :
    Nonempty (HasRightDual (C := BimodCatB k S) (algBimod f f)) :=
  let ⟨F⟩ := h
  ⟨@HasRightDual.mk (BimodCatB k S) _ _ (algBimod f f) (algBimod f f) F.exactPairing⟩

end Published2.FrobeniusDualityTests
