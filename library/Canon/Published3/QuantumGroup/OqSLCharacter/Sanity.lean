import Canon.Lemmas.Comodule.WeightDecomposition
import Canon.Lemmas.Links3.Comodule.Character
import Canon.Published3.QuantumGroup.OqSLCharacter

/-!
# Tests for the character on the torus of a comodule over `O_q(SL_n)`

Its coefficients are the dimensions of the weight spaces, and their sum is the dimension of the
comodule.  The vector comodule has the weights that read the diagonal entries, each once.  The
character of a tensor product is the product of the characters, and isomorphic comodules have the
same one.
-/

namespace Published3.OqSLCharacterTest

open CategoryTheory Published3.OqSL TensorProduct

universe u

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ} (M N : FDComod k (QuantumGroup.OqSL k q n).1)

/-- The coefficient of `e^μ` is the dimension of the weight space of `μ`. -/
theorem coeff_torusCharacter (μ : Fin (n - 1) → ℤ) :
    (torusCharacter M).coeff μ = (Module.finrank k (weightSpace M μ) : k) := by
  classical
  have h : comoduleCharacter (restrictTorus M) = torusCharacter M := by
    rw [restrictTorus, comoduleCharacter_restrict]
    rfl
  have hp : LinearMap.IsProj (weightSpace M μ) (weightProjection M μ) :=
    ⟨fun v => FDComod.act_weightFunctional_mem _ (restrictTorus M) μ v, fun v hv =>
      (FDComod.act_weightFunctional_eq _ (restrictTorus M) hv μ).trans (if_pos rfl)⟩
  rw [← h, ← hp.trace]
  exact apply_comoduleCharacter (restrictTorus M) (FDComod.weightFunctional (BialgHom.id k _) μ)

/-- The vector comodule has the weights `ε i`, each once. -/
theorem torusCharacter_vector (q : kˣ) (n : ℕ) :
    torusCharacter (QuantumGroup.OqSL.vectorComodule q n) =
      ∑ i, AddMonoidAlgebra.single (entryWeight n i) 1 := by
  rw [torusCharacter, comoduleCharacter_vectorComodule, map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (QuantumGroup.OqSL.lift_x _ _ i i).trans (if_pos rfl)

/-- The character on the torus of a tensor product is the product of those of the factors. -/
theorem torusCharacter_tensor :
    torusCharacter (FDComod.tensorObj M N) = torusCharacter M * torusCharacter N := by
  rw [torusCharacter, comoduleCharacter_tensor, map_mul]
  rfl

/-- The sum of the coefficients is the dimension. -/
theorem sum_coeff_torusCharacter :
    (torusCharacter M).coeff.sum (fun _ c => c) = (Module.finrank k M : k) := by
  have h (a : AddMonoidAlgebra k (Fin (n - 1) → ℤ)) :
      a.coeff.sum (fun _ c => c) = Coalgebra.counit (R := k) a := by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, ← ha, ← hb, AddMonoidAlgebra.coeff_add]
      exact Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl
    | single x c => simp
  rw [h, torusCharacter, CoalgHomClass.counit_comp_apply, apply_comoduleCharacter,
    FDComod.act_counit, LinearMap.trace_id]

variable {M N} in
/-- Isomorphic comodules have the same character on the torus. -/
theorem torusCharacter_congr (e : M ≅ N) : torusCharacter M = torusCharacter N :=
  congrArg (torusRestriction q n) (comoduleCharacter_congr e)

end Published3.OqSLCharacterTest
