/-
Tests for the classical limit of a topologically free module.
-/
import Canon.DrinfeldCategory.Tensor
import Canon.Lemmas.FormalHom.SeriesAdic
import Canon.Published2.DrinfeldCategory.ClassicalLimit
import Canon.Published2.DrinfeldCategory.Regular

/-!
# Tests for the classical limit of a topologically free module

* the reduction modulo `ℏ` commutes with the actions;
* the regular module, and tensor products;
* a deformation of the trivial representation.
-/

namespace Published2.DrinfeldCategory.ClassicalLimitSanity

universe u

open TopologicallyFreeLieModule
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- Property. The reduction modulo `ℏ`, which sends a series to its constant term, commutes with the
actions. -/
theorem coeff_zero_toEnd (X : TopologicallyFreeLieModule k g) (x : g) (v : FormalHom.Series X.V) :
    (X.toEnd x v).coeff 0 = classicalLimit X x (v.coeff 0) := by
  have h : X.toEnd x = FormalHom.Series.endEquiv (X.ρ x) := (RingEquiv.apply_symm_apply _ _).symm
  rw [h, FormalHom.Series.coeff_zero_endEquiv]
  rfl

/-- Value. The classical limit of the regular module is the enveloping algebra with left
multiplication. -/
theorem classicalLimit_regular [Module.Free k (UniversalEnvelopingAlgebra k g)] (x : g)
    (a : UniversalEnvelopingAlgebra k g) :
    classicalLimit (regular k g) x a = UniversalEnvelopingAlgebra.ι k x * a := by
  have h : (regular k g).ρ x =
      PowerSeries.C (Algebra.lmul k _ (UniversalEnvelopingAlgebra.ι k x)) :=
    ρ_ofFormalAction_apply _ _ x
  change PowerSeries.constantCoeff ((regular k g).ρ x) a = _
  rw [h]
  rfl

/-- Property. On a tensor product of modules the classical limit is the tensor product of
representations. -/
theorem classicalLimit_tensorObj (X Y : TopologicallyFreeLieModule k g) (x : g) (v : X.V)
    (w : Y.V) : classicalLimit (tensorObj X Y) x (v ⊗ₜ[k] w) =
      classicalLimit X x v ⊗ₜ[k] w + v ⊗ₜ[k] classicalLimit Y x w := by
  change PowerSeries.constantCoeff ((tensorObj X Y).ρ x) (v ⊗ₜ[k] w) = _
  rw [tensorObj_ρ_apply]
  rfl

/-- Example. The abelian Lie algebra `k` acts on `k[[ℏ]]` by multiplication with `ℏ x`; this is not
the trivial module, but its classical limit is trivial. -/
theorem exists_classicalLimit_eq_zero [Nontrivial k] :
    ∃ X : TopologicallyFreeLieModule k k, X.ρ 1 ≠ 0 ∧ ∀ x, classicalLimit X x = 0 := by
  let ρ : k →ₗ⁅k⁆ PowerSeries (Module.End k k) :=
    { toFun x := x • PowerSeries.X
      map_add' x y := add_smul x y _
      map_smul' c x := mul_smul c x _
      map_lie' {x y} := by
        rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket, mul_comm x y,
          sub_self, zero_smul, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm x y, sub_self] }
  refine ⟨.ofFormalAction k ρ, ?_, fun x => ?_⟩
  · rw [ρ_ofFormalAction_apply]
    change (1 : k) • (PowerSeries.X : PowerSeries (Module.End k k)) ≠ 0
    rw [one_smul]
    exact PowerSeries.X_ne_zero
  · change PowerSeries.constantCoeff ((TopologicallyFreeLieModule.ofFormalAction k ρ).ρ x) = 0
    rw [ρ_ofFormalAction_apply]
    change PowerSeries.constantCoeff (x • (PowerSeries.X : PowerSeries (Module.End k k))) = 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
      PowerSeries.coeff_zero_X, smul_zero]

end Published2.DrinfeldCategory.ClassicalLimitSanity
