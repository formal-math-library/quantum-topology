/-
The rigid monoidal category of the finitely generated projective weight representations.
-/
import Canon.Published3.QuantumGroup.WeightRepDuality
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Finitely generated projective weight representations

The weight representations of a quantum group over a commutative ring `k` whose underlying module is
finitely generated and projective are closed under tensor products and have duals. If `k` is a
field, they are the weight representations of finite dimension.

## Main definitions

* `Published3.QuantumGroup.ProjectiveWeightRep D k q`: the full subcategory of these
  representations.
* `Published3.QuantumGroup.ProjectiveWeightRep.rightRigidCategory`,
  `Published3.QuantumGroup.ProjectiveWeightRep.leftRigidCategory`: their duals.
-/

universe u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}

/-- The property of a weight representation that its underlying module is finitely generated and
projective. -/
abbrev WeightRep.isFiniteProjective (D : ∀ i j, h i (α j) = C.cartan i j) (k : Type u) [CommRing k]
    (q : kˣ) : ObjectProperty (WeightRep D k q) :=
  fun M => Module.Finite k M.V ∧ Module.Projective k M.V

variable {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}

instance WeightRep.isMonoidal_isFiniteProjective : (isFiniteProjective D k q).IsMonoidal where
  prop_unit := ⟨inferInstanceAs (Module.Finite k k), inferInstanceAs (Module.Projective k k)⟩
  prop_tensor M N hM hN := by
    obtain ⟨_, _⟩ := hM
    obtain ⟨_, _⟩ := hN
    exact ⟨inferInstanceAs (Module.Finite k (TensorProduct k M.V N.V)),
      inferInstanceAs (Module.Projective k (TensorProduct k M.V N.V))⟩

/-- The full subcategory of the finitely generated projective weight representations. -/
abbrev ProjectiveWeightRep (D : ∀ i j, h i (α j) = C.cartan i j) (k : Type u) [CommRing k] (q : kˣ) :
    Type _ :=
  (WeightRep.isFiniteProjective D k q).FullSubcategory

namespace ProjectiveWeightRep

instance instFinite (M : ProjectiveWeightRep D k q) : Module.Finite k M.obj.V :=
  M.property.1

instance instProjective (M : ProjectiveWeightRep D k q) : Module.Projective k M.obj.V :=
  M.property.2

/-- The dual of a finitely generated projective weight representation. -/
def dual (M : ProjectiveWeightRep D k q) : ProjectiveWeightRep D k q :=
  ⟨M.obj.dual, inferInstanceAs (Module.Finite k (Module.Dual k M.obj.V)),
    inferInstanceAs (Module.Projective k (Module.Dual k M.obj.V))⟩

/-- The dual on the other side of a finitely generated projective weight representation. -/
def leftDual (M : ProjectiveWeightRep D k q) : ProjectiveWeightRep D k q :=
  ⟨M.obj.leftDual, inferInstanceAs (Module.Finite k (Module.Dual k M.obj.V)),
    inferInstanceAs (Module.Projective k (Module.Dual k M.obj.V))⟩

/-- The duality of a weight representation and its dual, in the full subcategory. -/
@[reducible]
def exactPairing (M : ProjectiveWeightRep D k q) : ExactPairing M M.dual where
  coevaluation' := ObjectProperty.homMk M.obj.exactPairing.coevaluation'
  evaluation' := ObjectProperty.homMk M.obj.exactPairing.evaluation'
  coevaluation_evaluation' := ObjectProperty.hom_ext _ M.obj.exactPairing.coevaluation_evaluation'
  evaluation_coevaluation' := ObjectProperty.hom_ext _ M.obj.exactPairing.evaluation_coevaluation'

/-- The duality of a weight representation and its dual on the other side, in the full subcategory.
-/
@[reducible]
def leftExactPairing (M : ProjectiveWeightRep D k q) : ExactPairing M.leftDual M where
  coevaluation' := ObjectProperty.homMk M.obj.leftExactPairing.coevaluation'
  evaluation' := ObjectProperty.homMk M.obj.leftExactPairing.evaluation'
  coevaluation_evaluation' := ObjectProperty.hom_ext _
    M.obj.leftExactPairing.coevaluation_evaluation'
  evaluation_coevaluation' := ObjectProperty.hom_ext _
    M.obj.leftExactPairing.evaluation_coevaluation'

/-- The **duals** of the finitely generated projective weight representations. The dual of `M` is
the dual module `M^*`, on which the quantum group acts through its antipode. The evaluation
`M^* ⊗ M ⟶ 𝟙` is `f ⊗ v ↦ f v`, and the coevaluation `𝟙 ⟶ M ⊗ M^*` sends `1` to `∑ v_i ⊗ f_i`, where
`∑ f_i(w) v_i = w` for every vector `w`.

See more: egno-tensor-categories p.112
Convention: the left duals of part (i) of the cited corollary, which Mathlib calls right duals; over a commutative ring the finitely generated projective modules take the place of the finite-dimensional spaces. -/
@[instance_reducible]
def rightRigidCategory : RightRigidCategory (ProjectiveWeightRep D k q) where
  rightDual M := { rightDual := M.dual, exact := M.exactPairing }

instance instRightRigidCategory : RightRigidCategory (ProjectiveWeightRep D k q) :=
  rightRigidCategory

/-- The **duals on the other side** of the finitely generated projective weight representations. The
dual of `M` is the dual module `*M`, on which the quantum group acts through the inverse of its
antipode. The evaluation `M ⊗ *M ⟶ 𝟙` is `v ⊗ f ↦ f v`, and the coevaluation `𝟙 ⟶ *M ⊗ M` sends `1`
to `∑ f_i ⊗ v_i`, where `∑ f_i(w) v_i = w` for every vector `w`.

See more: egno-tensor-categories p.112
Convention: the right duals of part (ii) of the cited corollary, which Mathlib calls left duals; over a commutative ring the finitely generated projective modules take the place of the finite-dimensional spaces. -/
@[instance_reducible]
def leftRigidCategory : LeftRigidCategory (ProjectiveWeightRep D k q) where
  leftDual M := { leftDual := M.leftDual, exact := M.leftExactPairing }

instance instLeftRigidCategory : LeftRigidCategory (ProjectiveWeightRep D k q) :=
  leftRigidCategory

end ProjectiveWeightRep

end Published3.QuantumGroup

end
