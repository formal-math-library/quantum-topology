/-
The graded ribbon category of weight modules of the restricted unrolled quantum group of `sl(2)`.
-/
import Canon.Lemmas.QuantumGroup.UnrolledDecomposition
import Canon.Lemmas.QuantumGroup.UnrolledDuality
import Canon.Lemmas.QuantumGroup.UnrolledSigma
import Canon.QuantumGroup.UnrolledBraiding
import Canon.QuantumGroup.UnrolledTwist
import Canon.RelativeModular.Grading
import Canon.TensorCat.Ribbon

/-!
# The graded ribbon category of weight modules of `U_q^H sl(2)`

Let `r` be a positive integer and `q = exp (π i / r)`.  The finite-dimensional weight modules of
the unrolled quantum group `U_q^H sl(2)` on which `E ^ r` and `F ^ r` act as zero form a tensor
category with duals.  It is graded by the group `ℂ / 2ℤ`, a module being homogeneous of degree
`α` when all its weights lie in the class `α`, and it is a ribbon category: it is braided by the
R-matrix and carries the twist given by the ribbon operator.  This file gives that category with
its grading and its ribbon structure as one object.

## Main definitions

* `QuantumGroup.UnrolledSl2.GradedWeightModuleCat r`: the category `𝒞`, a `ℂ`-linear ribbon
  category graded by `ℂ / 2ℤ`: its objects, its structures, its twist, its grading and their
  laws.
* `QuantumGroup.UnrolledSl2.GradedWeightModuleCat.Obj r`: its type of objects, on which the
  structures are instances.
* `QuantumGroup.UnrolledSl2.GradedWeightModuleCat.twist r`: its twist.
* `QuantumGroup.UnrolledSl2.GradedWeightModuleCat.component r α`: the objects of the part `𝒞_α`
  of the grading, the modules homogeneous of degree `α`.
* `QuantumGroup.UnrolledSl2.GradedWeightModuleCat.forget r`: the functor to the category of all
  finite-dimensional representations of the algebra.
-/

open CategoryTheory MonoidalCategory

namespace QuantumGroup

namespace UnrolledSl2

noncomputable section

/-- The graded ribbon category `𝒞` of weight modules of the restricted unrolled quantum group of
`sl(2)` at `q = exp (π i / r)`: its type of objects, the structure of a category whose morphisms
are added and multiplied by complex numbers, a tensor product that is bilinear on morphisms,
right duals, a braiding, a twist `θ` and, for every class `α` of `ℂ / 2ℤ`, the class `𝒞 α` of the
objects homogeneous of degree `α`, together with the laws: `θ` is a ribbon structure, the
classes `𝒞 α` form a grading, and every object is a direct sum of finitely many homogeneous
objects.

* The algebra is `U_q^H sl(2)`, `UnrolledSl2 ℂ (rootQ r)`, with generators `E`, `F`, `K`, `K⁻¹`,
  `H` and its Hopf algebra structure; `U_q sl(2)` is its quotient by `E ^ r` and `F ^ r`.
* An object is a finite-dimensional weight module (`isWeightModule r`): a module on which
  `E ^ r` and `F ^ r` act as zero, which is the sum of the eigenspaces of `H` (the eigenvalues
  are the weights), and on which `K` acts as `q ^ H`, that is, by `exp (π i λ / r)` on the
  vectors of weight `λ`.  A morphism is a linear map commuting with the action; the tensor
  product and the duals are those of modules over a Hopf algebra.
* The grading: for a class `α` of `ℂ / 2ℤ` the part `𝒞_α` consists of the modules all of whose
  weights lie in `α`; these are the modules homogeneous of degree `α`.
* The ribbon structure: the braiding `V ⊗ W → W ⊗ V` is the R-matrix followed by the flip, and
  the twist is the inverse of the ribbon operator.

See more: bcgp-non-semisimple-tqft p.6
Convention: a module over the quotient is taken in the form of a module over `U_q^H sl(2)` on which `E ^ r` and `F ^ r` act as zero. The source takes `r ≥ 2` odd or twice an odd number; every `r ≥ 1` is admitted, with the same formulas: for `r = 1`, `q = -1` and `E`, `F` act as zero on every object. -/
def GradedWeightModuleCat (r : ℕ) [NeZero r] :
    (C : Type 1) ×' (_ : Category.{0} C) ×' (_ : Preadditive C) ×' (_ : Linear ℂ C) ×'
      (_ : MonoidalCategory C) ×' (_ : MonoidalPreadditive C) ×' (_ : MonoidalLinear ℂ C) ×'
      (_ : RightRigidCategory C) ×' (_ : BraidedCategory C) ×' (θ : 𝟭 C ≅ 𝟭 C) ×'
      (𝒞 : (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) → ObjectProperty C) ×'
      (TensorCat.IsRibbon θ ∧ RelativeModular.IsGrading 𝒞 ∧
        ∀ X : C, ∃ (n : ℕ) (α : Fin n → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (W : Fin n → C)
          (b : Limits.Bicone W), b.pt = X ∧ Nonempty b.IsBilimit ∧ ∀ i, 𝒞 (α i) (W i)) :=
  ⟨WeightModuleB r, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, WeightModuleB.instRightRigidCategory, WeightModuleB.instBraidedCategory,
    WeightModuleB.twist r, WeightModuleB.hasDegree r,
    WeightModuleB.isRibbon_of_ribbonSum (WeightModuleB.twist r) fun V v =>
      (WeightModuleB.ribbonOperatorEquiv V).apply_symm_apply v,
    WeightModuleB.isGrading_hasDegree, WeightModuleB.exists_decomposition⟩

namespace GradedWeightModuleCat

variable (r : ℕ) [NeZero r]

/-- The type of objects of the graded ribbon category of weight modules. -/
def Obj : Type 1 :=
  (GradedWeightModuleCat r).1

variable {r}

instance instCategory : Category.{0} (Obj r) :=
  (GradedWeightModuleCat r).2.1

instance instPreadditive : Preadditive (Obj r) :=
  (GradedWeightModuleCat r).2.2.1

instance instLinear : Linear ℂ (Obj r) :=
  (GradedWeightModuleCat r).2.2.2.1

instance instMonoidalCategory : MonoidalCategory (Obj r) :=
  (GradedWeightModuleCat r).2.2.2.2.1

instance instMonoidalPreadditive : MonoidalPreadditive (Obj r) :=
  (GradedWeightModuleCat r).2.2.2.2.2.1

instance instMonoidalLinear : MonoidalLinear ℂ (Obj r) :=
  (GradedWeightModuleCat r).2.2.2.2.2.2.1

instance instRightRigidCategory : RightRigidCategory (Obj r) :=
  (GradedWeightModuleCat r).2.2.2.2.2.2.2.1

instance instBraidedCategory : BraidedCategory (Obj r) :=
  (GradedWeightModuleCat r).2.2.2.2.2.2.2.2.1

variable (r)

/-- The twist of the graded ribbon category of weight modules: a natural automorphism of the
identity functor. -/
def twist : 𝟭 (Obj r) ≅ 𝟭 (Obj r) :=
  (GradedWeightModuleCat r).2.2.2.2.2.2.2.2.2.1

/-- The objects of the part `𝒞_α` of the grading of the category of weight modules, for a class
`α` of `ℂ / 2ℤ`: the modules homogeneous of degree `α`. -/
def component (α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) : ObjectProperty (Obj r) :=
  (GradedWeightModuleCat r).2.2.2.2.2.2.2.2.2.2.1 α

/-- The forgetful functor from the graded ribbon category of weight modules to the category of
all finite-dimensional representations of the unrolled quantum group: an object goes to its
representation and a morphism to its linear map. -/
def forget : Obj r ⥤ Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r)) :=
  ObjectProperty.ι (isWeightModule r)

end GradedWeightModuleCat

end

end UnrolledSl2

end QuantumGroup
