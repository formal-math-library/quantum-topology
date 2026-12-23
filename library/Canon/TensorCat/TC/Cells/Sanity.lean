import Canon.TensorCat.TC.Cells
import Canon.Lemmas.HigherFusion.FusionTwo.UnitEnd
import Canon.Lemmas.Hopf.BookAlgebra
import Canon.Lemmas.Hopf.FDRepFinite
import Canon.Lemmas.Ostrik.FiniteModule
import Canon.Lemmas.Ostrik.Functor
import Canon.Lemmas.TensorCat.ActionAdjunction
import Canon.Lemmas.TensorCat.ActionExact
import Canon.Lemmas.TensorCat.CyclicTwoRep
import Canon.Lemmas.TensorCat.DegenerateMonoidal
import Canon.Lemmas.TensorCat.Dual.EvaluationExact
import Canon.Lemmas.TensorCat.Dual.InternalHomExact
import Canon.Lemmas.TensorCat.Equivalence.Linear
import Canon.Lemmas.TensorCat.Finite.Morita
import Canon.Lemmas.TensorCat.FiniteModules.Basic
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Canon.Lemmas.TensorCat.FiniteModules.VectAction
import Canon.Lemmas.TensorCat.FiniteModules.VectLinearFunctor
import Canon.Lemmas.TensorCat.KongZheng.General.EndExact
import Canon.Lemmas.TensorCat.KongZheng.General.EndFinite
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain
import Canon.Lemmas.TensorCat.ModuleAdjoint.Bimodule
import Canon.Lemmas.TensorCat.ModuleEndRigid
import Canon.Lemmas.TensorCat.MonoidRep
import Canon.Lemmas.TensorCat.PairVec
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.TCSep.VectSeparable
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.Tensor
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Generator.Preadditive
import Mathlib.CategoryTheory.Monad.Monadicity
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Canon.Lemmas.ComplementaryLemmas.TensorCat.BimoduleAlong
import Canon.Lemmas.ComplementaryLemmas.TensorCat.BimoduleTwoSided
import Canon.Lemmas.ComplementaryLemmas.TensorCat.ModuleCategoryModules
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.TensorCat.FiniteModules.Inseparable
import Canon.Lemmas.TensorCat.KongZheng.DualMultifusion
import Canon.Lemmas.TensorCat.SemisimpleProjective

/-!
# Tests for finite tensor categories and finite bimodule categories

* Finite-dimensional vector spaces form a finite tensor category, and its identity
  bimodule category is a finite bimodule category.
* A finite tensor category is the same thing as a multitensor category that is finite:
  `FinTensorCat.isMultitensor` and `FinTensorCat.ofIsMultitensor`.
* In a finite tensor category, tensoring with an object on either side is additive, linear
  and exact, and the tensor product of a projective object with any object is projective.
* The category of all vector spaces is not finite, so it does not embed in a finite tensor
  category or in a finite bimodule category by a faithful linear functor.
* Rigidity is used and is independent of the other conditions: in a finite tensor category
  every nonzero object `X` has a nonzero morphism `𝟙 ⟶ X ⊗ Y` for some `Y`, while the
  representations of the two-element monoid `{0, 1}`, a finite linear monoidal category
  with right exact bilinear tensor product, have a nonzero object without this property.
  Hence no monoidal functor from these representations to a finite tensor category is an
  equivalence.
* A finite tensor category need not be semisimple: the representations of the group of
  order two in characteristic two (`FinTensorCat.repCyclicTwo`).
* The unit object of a finite tensor category need not be simple: pairs of vector spaces
  (`FinTensorCat.pairVect`).
* The identity bimodule category has the tensor product as both actions and the associator
  as middle associator; acting with a projective object on either side gives a projective
  object.
* The actions of a finite bimodule category are additive and linear in the acting object:
  zero objects and zero morphisms act by zero. Acting on the left with an object is exact.
* Both actions are exact in the acting object as well, although only right exactness is
  asked: acting on an object with a monomorphism gives a monomorphism
  (`FinBimodCat.mono_actionHomLeft`, `FinBimodCat.preservesFiniteLimits_actionLeft_flip`,
  `FinBimodCat.mono_actionHomRight`, `FinBimodCat.preservesFiniteLimits_actionRight_flip`).
* The finitely generated modules over a finite-dimensional algebra are a finite bimodule
  category over vector spaces (`FinBimodCat.fgModuleCat`), not semisimple for the dual
  numbers.
* Proposition 2.2.3: a finite linear category is the same as the finitely generated modules
  over a finite-dimensional algebra. Hence there are only finitely many classes of simple
  objects, and vector spaces graded by an infinite group are not a finite tensor category.
* Examples 2.2.5 and 2.2.11: the endofunctors of a finite bimodule category are a finite linear
  monoidal category, and in the semisimple case a finite tensor category that acts by evaluation
  (`FinBimodCat.endofunctors`, `FinBimodCat.overEndofunctors`).
* Example 2.2.9: over vector spaces the bimodule structure is unique, and every right exact
  linear functor is a bimodule functor.
* Lemma 2.2.13: adjoints of bimodule functors are bimodule functors.
* Theorem 2.2.12: a finite module category is the category of right modules over an algebra of the
  acting category, and of algebras of a monad `c ↦ c ⊗ A` on it.
* Example 2.3.4: a finite tensor category `C` is exact over `C ⊠ Cᵐᵖ`.
* The two actions of a finite bimodule category commute up to natural isomorphism.
* The identity bimodule category is a unit for composition: acting exhibits any bimodule category
  as its relative Deligne tensor product with the identity one, on either side.
* In the identity bimodule category `c` acts alike from both sides on the unit object. This tells
  it apart from its twist by the double dual, since over the field with seven elements there is a
  finite tensor category with an object that is not isomorphic to its double dual.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

/-- The linear maps from the line to a vector space with a basis indexed by the natural
numbers do not form a finite-dimensional space. -/
theorem not_finite_hom_moduleCat (K : Type w) [Field K] :
    ¬ Module.Finite K (ModuleCat.of K K ⟶ ModuleCat.of K (ULift.{w} ℕ →₀ K)) := by
  intro hfin
  have e : (ModuleCat.of K K ⟶ ModuleCat.of K (ULift.{w} ℕ →₀ K)) ≃ₗ[K] (ULift.{w} ℕ →₀ K) :=
    (ModuleCat.homLinearEquiv (S := K)).trans (LinearMap.ringLmapEquivSelf K K _)
  have hfin' : Module.Finite K (ULift.{w} ℕ →₀ K) := Module.Finite.equiv e
  have : Finite (ULift.{w} ℕ) :=
    Module.Finite.finite_basis (Finsupp.basisSingleOne (R := K) (ι := ULift.{w} ℕ))
  exact not_finite (ULift.{w} ℕ)

namespace FinTensorCat

section Examples

variable (k : Type w) [Field k]

/-- Finite-dimensional vector spaces over `k`, with their tensor product, as a finite
tensor category. -/
noncomputable def fgModuleCat : FinTensorCat.{w, w, w + 1} k where
  carrier := FGModuleCat.{w} k
  isFiniteAbelian := fgModuleCat_isFiniteAbelian
  tensor_bilinear :=
    isRightExactBilinear_curriedTensor_of_rigid k _ fgModuleCat_nonempty_rigidCategory
  rigid := fgModuleCat_nonempty_rigidCategory

/-- The finite tensor category of finite-dimensional vector spaces is semisimple and its
unit object has only scalar endomorphisms: it is a fusion category. -/
theorem fgModuleCat_isFusion : IsFusion k (fgModuleCat k).carrier :=
  TensorCat.fgModuleCat_isFusion

/-- The category of all vector spaces over `k` is not a finite linear category: the space
of morphisms from `k` to a space of infinite dimension is not finite-dimensional. Hence it
does not underlie a finite tensor category. -/
theorem not_isFiniteAbelian_moduleCat : ¬ IsFiniteAbelian k (ModuleCat.{w} k) :=
  fun h => not_finite_hom_moduleCat k
    (h.finite_hom (ModuleCat.of k k) (ModuleCat.of k (ULift.{w} ℕ →₀ k)))

end Examples

section NonSemisimple

variable (k : Type w) [Field k] [CharP k 2]

/-- Over a field of characteristic two, the finite-dimensional representations of the group
of order two, with the tensor product of representations, as a finite tensor category. -/
noncomputable def repCyclicTwo : FinTensorCat.{w, w, w + 1} k where
  carrier := FDRep k (Multiplicative (ZMod 2))
  isFiniteAbelian :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun _ _ => inferInstance
      hasFiniteLength :=
        fdRep_induction_simple_extension k _ HasFiniteLength.zero HasFiniteLength.step
      enoughProjectives := fdRep_cyclicTwo_enoughProjectives
      finite_simples := fdRep_cyclicTwo_finite_simples k }
  tensor_bilinear :=
    isRightExactBilinear_curriedTensor_of_rigid k _ (fdRep_nonempty_rigidCategory k _)
  rigid := fdRep_nonempty_rigidCategory k _

/-- A finite tensor category need not be semisimple: over a field of characteristic two,
the regular representation of the group of order two is not a direct sum of simple
representations. -/
theorem not_isSemisimple_repCyclicTwo : ¬ IsSemisimple (repCyclicTwo k).carrier :=
  fun h => swapPlane_not_exists_bicone_simple k
    (IsSemisimpleObject.exists_bicone (C := FDRep k (Multiplicative (ZMod 2)))
      (h.isSemisimpleObject (swapPlane k)))

/-- There is a finite tensor category that is not semisimple over the field with two
elements, which is perfect. -/
theorem exists_not_isSemisimple :
    ∃ C : FinTensorCat.{0, 0, 1} (ZMod 2), ¬ IsSemisimple C.carrier :=
  ⟨repCyclicTwo (ZMod 2), not_isSemisimple_repCyclicTwo (ZMod 2)⟩

end NonSemisimple

section NotSelfDoubleDual

/-- The representations of the book algebra over the field with seven elements, as a finite
tensor category. -/
noncomputable def repBook : FinTensorCat.{0, 0, 1} Hopf.BookAlgebra.F :=
  have h : Nonempty (RigidCategory (Hopf.FDRep Hopf.BookAlgebra.F Hopf.BookAlgebra)) :=
    ⟨Hopf.FDRep.rigidCategory⟩
  { carrier := Hopf.FDRep Hopf.BookAlgebra.F Hopf.BookAlgebra
    isFiniteAbelian := Hopf.FDRep.isFiniteAbelian _ _
    tensor_bilinear := isRightExactBilinear_curriedTensor_of_rigid _ _ h
    rigid := h }

/-- Some finite tensor category has an object that no choice of duals makes isomorphic to its
double dual: twisting the identity bimodule category by the double dual changes it. -/
theorem exists_not_iso_doubleDual :
    ∃ (C : FinTensorCat.{0, 0, 1} Hopf.BookAlgebra.F) (X : C.carrier),
      ∀ (X' X'' : C.carrier), ExactPairing X X' → ExactPairing X' X'' → IsEmpty (X ≅ X'') :=
  ⟨repBook, Hopf.BookAlgebra.plane, Hopf.BookAlgebra.isEmpty_plane_iso_of_exactPairing⟩

end NotSelfDoubleDual

section Properties

variable {k : Type w} [Field k]

/-- The underlying category of a finite tensor category is abelian. -/
theorem exists_abelian (C : FinTensorCat.{w, v, u} k) :
    ∃ a : Abelian C.carrier, a.toPreadditive = C.preadditive :=
  C.isFiniteAbelian.abelian

/-- A finite tensor category is a multitensor category: locally finite, rigid, with a
tensor product that is bilinear on morphisms. -/
theorem isMultitensor (C : FinTensorCat.{w, v, u} k) : IsMultitensor k C.carrier where
  toIsLocallyFinite := C.isFiniteAbelian.toIsLocallyFinite
  rigid := C.rigid
  monoidalPreadditiveB := inferInstance
  monoidalLinear := inferInstance

/-- A multitensor category that is finite is a finite tensor category: right exactness of
the tensor product in each variable follows from rigidity. -/
def ofIsMultitensor (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] (h : IsMultitensor k C) (h' : IsFiniteAbelian k C) :
    FinTensorCat.{w, v, u} k where
  carrier := C
  isFiniteAbelian := h'
  tensor_bilinear :=
    letI := h.monoidalPreadditiveB
    letI := h.monoidalLinear
    isRightExactBilinear_curriedTensor_of_rigid k C h.rigid
  rigid := h.rigid

/-- The finite tensor category made from a finite multitensor category has the same
objects. -/
theorem ofIsMultitensor_carrier (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] (h : IsMultitensor k C) (h' : IsFiniteAbelian k C) :
    (ofIsMultitensor C h h').carrier = C :=
  rfl

/-- In a finite tensor category, tensoring on the left with an object preserves finite
colimits. -/
theorem preservesFiniteColimits_tensorLeft (C : FinTensorCat.{w, v, u} k) (X : C.carrier) :
    PreservesFiniteColimits (tensorLeft X) :=
  (C.tensor_bilinear.1 X).2.2

/-- In a finite tensor category, tensoring on the right with an object preserves finite
colimits. -/
theorem preservesFiniteColimits_tensorRight (C : FinTensorCat.{w, v, u} k) (X : C.carrier) :
    PreservesFiniteColimits (tensorRight X) :=
  (C.tensor_bilinear.2 X).2.2

/-- In a finite tensor category the tensor product of morphisms is additive in the second
variable. -/
theorem whiskerLeft_add (C : FinTensorCat.{w, v, u} k) (X : C.carrier) {Y Z : C.carrier}
    (f g : Y ⟶ Z) : X ◁ (f + g) = X ◁ f + X ◁ g :=
  MonoidalPreadditive.whiskerLeft_add f g

/-- In a finite tensor category the tensor product of morphisms is `k`-linear in the first
variable. -/
theorem smul_whiskerRight (C : FinTensorCat.{w, v, u} k) (a : k) {Y Z : C.carrier}
    (f : Y ⟶ Z) (X : C.carrier) : (a • f) ▷ X = a • f ▷ X :=
  MonoidalLinear.smul_whiskerRight a f X

/-- A finite tensor category has finitely many simple objects up to isomorphism. -/
theorem finite_simples (C : FinTensorCat.{w, v, u} k) :
    ∃ (n : ℕ) (S : Fin n → C.carrier),
      (∀ i, Simple (S i)) ∧ ∀ X : C.carrier, Simple X → ∃ i, Nonempty (X ≅ S i) :=
  C.isFiniteAbelian.finite_simples

/-- Every object of a finite tensor category has a right dual. -/
theorem nonempty_hasRightDual (C : FinTensorCat.{w, v, u} k) (X : C.carrier) :
    Nonempty (HasRightDual X) := by
  obtain ⟨h⟩ := C.rigid
  exact ⟨inferInstance⟩

/-- Every object of a finite tensor category has a left dual. -/
theorem nonempty_hasLeftDual (C : FinTensorCat.{w, v, u} k) (X : C.carrier) :
    Nonempty (HasLeftDual X) := by
  obtain ⟨h⟩ := C.rigid
  exact ⟨inferInstance⟩

/-- In a finite tensor category every nonzero object `X` receives, tensored with a suitable
object `Y`, a nonzero morphism from the unit object: the coevaluation of a right dual of
`X` is not zero, by the zigzag equation. -/
theorem exists_hom_unit_tensor_ne_zero (C : FinTensorCat.{w, v, u} k) (X : C.carrier)
    (hX : ¬ IsZero X) : ∃ (Y : C.carrier) (f : 𝟙_ C.carrier ⟶ X ⊗ Y), f ≠ 0 := by
  obtain ⟨_⟩ := C.rigid
  refine ⟨Xᘁ, η_ X Xᘁ, fun h0 => hX ?_⟩
  rw [IsZero.iff_id_eq_zero]
  have hz := ExactPairing.evaluation_coevaluation X Xᘁ
  rw [h0, MonoidalPreadditive.zero_whiskerRight, zero_comp] at hz
  calc 𝟙 X = (λ_ X).inv ≫ ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (ρ_ X).hom := by simp
    _ = 0 := by rw [← hz, zero_comp, comp_zero]

/-- Rigidity does not follow from the other conditions on a finite tensor category: the
finite-dimensional representations of the two-element monoid `{0, 1}` under multiplication
are a finite abelian linear category with a right exact bilinear tensor product, and they
carry no rigid structure. -/
theorem fdRep_zmod_two_finite_not_rigid (K : Type u) [Field K] :
    IsFiniteAbelian K (FDRep K (ZMod 2)) ∧
      IsRightExactBilinear K (curriedTensor (FDRep K (ZMod 2))) ∧
        ¬ Nonempty (RigidCategory (FDRep K (ZMod 2))) :=
  ⟨fdRep_zmod_two_isFiniteAbelian K, isRightExactBilinear_curriedTensor_fdRep K (ZMod 2),
    TensorCat.fdRep_zmod_two_not_rigid K⟩

/-- In the representations of the two-element monoid `{0, 1}` the conclusion of
`exists_hom_unit_tensor_ne_zero` fails for the line on which `0` acts by zero, a nonzero
object: every morphism from the unit object to its tensor product with any object is
zero. -/
theorem zeroActionLine_hom_unit_tensor_eq_zero (K : Type u) [Field K] :
    ¬ IsZero (zeroActionLine K) ∧
      ∀ (Y : FDRep K (ZMod 2)) (f : 𝟙_ (FDRep K (ZMod 2)) ⟶ zeroActionLine K ⊗ Y), f = 0 :=
  ⟨fun hz => zeroActionLine_id_ne_zero K (hz.eq_of_src _ _),
    fun _ f => eq_zero_of_hom_unit_tensor K (Or.inl (zeroActionLine_ρ_zero K)) f⟩

end Properties

section NonExamples

variable (K : Type w) [Field K]

/-- The finite-dimensional representations of the multiplicative monoid `{0, 1}` form a
finite linear monoidal category in which the line with zero action has no dual. It is not
a finite tensor category: no monoidal functor from it to a finite tensor category is an
equivalence. -/
theorem not_isEquivalence_of_fdRep_zmod_two (C : FinTensorCat.{w, w, w + 1} K)
    (F : FDRep K (ZMod 2) ⥤ C.carrier) [F.Monoidal] : ¬ F.IsEquivalence := by
  intro hF
  obtain ⟨hr⟩ := C.rigid
  have adj : F ⊣ F.inv := F.asEquivalence.toAdjunction
  exact fdRep_zmod_two_not_rigid K ⟨rigidCategoryOfEquivalence adj⟩

/-- The category of all vector spaces over `K`, of any dimension, does not embed in a
finite tensor category by a faithful linear functor: the morphisms from the line to a space
of infinite dimension form a space of infinite dimension. -/
theorem not_faithful_of_moduleCat (C : FinTensorCat.{w, w, w + 1} K)
    (G : ModuleCat.{w} K ⥤ C.carrier) [G.Additive] [G.Linear K] : ¬ G.Faithful := by
  intro hG
  have hfin := C.isFiniteAbelian.finite_hom (G.obj (ModuleCat.of K K))
    (G.obj (ModuleCat.of K (ULift.{w} ℕ →₀ K)))
  have hinj : Function.Injective (G.mapLinearMap K (X := ModuleCat.of K K)
      (Y := ModuleCat.of K (ULift.{w} ℕ →₀ K))) := G.map_injective
  exact not_finite_hom_moduleCat K (Module.Finite.of_injective _ hinj)

end NonExamples

section Pair

variable (k : Type w) [Field k]

/-- Pairs of finite-dimensional vector spaces, with the componentwise tensor product, as a
finite tensor category. Its unit object is the pair `(k, k)`. -/
noncomputable def pairVect : FinTensorCat.{w, w, w + 1} k where
  carrier := Discrete WalkingPair ⥤ FGModuleCat.{w} k
  isFiniteAbelian :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := pairFGModuleCat_finite_hom
      hasFiniteLength :=
        pairFGModuleCat_induction_simple_extension HasFiniteLength.zero HasFiniteLength.step
      enoughProjectives := pairFGModuleCat_enoughProjectives
      finite_simples := pairFGModuleCat_finite_simples }
  tensor_bilinear :=
    haveI := functorCategory_monoidalPreadditive (C := FGModuleCat.{w} k) (Discrete WalkingPair)
    haveI := functorCategory_monoidalLinear (C := FGModuleCat.{w} k) k (Discrete WalkingPair)
    isRightExactBilinear_curriedTensor_of_rigid k _ pairFGModuleCat_nonempty_rigidCategory
  rigid := pairFGModuleCat_nonempty_rigidCategory

/-- The unit object of a finite tensor category need not be simple: that of the pairs of
finite-dimensional vector spaces is not. -/
theorem not_simple_unit_pairVect : ¬ Simple (𝟙_ (pairVect k).carrier) :=
  pairFGModuleCat_not_simple_unit

/-- Some finite tensor category over every field has a unit object that is not simple: unlike
a tensor category in the sense of Etingof, Gelaki, Nikshych and Ostrik, a finite tensor
category in the sense of Douglas, Schommer-Pries and Snyder may be decomposable. -/
theorem exists_not_simple_unit :
    ∃ C : FinTensorCat.{w, w, w + 1} k, ¬ Simple (𝟙_ C.carrier) :=
  ⟨pairVect k, not_simple_unit_pairVect k⟩

/-- The endomorphisms of the unit object of a finite tensor category need not all be
scalars: for the pairs of finite-dimensional vector spaces they are not. -/
theorem not_surjective_algebraMap_unit_pairVect :
    ¬ Function.Surjective (algebraMap k (End (𝟙_ (pairVect k).carrier))) :=
  pairFGModuleCat_unit_end_not_surjective

end Pair

section Exact

variable {k : Type w} [Field k]

/-- In a finite tensor category, tensoring on the left with an object preserves finite
limits: with right exactness, the tensor product is exact in the second variable. -/
theorem preservesFiniteLimits_tensorLeft (C : FinTensorCat.{w, v, u} k) (X : C.carrier) :
    PreservesFiniteLimits (tensorLeft X) := by
  obtain ⟨h⟩ := C.rigid
  have := (tensorLeftAdjunction X Xᘁ).rightAdjoint_preservesLimits
  infer_instance

/-- In a finite tensor category, tensoring on the right with an object preserves finite
limits: with right exactness, the tensor product is exact in the first variable. -/
theorem preservesFiniteLimits_tensorRight (C : FinTensorCat.{w, v, u} k) (X : C.carrier) :
    PreservesFiniteLimits (tensorRight X) := by
  obtain ⟨h⟩ := C.rigid
  have := (tensorRightAdjunction (ᘁX) X).rightAdjoint_preservesLimits
  infer_instance

/-- In a finite tensor category the tensor product of a projective object with any object
on its right is projective. -/
theorem projective_tensorObj_of_left (C : FinTensorCat.{w, v, u} k) {p : C.carrier}
    (hp : Projective p) (m : C.carrier) : Projective (p ⊗ m) := by
  obtain ⟨h⟩ := C.rigid
  have : (tensorRight mᘁ).PreservesEpimorphisms :=
    (tensorRight mᘁ).preservesEpimorphisms_of_adjunction (tensorRightAdjunction mᘁ mᘁᘁ)
  exact (tensorRightAdjunction m mᘁ).map_projective p hp

/-- In a finite tensor category the tensor product of any object with a projective object
on its right is projective. -/
theorem projective_tensorObj_of_right (C : FinTensorCat.{w, v, u} k) (m : C.carrier)
    {p : C.carrier} (hp : Projective p) : Projective (m ⊗ p) := by
  obtain ⟨h⟩ := C.rigid
  have : (tensorLeft (ᘁm)).PreservesEpimorphisms :=
    (tensorLeft (ᘁm)).preservesEpimorphisms_of_adjunction (tensorLeftAdjunction (ᘁᘁm) (ᘁm))
  exact (tensorLeftAdjunction (ᘁm) m).map_projective p hp

end Exact

end FinTensorCat

namespace FinBimodCat

variable {k : Type w} [Field k]

/-- The identity bimodule category of `C` has the objects of `C`. -/
theorem regular_carrier (C : FinTensorCat.{w, v, u} k) : (regular C).carrier = C.carrier :=
  rfl

/-- The left action on the identity bimodule category is the tensor product. -/
theorem regular_actionObj_left (C : FinTensorCat.{w, v, u} k) (c : C.carrier)
    (m : (regular C).carrier) : c ⊙ₗ m = (c ⊗ (m : C.carrier) : C.carrier) :=
  rfl

/-- The right action on the identity bimodule category is the tensor product. -/
theorem regular_actionObj_right (C : FinTensorCat.{w, v, u} k) (m : (regular C).carrier)
    (c : C.carrier) : m ⊙ᵣ c = ((m : C.carrier) ⊗ c : C.carrier) :=
  rfl

/-- The middle associator of the identity bimodule category is the associator of `C`. -/
theorem regular_middleAssocIso (C : FinTensorCat.{w, v, u} k) (c : C.carrier)
    (m : (regular C).carrier) (d : C.carrier) :
    BimoduleCategory.middleAssocIso c m d = α_ c (m : C.carrier) d :=
  rfl

/-- The unit object acts on the identity bimodule category from the left by the unitor of `C`
itself, with no scalar or other automorphism inserted. -/
theorem regular_actionUnitIso_left (C : FinTensorCat.{w, v, u} k) (m : (regular C).carrier) :
    (MonoidalLeftActionStruct.actionUnitIso (C := C.carrier) m).hom =
      (λ_ (show C.carrier from m)).hom :=
  rfl

/-- The unit object acts from the right by the right unitor of `C` itself. -/
theorem regular_actionUnitIso_right (C : FinTensorCat.{w, v, u} k) (m : (regular C).carrier) :
    (MonoidalRightActionStruct.actionUnitIso (C := C.carrier) m).hom =
      (ρ_ (show C.carrier from m)).hom :=
  rfl

/-- Both actions are associative by the associator of `C` itself. -/
theorem regular_actionAssocIso (C : FinTensorCat.{w, v, u} k) (c c' : C.carrier)
    (m : (regular C).carrier) :
    (MonoidalLeftActionStruct.actionAssocIso c c' m).hom =
        (α_ c c' (show C.carrier from m)).hom ∧
      (MonoidalRightActionStruct.actionAssocIso m c c').hom =
        (α_ (show C.carrier from m) c c').inv :=
  ⟨rfl, rfl⟩

/-- Over a perfect field the example of vector spaces is an identity bimodule category of a
separable tensor category: its category is semisimple, and so is the Drinfeld centre of the tensor
category whose objects it has. -/
theorem regular_vect_isSeparable (k : Type w) [Field k] [PerfectField k] :
    IsSeparable k (FinTensorCat.vect k).carrier ∧
      IsSemisimple (regular (FinTensorCat.vect k)).carrier :=
  ⟨FinTensorCat.isSeparable_vect, fgModuleCat_isSemisimple⟩

/-- The underlying category of a finite bimodule category is abelian. -/
theorem exists_abelian {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D) :
    ∃ a : Abelian M.carrier, a.toPreadditive = M.preadditive :=
  M.isFiniteAbelian.abelian

/-- Acting on the left with a fixed object preserves finite colimits. -/
theorem preservesFiniteColimits_actionLeft {C D : FinTensorCat.{w, v, u} k}
    (M : FinBimodCat k C D) (c : C.carrier) :
    PreservesFiniteColimits ((MonoidalLeftAction.curriedAction C.carrier M.carrier).obj c) :=
  (M.leftAction_bilinear.1 c).2.2

/-- Acting on the right with a fixed object preserves finite colimits. -/
theorem preservesFiniteColimits_actionRight {C D : FinTensorCat.{w, v, u} k}
    (M : FinBimodCat k C D) (d : D.carrier) :
    PreservesFiniteColimits ((MonoidalRightAction.curriedAction D.carrier M.carrier).obj d) :=
  (M.rightAction_bilinear.1 d).2.2

/-- A zero object of `C` acts by zero on a finite bimodule category from `C` to `D`: the
left action is additive in the acting object as well. -/
theorem isZero_actionLeft_of_isZero {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)
    {c : C.carrier} (hc : IsZero c) (m : M.carrier) : IsZero (c ⊙ₗ m) := by
  have := (M.leftAction_bilinear.2 m).1
  exact ((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m).map_isZero hc

/-- A zero object of `D` acts by zero on a finite bimodule category from `C` to `D`: the
right action is additive in the acting object as well. -/
theorem isZero_actionRight_of_isZero {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)
    (m : M.carrier) {d : D.carrier} (hd : IsZero d) : IsZero (m ⊙ᵣ d) := by
  have := (M.rightAction_bilinear.2 m).1
  exact ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj m).map_isZero hd

/-- The identity bimodule category of finite-dimensional vector spaces: a finite bimodule
category whose underlying category is semisimple. -/
theorem regular_fgModuleCat_isSemisimple (k : Type w) [Field k] :
    IsSemisimple (regular (FinTensorCat.fgModuleCat k)).carrier :=
  fgModuleCat_isSemisimple

section Modules

variable (k : Type w) [Field k] (A : Type w) [Ring A] [Algebra k A] [Module.Finite k A]

/-- The finitely generated modules over a finite-dimensional algebra `A`, as a finite
bimodule category from finite-dimensional vector spaces to themselves: a vector space `V`
acts on a module `M` from either side by `M ⊗[k] V`. -/
noncomputable def fgModuleCat :
    FinBimodCat k (FinTensorCat.fgModuleCat k) (FinTensorCat.fgModuleCat k) where
  carrier := FGModuleCat.{w} A
  leftAction := FiniteModules.vectLeftAction k A
  rightAction := FiniteModules.vectRightAction k A
  bimodule := FiniteModules.vectBimoduleCategory k A
  isFiniteAbelian := FiniteModules.isFiniteAbelian k A
  leftAction_bilinear := FiniteModules.isRightExactBilinear_vectLeftAction k A
  rightAction_bilinear := FiniteModules.isRightExactBilinear_vectRightAction k A

/-- The objects of the bimodule category of modules are the finitely generated modules. -/
theorem fgModuleCat_carrier : (fgModuleCat k A).carrier = FGModuleCat.{w} A :=
  rfl

/-- A finite bimodule category need not be semisimple: the modules over the dual numbers
`k[ε]`, as a bimodule category over vector spaces, are not. -/
theorem not_isSemisimple_fgModuleCat_dualNumber :
    haveI := FiniteModules.finite_dualNumber k
    ¬ IsSemisimple (fgModuleCat k (DualNumber k)).carrier :=
  FiniteModules.not_isSemisimple_dualNumber k

end Modules

section Bilinear

variable {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)

/-- Acting on the right by a zero morphism of `D` gives a zero morphism. -/
theorem actionHomRight_zero (m : M.carrier) (d d' : D.carrier) :
    m ⊴ᵣ (0 : d ⟶ d') = 0 :=
  have := (M.rightAction_bilinear.2 m).1
  ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj m).map_zero d d'

/-- Acting on the left by a zero morphism of `C` gives a zero morphism. -/
theorem actionHomLeft_zero (c c' : C.carrier) (m : M.carrier) :
    (0 : c ⟶ c') ⊵ₗ m = 0 :=
  have := (M.leftAction_bilinear.2 m).1
  ((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m).map_zero c c'

/-- The right action is additive in the acting variable. -/
theorem actionHomRight_add (m : M.carrier) {d d' : D.carrier} (f g : d ⟶ d') :
    m ⊴ᵣ (f + g) = m ⊴ᵣ f + m ⊴ᵣ g :=
  haveI := (M.rightAction_bilinear.2 m).1
  ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj m).map_add

/-- The left action is `k`-linear in the acting variable. -/
theorem actionHomLeft_smul (a : k) {c c' : C.carrier} (f : c ⟶ c') (m : M.carrier) :
    (a • f) ⊵ₗ m = a • f ⊵ₗ m :=
  haveI := (M.leftAction_bilinear.2 m).1
  haveI := (M.leftAction_bilinear.2 m).2.1
  ((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m).map_smul a f

/-- If the zero endomorphism of an object `d` of `D` acts on `m` as an isomorphism, then
`m ⊙ᵣ d` is a zero object. In particular a nonzero category on which every morphism of `D`
acts as an identity is not a finite bimodule category. -/
theorem isZero_of_isIso_actionHomRight_zero (m : M.carrier) (d : D.carrier)
    (h : IsIso (m ⊴ᵣ (0 : d ⟶ d))) : IsZero (m ⊙ᵣ d) := by
  rw [actionHomRight_zero] at h
  have h1 : (0 : m ⊙ᵣ d ⟶ m ⊙ᵣ d) ≫ inv (0 : m ⊙ᵣ d ⟶ m ⊙ᵣ d) = 𝟙 _ := IsIso.hom_inv_id _
  rw [zero_comp] at h1
  exact (IsZero.iff_id_eq_zero _).mpr h1.symm

/-- Acting on the left with an object of `C` preserves finite limits: with right exactness,
the action is exact in the variable of the bimodule category. -/
theorem preservesFiniteLimits_actionLeft (c : C.carrier) :
    PreservesFiniteLimits ((MonoidalLeftAction.curriedAction C.carrier M.carrier).obj c) := by
  obtain ⟨h⟩ := C.rigid
  exact _root_.TensorCat.preservesFiniteLimits_actionLeft M.carrier c

/-- Acting on an object of a finite bimodule category with a monomorphism of `C` gives a
monomorphism. Of the left action only right exactness in the acting object is asked; the
rest follows from the duals in `C`: morphisms `n ⟶ c ⊙ₗ m` are morphisms `cᘁ ⊙ₗ n ⟶ m`, and
the dual of a monomorphism is an epimorphism. -/
theorem mono_actionHomLeft {c c' : C.carrier} (f : c ⟶ c') (hf : Mono f) (m : M.carrier) :
    Mono (f ⊵ₗ m) := by
  obtain ⟨h⟩ := C.rigid
  have h1 : ∀ z : C.carrier, Mono (f ▷ z) := fun z => by
    have := (tensorRightAdjunction (ᘁz) z).rightAdjoint_preservesLimits
    have : (tensorRight z).PreservesMonomorphisms :=
      preservesMonomorphisms_of_preservesLimitsOfShape (tensorRight z)
    exact inferInstanceAs (Mono ((tensorRight z).map f))
  have h2 : Epi (fᘁ) := epi_rightAdjointMate f h1
  refine mono_actionHomLeft_of_epi_rightAdjointMate f (fun n => ?_) m
  have := (M.leftAction_bilinear.2 n).2.2
  exact inferInstanceAs
    (Epi (((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj n).map (fᘁ)))

/-- For each object `m` of a finite bimodule category the functor `c ↦ c ⊙ₗ m`, which is
right exact by definition, preserves finite limits: the left action is exact in the acting
object as well. With `preservesFiniteLimits_actionLeft` this is the exactness of the action
in each variable. -/
theorem preservesFiniteLimits_actionLeft_flip (m : M.carrier) :
    PreservesFiniteLimits
      ((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m) := by
  have := (M.leftAction_bilinear.2 m).1
  have := (M.leftAction_bilinear.2 m).2.2
  have : ((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj
      m).PreservesMonomorphisms :=
    ⟨fun f hf => M.mono_actionHomLeft f hf m⟩
  exact preservesFiniteLimits_of_preservesMonomorphisms C.isFiniteAbelian.abelian
    M.isFiniteAbelian.abelian _

/-- Acting on the right of an object of a finite bimodule category with a monomorphism of
`D` gives a monomorphism: the right action, of which only right exactness in the acting
object is asked, is a left action of the monoidal opposite of `D`, which is rigid. -/
theorem mono_actionHomRight (m : M.carrier) {d d' : D.carrier} (f : d ⟶ d') (hf : Mono f) :
    Mono (m ⊴ᵣ f) := by
  obtain ⟨h⟩ := D.rigid
  refine mono_actionHomRight_of_epi f (fun z => ?_) (fun n _ _ g hg => ?_) m
  · have := (tensorLeftAdjunction z zᘁ).rightAdjoint_preservesLimits
    have : (tensorLeft z).PreservesMonomorphisms :=
      preservesMonomorphisms_of_preservesLimitsOfShape (tensorLeft z)
    exact inferInstanceAs (Mono ((tensorLeft z).map f))
  · have := (M.rightAction_bilinear.2 n).2.2
    exact inferInstanceAs
      (Epi (((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj n).map g))

/-- For each object `m` of a finite bimodule category the functor `d ↦ m ⊙ᵣ d`, which is
right exact by definition, preserves finite limits: the right action is exact in the acting
object as well. -/
theorem preservesFiniteLimits_actionRight_flip (m : M.carrier) :
    PreservesFiniteLimits
      ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj m) := by
  have := (M.rightAction_bilinear.2 m).1
  have := (M.rightAction_bilinear.2 m).2.2
  have : ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj
      m).PreservesMonomorphisms :=
    ⟨fun f hf => M.mono_actionHomRight m f hf⟩
  exact preservesFiniteLimits_of_preservesMonomorphisms D.isFiniteAbelian.abelian
    M.isFiniteAbelian.abelian _

end Bilinear

section NonExample

/-- The category of all vector spaces over `k`, of any dimension, does not embed in a
finite bimodule category by a faithful linear functor. -/
theorem not_faithful_of_moduleCat {C D : FinTensorCat.{w, w, w + 1} k}
    (M : FinBimodCat k C D) (G : ModuleCat.{w} k ⥤ M.carrier) [G.Additive] [G.Linear k] :
    ¬ G.Faithful := by
  intro hG
  have hfin := M.isFiniteAbelian.finite_hom (G.obj (ModuleCat.of k k))
    (G.obj (ModuleCat.of k (ULift.{w} ℕ →₀ k)))
  have hinj : Function.Injective (G.mapLinearMap k (X := ModuleCat.of k k)
      (Y := ModuleCat.of k (ULift.{w} ℕ →₀ k))) := G.map_injective
  exact not_finite_hom_moduleCat k (Module.Finite.of_injective _ hinj)

end NonExample

section Regular

/-- A finite tensor category is exact as a left module category over itself: in its
identity bimodule category, acting on the left with a projective object gives a projective
object. -/
theorem projective_regular_actionLeft (C : FinTensorCat.{w, v, u} k) {p : C.carrier}
    (hp : Projective p) (m : (regular C).carrier) : Projective (p ⊙ₗ m) :=
  FinTensorCat.projective_tensorObj_of_left C hp m

/-- A finite tensor category is exact as a right module category over itself: in its
identity bimodule category, acting on the right with a projective object gives a projective
object. -/
theorem projective_regular_actionRight (C : FinTensorCat.{w, v, u} k)
    (m : (regular C).carrier) {p : C.carrier} (hp : Projective p) : Projective (m ⊙ᵣ p) :=
  FinTensorCat.projective_tensorObj_of_right C m hp


/-- Acting on the unit object from the left identifies `C` with its identity bimodule category. -/
theorem regular_actionLeft_unit_isEquivalence (C : FinTensorCat.{w, v, u} k) :
    ((MonoidalLeftAction.curriedAction C.carrier (regular C).carrier).flip.obj
      (𝟙_ C.carrier)).IsEquivalence :=
  have h : (tensorRight (𝟙_ C.carrier)).IsEquivalence :=
    Functor.isEquivalence_of_iso (F := 𝟭 C.carrier) (rightUnitorNatIso C.carrier).symm
  h

/-- Acting on the unit object from the right identifies `C` with its identity bimodule category. -/
theorem regular_actionRight_unit_isEquivalence (C : FinTensorCat.{w, v, u} k) :
    ((MonoidalRightAction.curriedAction C.carrier (regular C).carrier).flip.obj
      (𝟙_ C.carrier)).IsEquivalence :=
  have h : (tensorLeft (𝟙_ C.carrier)).IsEquivalence :=
    Functor.isEquivalence_of_iso (F := 𝟭 C.carrier) (leftUnitorNatIso C.carrier).symm
  h

/-- The identity bimodule category has an object on which each action is an equivalence from the
acting category. -/
theorem regular_exists_free_generator (C : FinTensorCat.{w, v, u} k) :
    ∃ m : (regular C).carrier,
      ((MonoidalLeftAction.curriedAction C.carrier (regular C).carrier).flip.obj m).IsEquivalence ∧
        ((MonoidalRightAction.curriedAction C.carrier (regular C).carrier).flip.obj
          m).IsEquivalence :=
  ⟨𝟙_ C.carrier, regular_actionLeft_unit_isEquivalence C, regular_actionRight_unit_isEquivalence C⟩

/-- The identity bimodule category is free on the unit object as a left module category: a
functor of left module categories out of it is acting on its value at the unit. -/
theorem regular_leftLinear_iso {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)
    (F : (regular C).carrier ⥤ M.carrier) [F.LeftLinear C.carrier] :
    Nonempty (F ≅ (MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj
      (F.obj (𝟙_ C.carrier))) := by
  let G : C.carrier ⥤ M.carrier := F
  let e : ∀ c : C.carrier, G.obj c ≅ c ⊙ₗ G.obj (𝟙_ C.carrier) := fun c =>
    G.mapIso (ρ_ c).symm ≪≫
      (Functor.LeftLinear.μₗIso F c (show (regular C).carrier from 𝟙_ C.carrier)).symm
  have h : ∀ {c c' : C.carrier} (f : c ⟶ c'),
      G.map f ≫ (e c').hom = (e c).hom ≫
        MonoidalLeftActionStruct.actionHomLeft f (G.obj (𝟙_ C.carrier)) := by
    intro c c' f
    have h₂ : G.map (f ▷ 𝟙_ C.carrier) ≫
          Functor.OplaxLeftLinear.δₗ F c' (show (regular C).carrier from 𝟙_ C.carrier) =
        Functor.OplaxLeftLinear.δₗ F c (show (regular C).carrier from 𝟙_ C.carrier) ≫
          MonoidalLeftActionStruct.actionHomLeft f (G.obj (𝟙_ C.carrier)) :=
      Functor.OplaxLeftLinear.δₗ_naturality_left F f
        (show (regular C).carrier from 𝟙_ C.carrier)
    change G.map f ≫ G.map (ρ_ c').inv ≫ _ = (G.map (ρ_ c).inv ≫ _) ≫ _
    rw [← G.map_comp_assoc, rightUnitor_inv_naturality, G.map_comp_assoc, Category.assoc]
    exact congrArg (G.map (ρ_ c).inv ≫ ·) h₂
  exact ⟨NatIso.ofComponents (fun c => e c) fun f => h f⟩

/-- A morphism of left module functors out of the identity bimodule category is determined by
its component at the unit object. -/
theorem regular_leftLinear_hom_ext {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)
    {F G : (regular C).carrier ⥤ M.carrier} [F.LeftLinear C.carrier] [G.LeftLinear C.carrier]
    (η θ : F ⟶ G)
    (hη : ∀ (c : C.carrier) (m : (regular C).carrier),
      Functor.OplaxLeftLinear.δₗ F c m ≫ c ⊴ₗ η.app m =
        η.app (c ⊙ₗ m) ≫ Functor.OplaxLeftLinear.δₗ G c m)
    (hθ : ∀ (c : C.carrier) (m : (regular C).carrier),
      Functor.OplaxLeftLinear.δₗ F c m ≫ c ⊴ₗ θ.app m =
        θ.app (c ⊙ₗ m) ≫ Functor.OplaxLeftLinear.δₗ G c m)
    (h : η.app (𝟙_ C.carrier) = θ.app (𝟙_ C.carrier)) : η = θ := by
  ext c
  let x : C.carrier := c
  let one : (regular C).carrier := 𝟙_ C.carrier
  have h₁ : η.app (x ⊙ₗ one) ≫ Functor.OplaxLeftLinear.δₗ G x one =
      θ.app (x ⊙ₗ one) ≫ Functor.OplaxLeftLinear.δₗ G x one :=
    (hη x one).symm.trans
      ((congrArg (fun g => Functor.OplaxLeftLinear.δₗ F x one ≫ x ⊴ₗ g) h).trans (hθ x one))
  have h₂ : η.app (x ⊙ₗ one) = θ.app (x ⊙ₗ one) :=
    (cancel_mono (Functor.LeftLinear.μₗIso G x one).inv).1 h₁
  have ρ : x ⊗ 𝟙_ C.carrier ≅ x := ρ_ x
  let r : x ⊙ₗ one ≅ c := ρ
  rw [← cancel_epi (F.mapIso r).hom]
  exact ((η.naturality r.hom).trans (congrArg (· ≫ _) h₂)).trans (θ.naturality r.hom).symm

/-- Every object is the value at the unit of the functor that it defines by the action. -/
theorem regular_value_at_unit {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)
    (m : M.carrier) :
    Nonempty (((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m).obj
      (𝟙_ C.carrier) ≅ m) :=
  ⟨λₗ m⟩

/-- The identity bimodule category is free on the unit object also for existence: acting on any
object of a bimodule category is a functor of left module categories out of it. -/
theorem regular_exists_leftLinear {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)
    (m : M.carrier) :
    ∃ F : (regular C).carrier ⥤ M.carrier, Nonempty (F.LeftLinear C.carrier) ∧
      Nonempty (F.obj (𝟙_ C.carrier) ≅ m) := by
  refine ⟨(MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m, ⟨?_⟩, ⟨λₗ m⟩⟩
  let A : C.carrier ⥤ M.carrier :=
    (MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m
  change A.LeftLinear C.carrier
  exact
    { μₗ := fun c x => (αₗ c x m).inv
      δₗ := fun c x => (αₗ c x m).hom
      μₗ_naturality_left := fun f x => by simp [A, MonoidalLeftAction.curriedAction]
      μₗ_naturality_right := fun c _ _ f => by simp [A, MonoidalLeftAction.curriedAction]
      μₗ_associativity := fun c c' x => by
        simp [A, MonoidalLeftAction.curriedAction]
        rw [Iso.inv_comp_eq,
          ← cancel_mono ((αₗ c (c' ⊗ x) m).hom ≫ c ⊴ₗ (αₗ c' x m).hom)]
        simp
      μₗ_unitality := fun x => by simp [A, MonoidalLeftAction.curriedAction]
      δₗ_naturality_left := fun f x => by simp [A, MonoidalLeftAction.curriedAction]
      δₗ_naturality_right := fun c _ _ f => by simp [A, MonoidalLeftAction.curriedAction]
      δₗ_associativity := fun c c' x => by simp [A, MonoidalLeftAction.curriedAction]
      δₗ_unitality_inv := fun x => by
        simp [A, MonoidalLeftAction.curriedAction]
        rw [← cancel_mono (λₗ (x ⊙ₗ m)).hom, Iso.inv_hom_id, Category.assoc,
          ← MonoidalLeftAction.leftUnitor_actionHom, ← MonoidalLeftAction.comp_actionHomLeft,
          Iso.inv_hom_id, MonoidalLeftAction.id_actionHomLeft]
      μₗ_comp_δₗ := fun c x => by simp [A, MonoidalLeftAction.curriedAction]
      δₗ_comp_μₗ := fun c x => by simp [A, MonoidalLeftAction.curriedAction] }

/-- The identity bimodule category is not twisted by a functor: on the unit object the two actions
agree by isomorphisms that are natural and turn a product into the composite through the middle
associator. -/
theorem regular_untwisted (C : FinTensorCat.{w, v, u} k) :
    ∃ e : ∀ c : C.carrier, c ⊙ₗ (show (regular C).carrier from 𝟙_ C.carrier) ≅
        (show (regular C).carrier from 𝟙_ C.carrier) ⊙ᵣ c,
      (∀ {c c' : C.carrier} (f : c ⟶ c'),
        MonoidalLeftActionStruct.actionHomLeft f (show (regular C).carrier from 𝟙_ C.carrier) ≫
            (e c').hom =
          (e c).hom ≫
            MonoidalRightActionStruct.actionHomRight
              (show (regular C).carrier from 𝟙_ C.carrier) f) ∧
      ∀ c d : C.carrier,
        (e (c ⊗ d)).hom ≫ (αᵣ (show (regular C).carrier from 𝟙_ C.carrier) c d).hom =
          (αₗ c d (show (regular C).carrier from 𝟙_ C.carrier)).hom ≫ c ⊴ₗ (e d).hom ≫
            (BimoduleCategory.middleAssocIso c
              (show (regular C).carrier from 𝟙_ C.carrier) d).inv ≫ (e c).hom ⊵ᵣ d := by
  let ρ : ∀ c : C.carrier, c ⊗ 𝟙_ C.carrier ≅ 𝟙_ C.carrier ⊗ c := fun c => ρ_ c ≪≫ (λ_ c).symm
  refine ⟨ρ, fun {c c'} f => ?_, fun c d => ?_⟩
  · change f ▷ 𝟙_ C.carrier ≫ (ρ_ c').hom ≫ (λ_ c').inv =
      ((ρ_ c).hom ≫ (λ_ c).inv) ≫ 𝟙_ C.carrier ◁ f
    simp
  · change ((ρ_ (c ⊗ d)).hom ≫ (λ_ (c ⊗ d)).inv) ≫ (α_ (𝟙_ C.carrier) c d).inv =
      (α_ c d (𝟙_ C.carrier)).hom ≫ c ◁ ((ρ_ d).hom ≫ (λ_ d).inv) ≫
        (α_ c (𝟙_ C.carrier) d).inv ≫ ((ρ_ c).hom ≫ (λ_ c).inv) ▷ d
    monoidal

/-- The identity bimodule category is a left unit for composition: acting from the left exhibits
any finite bimodule category as the relative Deligne tensor product of the identity bimodule
category with it, and the unit object is sent to the identity functor. -/
theorem regular_leftUnit_composite {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D) :
    ∃ B : BalancedFunctor k C.carrier (regular C).carrier M.carrier M.carrier,
      IsRelativeDeligneProduct k B ∧
        Nonempty (B.functor.obj (show (regular C).carrier from 𝟙_ C.carrier) ≅ 𝟭 M.carrier) :=
  ⟨BalancedFunctor.ofLeftAction k C.carrier M.carrier M.leftAction_bilinear,
    isRelativeDeligneProduct_ofLeftAction M.leftAction_bilinear M.isFiniteAbelian.abelian,
    ⟨MonoidalLeftAction.actionUnitNatIso C.carrier M.carrier⟩⟩

/-- The identity bimodule category is a right unit for composition. -/
theorem regular_rightUnit_composite {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D) :
    ∃ B : BalancedFunctor k D.carrier M.carrier (regular D).carrier M.carrier,
      IsRelativeDeligneProduct k B ∧
        Nonempty (B.functor.flip.obj (show (regular D).carrier from 𝟙_ D.carrier) ≅
          𝟭 M.carrier) :=
  ⟨BalancedFunctor.ofRightAction k D.carrier M.carrier M.rightAction_bilinear,
    isRelativeDeligneProduct_ofRightAction M.rightAction_bilinear M.isFiniteAbelian.abelian,
    ⟨MonoidalRightAction.actionUnitNatIso D.carrier M.carrier⟩⟩

/-- On the unit object the two actions of the identity bimodule category agree, object by
object. -/
theorem regular_actions_agree_on_unit (C : FinTensorCat.{w, v, u} k) (c : C.carrier) :
    Nonempty (c ⊙ₗ (show (regular C).carrier from 𝟙_ C.carrier) ≅
      (show (regular C).carrier from 𝟙_ C.carrier) ⊙ᵣ c) :=
  let ⟨e, _⟩ := regular_untwisted C
  ⟨e c⟩

/-- The endomorphisms of the left module category underlying the identity bimodule category
separate the morphisms of `C`: a morphism that acts by zero on every object is zero. -/
theorem regular_actionLeft_faithful (C : FinTensorCat.{w, v, u} k) {c c' : C.carrier}
    (f g : c ⟶ c') (h : ∀ m : (regular C).carrier, f ⊵ₗ m = g ⊵ₗ m) : f = g := by
  have := regular_actionLeft_unit_isEquivalence C
  exact ((MonoidalLeftAction.curriedAction C.carrier (regular C).carrier).flip.obj
    (𝟙_ C.carrier)).map_injective (h _)

end Regular

end FinBimodCat

namespace FinTensorCat

section Finite

variable {k : Type w} [Field k]

/-- Proposition 2.2.3 for finite tensor categories: the underlying linear category is
equivalent to the finitely generated modules over some finite-dimensional algebra, by a
linear functor. -/
theorem exists_equivalence_fgModuleCat (C : FinTensorCat.{w, v, u} k) :
    ∃ (A : Type v) (_ : Ring A) (_ : Algebra k A) (_ : Module.Finite k A)
      (e : C.carrier ≌ FGModuleCat.{v} A), e.functor.Additive ∧ e.functor.Linear k :=
  IsFiniteAbelian.exists_equivalence_fgModuleCat k C.carrier

/-- The converse half of Proposition 2.2.3: a linear category that is linearly equivalent to
the finitely generated modules over a finite-dimensional algebra is finite. -/
theorem isFiniteAbelian_of_equivalence_fgModuleCat (K : Type v) [Field K] (A : Type v) [Ring A]
    [Algebra K A] [Module.Finite K A] (L : Type u) [Category.{v} L] [Preadditive L] [Linear K L]
    (e : L ≌ FGModuleCat.{v} A) [e.functor.Additive] [e.functor.Linear K] :
    IsFiniteAbelian K L :=
  (isFiniteAbelian_congr K e).2 (FiniteModules.isFiniteAbelian K A)

/-- In a finite linear category any family of pairwise non-isomorphic simple objects has
finitely many members. -/
theorem finite_of_pairwise_not_iso_of_isFiniteAbelian {L : Type u} [Category.{v} L]
    [Preadditive L] [Linear k L] (h : IsFiniteAbelian k L) {ι : Type} (X : ι → L)
    (hX : ∀ a, Simple (X a)) (hinj : ∀ a b, Nonempty (X a ≅ X b) → a = b) : Finite ι := by
  obtain ⟨n, S, -, hS⟩ := h.finite_simples
  choose f hf using fun a => hS (X a) (hX a)
  refine Finite.of_injective f fun a b hab => hinj a b ?_
  obtain ⟨ea⟩ := hf a
  obtain ⟨eb⟩ := hf b
  rw [hab] at ea
  exact ⟨ea ≪≫ eb.symm⟩

/-- In a finite tensor category any family of pairwise non-isomorphic simple objects has
finitely many members. -/
theorem finite_of_pairwise_not_iso (C : FinTensorCat.{w, v, u} k) {ι : Type} (L : ι → C.carrier)
    (hL : ∀ a, Simple (L a)) (hinj : ∀ a b, Nonempty (L a ≅ L b) → a = b) : Finite ι :=
  finite_of_pairwise_not_iso_of_isFiniteAbelian C.isFiniteAbelian L hL hinj

/-- Vector spaces graded by an infinite group form a locally finite rigid linear monoidal
category, with infinitely many classes of simple objects: no linear equivalence relates
them to a finite tensor category. -/
theorem isTensor_vecG_and_not_isEquivalence (K : Type) [Field K] (G : Type) [Group G]
    [Infinite G] (C : FinTensorCat.{0, 0, 1} K)
    (F : VecG K (1 : groupCohomology.mulCocycles₃ G Kˣ) ⥤ C.carrier)
    [F.Additive] :
    IsTensor K (VecG K (1 : groupCohomology.mulCocycles₃ G Kˣ)) ∧ ¬ F.IsEquivalence := by
  refine ⟨VecG.isTensor, fun hF => ?_⟩
  have hfin : Finite G := finite_of_pairwise_not_iso C (fun g => F.obj (VecG.single K _ g))
    (fun g => simple_obj F _) (fun g h ⟨e⟩ => VecG.single_iso_iff.1 ⟨F.preimageIso e⟩)
  exact not_finite G

end Finite

section Endofunctors

variable {k : Type v} [Field k]

/-- Examples 2.2.5 and 2.2.11: for a finite semisimple module category over a finite tensor
category the module endofunctors, tensored by composition, form a rigid category, whose
duals are given by adjoints. For the action of vector spaces these are all right exact
linear endofunctors. -/
theorem nonempty_rigidCategory_moduleEnd {C D : FinTensorCat.{v, v, u} k}
    (M : FinBimodCat.{v, v, u} k C D) (hM : IsSemisimple M.carrier) :
    Nonempty (RigidCategory (ModuleEnd k C.carrier M.carrier)) := by
  obtain ⟨_⟩ := C.rigid
  have := M.isFiniteAbelian
  exact ModuleEnd.nonempty_rigidCategory_of_isSemisimple k C.carrier M.carrier

/-- Example 2.2.11 over an algebraically closed field of characteristic zero: the module
endofunctors of a semisimple finite bimodule category over a semisimple finite tensor category
are a finite tensor category again. -/
theorem exists_moduleEnd {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat.{w, v, u} k C D)
    (hC : IsSemisimple C.carrier) (hM : IsSemisimple M.carrier) :
    ∃ (E : FinTensorCat.{w, max u v, max u v} k)
      (F : E.carrier ⥤ ModuleEnd k C.carrier M.carrier), F.IsEquivalence ∧ Nonempty F.Monoidal := by
  have : ActionLinear k C.carrier M.carrier :=
    actionLinear_of_isRightExactBilinear M.leftAction_bilinear
  have := M.isFiniteAbelian
  have : IsMultifusion k C.carrier :=
    { toIsMultitensor := C.isMultitensor
      toIsSemisimple := hC
      enoughProjectives := C.isFiniteAbelian.enoughProjectives
      finite_simples := C.isFiniteAbelian.finite_simples }
  have h : IsMultifusion k (ModuleEnd k C.carrier M.carrier) := isMultifusion_moduleEnd k
  have e : (𝟭 (ModuleEnd k C.carrier M.carrier)).IsEquivalence := inferInstance
  let μ : (𝟭 (ModuleEnd k C.carrier M.carrier)).Monoidal := inferInstance
  exact ⟨ofIsMultitensor (ModuleEnd k C.carrier M.carrier) h.toIsMultitensor
    ⟨h.enoughProjectives, h.finite_simples⟩, 𝟭 (ModuleEnd k C.carrier M.carrier), e, ⟨μ⟩⟩

end Endofunctors

end FinTensorCat

namespace FinBimodCat

variable {k : Type w} [Field k]

/-- Lemma 2.2.13: a right exact linear right adjoint of the functor under a bimodule functor
between finite bimodule categories carries the structure of a bimodule functor. -/
theorem exists_bimoduleFunctor_rightAdjoint {C D : FinTensorCat.{w, v, u} k}
    {M N : FinBimodCat k C D} (f : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier)
    (G : N.carrier ⥤ M.carrier) (adj : f.toFunctor ⊣ G) (hG : IsRightExactLinear k G) :
    ∃ g : BimoduleFunctor k C.carrier D.carrier N.carrier M.carrier, g.toFunctor = G := by
  obtain ⟨_⟩ := C.rigid
  obtain ⟨_⟩ := D.rigid
  exact ⟨f.rightAdjoint adj hG, rfl⟩

/-- Lemma 2.2.13 for left adjoints. -/
theorem exists_bimoduleFunctor_leftAdjoint {C D : FinTensorCat.{w, v, u} k}
    {M N : FinBimodCat k C D} (f : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier)
    (L : N.carrier ⥤ M.carrier) (adj : L ⊣ f.toFunctor) (hL : IsRightExactLinear k L) :
    ∃ g : BimoduleFunctor k C.carrier D.carrier N.carrier M.carrier, g.toFunctor = L := by
  obtain ⟨_⟩ := C.rigid
  obtain ⟨_⟩ := D.rigid
  exact ⟨f.leftAdjoint adj hL, rfl⟩

/-- Example 2.2.9, uniqueness: between finite bimodule categories over vector spaces every
right exact linear functor, in particular every linear equivalence and the identity between
two structures on one linear category, is a bimodule functor. -/
theorem exists_bimoduleFunctor_of_vect
    (M N : FinBimodCat k (FinTensorCat.fgModuleCat k) (FinTensorCat.fgModuleCat k))
    (F : M.carrier ⥤ N.carrier) (hF : IsRightExactLinear k F) :
    ∃ G : BimoduleFunctor k (FinTensorCat.fgModuleCat k).carrier
      (FinTensorCat.fgModuleCat k).carrier M.carrier N.carrier, G.toFunctor = F :=
  letI : MonoidalLeftAction (FGModuleCat.{w} k) M.carrier := M.leftAction
  letI : MonoidalRightAction (FGModuleCat.{w} k) M.carrier := M.rightAction
  letI : BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) M.carrier := M.bimodule
  letI : MonoidalLeftAction (FGModuleCat.{w} k) N.carrier := N.leftAction
  letI : MonoidalRightAction (FGModuleCat.{w} k) N.carrier := N.rightAction
  letI : BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) N.carrier := N.bimodule
  FiniteModules.exists_bimoduleFunctor_of_isRightExactLinear (k := k) (M := M.carrier)
    (N := N.carrier) M.leftAction_bilinear N.leftAction_bilinear M.rightAction_bilinear
    N.rightAction_bilinear hF

/-- Over vector spaces a pair of actions, right exact and linear in each variable, has at
most one middle associator: the naturality in the left vector space determines it from its
value at the line, which the triangle fixes. -/
theorem middleAssocIso_unique_of_vectAction {L : Type (w + 1)} [Category.{w} L] [Preadditive L]
    [Linear k L] [MonoidalLeftAction (FGModuleCat.{w} k) L]
    [MonoidalRightAction (FGModuleCat.{w} k) L]
    (hl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) L))
    (hr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) L))
    (B B' : BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) L)
    (V : FGModuleCat.{w} k) (m : L) (W : FGModuleCat.{w} k) :
    B.middleAssocIso V m W = B'.middleAssocIso V m W := by
  obtain ⟨hadd, -, hcolim⟩ := (hl.2 m).comp (hr.1 W)
  have hnat : ∀ (B₀ : BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) L)
      {X Y : FGModuleCat.{w} k} (f : X ⟶ Y),
      (f ⊵ₗ m) ⊵ᵣ W ≫ (B₀.middleAssocIso Y m W).hom =
        (B₀.middleAssocIso X m W).hom ≫ f ⊵ₗ (m ⊙ᵣ W) := fun B₀ _ _ f => by
    simpa using B₀.middleAssocIso_hom_naturality f (𝟙 m) (𝟙 W)
  have hone : ∀ B₀ : BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) L,
      (B₀.middleAssocIso (𝟙_ (FGModuleCat.{w} k)) m W).hom =
        (λₗ m).hom ⊵ᵣ W ≫ (λₗ (m ⊙ᵣ W)).inv := fun B₀ => by
    rw [Iso.eq_comp_inv]; exact B₀.triangle_left m W
  have key : (⟨fun V => (B.middleAssocIso V m W).hom, fun _ _ f => hnat B f⟩ :
      (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) L).flip.obj m ⋙
          (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) L).obj W ⟶
        (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) L).flip.obj (m ⊙ᵣ W)) =
      ⟨fun V => (B'.middleAssocIso V m W).hom, fun _ _ f => hnat B' f⟩ :=
    FiniteModules.natTrans_ext_of_app_ring ((hone B).trans (hone B').symm)
  exact Iso.ext (congrArg (fun t => t.app V) key)

/-- Example 2.2.9, uniqueness of the coherence: over vector spaces the middle associator of a
finite bimodule category is the only bimodule structure on its pair of actions. -/
theorem middleAssocIso_eq_of_vect
    (M : FinBimodCat k (FinTensorCat.fgModuleCat k) (FinTensorCat.fgModuleCat k))
    (B : BimoduleCategory (FinTensorCat.fgModuleCat k).carrier
      (FinTensorCat.fgModuleCat k).carrier M.carrier)
    (V : (FinTensorCat.fgModuleCat k).carrier) (m : M.carrier)
    (W : (FinTensorCat.fgModuleCat k).carrier) :
    B.middleAssocIso V m W = M.bimodule.middleAssocIso V m W :=
  @middleAssocIso_unique_of_vectAction k _ M.carrier _ _ _ M.leftAction M.rightAction
    M.leftAction_bilinear M.rightAction_bilinear B M.bimodule V m W

/-- A finite linear category with a right exact bilinear action of a finite rigid linear
monoidal category has a projective object `q` whose internal Hom functor `G` is monadic, with
monad `b ↦ b ⊗ G q`, and each object is the cokernel of a morphism between objects `b ⊙ₗ q`. -/
theorem exists_monadic_internalHom_aux {B : Type u} [Category.{v} B] [MonoidalCategory B]
    [Preadditive B] [Linear k B] [RigidCategory B] [IsFiniteAbelian k B] {N : Type u}
    [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N] [IsFiniteAbelian k N]
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction B N)) :
    ∃ (q : N) (G : N ⥤ B), Projective q ∧
      Nonempty (MonoidalLeftAction.actionRight B q ⊣ G) ∧ Nonempty (MonadicRightAdjoint G) ∧
      (∀ b : B, Nonempty (b ⊗ G.obj q ≅ G.obj (b ⊙ₗ q))) ∧
      ∀ n : N, ∃ (c c' : B) (f : c' ⊙ₗ q ⟶ c ⊙ₗ q) (p : c ⊙ₗ q ⟶ n) (h : f ≫ p = 0),
        Nonempty (IsColimit (CokernelCofork.ofπ p h)) := by
  obtain ⟨aB, haB⟩ := IsLocallyFinite.abelian (k := k) (C := B)
  subst haB
  obtain ⟨aN, haN⟩ := IsLocallyFinite.abelian (k := k) (C := N)
  subst haN
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := N)
  obtain ⟨q, hq, hdet⟩ := exists_projective_detecting_isZero
    (IsLocallyFinite.hasFiniteLength (k := k) (C := N))
    (IsFiniteAbelian.finite_simples (k := k) (C := N))
  have hsep : IsSeparator q := (Preadditive.isSeparator_iff q).2 fun _ _ f h =>
    FiniteModules.eq_zero_of_forall_comp_eq_zero q hdet f h
  have hfin : ∀ X Y : N, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
  have hih : ∀ n : N, Nonempty (InternalHom B q n) := fun n =>
    nonempty_internalHom_of_isFiniteAbelian hfin hN q n
  let ih : ∀ n : N, InternalHom B q n := fun n => (hih n).some
  have hAL : ActionLinear k B N := actionLinear_of_isRightExactBilinear hN
  have hadd : (Ostrik.ihom ih).Additive := Ostrik.ihom_additive (k := k) ih
  have := Ostrik.preservesFiniteColimits_ihom ih
  have := Ostrik.faithful_ihom ih hsep
  have hrefl : (Ostrik.ihom ih).ReflectsIsomorphisms :=
    inferInstance
  have hpres : Monad.PreservesColimitOfIsReflexivePair (Ostrik.ihom ih) :=
    ⟨fun _ _ _ _ _ => inferInstance⟩
  exact ⟨q, Ostrik.ihom ih, hq, ⟨Ostrik.ihomAdjunction ih⟩,
    ⟨Monad.monadicOfHasPreservesReflexiveCoequalizersOfReflectsIsomorphisms
      (Ostrik.ihomAdjunction ih)⟩,
    fun b => ⟨@asIso _ _ _ _ (Ostrik.tau ih b q) (Ostrik.isIso_tau ih b bᘁ q)⟩,
    fun n => ⟨_, _, _, _, Ostrik.presentationMap_ev ih n,
      Ostrik.isColimit_presentation ih hsep n⟩⟩

/-- Theorem 2.2.12, in monadic form: for some projective object `q` of a finite bimodule
category `M` the right adjoint `G` of `c ↦ c ⊙ₗ q` is monadic, so `M` is the category of
algebras of a monad on `C`, and this monad is `c ↦ c ⊗ A` for the object `A = G q`. Every
object is the cokernel of a morphism between objects `c ⊙ₗ q`. -/
theorem exists_monadic_internalHom {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D) :
    ∃ (q : M.carrier) (G : M.carrier ⥤ C.carrier), Projective q ∧
      Nonempty (MonoidalLeftAction.actionRight C.carrier q ⊣ G) ∧
      Nonempty (MonadicRightAdjoint G) ∧
      (∀ c : C.carrier, Nonempty (c ⊗ G.obj q ≅ G.obj (c ⊙ₗ q))) ∧
      ∀ n : M.carrier, ∃ (c c' : C.carrier) (f : c' ⊙ₗ q ⟶ c ⊙ₗ q) (p : c ⊙ₗ q ⟶ n)
        (h : f ≫ p = 0), Nonempty (IsColimit (CokernelCofork.ofπ p h)) := by
  obtain ⟨r⟩ := C.rigid
  exact exists_monadic_internalHom_aux (B := C.carrier) (N := M.carrier) M.leftAction_bilinear

/-- Theorem 2.2.12: as a left module category over `C`, a finite bimodule category is equivalent to
the right modules over an algebra in `C`. -/
theorem exists_equivalence_rightMod {C D : FinTensorCat.{w, v, max u v} k} (M : FinBimodCat k C D) :
    ∃ (A : Mon C.carrier) (F : M.carrier ⥤ RightMod A.X) (_ : F.LeftLinear C.carrier),
      F.IsEquivalence ∧ IsRightExactLinear k F := by
  obtain ⟨_⟩ := C.rigid
  exact exists_isEquivalence_rightMod M.leftAction_bilinear

/-- Example 2.3.4: a finite tensor category `C` is exact over `C ⊠ Cᵐᵖ`, which acts on it by
`(c ⊠ d) ⊙ₗ m = (c ⊗ m) ⊗ d`: a projective object acts on each object by a projective one. -/
theorem projective_evaluation {C E : FinTensorCat.{w, w, w + 1} k}
    (P : FinTensorCat.Product C C.mop E) {Q : E.carrier} (hQ : Projective Q)
    (m : P.evaluation.carrier) : Projective (Q ⊙ₗ m) :=
  P.projective_evaluation_actionObj Q m hQ

/-- The two actions of a finite bimodule category commute: acting by `c` on the left and by
`d` on the right, in either order, gives naturally isomorphic endofunctors. -/
theorem nonempty_natIso_actionLeft_actionRight {C D : FinTensorCat.{w, v, u} k}
    (M : FinBimodCat k C D) (c : C.carrier) (d : D.carrier) :
    Nonempty ((MonoidalLeftAction.curriedAction C.carrier M.carrier).obj c ⋙
        (MonoidalRightAction.curriedAction D.carrier M.carrier).obj d ≅
      (MonoidalRightAction.curriedAction D.carrier M.carrier).obj d ⋙
        (MonoidalLeftAction.curriedAction C.carrier M.carrier).obj c) :=
  ⟨NatIso.ofComponents (fun m => BimoduleCategory.middleAssocIso c m d) fun {m m'} g => by
    change (c ⊴ₗ g) ⊵ᵣ d ≫ _ = _ ≫ c ⊴ₗ (g ⊵ᵣ d)
    simpa using BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) g (𝟙 d)⟩

/-- The two actions of a finite bimodule category commute coherently, and not only up to a natural
isomorphism. -/
theorem nonempty_bimoduleCategory {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D) :
    Nonempty (BimoduleCategory C.carrier D.carrier M.carrier) :=
  ⟨M.bimodule⟩

/-- In a finite bimodule category any family of pairwise non-isomorphic simple objects has
finitely many members. So the vector spaces graded by an infinite group, on which the vector
spaces act from both sides, are not one. -/
theorem finite_of_pairwise_not_iso {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)
    {ι : Type} (L : ι → M.carrier) (hL : ∀ a, Simple (L a))
    (hinj : ∀ a b, Nonempty (L a ≅ L b) → a = b) : Finite ι :=
  FinTensorCat.finite_of_pairwise_not_iso_of_isFiniteAbelian M.isFiniteAbelian L hL hinj

/-- The simple objects of a finite bimodule category form finitely many isomorphism
classes. -/
theorem finite_simples {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D) :
    ∃ (n : ℕ) (L : Fin n → M.carrier), (∀ i, Simple (L i)) ∧
      ∀ X : M.carrier, Simple X → ∃ i, Nonempty (X ≅ L i) :=
  M.isFiniteAbelian.finite_simples

/-- Example 2.2.9, existence: every finite linear category carries, up to linear equivalence,
the structure of a bimodule category over vector spaces. With `middleAssocIso_eq_of_vect` and
`exists_bimoduleFunctor_of_vect` the structure is unique. -/
theorem exists_vect_bimodule_equivalence (L : Type (w + 1)) [Category.{w} L] [Preadditive L]
    [Linear k L] (h : IsFiniteAbelian k L) :
    ∃ (M : FinBimodCat k (FinTensorCat.fgModuleCat k) (FinTensorCat.fgModuleCat k))
      (e : L ≌ M.carrier), e.functor.Additive ∧ e.functor.Linear k :=
  haveI := h
  let ⟨A, _, _, _, e, ha, hl⟩ := IsFiniteAbelian.exists_equivalence_fgModuleCat k L
  ⟨fgModuleCat k A, e, ha, hl⟩

/-- Examples 2.2.5 and 2.2.11: the bimodule endofunctors of a finite bimodule category, with
`F ⊗ G = G ∘ F`, are a finite linear monoidal category, whose tensor product is right exact and
linear in each variable. -/
theorem isFiniteAbelian_and_isRightExactBilinear_endofunctors {C D : FinTensorCat.{w, v, v} k}
    (M : FinBimodCat k C D) : IsFiniteAbelian k M.oppositeEndCat ∧
      IsRightExactBilinear k (curriedTensor M.oppositeEndCat) := by
  have := M.isFiniteAbelian_endCat
  exact ⟨M.isFiniteAbelian_oppositeEndCat,
    fun F => ⟨inferInstanceAs (tensorLeft F).Additive, inferInstanceAs ((tensorLeft F).Linear k),
      preservesFiniteColimits_tensorLeft_oppositeEndCat F⟩,
    fun F => ⟨inferInstanceAs (tensorRight F).Additive, inferInstanceAs ((tensorRight F).Linear k),
      preservesFiniteColimits_tensorRight_oppositeEndCat F⟩⟩

end FinBimodCat

namespace FinBimodCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {k : Type v} [Field k] {C D : FinTensorCat.{v, v, v} k} (M : FinBimodCat k C D)

/-- Examples 2.2.5 and 2.2.11: the bimodule endofunctors of a finite semisimple bimodule category
are a finite tensor category. Duals are adjoint functors. -/
def endofunctors [IsSemisimple M.carrier] : FinTensorCat.{v, v, v} k where
  carrier := M.oppositeEndCat
  isFiniteAbelian := M.isFiniteAbelian_oppositeEndCat
  tensor_bilinear := M.isFiniteAbelian_and_isRightExactBilinear_endofunctors.2
  rigid := HigherFusion.nonempty_rigidCategory_end fun F =>
    ⟨exists_rightAdjoint_of_isSemisimple F, exists_leftAdjoint_of_isSemisimple F⟩

/-- The bimodule endofunctors act from the right by evaluation: `m ⊙ᵣ F = F m`. -/
@[implicit_reducible]
def evaluationAction : MonoidalRightAction M.oppositeEndCat M.carrier where
  actionObj m F := F.toFunctor.obj m
  actionHomLeft f F := F.toFunctor.map f
  actionHomRight m _ _ η := η.1.app m
  actionAssocIso m F G := Iso.refl _
  actionUnitIso m := Iso.refl _
  actionHom_def _ _ := rfl
  actionHomRight_id _ _ := rfl
  id_actionHomLeft F m := F.toFunctor.map_id m
  actionHom_comp {F G H m m' m''} f g η θ := by
    change F.toFunctor.map (f ≫ g) ≫ η.1.app m'' ≫ θ.1.app m'' =
      (F.toFunctor.map f ≫ η.1.app m') ≫ G.toFunctor.map g ≫ θ.1.app m''
    rw [F.toFunctor.map_comp, Category.assoc, Category.assoc, η.1.naturality_assoc]
  actionAssocIso_hom_naturality {m m' F G H K} f η θ := by
    change (H.toFunctor.map (F.toFunctor.map f) ≫ (H.toFunctor.map (η.1.app m') ≫ θ.1.app _)) ≫
      𝟙 _ = 𝟙 _ ≫ H.toFunctor.map (F.toFunctor.map f ≫ η.1.app m') ≫ θ.1.app _
    rw [Category.comp_id, Category.id_comp, H.toFunctor.map_comp, Category.assoc]
  actionUnitIso_hom_naturality f := (Category.id_comp _).trans (Category.comp_id _).symm
  actionHomRight_whiskerRight η F m := by
    change F.toFunctor.map (η.1.app m) = 𝟙 _ ≫ F.toFunctor.map (η.1.app m) ≫ 𝟙 _
    simp
  whiskerRight_actionHomLeft F _ _ η m := by
    change η.1.app (F.toFunctor.obj m) = 𝟙 _ ≫ η.1.app (F.toFunctor.obj m) ≫ 𝟙 _
    simp
  actionHom_associator F G H m := by
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ H.toFunctor.map (𝟙 _)
    simp
  actionHom_leftUnitor F m := by
    change 𝟙 _ = 𝟙 _ ≫ F.toFunctor.map (𝟙 _)
    simp
  actionHom_rightUnitor F m := (Category.id_comp _).symm

attribute [local instance] evaluationAction

variable {M} in
/-- The comparison `F (c ⊙ₗ m) ⟶ c ⊙ₗ F m` is natural in `c`, `m` and `F`. -/
theorem comparison_naturality {F G : M ⟶ M} (η : F ⟶ G) {c c' : C.carrier} {m m' : M.carrier}
    (f : c ⟶ c') (g : m ⟶ m') :
    (F.toFunctor.map (f ⊙ₗₘ g) ≫ η.1.app (c' ⊙ₗ m')) ≫ δₗ G.toFunctor c' m' =
      δₗ F.toFunctor c m ≫ (f ⊙ₗₘ (F.toFunctor.map g ≫ η.1.app m')) := by
  rw [Category.assoc, ← η.2.1 c' m', MonoidalLeftAction.actionHom_def,
    MonoidalLeftAction.actionHom_def, F.toFunctor.map_comp, Category.assoc,
    δₗ_naturality_right_assoc, δₗ_naturality_left_assoc, MonoidalLeftAction.actionHomRight_comp]

/-- The action by evaluation commutes with the left action, by `F (c ⊙ₗ m) ≅ c ⊙ₗ F m`. -/
@[implicit_reducible]
def evaluationBimodule : BimoduleCategory C.carrier M.oppositeEndCat.carrier M.carrier :=
  let e (F : M ⟶ M) (c : C.carrier) (m : M.carrier) :
      F.toFunctor.obj (c ⊙ₗ m) ≅ c ⊙ₗ F.toFunctor.obj m :=
    (Functor.LeftLinear.μₗIso F.toFunctor c m).symm
  have h₁ (F : M ⟶ M) (c c' : C.carrier) (m : M.carrier) :
      F.toFunctor.map (αₗ c c' m).hom ≫ δₗ F.toFunctor c (c' ⊙ₗ m) ≫ c ⊴ₗ δₗ F.toFunctor c' m =
        δₗ F.toFunctor (c ⊗ c') m ≫ (αₗ c c' (F.toFunctor.obj m)).hom :=
    (δₗ_associativity F.toFunctor c c' m).symm
  have h₂ (F G : M ⟶ M) (c : C.carrier) (m : M.carrier) :
      δₗ (F ≫ G).toFunctor c m ≫ c ⊴ₗ 𝟙 _ =
        𝟙 _ ≫ G.toFunctor.map (δₗ F.toFunctor c m) ≫ δₗ G.toFunctor c (F.toFunctor.obj m) := by
    rw [MonoidalLeftAction.actionHomRight_id, Category.comp_id, Category.id_comp]
    rfl
  have h₃ (F : M ⟶ M) (m : M.carrier) : δₗ F.toFunctor (𝟙_ C.carrier) m ≫
      (λₗ (F.toFunctor.obj m)).hom = F.toFunctor.map (λₗ m).hom :=
    δₗ_unitality_hom F.toFunctor m
  have h₄ (c : C.carrier) (m : M.carrier) :
      δₗ (𝟙 M : M ⟶ M).toFunctor c m ≫ c ⊴ₗ 𝟙 _ = 𝟙 _ := by
    rw [MonoidalLeftAction.actionHomRight_id, Category.comp_id]
    rfl
  { middleAssocIso := fun c m F => e F c m
    middleAssocIso_hom_naturality := fun f g η => comparison_naturality η f g
    pentagon_left := fun c c' m F => h₁ F c c' m
    pentagon_right := fun c m F G => h₂ F G c m
    triangle_left := fun m F => h₃ F m
    triangle_right := h₄ }

/-- Example 2.2.11: a finite semisimple bimodule category from `C` is one from `C` to the finite
tensor category of its endofunctors. The middle associator is the comparison `F (c ⊙ₗ m) ≅ c ⊙ₗ F m`
that belongs to the module functor `F`. -/
def overEndofunctors [IsSemisimple M.carrier] : FinBimodCat k C M.endofunctors where
  carrier := M.carrier
  leftAction := M.leftAction
  rightAction := M.evaluationAction
  bimodule := M.evaluationBimodule
  isFiniteAbelian := M.isFiniteAbelian
  leftAction_bilinear := M.leftAction_bilinear
  rightAction_bilinear :=
    have := M.isFiniteAbelian_endCat
    ⟨fun F => BimoduleFunctor.isRightExactLinear (M := M.carrier) (N := M.carrier) F,
      fun m => ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, preservesFiniteColimits_evalAt m⟩⟩

end FinBimodCat

namespace FinTensorCat

section Unit

variable {k : Type w} [Field k]

/-- A finite linear category all of whose objects are projective is semisimple. -/
theorem isSemisimple_of_forall_projective {L : Type u} [Category.{v} L] [Preadditive L]
    [Linear k L] (h : IsFiniteAbelian k L) (hL : ∀ X : L, Projective X) : IsSemisimple L := by
  obtain ⟨a, ha⟩ := h.abelian
  subst ha
  exact SemisimpleAbelian.isSemisimple_of_regular k
    (fun f => Ostrik.exists_regular_of_projective hL f) fun X => h.finite_hom X X

/-- A finite tensor category is semisimple exactly when its unit object is projective. -/
theorem isSemisimple_iff_projective_unit (C : FinTensorCat.{w, v, u} k) :
    IsSemisimple C.carrier ↔ Projective (𝟙_ C.carrier) :=
  ⟨fun _ => projective_of_isSemisimple_of_isLocallyFinite k _, fun h =>
    isSemisimple_of_forall_projective C.isFiniteAbelian fun X =>
      Projective.of_iso (λ_ X) (projective_tensorObj_of_left C h X)⟩

open MonoidalOpposite Opposite in
/-- Taking right duals is a monoidal equivalence from the opposite of a finite tensor category to
the category with the reversed tensor product. -/
theorem exists_dual_equivalence (C : FinTensorCat.{w, v, u} k) :
    ∃ (F : C.carrierᵒᵖ ⥤ C.carrierᴹᵒᵖ) (_ : F.Monoidal), F.IsEquivalence ∧
      ∀ X : C.carrier, Nonempty (ExactPairing X (F.obj (op X)).unmop) := by
  obtain ⟨_⟩ := C.rigid
  refine ⟨rightDualOpFunctor C.carrier, inferInstance, { essSurj := ⟨fun Y => ?_⟩ },
    fun X => ⟨inferInstanceAs (ExactPairing X Xᘁ)⟩⟩
  exact ⟨op (ᘁY.unmop), ⟨(rightDualIso (@HasRightDual.exact _ _ _ _
    (RightRigidCategory.rightDual (ᘁY.unmop))) HasLeftDual.exact).mop⟩⟩

end Unit

section Inseparable

open TensorProduct

/-- For a finite inseparable field extension `K` of `k` the modules over `K ⊗[k] K` are a finite
linear category, but not a finite tensor category with the free module of rank one as unit object:
the Deligne tensor square of the vector spaces over `K` is not rigid. -/
theorem isEmpty_unit_iso_of_not_isSeparable (k K : Type w) [Field k] [Field K] [Algebra k K]
    [Module.Finite k K] (hK : ¬ Algebra.IsSeparable k K) (C : FinTensorCat.{w, w, w + 1} k)
    (e : FGModuleCat.{w} (K ⊗[k] K) ≌ C.carrier) :
    IsEmpty (e.functor.obj (FGModuleCat.of (K ⊗[k] K) (K ⊗[k] K)) ≅ 𝟙_ C.carrier) := by
  refine ⟨fun i => ?_⟩
  have : IsNoetherianRing (K ⊗[k] K) := IsNoetherianRing.of_finite k (K ⊗[k] K)
  have : Module.Projective (K ⊗[k] K) (FGModuleCat.of (K ⊗[k] K) (K ⊗[k] K)) :=
    inferInstanceAs (Module.Projective (K ⊗[k] K) (K ⊗[k] K))
  have hu : Projective (𝟙_ C.carrier) := Projective.of_iso i
    ((e.map_projective_iff _).2 (FiniteModules.projective_of_module_projective _))
  have hall (X : FGModuleCat.{w} (K ⊗[k] K)) : Projective X := (e.map_projective_iff X).1
    (Projective.of_iso (λ_ _) (projective_tensorObj_of_left C hu _))
  exact FiniteModules.not_isSemisimpleRing_tensorProduct k K hK
    (FiniteModules.isSemisimple_iff_isSemisimpleRing.1
      (isSemisimple_of_forall_projective (FiniteModules.isFiniteAbelian k (K ⊗[k] K)) hall))

end Inseparable

end FinTensorCat

namespace FinBimodCat

variable {k : Type w} [Field k]

/-- Example 2.3.3: over a semisimple finite tensor category a finite module category is exact, that
is, acting with a projective object gives a projective object, exactly when it is semisimple. -/
theorem isSemisimple_iff_exact {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)
    (hC : IsSemisimple C.carrier) : IsSemisimple M.carrier ↔
      ∀ (p : C.carrier) (m : M.carrier), Projective p → Projective (p ⊙ₗ m) :=
  ⟨fun _ _ _ _ => projective_of_isSemisimple_of_isLocallyFinite k _, fun h =>
    FinTensorCat.isSemisimple_of_forall_projective M.isFiniteAbelian fun m =>
      Projective.of_iso (λₗ m) (h (𝟙_ C.carrier) m ((C.isSemisimple_iff_projective_unit).1 hC))⟩

/-- Theorem 2.2.12: a finite module category over a finite tensor category `C` is equivalent, by a
linear functor of module categories, to the right modules over an algebra in `C`. -/
theorem exists_rightMod_equivalence {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D) :
    ∃ (A : Mon C.carrier) (F : M.carrier ⥤ RightMod A.X) (_ : F.Additive),
      F.IsEquivalence ∧ F.Linear k ∧ Nonempty (F.LeftLinear C.carrier) := by
  obtain ⟨_⟩ := C.rigid
  exact ComplementaryLemmas.ModuleCategoryModules.exists_isEquivalence M.leftAction_bilinear

/-- A finite bimodule category from `C` to `D` is a left module category over the product of `C`
with `D` with the reversed tensor product: the pair of `c` and `d` takes `m` to `(c ⊙ₗ m) ⊙ᵣ d`. -/
theorem exists_prod_leftAction {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D) :
    ∃ (_ : MonoidalLeftAction (C.carrier × D.carrierᴹᵒᵖ) M.carrier)
      (e : ∀ (x : C.carrier × D.carrierᴹᵒᵖ) (m : M.carrier), x ⊙ₗ m ≅ (x.1 ⊙ₗ m) ⊙ᵣ x.2.unmop),
      ∀ {x y : C.carrier × D.carrierᴹᵒᵖ} (f : x ⟶ y) {m n : M.carrier} (g : m ⟶ n),
        (f ⊙ₗₘ g) ≫ (e y n).hom = (e x m).hom ≫ ((f.1 ⊙ₗₘ g) ⊙ᵣₘ f.2.unmop) :=
  ComplementaryLemmas.BimoduleTwoSided.exists_leftAction C.carrier D.carrier M.carrier

section Functors

/-- Right exact linear monoidal functors `Φ : C ⥤ E` and `Ψ : D ⥤ E` of finite tensor categories
make `E` a finite bimodule category, with `c ⊙ₗ e = Φ c ⊗ e` and `e ⊙ᵣ d = e ⊗ Ψ d`. -/
noncomputable def ofFunctors {C D E : FinTensorCat.{w, v, u} k} (Φ : C.carrier ⥤ E.carrier)
    [Φ.Monoidal] (hΦ : IsRightExactLinear k Φ) (Ψ : D.carrier ⥤ E.carrier) [Ψ.Monoidal]
    (hΨ : IsRightExactLinear k Ψ) : FinBimodCat k C D :=
  letI := PrTensorLemmas.actionAlong Φ E.carrier
  letI := ComplementaryLemmas.BimoduleAlong.rightAction Ψ
  { carrier := E.carrier
    bimodule := ComplementaryLemmas.BimoduleAlong.bimodule Φ Ψ
    isFiniteAbelian := E.isFiniteAbelian
    leftAction_bilinear :=
      ComplementaryLemmas.BimoduleAlong.isRightExactBilinear_left Φ hΦ E.tensor_bilinear
    rightAction_bilinear :=
      ComplementaryLemmas.BimoduleAlong.isRightExactBilinear_right Ψ hΨ E.tensor_bilinear }

variable (k) [CharP k 2]

/-- The functor from the representations of the group of order two to their underlying spaces. -/
noncomputable def fibreFunctor :
    (FinTensorCat.repCyclicTwo k).carrier ⥤ (FinTensorCat.fgModuleCat k).carrier :=
  Action.forget (FGModuleCat.{w} k) (Multiplicative (ZMod 2))

noncomputable instance : (fibreFunctor k).Monoidal :=
  inferInstanceAs (Action.forget (FGModuleCat.{w} k) (Multiplicative (ZMod 2))).Monoidal

/-- The functor to the underlying spaces is right exact and linear. -/
theorem isRightExactLinear_fibreFunctor : IsRightExactLinear k (fibreFunctor k) :=
  ⟨inferInstanceAs (Action.forget (FGModuleCat.{w} k) (Multiplicative (ZMod 2))).Additive,
    inferInstanceAs ((Action.forget (FGModuleCat.{w} k) (Multiplicative (ZMod 2))).Linear k),
    inferInstanceAs (PreservesFiniteColimits
      (Action.forget (FGModuleCat.{w} k) (Multiplicative (ZMod 2))))⟩

/-- The representations of the group of order two in characteristic two act on the vector spaces
through their underlying spaces. -/
noncomputable def fibre :
    FinBimodCat k (FinTensorCat.repCyclicTwo k) (FinTensorCat.repCyclicTwo k) :=
  ofFunctors (fibreFunctor k) (isRightExactLinear_fibreFunctor k) (fibreFunctor k)
    (isRightExactLinear_fibreFunctor k)

/-- A finite bimodule category can be semisimple when the acting tensor categories are not. -/
theorem isSemisimple_fibre : IsSemisimple (fibre k).carrier ∧
    ¬ IsSemisimple (regular (FinTensorCat.repCyclicTwo k)).carrier :=
  ⟨fgModuleCat_isSemisimple, FinTensorCat.not_isSemisimple_repCyclicTwo k⟩

end Functors

end FinBimodCat

end TensorCat
