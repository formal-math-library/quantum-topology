import Canon.Lemmas.TensorCat.Condensation.CentreDecomposition
import Canon.Lemmas.TensorCat.FPGauss.PhaseBasic
import Canon.Lemmas.TensorCat.IsingExistence
import Canon.Lemmas.TensorCat.RightModBridge.Equivalence
import Canon.Lemmas.TensorCat.WittGroup.Basic
import Canon.Lemmas.TensorCat.WittGroup.FermionFourPowers
import Canon.TensorCat.DeligneProduct.Sanity
import Canon.TensorCat.Witt.Sanity
import Canon.TensorCat.WittGroup
import Canon.TensorCat.WittNondegenerate

/-!
# Tests for the categorical Witt group

The Witt group `TensorCat.WittGroup k` is the set of the classes `[C]` of the non-degenerate braided
fusion categories over `k` modulo Witt equivalence, multiplied by the Deligne product.

* **The elements.**  Every element is the class of a category (`exists_cls_eq`), and two categories
  have the same class exactly when they are Witt equivalent (`cls_eq_cls_iff`).  The group is
  defined exactly over the fields for which there are such categories (`nonempty_iff_small`).
* **The multiplication.**  The product of the classes of `C` and `D` is the class of every Deligne
  product of `C` and `D` (`cls_eq_mul_of_isProduct`), in particular of the constructed one
  (`cls_mul_cls`).
* **The neutral element and inverses.**  The class of `C` is neutral exactly when `C` is the
  Drinfeld centre of a fusion category (`cls_eq_one_iff`); the class of the category of vector
  spaces is neutral, and so is the class of the toric code, which is not braided equivalent to the
  category of vector spaces.  The category with the reversed braiding has the inverse class
  (`cls_reverse`).
* **The universal property.**  A function on the categories with values in a group that is constant
  on the Witt classes and multiplicative on Deligne products factors through the classes by exactly
  one homomorphism (`existsUnique_lift`).
* **The categories.**  The category of vector spaces, the Fibonacci category, the toric code and the
  Deligne product of two non-degenerate braided fusion categories are non-degenerate braided fusion
  categories; the category of super vector spaces is not braided equivalent to one
  (`not_isBraidedEquivalent_sVec`).
* **The group is not trivial.**  The global dimension modulo squares of totally positive numbers is
  an invariant of the class (`exists_globalDim_mul_sq_eq`), and the class of the Fibonacci category
  over the complex numbers is not the neutral element (`cls_fib_ne_one`).

The tests of the Witt class (`TensorCat.WittClassSanity`):

* Two categories have the same class exactly when they are Witt equivalent, every element is a
  class, and Deligne products multiply the classes.
* Values: the class of vector spaces and of the toric code is the neutral element.
* The class of the category with the reversed braiding is the inverse class.
* The class is neutral exactly for the centres of fusion categories, in particular for every such
  centre, and two classes agree exactly when the product of the one category with the reverse of the
  other is such a centre.  Condensation does not change the class: local modules over a connected
  étale algebra have the class of the category.
* Pointed values: of the pointed categories of dimension four with a fermion, indexed by an
  eighth root of unity, only that of the root `1` has neutral class.
* Link: the group of braided equivalence classes modulo the classes of Drinfeld centres is
  isomorphic to the Witt group, class by class.
* Order: the class of an Ising category has order sixteen, and such categories exist.
* Value: under the character given by the phase of the Gauss sum the square of the semion class
  goes to `-i`.
* Non-examples: the class of the Fibonacci category is not the neutral element, and that of the
  semion category is not its own inverse.

Over a field of any characteristic (`Supplements.WittClassSanity`):

* Witt equivalent categories have the same class, and so have braided equivalent ones; a function
  with equal values at Witt equivalent categories is a function of the class, and of exactly one.
* The centres that are fusion categories have the class of the category of vector spaces.
* In characteristic zero a class consists of the categories that are Witt equivalent to a given one.
-/

namespace TensorCat.WittGroupSanity

open CategoryTheory MonoidalCategory NondegenerateBraidedFusionCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory

/-- A non-degenerate braided fusion category is a fusion category. -/
theorem isFusion_obj {k : Type w} [Field k] (C : NondegenerateBraidedFusionCat.{w, v} k) :
    IsFusion k C.Obj :=
  C.2.2.2.2.2.2.1

/-- The Müger centre of a non-degenerate braided fusion category is trivial. -/
theorem hasTrivialMugerCenter_obj {k : Type w} [Field k]
    (C : NondegenerateBraidedFusionCat.{w, v} k) : HasTrivialMugerCenter C.Obj :=
  C.2.2.2.2.2.2.2

attribute [local instance] isFusion_obj

/-- A braided fusion category over `k` with trivial Müger centre, whose objects form a
type in the universe above that of its morphisms, as a non-degenerate braided fusion
category. -/
abbrev ofCat {k : Type w} [Field k] (Obj : Type (v + 1)) [Category.{v} Obj] [Preadditive Obj]
    [Linear k Obj] [MonoidalCategory Obj] [BraidedCategory Obj] [IsFusion k Obj]
    (h : HasTrivialMugerCenter Obj) : NondegenerateBraidedFusionCat.{w, v} k :=
  ⟨Obj, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, h⟩

section Classes

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] [Small.{v} k]
  {C D P : NondegenerateBraidedFusionCat.{w, v} k}

/-- The class `[C]` of a non-degenerate braided fusion category in the Witt group. -/
abbrev cls (C : NondegenerateBraidedFusionCat.{w, v} k) : WittGroup.{w, v} k :=
  WittGroup.mk C

/-- **Every element of the Witt group is the class of a category.** -/
theorem exists_cls_eq (x : WittGroup.{w, v} k) :
    ∃ C : NondegenerateBraidedFusionCat.{w, v} k, cls C = x :=
  WittGroup.mk_surjective x

/-- **Two categories have the same class in the Witt group exactly when they are Witt
equivalent.** -/
theorem cls_eq_cls_iff : cls C = cls D ↔ IsWittEquivalent k C.Obj D.Obj :=
  WittGroup.mk_eq_mk_iff

omit [Small.{v} k] in
variable (k) in
/-- Property. There is a non-degenerate braided fusion category over `k` with morphisms in `Type v`
exactly when `k` has a copy in `Type v`.  So the Witt group is defined exactly where there are
categories whose classes form it: over a larger field there is none. -/
theorem nonempty_iff_small :
    Nonempty (NondegenerateBraidedFusionCat.{w, v} k) ↔ Small.{v} k :=
  ⟨fun ⟨C⟩ => small C, fun _ => (WittGroup.exists_isCenter k).nonempty⟩

/-- Property. Witt equivalent categories have the same class in the Witt group. -/
theorem cls_eq_of_isWittEquivalent (h : IsWittEquivalent k C.Obj D.Obj) : cls C = cls D :=
  cls_eq_cls_iff.2 h

/-- **The class of every Deligne product is the product of the classes:** `[C ⊠ D] = [C] · [D]`. -/
theorem cls_eq_mul_of_isProduct (h : IsProduct C D P) : cls P = cls C * cls D :=
  WittGroup.mk_eq_mul h

/-- **The class is neutral exactly for the Drinfeld centres of fusion categories.** -/
theorem cls_eq_one_iff : cls C = 1 ↔ IsCenter C :=
  WittGroup.mk_eq_one_iff

/-- Property. The class of the Drinfeld centre of a fusion category is the neutral element. -/
theorem cls_eq_one_of_isCenter {Z : NondegenerateBraidedFusionCat.{w, v} k} (h : IsCenter Z) :
    cls Z = 1 :=
  cls_eq_one_iff.2 h

/-- Property. The universal property of the Witt group: a function on the non-degenerate
braided fusion categories with values in a group that is constant on the Witt classes and
multiplicative on Deligne products factors through the classes by exactly one homomorphism of
groups.  So the Witt group is the group presented by these relations. -/
theorem existsUnique_lift {G : Type*} [Group G] (f : NondegenerateBraidedFusionCat.{w, v} k → G)
    (hW : ∀ C D : NondegenerateBraidedFusionCat.{w, v} k,
      IsWittEquivalent k C.Obj D.Obj → f C = f D)
    (hP : ∀ C D P : NondegenerateBraidedFusionCat.{w, v} k, IsProduct C D P → f P = f C * f D) :
    ∃! φ : WittGroup.{w, v} k →* G, ∀ C, φ (cls C) = f C := by
  refine ⟨WittGroup.lift f hW hP, fun _ => rfl, fun φ hφ => MonoidHom.ext fun x => ?_⟩
  obtain ⟨C, rfl⟩ := exists_cls_eq x
  exact hφ C

end Classes

section Product

variable {k : Type w} [Field k] [IsAlgClosed k]

attribute [local instance] matCompletionLinear boxMonoidal

/-- The constructed Deligne product of two fusion categories over an algebraically
closed field is a fusion category. -/
theorem isFusion_deligneProduct
    (K : Type (v + 1)) [Category.{v} K] [Preadditive K] [Linear k K] [MonoidalCategory K]
    [MonoidalPreadditive K] [MonoidalLinear k K] [BraidedCategory K] [IsFusion k K]
    (L : Type (v + 1)) [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalCategory L]
    [MonoidalPreadditive L] [MonoidalLinear k L] [BraidedCategory L] [IsFusion k L] :
    IsFusion k (DeligneProduct k K L) := by
  let _ : RigidCategory K := IsMultitensor.rigidCategory k K
  let _ : RigidCategory L := IsMultitensor.rigidCategory k L
  have := IsLocallyFinite.hasFiniteBiproducts k K
  have := IsLocallyFinite.hasFiniteBiproducts k L
  have hT : IsDeligneProduct k (box k K L) := isDeligneProduct_box k K L
  let _ : RigidCategory (DeligneProduct k K L) := hT.nonempty_rigidCategory.some
  exact isFusion_of_isDeligneProduct hT

/-- The constructed Deligne product of two braided fusion categories with trivial
Müger centres has trivial Müger centre. -/
theorem hasTrivialMugerCenter_deligneProduct
    (K : Type (v + 1)) [Category.{v} K] [Preadditive K] [Linear k K] [MonoidalCategory K]
    [MonoidalPreadditive K] [MonoidalLinear k K] [BraidedCategory K] [IsFusion k K]
    (L : Type (v + 1)) [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalCategory L]
    [MonoidalPreadditive L] [MonoidalLinear k L] [BraidedCategory L] [IsFusion k L]
    (hK : HasTrivialMugerCenter K) (hL : HasTrivialMugerCenter L) :
    HasTrivialMugerCenter (DeligneProduct k K L) := by
  let _ : RigidCategory K := IsMultitensor.rigidCategory k K
  let _ : RigidCategory L := IsMultitensor.rigidCategory k L
  have := IsLocallyFinite.hasFiniteBiproducts k K
  have := IsLocallyFinite.hasFiniteBiproducts k L
  obtain ⟨hT, hb⟩ := isDeligneProduct_isProdBraided_box k K L
  let _ : RigidCategory (DeligneProduct k K L) := hT.nonempty_rigidCategory.some
  exact hasTrivialMugerCenter_of_isDeligneProduct hT hb hK hL

/-- Example. The constructed Deligne product `C ⊠ D` of two non-degenerate braided fusion
categories is a non-degenerate braided fusion category, with objects in the same universe. -/
noncomputable def deligne (C D : NondegenerateBraidedFusionCat.{w, v} k) :
    NondegenerateBraidedFusionCat.{w, v} k :=
  haveI : MonoidalPreadditive C.Obj := IsMultitensor.monoidalPreadditiveB (k := k)
  haveI : MonoidalLinear k C.Obj := IsMultitensor.monoidalLinear (k := k)
  haveI : MonoidalPreadditive D.Obj := IsMultitensor.monoidalPreadditiveB (k := k)
  haveI : MonoidalLinear k D.Obj := IsMultitensor.monoidalLinear (k := k)
  haveI : IsFusion k (DeligneProduct k C.Obj D.Obj) := isFusion_deligneProduct C.Obj D.Obj
  ofCat (DeligneProduct k C.Obj D.Obj)
    (hasTrivialMugerCenter_deligneProduct C.Obj D.Obj (hasTrivialMugerCenter_obj C)
      (hasTrivialMugerCenter_obj D))

/-- Example. The constructed Deligne product of two non-degenerate braided fusion categories
is a Deligne product of them among the non-degenerate braided fusion categories. -/
theorem isProduct_deligne (C D : NondegenerateBraidedFusionCat.{w, v} k) :
    IsProduct C D (deligne C D) := by
  have : MonoidalPreadditive C.Obj := IsMultitensor.monoidalPreadditiveB (k := k)
  have : MonoidalLinear k C.Obj := IsMultitensor.monoidalLinear (k := k)
  have : MonoidalPreadditive D.Obj := IsMultitensor.monoidalPreadditiveB (k := k)
  have : MonoidalLinear k D.Obj := IsMultitensor.monoidalLinear (k := k)
  obtain ⟨hT, hb⟩ := isDeligneProduct_isProdBraided_box k C.Obj D.Obj
  exact ⟨box k C.Obj D.Obj, boxMonoidal k C.Obj D.Obj, hT, hb⟩

/-- Property. Witt equivalence is reflexive on the non-degenerate braided fusion categories. -/
theorem isWittEquivalent_refl (C : NondegenerateBraidedFusionCat.{w, v} k) :
    IsWittEquivalent k C.Obj C.Obj :=
  isWittEquivalent_refl_of_hasTrivialMugerCenter (hasTrivialMugerCenter_obj C)

/-- Property. The relation of the classes is Witt equivalence of non-degenerate braided fusion
categories (`TensorCat.IsNondegenerateWittEquivalent`): on the non-degenerate braided fusion
categories it is Witt equivalence. -/
theorem isNondegenerateWittEquivalent_iff (C D : NondegenerateBraidedFusionCat.{w, v} k) :
    IsNondegenerateWittEquivalent k C.Obj D.Obj ↔ IsWittEquivalent k C.Obj D.Obj :=
  ⟨fun h => h.2.2, fun h => ⟨hasTrivialMugerCenter_obj C, hasTrivialMugerCenter_obj D, h⟩⟩

variable [CharZero k] [Small.{v} k]

/-- Value. The product of two classes is the class of the constructed Deligne product:
`[C] · [D] = [C ⊠ D]`. -/
theorem cls_mul_cls (C D : NondegenerateBraidedFusionCat.{w, v} k) :
    cls C * cls D = cls (deligne C D) :=
  (cls_eq_mul_of_isProduct (isProduct_deligne C D)).symm

/-- Property. Braided equivalent non-degenerate braided fusion categories have the same
class. -/
theorem cls_eq_of_isBraidedEquivalent {C D : NondegenerateBraidedFusionCat.{w, v} k}
    (h : IsBraidedEquivalent k C.Obj D.Obj) : cls C = cls D :=
  cls_eq_of_isWittEquivalent
    (isWittEquivalent_of_isBraidedEquivalent (hasTrivialMugerCenter_obj D) h)

end Product

section Center

variable {k : Type w} [Field k] [IsAlgClosed k]

attribute [local instance] matCompletionLinear boxMonoidal

/-- Example. The Drinfeld centre of a fusion category, when it is a fusion category, is a
non-degenerate braided fusion category. -/
noncomputable def center (A : Type (v + 1)) [Category.{v} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [IsFusion k A]
    [IsFusion k (DrinfeldCenter A)] : NondegenerateBraidedFusionCat.{w, v} k :=
  ofCat (DrinfeldCenter A) <| by
    let _ : RigidCategory A := IsMultitensor.rigidCategory k A
    exact DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k inferInstance

/-- Example. The Drinfeld centre of a fusion category, when it is a fusion category, is the
Drinfeld centre of a fusion category among the non-degenerate braided fusion categories. -/
theorem isCenter_center (A : Type (v + 1)) [Category.{v} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [IsFusion k A]
    [IsFusion k (DrinfeldCenter A)] : IsCenter (center (k := k) A) :=
  ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, DrinfeldCenter.isInherited k A,
    IsBraidedEquivalent.refl k _⟩

end Center

section Reverse

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- Two objects centralize each other for the reversed braiding exactly when they do
for the braiding. -/
theorem centralize_reverseBraiding_iff {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] (X Y : C) :
    @Centralize C _ _ (reverseBraiding C) X Y ↔ Centralize X Y := by
  unfold Centralize
  change (β_ Y X).inv ≫ (β_ X Y).inv = 𝟙 (X ⊗ Y) ↔ (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)
  constructor
  · intro h
    have h1 := congrArg (fun f => (β_ X Y).hom ≫ (β_ Y X).hom ≫ f) h
    simpa using h1.symm
  · intro h
    have h1 := congrArg (fun f => f ≫ (β_ Y X).inv ≫ (β_ X Y).inv) h
    simpa using h1.symm

/-- The Müger centre for the reversed braiding is trivial when the Müger centre is. -/
theorem hasTrivialMugerCenter_reverseBraiding {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] [Limits.HasZeroMorphisms C] (h : HasTrivialMugerCenter C) :
    @HasTrivialMugerCenter C _ _ (reverseBraiding C) _ := fun X hX =>
  h X fun Y hY => (centralize_reverseBraiding_iff X Y).1 (hX Y hY)

/-- Example. A non-degenerate braided fusion category with the reversed braiding
`c_{Y,X}⁻¹` is a non-degenerate braided fusion category. -/
noncomputable def reverse (C : NondegenerateBraidedFusionCat.{w, v} k) :
    NondegenerateBraidedFusionCat.{w, v} k :=
  ⟨C.Obj, inferInstance, inferInstance, inferInstance, inferInstance, reverseBraiding C.Obj,
    inferInstance, hasTrivialMugerCenter_reverseBraiding (hasTrivialMugerCenter_obj C)⟩

variable [CharZero k] [Small.{v} k]

/-- **The category with the reversed braiding has the inverse class.** -/
theorem cls_reverse (C : NondegenerateBraidedFusionCat.{w, v} k) :
    cls (reverse C) = (cls C)⁻¹ :=
  WittGroup.mk_reverse C

end Reverse

section Vec

variable (k : Type v) [Field k] [IsAlgClosed k]

/-- Example. The category of finite-dimensional vector spaces over an algebraically closed
field is a non-degenerate braided fusion category. -/
noncomputable def vec : NondegenerateBraidedFusionCat.{v, v} k :=
  haveI : IsFusion k (FGModuleCat.{v} k) := fgModuleCat_isFusion
  ofCat (FGModuleCat.{v} k)
    (isWittEquivalent_fgModuleCat_hasTrivialMugerCenter (isWittEquivalent_fgModuleCat k))

/-- Example. The category of finite-dimensional vector spaces is the Drinfeld centre of a
fusion category, the category of finite-dimensional vector spaces itself. -/
theorem isCenter_vec : IsCenter (vec k) :=
  ⟨FGModuleCat.{v} k, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fgModuleCat_isFusion, inferInstance, inferInstance,
    DrinfeldCenter.isInherited k _, (isBraidedEquivalent_center_fgModuleCat k).symm⟩

/-- Value. The class of the category of finite-dimensional vector spaces is the neutral
element of the Witt group. -/
theorem cls_vec [CharZero k] : cls (vec k) = 1 :=
  cls_eq_one_of_isCenter (isCenter_vec k)

end Vec

section Dimension

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] [Small.{v} k]

/-- In characteristic zero the class of the global dimension modulo squares of totally
positive numbers is defined on the Witt group. -/
theorem exists_hom_globalDimClass :
    ∃ φ : WittGroup.{w, v} k →* kˣ ⧸ totallyPositiveSquareUnits k,
      ∀ C : NondegenerateBraidedFusionCat.{w, v} k, φ (cls C) = globalDimClass k C.Obj := by
  have hW : ∀ C D : NondegenerateBraidedFusionCat.{w, v} k,
      IsWittEquivalent k C.Obj D.Obj → globalDimClass k C.Obj = globalDimClass k D.Obj :=
    fun C D h => globalDimClass_eq_of_isWittEquivalent h
  have hP : ∀ C D P : NondegenerateBraidedFusionCat.{w, v} k, IsProduct C D P →
      globalDimClass k P.Obj = globalDimClass k C.Obj * globalDimClass k D.Obj := by
    rintro C D P ⟨T, _, hT, -⟩
    exact globalDimClass_eq_mul_of_isDeligneProduct hT
  obtain ⟨φ, hφ, -⟩ := existsUnique_lift (fun C => globalDimClass k C.Obj) hW hP
  exact ⟨φ, hφ⟩

/-- Property. Over an algebraically closed field of characteristic zero, the global dimension
modulo squares of totally positive numbers is an invariant of the class: if `[C] = [D]`, then
`dim C · a² = dim D · b²` for some totally positive `a` and `b`. -/
theorem exists_globalDim_mul_sq_eq {C D : NondegenerateBraidedFusionCat.{w, v} k}
    [RightRigidCategory C.Obj] [RightRigidCategory D.Obj] (h : cls C = cls D) :
    ∃ a b : k, IsTotallyPositiveB a ∧ IsTotallyPositiveB b ∧
      globalDim k C.Obj * a ^ 2 = globalDim k D.Obj * b ^ 2 := by
  obtain ⟨φ, hφ⟩ := exists_hom_globalDimClass (k := k)
  exact globalDimClass_eq_iff.1 ((hφ C).symm.trans ((congrArg φ h).trans (hφ D)))

end Dimension

section Examples

open FSymbol.Fibonacci groupCohomology

/-- Example. The Fibonacci category over the complex numbers is a non-degenerate braided
fusion category. -/
noncomputable def fib : NondegenerateBraidedFusionCat.{0, 0} ℂ :=
  haveI : IsFusion ℂ (Fib complexDatum) := Fib.isFusion complexDatum
  ofCat (Fib complexDatum) Fib.hasTrivialMugerCenter

/-- **The Witt group of the complex numbers is not trivial.**  The class of the Fibonacci
category is not the neutral element: its global dimension `x`, a root of `x² - 5x + 5`, is
not the square of a quotient of totally positive numbers. -/
theorem cls_fib_ne_one : cls fib ≠ 1 := by
  obtain ⟨φ, hφ⟩ := exists_hom_globalDimClass (k := ℂ)
  intro h
  have h1 := hφ fib
  rw [h, map_one] at h1
  exact globalDimClass_fib_ne_one h1.symm

/-- Non-example. The Fibonacci category and the category of finite-dimensional complex vector
spaces have different classes. -/
theorem cls_fib_ne_cls_vec : cls fib ≠ cls (vec ℂ) := by
  rw [cls_vec]
  exact cls_fib_ne_one

/-- Non-example. The Fibonacci category is not the Drinfeld centre of a fusion category. -/
theorem not_isCenter_fib : ¬ IsCenter fib := fun h => cls_fib_ne_one (cls_eq_one_of_isCenter h)

/-- Example. The toric code, the Drinfeld centre of the category of complex vector spaces
graded by the group with two elements, is a non-degenerate braided fusion category. -/
noncomputable def toricCode : NondegenerateBraidedFusionCat.{0, 0} ℂ :=
  haveI : IsFusion ℂ (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) :=
    DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  center (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))

/-- Example. The class of the toric code is the neutral element, the class of the category of
finite-dimensional complex vector spaces, and the toric code is not braided equivalent to that
category: a Witt class contains categories that are not braided equivalent. -/
theorem cls_toricCode :
    cls toricCode = cls (vec ℂ) ∧ ¬ IsBraidedEquivalent ℂ toricCode.Obj (vec ℂ).Obj := by
  have : IsFusion ℂ (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) :=
    DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  refine ⟨?_, (isWittEquivalent_and_not_isBraidedEquivalent_toricCode 1 rfl).2⟩
  rw [cls_vec]
  exact cls_eq_one_of_isCenter (isCenter_center _)

/-- Non-example. The category of super vector spaces, in which the fermion is a transparent
simple object that is not the unit object, has no class in the Witt group: no class is the
class of a category that is braided equivalent to it. -/
theorem not_isBraidedEquivalent_sVec (x : WittGroup.{0, 0} ℂ) :
    ¬ ∃ C : NondegenerateBraidedFusionCat.{0, 0} ℂ,
      x = cls C ∧ IsBraidedEquivalent ℂ C.Obj SVec.1 := by
  rintro ⟨C, -, h⟩
  have h1 : HasTrivialMugerCenter SVec.1 :=
    h.hasTrivialMugerCenter_iff.1 (hasTrivialMugerCenter_obj C)
  have : IsSemisimple SVec.1 := inferInstance
  rw [hasTrivialMugerCenter_iff_forall_simple ℂ] at h1
  exact SVec.not_nonempty_fermion_iso_unit
    (h1 SVec.fermion SVec.simple_fermion (SVec.mugerCenter_eq_top ▸ trivial))

end Examples

end TensorCat.WittGroupSanity

namespace TensorCat.WittClassSanity

open CategoryTheory MonoidalCategory NondegenerateBraidedFusionCat WittGroupSanity

universe w v

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory

section General

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] [Small.{v} k]

/-- Link. The Witt class of a category is its class in the Witt group. -/
theorem wittClass_eq_cls (C : NondegenerateBraidedFusionCat.{w, v} k) :
    wittClass k C.Obj (WittGroupSanity.isFusion_obj C)
      (WittGroupSanity.hasTrivialMugerCenter_obj C) = cls C :=
  rfl

/-- Property. Two categories have the same class exactly when they are Witt equivalent. -/
theorem wittClass_eq_iff {C D : NondegenerateBraidedFusionCat.{w, v} k} :
    wittClass k C.Obj (WittGroupSanity.isFusion_obj C)
          (WittGroupSanity.hasTrivialMugerCenter_obj C) =
        wittClass k D.Obj (WittGroupSanity.isFusion_obj D)
          (WittGroupSanity.hasTrivialMugerCenter_obj D) ↔
      IsWittEquivalent k C.Obj D.Obj :=
  cls_eq_cls_iff

/-- Property. Every element of the Witt group is a class. -/
theorem exists_wittClass_eq (x : WittGroup.{w, v} k) :
    ∃ C : NondegenerateBraidedFusionCat.{w, v} k,
      wittClass k C.Obj (WittGroupSanity.isFusion_obj C)
        (WittGroupSanity.hasTrivialMugerCenter_obj C) = x :=
  exists_cls_eq x

/-- Property. The class of a Deligne product is the product of the classes. -/
theorem wittClass_eq_mul_of_isProduct {C D P : NondegenerateBraidedFusionCat.{w, v} k}
    (h : IsProduct C D P) :
    wittClass k P.Obj (WittGroupSanity.isFusion_obj P)
        (WittGroupSanity.hasTrivialMugerCenter_obj P) =
      wittClass k C.Obj (WittGroupSanity.isFusion_obj C)
          (WittGroupSanity.hasTrivialMugerCenter_obj C) *
        wittClass k D.Obj (WittGroupSanity.isFusion_obj D)
          (WittGroupSanity.hasTrivialMugerCenter_obj D) :=
  cls_eq_mul_of_isProduct h

/-- Property. The class of the category with the reversed braiding is the inverse class. -/
theorem wittClass_reverse_eq_inv (C : NondegenerateBraidedFusionCat.{w, v} k) :
    wittClass k (NondegenerateBraidedFusionCat.reverse C).Obj (WittGroupSanity.isFusion_obj _)
        (WittGroupSanity.hasTrivialMugerCenter_obj _) =
      (wittClass k C.Obj (WittGroupSanity.isFusion_obj C)
        (WittGroupSanity.hasTrivialMugerCenter_obj C))⁻¹ :=
  WittGroup.mk_reverse C

/-- Property. The class is neutral exactly when the category is the centre of a fusion category. -/
theorem wittClass_eq_one_iff_isFusionCenter (C : NondegenerateBraidedFusionCat.{w, v} k) :
    wittClass k C.Obj (WittGroupSanity.isFusion_obj C)
        (WittGroupSanity.hasTrivialMugerCenter_obj C) = 1 ↔
      IsFusionCenter k C.Obj :=
  cls_eq_one_iff.trans isCenter_iff_isFusionCenter

/-- Property. Two categories have the same class exactly when a Deligne product of the first with
the second, this one with the reversed braiding, is the centre of a fusion category. -/
theorem wittClass_eq_iff_isFusionCenter {C D P : NondegenerateBraidedFusionCat.{w, v} k}
    (h : IsProduct C (NondegenerateBraidedFusionCat.reverse D) P) :
    wittClass k C.Obj (WittGroupSanity.isFusion_obj C)
          (WittGroupSanity.hasTrivialMugerCenter_obj C) =
        wittClass k D.Obj (WittGroupSanity.isFusion_obj D)
          (WittGroupSanity.hasTrivialMugerCenter_obj D) ↔
      IsFusionCenter k P.Obj := by
  rw [← wittClass_eq_one_iff_isFusionCenter, wittClass_eq_mul_of_isProduct h,
    wittClass_reverse_eq_inv, mul_inv_eq_one]

/-- Link. The group of braided equivalence classes modulo the classes of Drinfeld centres, a
quotient of a commutative monoid, is isomorphic to the Witt group, class by class. -/
theorem exists_mulEquiv_wittClass :
    ∃ e : WittGroup.{w, v} k ≃* WittClass.{w, v} k,
      ∀ C : NondegenerateBraidedFusionCat.{w, v} k, e (cls C) =
        NondegenerateBraidedFusionCat.wittClass C := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_lift
    (fun C : NondegenerateBraidedFusionCat.{w, v} k => NondegenerateBraidedFusionCat.wittClass C)
    (fun _ _ h => wittClass_eq_iff_isWittEquivalent.2 h) fun _ _ _ h => wittClass_eq_mul h
  refine ⟨MulEquiv.ofBijective φ ⟨fun x y h => ?_, fun z => ?_⟩, hφ⟩
  · obtain ⟨C, rfl⟩ := exists_cls_eq x
    obtain ⟨D, rfl⟩ := exists_cls_eq y
    rw [hφ, hφ] at h
    exact cls_eq_cls_iff.2 (wittClass_eq_iff_isWittEquivalent.1 h)
  · obtain ⟨C, rfl⟩ := wittClass_surjective z
    exact ⟨cls C, hφ C⟩

end General

section Classes

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]

/-- Value. Every centre of a fusion category has neutral class. -/
theorem wittClass_drinfeldCenter (A : Type (v + 1)) [Category.{v} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [IsFusion k A]
    (h : IsFusion k (DrinfeldCenter A)) (h' : HasTrivialMugerCenter (DrinfeldCenter A)) :
    wittClass k (DrinfeldCenter A) h h' = 1 :=
  (wittClass_eq_one_iff_isFusionCenter
      ⟨DrinfeldCenter A, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, h, h'⟩).2
    ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, IsBraidedEquivalent.refl k _⟩

section Condensation

variable {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [IsFusion k C]
  [Limits.HasCoequalizers C]
  [∀ X : C, Limits.PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, Limits.PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Property. Condensation does not change the class: the local modules over a connected étale
algebra of `C` have the class of `C`. -/
theorem wittClass_localMod (hC : HasTrivialMugerCenter C) (A : C) [MonObj A] [IsCommMonObj A]
    (hA : IsCondensable k A) (h : IsFusion k (LocalMod A))
    (h' : HasTrivialMugerCenter (LocalMod A)) :
    wittClass k (LocalMod A) h h' = wittClass k C inferInstance hC := by
  have : IsIdempotentComplete C :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
  have hR : IsFusion k (RightMod A) := RightMod.isFusion_of_isCondensable k A hA
  let _ : RigidCategory (RightMod A) := IsMultitensor.rigidCategory k (RightMod A)
  obtain ⟨T, hTm, hT, hb⟩ := exists_centreDecomposition_of_isTensorEquivalent k A hC hA
    (RightMod.isTensorEquivalent_projMod k A hA.2.1) (DrinfeldCenter.isInherited k (RightMod A))
  have hZ : IsFusion k (DrinfeldCenter (RightMod A)) :=
    DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hZM : HasTrivialMugerCenter (DrinfeldCenter (RightMod A)) :=
    DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k hR
  let C₀ : NondegenerateBraidedFusionCat.{v, v} k :=
    ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hC⟩
  let L₀ : NondegenerateBraidedFusionCat.{v, v} k :=
    ⟨LocalMod A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, h, h'⟩
  let Z₀ : NondegenerateBraidedFusionCat.{v, v} k :=
    ⟨DrinfeldCenter (RightMod A), inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hZ, hZM⟩
  have hP : IsProduct C₀ L₀.reverse Z₀.reverse := ⟨T, hTm, hT, hb⟩
  have hm : (cls Z₀)⁻¹ = cls C₀ * (cls L₀)⁻¹ := cls_eq_mul_of_isProduct hP
  have hZ1 : cls Z₀ = 1 := wittClass_drinfeldCenter (RightMod A) hZ hZM
  rw [hZ1, inv_one, eq_comm, mul_inv_eq_one] at hm
  exact hm.symm

end Condensation

/-- Value. A pointed category of dimension four with a fermion has neutral class exactly when
the eighth root of unity by which its other simple objects braid with themselves is `1`. -/
theorem wittClass_eq_one_iff_of_pointed_four (C : NondegenerateBraidedFusionCat.{v, v} k)
    {ω : kˣ} (hω : NondegenerateBraidedFusionCat.HasPointedInvariant C ω) :
    wittClass k C.Obj (WittGroupSanity.isFusion_obj C)
        (WittGroupSanity.hasTrivialMugerCenter_obj C) = 1 ↔ ω = 1 := by
  obtain ⟨e, he⟩ := exists_mulEquiv_wittClass (k := k)
  rw [← NondegenerateBraidedFusionCat.wittClass_eq_one_iff_of_hasPointedInvariant hω, ← he]
  exact (map_eq_one_iff e e.injective).symm

/-- Value. Every eighth root of unity occurs, so the pointed classes are not all neutral. -/
theorem exists_pointed_wittClass_ne_one :
    ∃ C : NondegenerateBraidedFusionCat.{v, v} k, IsPointed C.Obj ∧
      wittClass k C.Obj (WittGroupSanity.isFusion_obj C)
        (WittGroupSanity.hasTrivialMugerCenter_obj C) ≠ 1 := by
  obtain ⟨C, hC⟩ := NondegenerateBraidedFusionCat.exists_hasPointedInvariant (k := k) (-1)
    (by norm_num)
  refine ⟨C, hC.1, fun h => ?_⟩
  have h1 := congrArg Units.val ((wittClass_eq_one_iff_of_pointed_four C hC).1 h)
  norm_num at h1

attribute [local instance] NondegenerateBraidedFusionCat.isFusion_obj in
/-- Value. The class of an Ising category has order sixteen. -/
theorem orderOf_wittClass_of_isIsingBraided (C : NondegenerateBraidedFusionCat.{v, v} k)
    (hC : IsIsingBraided k C.Obj) :
    orderOf (wittClass k C.Obj (WittGroupSanity.isFusion_obj C)
      (WittGroupSanity.hasTrivialMugerCenter_obj C)) = 16 := by
  obtain ⟨e, he⟩ := exists_mulEquiv_wittClass (k := k)
  rw [wittClass_eq_cls, ← e.orderOf_eq, he]
  exact NondegenerateBraidedFusionCat.orderOf_wittClass_of_isIsingBraided hC

/-- Value. Some class has order sixteen. -/
theorem exists_wittClass_orderOf_eq_sixteen :
    ∃ C : NondegenerateBraidedFusionCat.{v, v} k,
      orderOf (wittClass k C.Obj (WittGroupSanity.isFusion_obj C)
        (WittGroupSanity.hasTrivialMugerCenter_obj C)) = 16 := by
  obtain ⟨I, hI, hP, hL, hM, hB, hF, hIs⟩ := exists_isIsingBraided k
  exact ⟨⟨I, hI, hP, hL, hM, hB, hF, IsIsingBraided.hasTrivialMugerCenter k hIs⟩,
    orderOf_wittClass_of_isIsingBraided _ hIs⟩

end Classes

section Values

/-- Value. The class of finite-dimensional vector spaces is the neutral element. -/
theorem wittClass_fgModuleCat (k : Type v) [Field k] [IsAlgClosed k] [CharZero k]
    (h : IsFusion k (FGModuleCat.{v} k)) (h' : HasTrivialMugerCenter (FGModuleCat.{v} k)) :
    wittClass k (FGModuleCat.{v} k) h h' = 1 :=
  cls_vec k

/-- Value. Finite-dimensional complex vector spaces are a non-degenerate braided fusion category,
and their class is the neutral element. -/
theorem exists_wittClass_fgModuleCat :
    ∃ h h', wittClass ℂ (FGModuleCat.{0} ℂ) h h' = 1 :=
  ⟨fgModuleCat_isFusion, fun V _ =>
    ⟨_, fgModuleCatBasisBicone V, ⟨fgModuleCatBasisBiconeIsBilimit V⟩, ⟨Iso.refl _⟩⟩,
    wittClass_fgModuleCat ℂ _ _⟩

/-- Value. The class of the toric code is the neutral element. -/
theorem wittClass_toricCode :
    wittClass ℂ toricCode.Obj (WittGroupSanity.isFusion_obj toricCode)
      (WittGroupSanity.hasTrivialMugerCenter_obj toricCode) = 1 :=
  cls_toricCode.1.trans (cls_vec ℂ)

/-- Non-example. The class of the Fibonacci category, a non-degenerate braided fusion category, is
not the neutral element. -/
theorem wittClass_fib_ne_one :
    wittClass ℂ (FSymbol.Fibonacci.Fib FSymbol.Fibonacci.complexDatum)
      (FSymbol.Fibonacci.Fib.isFusion FSymbol.Fibonacci.complexDatum)
      FSymbol.Fibonacci.Fib.hasTrivialMugerCenter ≠ 1 :=
  cls_fib_ne_one

attribute [local instance] NondegenerateBraidedFusionCat.isFusion_obj in
open groupCohomology in
/-- Value. The phase of the Gauss sum is a character of the Witt group, and at the class of the
semion category its square is `-i`, neither a sign nor its own inverse. -/
theorem exists_hom_gaussPhase_semion :
    ∃ χ : WittGroup.{0, 0} ℂ →* ℂˣ, (∀ C, (χ (cls C) : ℂ) = gaussPhase C.Obj) ∧
      (χ (wittClass ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) VecG.isFusion
        VecG.hasTrivialMugerCenter_semion) : ℂ) ^ 2 = -Complex.I := by
  obtain ⟨χ, hχ, -⟩ := WittGroupSanity.existsUnique_lift
    (fun C : NondegenerateBraidedFusionCat.{0, 0} ℂ =>
      Units.mk0 (gaussPhase C.Obj)
        (gaussPhase_ne_zero (WittGroupSanity.hasTrivialMugerCenter_obj C)))
    (fun C D h => Units.ext h.gaussPhase_eq)
    (fun C D P ⟨_, _, hT, hb⟩ => Units.ext (hT.gaussPhase_eq_mul hb))
  refine ⟨χ, fun C => congrArg Units.val (hχ C), ?_⟩
  exact (congrArg (fun u : ℂˣ => (u : ℂ) ^ 2) (hχ _)).trans VecG.gaussPhase_semion_sq

open groupCohomology in
/-- Value. The class of the semion category is not its own inverse: the product of two semion
categories is no Drinfeld centre. -/
theorem wittClass_semion_ne_inv :
    wittClass ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) VecG.isFusion
        VecG.hasTrivialMugerCenter_semion ≠
      (wittClass ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) VecG.isFusion
        VecG.hasTrivialMugerCenter_semion)⁻¹ := by
  intro h
  obtain ⟨χ, -, hχ⟩ := exists_hom_gaussPhase_semion
  rw [sq, ← Units.val_mul, ← map_mul, mul_eq_one_iff_eq_inv.2 h, map_one, Units.val_one] at hχ
  simp [Complex.ext_iff] at hχ

end Values

end TensorCat.WittClassSanity

namespace Supplements.WittClassSanity

open CategoryTheory TensorCat NondegenerateBraidedFusionCat
open TensorCat.WittGroupSanity (center vec)

universe w v

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory

section General

variable {k : Type w} [Field k] [IsAlgClosed k] {C D : NondegenerateBraidedFusionCat.{w, v} k}

/-- The Witt class of a non-degenerate braided fusion category over an algebraically closed
field of any characteristic. -/
abbrev cls (C : NondegenerateBraidedFusionCat.{w, v} k) : WittClasses.{w, v} k :=
  wittClass k C.Obj (isFusion_obj C) (hasTrivialMugerCenter_obj C)

/-- Property. In every characteristic Witt equivalent categories have the same class. -/
theorem cls_eq_of_isWittEquivalent (h : IsWittEquivalent k C.Obj D.Obj) : cls C = cls D :=
  Quot.sound h

/-- Property. In every characteristic braided equivalent categories have the same class. -/
theorem cls_eq_of_isBraidedEquivalent (h : IsBraidedEquivalent k C.Obj D.Obj) : cls C = cls D :=
  have := isFusion_obj D
  cls_eq_of_isWittEquivalent
    (isWittEquivalent_of_isBraidedEquivalent (hasTrivialMugerCenter_obj D) h)

/-- Property. In every characteristic a function on the categories with equal values at Witt
equivalent ones is a function of the class, and of exactly one: so every Witt class is the class of
a category, and the classes are no coarser than Witt equivalence makes them. -/
theorem existsUnique_comp_cls_eq {S : Type*} (f : NondegenerateBraidedFusionCat.{w, v} k → S)
    (hf : ∀ C D : NondegenerateBraidedFusionCat.{w, v} k,
      IsWittEquivalent k C.Obj D.Obj → f C = f D) :
    ∃! g : WittClasses.{w, v} k → S, ∀ C, g (cls C) = f C :=
  ⟨Quot.lift f hf, fun _ => rfl, fun g hg => funext fun x =>
    Quot.ind (β := fun x => g x = Quot.lift f hf x) hg x⟩

/-- Property. In characteristic zero the Witt class of `C` consists of the categories that are Witt
equivalent to `C`. -/
theorem cls_eq_cls_iff [CharZero k] : cls C = cls D ↔ IsWittEquivalent k C.Obj D.Obj :=
  Quotient.eq (r := wittSetoid k)

end General

/-- Value. In every characteristic the centre of a fusion category, when it is a fusion category,
has the class of the category of finite-dimensional vector spaces. -/
theorem cls_center {k : Type v} [Field k] [IsAlgClosed k] (A : Type (v + 1)) [Category.{v} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    [IsFusion k A] [IsFusion k (DrinfeldCenter A)] : cls (center (k := k) A) = cls (vec k) :=
  cls_eq_of_isWittEquivalent (isWittEquivalent_center_fgModuleCat_of_isFusion A)

end Supplements.WittClassSanity
