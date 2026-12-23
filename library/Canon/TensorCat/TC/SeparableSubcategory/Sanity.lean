/-
Tests for the 3-category of separable tensor categories.
-/
import Canon.TensorCat.TC.SeparableSubcategory
import Canon.TensorCat.TC.Subcategory.Sanity

/-!
# Tests for the 3-category of separable tensor categories

The tests on four arbitrary classes of cells are stated for
`TensorCat.SubThreeCat.IsSeparableSubcategory.Cells`; those on a sub-3-category for
`TensorCat.SubThreeCat.IsSeparableSubcategory`.

* Link. The condition agrees with `TensorCat.SubThreeCat.IsTCSep`, the form in which the
  theorems of this library on `TC^sep` are stated, on classes of cells and on
  sub-3-categories.
* Values. Finite-dimensional vector spaces are an object, and their identity 1-morphism is
  a 1-morphism, exactly when the field is perfect; over a perfect field the identity
  functor of vector spaces is a 2-morphism and the zero transformation of that functor is a
  3-morphism, so 3-morphisms that are not invertible are kept. For a prime `p`, the vector
  spaces graded by the cyclic group of order `p` are an object exactly when `p` is not zero
  in the field. The identity 1-morphism of a finite tensor category is a 1-morphism exactly
  when the category is separable. The modules over a finite-dimensional algebra are a
  1-morphism from vector spaces to themselves exactly when they form a semisimple category.
* Non-examples. In characteristic `p` the vector spaces graded by the cyclic group of order
  `p` are not an object. The modules over the dual numbers are not a 1-morphism. The whole
  3-category of finite tensor categories, and its sub-3-category with only the invertible
  3-morphisms, do not satisfy the condition. Over a field that is not perfect no
  sub-3-category satisfies it.
* Properties. The objects are multifusion categories, the 1-morphisms are semisimple and lie
  between separable tensor categories, every 2-morphism between two 1-morphisms and every
  3-morphism between two 2-morphisms is kept. At most one sub-3-category satisfies the
  condition. If one does, the field is perfect, Deligne tensor products of separable tensor
  categories are separable and composites of semisimple bimodule categories between
  separable tensor categories are semisimple; one exists exactly when the field is perfect
  and these closure properties, with the one for Deligne tensor products of bimodule
  categories, hold.
-/

namespace TensorCat

open CategoryTheory

universe w

namespace SubThreeCat

namespace IsSeparableSubcategory

section Cells

variable {k : Type w} [Field k] {obj : FinTensorCat.{w, w, w + 1} k → Prop}
  {one : ∀ {C D : FinTensorCat.{w, w, w + 1} k}, FinBimodCat k C D → Prop}
  {two : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D}, (M ⟶ N) → Prop}
  {three : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N},
    (f ⟶ g) → Prop}

/-- Link. Four classes of cells are the cells of `TC_sep` exactly when they satisfy the
condition `TensorCat.SubThreeCat.IsTCSep.Cells`, in which the source and the target of a
1-morphism are asked to be separable rather than to be objects. -/
theorem cells_iff_isTCSep_cells :
    Cells obj one two three ↔ IsTCSep.Cells obj one two three := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, fun C D M => (h2 C D M).trans (Iff.and (h1 C) (Iff.and (h1 D) Iff.rfl)), h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, fun C D M => (h2 C D M).trans (Iff.and (h1 C).symm (Iff.and (h1 D).symm Iff.rfl)),
      h3, h4⟩

/-- Value. The unit object, the category of finite-dimensional vector spaces, is an object
of `TC_sep` exactly when the field is perfect. -/
theorem Cells.obj_vect_iff (h : Cells obj one two three) :
    obj (FinTensorCat.vect k) ↔ PerfectField k :=
  (h.1 _).trans (isSeparable_fgModuleCat_iff k)

/-- Value. The identity 1-morphism of the unit object is a 1-morphism of `TC_sep` exactly
when the field is perfect. -/
theorem Cells.one_regular_vect_iff (h : Cells obj one two three) :
    one (FinBimodCat.regular (FinTensorCat.vect k)) ↔ PerfectField k :=
  ⟨fun h' => h.obj_vect_iff.1 ((h.2.1 _ _ _).1 h').1, fun hk =>
    (h.2.1 _ _ _).2 ⟨h.obj_vect_iff.2 hk, h.obj_vect_iff.2 hk,
      (isSeparable_fgModuleCat k).isSemisimple⟩⟩

/-- Value. Over a perfect field the identity functor of finite-dimensional vector spaces is
a 2-morphism of `TC_sep`. -/
theorem Cells.two_id_regular_vect [PerfectField k] (h : Cells obj one two three) :
    two (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))) :=
  (h.2.2.1 _ _ _ _ _).2
    ⟨h.one_regular_vect_iff.2 inferInstance, h.one_regular_vect_iff.2 inferInstance⟩

/-- Value. Over a perfect field the zero transformation of the identity functor of
finite-dimensional vector spaces is a 3-morphism of `TC_sep`: the 3-morphisms need not be
invertible. -/
theorem Cells.three_zeroHom_regular_vect [PerfectField k] (h : Cells obj one two three) :
    three (FinBimodCat.zeroHom (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))
      (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))) :=
  (h.2.2.2 _ _ _ _ _ _ _).2 ⟨h.two_id_regular_vect, h.two_id_regular_vect⟩

/-- Property. The objects of `TC_sep` are multifusion categories: finite semisimple tensor
categories. -/
theorem Cells.isMultifusion_of_obj (h : Cells obj one two three)
    {C : FinTensorCat.{w, w, w + 1} k} (hC : obj C) : IsMultifusion k C.carrier :=
  ((h.1 C).1 hC).isMultifusion

/-- Property. A 1-morphism of `TC_sep` is a semisimple category. -/
theorem Cells.isSemisimple_of_one (h : Cells obj one two three)
    {C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C D} (hM : one M) :
    IsSemisimple M.carrier :=
  ((h.2.1 C D M).1 hM).2.2

/-- Property. The source and the target of a 1-morphism of `TC_sep` are separable tensor
categories. -/
theorem Cells.isSeparable_of_one (h : Cells obj one two three)
    {C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C D} (hM : one M) :
    IsSeparable k C.carrier ∧ IsSeparable k D.carrier :=
  ⟨(h.1 C).1 ((h.2.1 C D M).1 hM).1, (h.1 D).1 ((h.2.1 C D M).1 hM).2.1⟩

/-- Property. Every semisimple bimodule category between two separable tensor categories
is a 1-morphism of `TC_sep`. -/
theorem Cells.one_of_isSemisimple (h : Cells obj one two three)
    {C D : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C D) (hC : IsSeparable k C.carrier)
    (hD : IsSeparable k D.carrier) (hM : IsSemisimple M.carrier) : one M :=
  (h.2.1 C D M).2 ⟨(h.1 C).2 hC, (h.1 D).2 hD, hM⟩

/-- Value. The identity 1-morphism of a finite tensor category is a 1-morphism of `TC_sep`
exactly when the category is separable. -/
theorem Cells.one_regular_iff (h : Cells obj one two three)
    (C : FinTensorCat.{w, w, w + 1} k) :
    one (FinBimodCat.regular C) ↔ IsSeparable k C.carrier :=
  ⟨fun hC => (h.isSeparable_of_one hC).1,
    fun hC => h.one_of_isSemisimple _ hC hC hC.isSemisimple⟩

/-- Property. `TC_sep` is full on 2-morphisms: every bimodule functor between two of its
1-morphisms is a 2-morphism. -/
theorem Cells.two_of_one (h : Cells obj one two three) {C D : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k C D} (hM : one M) (hN : one N) (f : M ⟶ N) : two f :=
  (h.2.2.1 C D M N f).2 ⟨hM, hN⟩

/-- Property. `TC_sep` is full on 3-morphisms: every transformation between two of its
2-morphisms is a 3-morphism. -/
theorem Cells.three_of_two (h : Cells obj one two three) {C D : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k C D} {f g : M ⟶ N} (hf : two f) (hg : two g) (η : f ⟶ g) :
    three η :=
  (h.2.2.2 C D M N f g η).2 ⟨hf, hg⟩

/-- Value. The modules over a finite-dimensional algebra `A`, as a bimodule category over
vector spaces, are a 1-morphism of `TC_sep` exactly when the field is perfect and they form
a semisimple category. -/
theorem Cells.one_fgModuleCat_iff (h : Cells obj one two three) (A : Type w) [Ring A]
    [Algebra k A] [Module.Finite k A] :
    one (FinBimodCat.fgModuleCat k A) ↔ PerfectField k ∧ IsSemisimple (FGModuleCat.{w} A) :=
  ⟨fun h' => ⟨h.obj_vect_iff.1 ((h.2.1 _ _ _).1 h').1, ((h.2.1 _ _ _).1 h').2.2⟩,
    fun h' => (h.2.1 _ _ _).2 ⟨h.obj_vect_iff.2 h'.1, h.obj_vect_iff.2 h'.1, h'.2⟩⟩

/-- Non-example. The modules over the dual numbers are not a 1-morphism of `TC_sep`: they
form a finite bimodule category between separable tensor categories that is not
semisimple. -/
theorem Cells.not_one_fgModuleCat_dualNumber (h : Cells obj one two three) :
    haveI := FiniteModules.finite_dualNumber k
    ¬ one (FinBimodCat.fgModuleCat k (DualNumber k)) :=
  IsTCSep.Cells.not_one_fgModuleCat_dualNumber (cells_iff_isTCSep_cells.1 h)

end Cells

section Graded

variable {k : Type} [Field k] (p : ℕ) [NeZero p] {obj : FinTensorCat.{0, 0, 1} k → Prop}
  {one : ∀ {C D : FinTensorCat.{0, 0, 1} k}, FinBimodCat k C D → Prop}
  {two : ∀ {C D : FinTensorCat.{0, 0, 1} k} {M N : FinBimodCat k C D}, (M ⟶ N) → Prop}
  {three : ∀ {C D : FinTensorCat.{0, 0, 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N},
    (f ⟶ g) → Prop}

/-- Non-example. Over a field of characteristic `p`, the vector spaces graded by the cyclic
group of order `p` (with trivial associator, the 3-cocycle `ω = 1`) are not an object of
`TC_sep`: this fusion category is not separable. -/
theorem Cells.not_obj_vecG_zmod [CharP k p] (h : Cells obj one two three)
    (ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod p)) kˣ) (hω : ω = 1) :
    ¬ obj (FinTensorCat.vecG k ω) :=
  IsTCSep.Cells.not_obj_vecG_zmod p (cells_iff_isTCSep_cells.1 h) ω hω

/-- Value. For a prime `p` and a perfect field, the vector spaces graded by the cyclic group
of order `p` (with trivial associator) are an object of `TC_sep` exactly when `p` is not
zero in the field. -/
theorem Cells.obj_vecG_zmod_iff [PerfectField k] (hp : p.Prime) (h : Cells obj one two three)
    (ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod p)) kˣ) (hω : ω = 1) :
    obj (FinTensorCat.vecG k ω) ↔ (p : k) ≠ 0 := by
  have := Fact.mk hp
  exact (h.1 _).trans (isSeparable_vecG_zmod_iff k p ω hω)

end Graded

end IsSeparableSubcategory

section Subcategory

variable {k : Type w} [Field k] {S T : SubThreeCat k}

/-- Link. A sub-3-category is `TC_sep` in the sense of this file exactly when it is
`TC^sep` in the sense of `TensorCat.SubThreeCat.IsTCSep`. -/
theorem isSeparableSubcategory_iff_isTCSep : S.IsSeparableSubcategory ↔ S.IsTCSep :=
  IsSeparableSubcategory.cells_iff_isTCSep_cells

/-- Property, uniqueness. At most one sub-3-category is `TC_sep`. -/
theorem IsSeparableSubcategory.eq (h : S.IsSeparableSubcategory)
    (h' : T.IsSeparableSubcategory) : S = T :=
  (isSeparableSubcategory_iff_isTCSep.1 h).eq (isSeparableSubcategory_iff_isTCSep.1 h')

/-- Property. If some sub-3-category is `TC_sep`, the field is perfect: a sub-3-category
contains the unit object. -/
theorem IsSeparableSubcategory.perfectField (h : S.IsSeparableSubcategory) : PerfectField k :=
  h.obj_vect_iff.1 S.obj_vect

/-- Property. If some sub-3-category is `TC_sep`, a Deligne tensor product of two separable
tensor categories is separable: the sub-3-category is closed under the monoidal product. -/
theorem IsSeparableSubcategory.isSeparable_product (h : S.IsSeparableSubcategory)
    {C D E : FinTensorCat.{w, w, w + 1} k} (P : FinTensorCat.Product C D E)
    (hC : IsSeparable k C.carrier) (hD : IsSeparable k D.carrier) : IsSeparable k E.carrier :=
  (h.1 E).1 (S.obj_product P ((h.1 C).2 hC) ((h.1 D).2 hD))

/-- Property. If some sub-3-category is `TC_sep`, a composite (a relative Deligne tensor
product) of two semisimple bimodule categories between separable tensor categories is
semisimple: the sub-3-category is closed under the composition of 1-morphisms. -/
theorem IsSeparableSubcategory.isSemisimple_composite (h : S.IsSeparableSubcategory)
    {A B C : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k A B} {N : FinBimodCat k B C}
    {P : FinBimodCat k A C} (c : FinBimodCat.Composite M N P) (hM : S.one M) (hN : S.one N) :
    IsSemisimple P.carrier :=
  h.isSemisimple_of_one (S.one_composite c hM hN)

/-- Value. In `TC_sep` the modules over a finite-dimensional algebra `A` are a 1-morphism
from vector spaces to themselves exactly when they form a semisimple category. -/
theorem IsSeparableSubcategory.one_fgModuleCat_iff_isSemisimple (h : S.IsSeparableSubcategory)
    (A : Type w) [Ring A] [Algebra k A] [Module.Finite k A] :
    S.one (FinBimodCat.fgModuleCat k A) ↔ IsSemisimple (FGModuleCat.{w} A) :=
  (IsSeparableSubcategory.Cells.one_fgModuleCat_iff h A).trans
    (and_iff_right h.perfectField)

variable (k)

/-- Non-example. The whole 3-category of finite tensor categories is not `TC_sep`: the
modules over the dual numbers are a 1-morphism of it that is not semisimple. -/
theorem not_isSeparableSubcategory_top : ¬ (top k).IsSeparableSubcategory := fun h =>
  not_isTCSep_top k (isSeparableSubcategory_iff_isTCSep.1 h)

/-- Non-example. The sub-3-category with all objects, 1-morphisms and 2-morphisms and only
the invertible 3-morphisms is not `TC_sep`. -/
theorem not_isSeparableSubcategory_invertible : ¬ (invertible k).IsSeparableSubcategory :=
  fun h => not_isTCSep_invertible k (isSeparableSubcategory_iff_isTCSep.1 h)

variable {k}

/-- Non-example. Over a field that is not perfect, no sub-3-category is `TC_sep`: it would
contain the unit object, and no category is separable there. -/
theorem not_isSeparableSubcategory_of_not_perfectField (hk : ¬ PerfectField k)
    (S : SubThreeCat k) : ¬ S.IsSeparableSubcategory := fun h =>
  hk h.perfectField

/-- Property, existence. There is a sub-3-category that is `TC_sep` exactly when the field
is perfect, a Deligne tensor product of two separable tensor categories is separable, and
composites and Deligne tensor products of semisimple bimodule categories between separable
tensor categories are semisimple. -/
theorem exists_isSeparableSubcategory_iff :
    (∃ S : SubThreeCat k, S.IsSeparableSubcategory) ↔
      PerfectField k ∧
      (∀ {C D E : FinTensorCat.{w, w, w + 1} k}, FinTensorCat.Product C D E →
        IsSeparable k C.carrier → IsSeparable k D.carrier → IsSeparable k E.carrier) ∧
      (∀ {A B C : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k A B}
        {N : FinBimodCat k B C} {P : FinBimodCat k A C}, FinBimodCat.Composite M N P →
        IsSeparable k A.carrier → IsSeparable k B.carrier → IsSeparable k C.carrier →
        IsSemisimple M.carrier → IsSemisimple N.carrier → IsSemisimple P.carrier) ∧
      ∀ {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k A₁ B₁}
        {N : FinBimodCat k A₂ B₂} {TA : FinTensorCat.Product A₁ A₂ A}
        {TB : FinTensorCat.Product B₁ B₂ B} {P : FinBimodCat k A B},
        FinBimodCat.ExternalProduct M N TA TB P →
        IsSeparable k A₁.carrier → IsSeparable k B₁.carrier → IsSeparable k A₂.carrier →
        IsSeparable k B₂.carrier → IsSemisimple M.carrier → IsSemisimple N.carrier →
        IsSemisimple P.carrier :=
  (exists_congr fun _ => isSeparableSubcategory_iff_isTCSep).trans exists_isTCSep_iff

end Subcategory

end SubThreeCat

end TensorCat
