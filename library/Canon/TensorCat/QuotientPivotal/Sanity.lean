import Canon.TensorCat.QuotientPivotal
import Canon.TensorCat.AdditiveSpherical
import Canon.TensorCat.QuotientMonoidal.Sanity
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.HomSystemPivotal
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.TensorCat.PivotalRigid
import Canon.Lemmas.TensorCat.Semisimplification
import Canon.Lemmas.Hopf.FDRepPivotal
import Canon.Lemmas.Hopf.FiniteOrderTrace
import Canon.Hopf.FDRep.Tensor
import Mathlib.Algebra.Order.Field.Rat

/-!
# Tests for the duals and the pivotal structure of the quotient by a tensor ideal

General properties are proved for every tensor ideal of a linear right rigid, or pivotal,
monoidal category: the quotient functor commutes with duals, coevaluations, evaluations, dual
morphisms, the canonical isomorphisms from the dual of a tensor product to the tensor product
of the duals, the pivotal isomorphisms, the coevaluation and the evaluation that these give to
the dual of an object as a left dual, both traces and the dimension; the pivotal structure of
the quotient is the only one whose pivotal isomorphisms are images; members of the ideal have
traces in the ideal; the quotient of a spherical category is spherical, and the converse holds
when the ideal contains no non-zero endomorphism of the unit object. For a rigid category the
quotient functor commutes with right and left duals, their coevaluations and evaluations and
right and left dual morphisms, the left dual of a member of the ideal is a member, and the
right duals of the rigid structure of the quotient are those that the quotient has as a right
rigid category.

Values are computed in the categories of systems of morphism spaces
(`TensorCat.HomSystem`), where the coevaluations and the evaluations of the right and left
duals, and those that the pivotal isomorphism gives, have value `1` and the traces of an
endomorphism have its value, and in the quotients of the linear category of the
integers by its ideals of threshold `d`: for `d ≥ 1` every object of the quotient has
dimension `1`; the quotient by the ideal of threshold `1`, the negligible morphisms, is
non-degenerate, the quotient by the ideal of threshold `2` is not, and in the quotient by the
ideal of threshold `0` every object has dimension zero.

For the ideal of negligible morphisms of a spherical category, the quotient of an additive
spherical category is additive spherical and non-degenerate (Barrett and Westbury,
Theorem 2.9), the quotient functor of a non-degenerate spherical category is bijective on
morphisms (Etingof and Ostrik, Example 2.7(1)), and the passage to the quotient is idempotent.

When moreover the field is algebraically closed, idempotents split and nilpotent endomorphisms
have trace zero, the quotient is semisimple, a morphism between objects without non-trivial
idempotents is negligible exactly when it is not invertible or their dimension is zero, and the
simple objects of the quotient are the classes of such objects of non-zero dimension (Etingof
and Ostrik, Lemma 2.2 and Proposition 2.4).

The pivotal structure of the quotient follows the one given on the category: in the categories
of systems of morphism spaces a family of units `χ` gives the traces `χ⁻¹ f` and `χ f`, and the
quotient of such a category need not be spherical; in the quotient of the representations of a
Hopf algebra with a pivotal element `g` the traces are those at `g⁻¹` and at `g`, and over the
complex numbers the two dimensions of an object vanish together when the algebra is finite
dimensional (Etingof and Ostrik, Remark 2.9(1)).
-/

namespace CategoryTheory

namespace QuotientPivotalSanity

open MonoidalCategory PivotalCategoryB TensorCat

universe w v u

section Rigid

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]

/-- The dual of the image of an object in the quotient is the image of its dual. -/
theorem rightDual_quotientFunctor_obj (I : TensorIdeal k C) (X : C) :
    ((I.quotientFunctor.obj X)ᘁ : I.Quotient) = I.quotientFunctor.obj (Xᘁ : C) :=
  rfl

/-- The coevaluation of the image of an object in the quotient is the image of its
coevaluation. -/
theorem coevaluation_quotientFunctor_obj (I : TensorIdeal k C) (X : C) :
    η_ (I.quotientFunctor.obj X) ((I.quotientFunctor.obj X)ᘁ : I.Quotient) =
      I.quotientFunctor.map (η_ X (Xᘁ : C)) :=
  rfl

/-- The evaluation of the image of an object in the quotient is the image of its evaluation. -/
theorem evaluation_quotientFunctor_obj (I : TensorIdeal k C) (X : C) :
    ε_ (I.quotientFunctor.obj X) ((I.quotientFunctor.obj X)ᘁ : I.Quotient) =
      I.quotientFunctor.map (ε_ X (Xᘁ : C)) :=
  rfl

/-- The quotient functor commutes with the passage to the dual morphism. -/
theorem rightAdjointMate_quotientFunctor_map (I : TensorIdeal k C) {X Y : C} (f : X ⟶ Y) :
    (I.quotientFunctor.map f)ᘁ = I.quotientFunctor.map (fᘁ) :=
  (I.quotientFunctor_map_rightAdjointMate f).symm

/-- The dual of a member of a tensor ideal is a member. -/
theorem rightAdjointMate_mem (I : TensorIdeal k C) {X Y : C} {f : X ⟶ Y}
    (hf : f ∈ I.hom X Y) : fᘁ ∈ I.hom (Yᘁ : C) (Xᘁ : C) :=
  I.comp_mem_left _ (I.comp_mem_left _ (I.comp_mem_right
    (I.whiskerLeft_mem _ (I.whiskerRight_mem hf _)) _))

/-- The quotient functor commutes with the canonical isomorphism from the dual of a tensor
product to the tensor product of the duals in the opposite order. -/
theorem rightDualTensorIso_quotientFunctor_obj (I : TensorIdeal k C) (X Y : C) :
    (rightDualTensorIso (I.quotientFunctor.obj X) (I.quotientFunctor.obj Y)).hom =
      I.quotientFunctor.map (rightDualTensorIso X Y).hom :=
  (I.quotientFunctor_map_rightDualTensorIso_hom X Y).symm

/-- The quotient functor sends the comparison of the double dual of a tensor product with the
tensor product of the double duals to the comparison of the images. -/
theorem doubleDualTensorHom_quotientFunctor_obj (I : TensorIdeal k C) (X Y : C) :
    doubleDualTensorHom (I.quotientFunctor.obj X) (I.quotientFunctor.obj Y) =
      I.quotientFunctor.map (doubleDualTensorHom X Y) :=
  (I.quotientFunctor_map_doubleDualTensorHom X Y).symm

/-- The quotient functor commutes with the quantum trace of a morphism from an object to its
double dual. -/
theorem quantumTrace_quotientFunctor_map (I : TensorIdeal k C) {X : C}
    (a : X ⟶ ((Xᘁ : C)ᘁ : C)) :
    quantumTraceB (I.quotientFunctor.map a) = I.quotientFunctor.map (quantumTraceB a) := by
  simp only [quantumTraceB, Functor.map_comp]
  rfl

end Rigid

/-! ### The quotient of a rigid category -/

section TwoSided

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- The right dual of the image of an object in the quotient of a rigid category is the image of
its right dual, and its coevaluation and its evaluation are the images of those of the
object. -/
theorem rightDual_quotientFunctor_obj_of_rigid (I : TensorIdeal k C) (X : C) :
    ((I.quotientFunctor.obj X)ᘁ : I.Quotient) = I.quotientFunctor.obj (Xᘁ : C) ∧
      η_ (I.quotientFunctor.obj X) ((I.quotientFunctor.obj X)ᘁ : I.Quotient) =
        I.quotientFunctor.map (η_ X (Xᘁ : C)) ∧
      ε_ (I.quotientFunctor.obj X) ((I.quotientFunctor.obj X)ᘁ : I.Quotient) =
        I.quotientFunctor.map (ε_ X (Xᘁ : C)) :=
  ⟨rfl, rfl, rfl⟩

/-- The left dual of the image of an object in the quotient of a rigid category is the image of
its left dual, and its coevaluation and its evaluation are the images of those of the object. -/
theorem leftDual_quotientFunctor_obj (I : TensorIdeal k C) (X : C) :
    (ᘁ(I.quotientFunctor.obj X) : I.Quotient) = I.quotientFunctor.obj (ᘁX : C) ∧
      η_ (ᘁ(I.quotientFunctor.obj X) : I.Quotient) (I.quotientFunctor.obj X) =
        I.quotientFunctor.map (η_ (ᘁX : C) X) ∧
      ε_ (ᘁ(I.quotientFunctor.obj X) : I.Quotient) (I.quotientFunctor.obj X) =
        I.quotientFunctor.map (ε_ (ᘁX : C) X) :=
  ⟨rfl, rfl, rfl⟩

/-- The right duals of the rigid structure of the quotient of a rigid category are the duals
under which the pivotal structure of the quotient is given. -/
theorem rigidCategory_toRightRigidCategory (I : TensorIdeal k C) :
    (TensorIdeal.Quotient.rigidCategory I).toRightRigidCategory = I.quotientRightRigid :=
  rfl

/-- The quotient functor of a rigid category commutes with the passage to the right dual
morphism and to the left dual morphism. -/
theorem rightAdjointMate_and_leftAdjointMate_quotientFunctor_map (I : TensorIdeal k C)
    {X Y : C} (f : X ⟶ Y) :
    (I.quotientFunctor.map f)ᘁ = I.quotientFunctor.map (fᘁ) ∧
      (ᘁ(I.quotientFunctor.map f)) = I.quotientFunctor.map (ᘁf) := by
  refine ⟨(I.quotientFunctor_map_rightAdjointMate f).symm, ?_⟩
  simp only [leftAdjointMate, Functor.map_comp]
  rfl

/-- The left dual of a member of a tensor ideal of a rigid category is a member. -/
theorem leftAdjointMate_mem (I : TensorIdeal k C) {X Y : C} {f : X ⟶ Y}
    (hf : f ∈ I.hom X Y) : (ᘁf) ∈ I.hom (ᘁY : C) (ᘁX : C) :=
  I.comp_mem_left _ (I.comp_mem_left _ (I.comp_mem_right
    (I.whiskerRight_mem (I.whiskerLeft_mem _ hf) _) _))

end TwoSided

section Pivotal

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The pivotal isomorphism of the image of an object in the quotient is the image of its
pivotal isomorphism. -/
theorem pivotalIso_quotientFunctor_obj (I : TensorIdeal k C) (X : C) :
    pivotalIso (I.quotientFunctor.obj X) = I.quotientFunctor.mapIso (pivotalIso X) :=
  rfl

/-- The pivotal structure of the quotient is the only one whose pivotal isomorphisms are the
images of those of the category. -/
theorem eq_pivotalCategory_of_map_pivotalIso (I : TensorIdeal k C)
    (P : PivotalCategoryB I.Quotient)
    (h : ∀ X : C, (P.pivotalIso (I.quotientFunctor.obj X)).hom =
      I.quotientFunctor.map (pivotalIso X).hom) :
    P = TensorIdeal.Quotient.pivotalCategory I := by
  obtain ⟨a, h₁, h₂⟩ := P
  have : a = fun X : I.Quotient => I.quotientFunctor.mapIso (pivotalIso X.as) := by
    funext X
    exact Iso.ext (h X.as)
  subst this
  rfl

/-- The pivotal isomorphism makes the dual of an object a left dual of it as well, with the
coevaluation `η_ Xᘁ Xᘁᘁ ≫ Xᘁ ◁ (pivotalIso X).inv`. That of the image of an object in the
quotient is the image of that of the object. -/
theorem leftDualCoevaluation_quotientFunctor_obj (I : TensorIdeal k C) (X : C) :
    η_ ((I.quotientFunctor.obj X)ᘁ : I.Quotient) (((I.quotientFunctor.obj X)ᘁ : I.Quotient)ᘁ) ≫
        ((I.quotientFunctor.obj X)ᘁ : I.Quotient) ◁ (pivotalIso (I.quotientFunctor.obj X)).inv =
      I.quotientFunctor.map (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ) ≫ (Xᘁ : C) ◁ (pivotalIso X).inv) :=
  rfl

/-- The evaluation `(pivotalIso X).hom ▷ Xᘁ ≫ ε_ Xᘁ Xᘁᘁ` of the dual of an object as a left
dual of it: that of the image of an object in the quotient is the image of that of the
object. -/
theorem leftDualEvaluation_quotientFunctor_obj (I : TensorIdeal k C) (X : C) :
    (pivotalIso (I.quotientFunctor.obj X)).hom ▷ ((I.quotientFunctor.obj X)ᘁ : I.Quotient) ≫
        ε_ ((I.quotientFunctor.obj X)ᘁ : I.Quotient)
          (((I.quotientFunctor.obj X)ᘁ : I.Quotient)ᘁ) =
      I.quotientFunctor.map ((pivotalIso X).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ)) :=
  rfl

/-- The quotient functor commutes with the left trace. -/
theorem leftTrace_quotientFunctor_map (I : TensorIdeal k C) {X : C} (f : X ⟶ X) :
    leftTrace (I.quotientFunctor.map f) = I.quotientFunctor.map (leftTrace f) :=
  (I.quotientFunctor_map_leftTrace f).symm

/-- The quotient functor commutes with the right trace. -/
theorem rightTrace_quotientFunctor_map (I : TensorIdeal k C) {X : C} (f : X ⟶ X) :
    rightTrace (I.quotientFunctor.map f) = I.quotientFunctor.map (rightTrace f) :=
  (I.quotientFunctor_map_rightTrace f).symm

/-- The dimension of the image of an object in the quotient is the image of its dimension. -/
theorem dim_quotientFunctor_obj (I : TensorIdeal k C) (X : C) :
    dim (I.quotientFunctor.obj X) = I.quotientFunctor.map (dim X) := by
  have h := I.quotientFunctor_map_leftTrace (𝟙 X)
  rw [Functor.map_id] at h
  exact h.symm

/-- Both traces of a member of a tensor ideal are members. -/
theorem leftTrace_mem_and_rightTrace_mem (I : TensorIdeal k C) {X : C} {f : X ⟶ X}
    (hf : f ∈ I.hom X X) :
    leftTrace f ∈ I.hom (𝟙_ C) (𝟙_ C) ∧ rightTrace f ∈ I.hom (𝟙_ C) (𝟙_ C) :=
  ⟨I.comp_mem_left _ (I.comp_mem_right (I.whiskerLeft_mem _ (I.comp_mem_left _ hf)) _),
    I.comp_mem_left _ (I.comp_mem_right (I.whiskerRight_mem (I.comp_mem_right hf _) _) _)⟩

/-- The image in the quotient of a member of the ideal has left and right trace zero. -/
theorem leftTrace_eq_zero_and_rightTrace_eq_zero_of_mem (I : TensorIdeal k C) {X : C}
    {f : X ⟶ X} (hf : f ∈ I.hom X X) :
    leftTrace (I.quotientFunctor.map f) = 0 ∧ rightTrace (I.quotientFunctor.map f) = 0 := by
  rw [leftTrace_quotientFunctor_map, rightTrace_quotientFunctor_map]
  exact ⟨(I.quotientFunctor_map_eq_zero_iff _).2 (leftTrace_mem_and_rightTrace_mem I hf).1,
    (I.quotientFunctor_map_eq_zero_iff _).2 (leftTrace_mem_and_rightTrace_mem I hf).2⟩

/-- An object whose identity is a member of the ideal has dimension zero in the quotient. -/
theorem dim_quotientFunctor_obj_eq_zero_of_id_mem (I : TensorIdeal k C) {X : C}
    (h : 𝟙 X ∈ I.hom X X) : dim (I.quotientFunctor.obj X) = 0 := by
  have := (leftTrace_eq_zero_and_rightTrace_eq_zero_of_mem I h).1
  rwa [Functor.map_id] at this

/-- The quotient of a spherical category by a tensor ideal is spherical. -/
theorem isSpherical_quotient (I : TensorIdeal k C) [IsSpherical C] : IsSpherical I.Quotient where
  leftTrace_eq_rightTrace := by
    intro X f
    obtain ⟨f, rfl⟩ := I.quotientFunctor_map_surjective X.as X.as f
    exact ((leftTrace_quotientFunctor_map I f).trans
      (congrArg _ (IsSpherical.leftTrace_eq_rightTrace f))).trans
      (rightTrace_quotientFunctor_map I f).symm

/-- When no non-zero endomorphism of the unit object is a member of the ideal, the quotient is
spherical exactly when the category is. -/
theorem isSpherical_quotient_iff (I : TensorIdeal k C) (h : I.hom (𝟙_ C) (𝟙_ C) = ⊥) :
    IsSpherical I.Quotient ↔ IsSpherical C := by
  refine ⟨fun hs => ⟨fun {X} f => ?_⟩, fun hs => isSpherical_quotient I⟩
  have e := hs.leftTrace_eq_rightTrace (I.quotientFunctor.map f)
  rw [leftTrace_quotientFunctor_map, rightTrace_quotientFunctor_map] at e
  have e' := (I.quotientFunctor_map_eq_iff _ _).1 e
  rw [h, Submodule.mem_bot] at e'
  exact sub_eq_zero.1 e'

/-- The scalar trace of the image of an endomorphism in the quotient is its scalar trace, when
the endomorphisms of the unit object are scalars and its identity is not a member of the
ideal. -/
theorem scalarTrace_quotientFunctor_map (I : TensorIdeal k C)
    (h₁ : 𝟙 (𝟙_ C) ∉ I.hom (𝟙_ C) (𝟙_ C))
    (hs : Function.Surjective (algebraMap k (End (𝟙_ C)))) {X : C} (f : X ⟶ X) :
    scalarTrace k (I.quotientFunctor.map f) = scalarTrace k f := by
  obtain ⟨a, ha⟩ := hs (leftTrace f)
  rw [algebraMap_end_apply] at ha
  have h0 : 𝟙 (𝟙_ C) ≠ 0 := fun h => h₁ (h ▸ Submodule.zero_mem _)
  have h0' : 𝟙 (𝟙_ I.Quotient) ≠ 0 := fun h =>
    h₁ ((I.quotientFunctor_map_eq_zero_iff (𝟙 (𝟙_ C))).1 ((I.quotientFunctor.map_id _).trans h))
  have e : leftTrace (I.quotientFunctor.map f) = a • 𝟙 (𝟙_ I.Quotient) := by
    rw [leftTrace_quotientFunctor_map, ← ha, Functor.map_smul, Functor.map_id]
    rfl
  unfold scalarTrace
  rw [e, ← ha, endScalar_smul_id k h0, endScalar_smul_id k h0']

/-- The scalar dimension of the image of an object in the quotient is its scalar dimension,
when the endomorphisms of the unit object are scalars and its identity is not a member of the
ideal. -/
theorem scalarDim_quotientFunctor_obj (I : TensorIdeal k C)
    (h₁ : 𝟙 (𝟙_ C) ∉ I.hom (𝟙_ C) (𝟙_ C))
    (hs : Function.Surjective (algebraMap k (End (𝟙_ C)))) (X : C) :
    scalarDim k (I.quotientFunctor.obj X) = scalarDim k X := by
  have h := scalarTrace_quotientFunctor_map I h₁ hs (𝟙 X)
  rwa [Functor.map_id] at h

end Pivotal

/-! ### Systems of morphism spaces -/

section HomSystem

variable {k : Type w} [Field k] {S : Type v} [CommRing S] [Algebra k S] {A : Type u} [AddGroup A]
  {H : HomSystem k S A}

/-- In the quotient of the category of a system of morphism spaces by any tensor ideal, the
coevaluation of an object is the class of the morphism with value `1`. -/
theorem coevaluation_quotient_homSystem (I : TensorIdeal k H.Cat) (X : H.Cat)
    (h : (1 : S) ∈ H.hom (𝟙_ H.Cat).as (X ⊗ (Xᘁ : H.Cat)).as) :
    η_ (I.quotientFunctor.obj X) ((I.quotientFunctor.obj X)ᘁ : I.Quotient) =
      I.quotientFunctor.map (HomSystem.homMk 1 h) :=
  rfl

/-- In the quotient of the category of a system of morphism spaces by any tensor ideal, the
evaluation of an object is the class of the morphism with value `1`. -/
theorem evaluation_quotient_homSystem (I : TensorIdeal k H.Cat) (X : H.Cat)
    (h : (1 : S) ∈ H.hom ((Xᘁ : H.Cat) ⊗ X).as (𝟙_ H.Cat).as) :
    ε_ (I.quotientFunctor.obj X) ((I.quotientFunctor.obj X)ᘁ : I.Quotient) =
      I.quotientFunctor.map (HomSystem.homMk 1 h) :=
  rfl

/-- In the quotient of the category of a system of morphism spaces by any tensor ideal, the
canonical isomorphism from the dual of a tensor product to the tensor product of the duals in
the opposite order is the class of the morphism with value `1`. -/
theorem rightDualTensorIso_quotient_homSystem (I : TensorIdeal k H.Cat) (X Y : H.Cat)
    (h : (1 : S) ∈ H.hom ((X ⊗ Y)ᘁ : H.Cat).as ((Yᘁ : H.Cat) ⊗ (Xᘁ : H.Cat)).as) :
    (rightDualTensorIso (I.quotientFunctor.obj X) (I.quotientFunctor.obj Y)).hom =
      I.quotientFunctor.map (HomSystem.homMk 1 h) := by
  rw [rightDualTensorIso_quotientFunctor_obj]
  refine congrArg _ (HomSystem.hom_ext ?_)
  simp [rightDualTensorIso, rightDualIso, rightAdjointMate, ExactPairing.tensor_coevaluation,
    monoidalComp]

/-- The category of a system of morphism spaces is rigid, its standard pivotal structure making
the right dual of an object a left dual. In its quotient by any tensor ideal, with the rigid
structure of the quotient of a rigid category, the right dual of the class of an object is the
class of its right dual, and the coevaluation and the evaluation of this right dual are the
classes of the morphisms with value `1`. -/
theorem rightDual_quotient_homSystem_of_rigid (I : TensorIdeal k H.Cat) (X : H.Cat)
    (h : (1 : S) ∈ H.hom (𝟙_ H.Cat).as (X ⊗ (Xᘁ : H.Cat)).as)
    (h' : (1 : S) ∈ H.hom ((Xᘁ : H.Cat) ⊗ X).as (𝟙_ H.Cat).as) :
    letI : RigidCategory H.Cat := PivotalCategoryB.rigidCategory H.Cat
    ((I.quotientFunctor.obj X)ᘁ : I.Quotient) = I.quotientFunctor.obj (Xᘁ : H.Cat) ∧
      η_ (I.quotientFunctor.obj X) ((I.quotientFunctor.obj X)ᘁ : I.Quotient) =
        I.quotientFunctor.map (HomSystem.homMk 1 h) ∧
      ε_ (I.quotientFunctor.obj X) ((I.quotientFunctor.obj X)ᘁ : I.Quotient) =
        I.quotientFunctor.map (HomSystem.homMk 1 h') :=
  ⟨rfl, rfl, rfl⟩

/-- In the same quotient the left dual of the class of an object is the class of its right
dual, and the coevaluation and the evaluation of this left dual are the classes of the
morphisms with value `1`. -/
theorem leftDual_quotient_homSystem (I : TensorIdeal k H.Cat) (X : H.Cat)
    (h : (1 : S) ∈ H.hom (𝟙_ H.Cat).as ((Xᘁ : H.Cat) ⊗ X).as)
    (h' : (1 : S) ∈ H.hom (X ⊗ (Xᘁ : H.Cat)).as (𝟙_ H.Cat).as) :
    letI : RigidCategory H.Cat := PivotalCategoryB.rigidCategory H.Cat
    (ᘁ(I.quotientFunctor.obj X) : I.Quotient) = I.quotientFunctor.obj (Xᘁ : H.Cat) ∧
      η_ (ᘁ(I.quotientFunctor.obj X) : I.Quotient) (I.quotientFunctor.obj X) =
        I.quotientFunctor.map (HomSystem.homMk 1 h) ∧
      ε_ (ᘁ(I.quotientFunctor.obj X) : I.Quotient) (I.quotientFunctor.obj X) =
        I.quotientFunctor.map (HomSystem.homMk 1 h') := by
  refine ⟨rfl, congrArg I.quotientFunctor.map (HomSystem.hom_ext ?_),
    congrArg I.quotientFunctor.map (HomSystem.hom_ext ?_)⟩
  · change (η_ (Xᘁ : H.Cat) ((Xᘁ : H.Cat)ᘁ : H.Cat) ≫
      (Xᘁ : H.Cat) ◁ (PivotalCategoryB.pivotalIso X).inv).1 = 1
    simp
  · change ((PivotalCategoryB.pivotalIso X).hom ▷ (Xᘁ : H.Cat) ≫
      ε_ (Xᘁ : H.Cat) ((Xᘁ : H.Cat)ᘁ : H.Cat)).1 = 1
    simp

/-- In the quotient of the category of a system of morphism spaces, with its standard pivotal
structure, by any tensor ideal, the coevaluation that the pivotal isomorphism gives to the dual
of the class of an object, as a left dual of it, is the class of the morphism with value `1`. -/
theorem leftDualCoevaluation_quotient_homSystem (I : TensorIdeal k H.Cat) (X : H.Cat)
    (h : (1 : S) ∈ H.hom (𝟙_ H.Cat).as ((Xᘁ : H.Cat) ⊗ X).as) :
    η_ ((I.quotientFunctor.obj X)ᘁ : I.Quotient) (((I.quotientFunctor.obj X)ᘁ : I.Quotient)ᘁ) ≫
        ((I.quotientFunctor.obj X)ᘁ : I.Quotient) ◁ (pivotalIso (I.quotientFunctor.obj X)).inv =
      I.quotientFunctor.map (HomSystem.homMk 1 h) := by
  refine congrArg I.quotientFunctor.map (HomSystem.hom_ext ?_)
  change (η_ (Xᘁ : H.Cat) ((Xᘁ : H.Cat)ᘁ : H.Cat) ≫
    (Xᘁ : H.Cat) ◁ (PivotalCategoryB.pivotalIso X).inv).1 = 1
  simp

/-- In the quotient of the category of a system of morphism spaces, with its standard pivotal
structure, by any tensor ideal, the evaluation that the pivotal isomorphism gives to the dual of
the class of an object, as a left dual of it, is the class of the morphism with value `1`. -/
theorem leftDualEvaluation_quotient_homSystem (I : TensorIdeal k H.Cat) (X : H.Cat)
    (h : (1 : S) ∈ H.hom (X ⊗ (Xᘁ : H.Cat)).as (𝟙_ H.Cat).as) :
    (pivotalIso (I.quotientFunctor.obj X)).hom ▷ ((I.quotientFunctor.obj X)ᘁ : I.Quotient) ≫
        ε_ ((I.quotientFunctor.obj X)ᘁ : I.Quotient)
          (((I.quotientFunctor.obj X)ᘁ : I.Quotient)ᘁ) =
      I.quotientFunctor.map (HomSystem.homMk 1 h) := by
  refine congrArg I.quotientFunctor.map (HomSystem.hom_ext ?_)
  change ((PivotalCategoryB.pivotalIso X).hom ▷ (Xᘁ : H.Cat) ≫
    ε_ (Xᘁ : H.Cat) ((Xᘁ : H.Cat)ᘁ : H.Cat)).1 = 1
  simp

/-- In the quotient of the category of a system of morphism spaces, with its standard pivotal
structure, by any tensor ideal, the left trace and the right trace of the class of an
endomorphism are the class of the endomorphism of the unit object with the same value. -/
theorem leftTrace_quotient_homSystem (I : TensorIdeal k H.Cat) {X : H.Cat} (f : X ⟶ X)
    (h : f.1 ∈ H.hom (𝟙_ H.Cat).as (𝟙_ H.Cat).as) :
    leftTrace (I.quotientFunctor.map f) = I.quotientFunctor.map (HomSystem.homMk f.1 h) ∧
      rightTrace (I.quotientFunctor.map f) = I.quotientFunctor.map (HomSystem.homMk f.1 h) := by
  rw [leftTrace_quotientFunctor_map, rightTrace_quotientFunctor_map]
  exact ⟨congrArg _ (HomSystem.hom_ext (by simp)), congrArg _ (HomSystem.hom_ext (by simp))⟩

end HomSystem

/-! ### The linear category of the integers -/

section Integers

open TensorIdealSanity QuotientMonoidalSanity

variable (k : Type) [Field k]

/-- The identity of the unit object of the linear category of the integers is not a member of
the ideal of threshold `d ≥ 1`. -/
theorem id_tensorUnit_not_mem_thresholdIdeal {d : ℕ} (hd : 1 ≤ d) :
    𝟙 (𝟙_ (LinInt k)) ∉ (thresholdIdeal k d).hom (𝟙_ (LinInt k)) (𝟙_ (LinInt k)) := by
  rw [mem_thresholdIdeal_iff]
  rintro (h | h)
  · simp only [HomSystem.tensorUnit_as, zero_add] at h
    omega
  · have := congrArg Subtype.val h
    simp at this

/-- The endomorphisms of the unit object of the linear category of the integers are the
scalars. -/
theorem algebraMap_end_tensorUnit_linInt_surjective :
    Function.Surjective (algebraMap k (End (𝟙_ (LinInt k)))) := fun t =>
  ⟨(show 𝟙_ (LinInt k) ⟶ 𝟙_ (LinInt k) from t).1,
    HomSystem.hom_ext (by rw [HomSystem.algebraMap_end_val]; rfl)⟩

/-- In the linear category of the integers the scalar trace of an endomorphism is its
value, and the scalar dimension of every object is `1`. -/
theorem scalarTrace_linInt {X : LinInt k} (f : X ⟶ X) :
    scalarTrace k f = f.1 ∧ scalarDim k X = 1 := by
  have h0 : 𝟙 (𝟙_ (LinInt k)) ≠ 0 := fun h => by
    have := congrArg Subtype.val h
    simp at this
  have e : ∀ g : X ⟶ X, leftTrace g = g.1 • 𝟙 (𝟙_ (LinInt k)) := fun g =>
    HomSystem.hom_ext (by simp)
  constructor
  · unfold scalarTrace
    rw [e, endScalar_smul_id k h0]
  · unfold scalarDim dim
    rw [e, endScalar_smul_id k h0]
    rfl

/-- In the quotient of the linear category of the integers by the ideal of threshold `d ≥ 1`
the scalar trace of the class of an endomorphism is its value. -/
theorem scalarTrace_quotient_thresholdIdeal {d : ℕ} (hd : 1 ≤ d) {X : LinInt k} (f : X ⟶ X) :
    scalarTrace k ((thresholdIdeal k d).quotientFunctor.map f) = f.1 := by
  rw [scalarTrace_quotientFunctor_map _ (id_tensorUnit_not_mem_thresholdIdeal k hd)
    (algebraMap_end_tensorUnit_linInt_surjective k)]
  exact (scalarTrace_linInt k f).1

/-- In the quotient of the linear category of the integers by the ideal of threshold `d ≥ 1`
every object has scalar dimension `1`. -/
theorem scalarDim_quotient_thresholdIdeal {d : ℕ} (hd : 1 ≤ d) (X : LinInt k) :
    scalarDim k ((thresholdIdeal k d).quotientFunctor.obj X) = 1 := by
  rw [scalarDim_quotientFunctor_obj _ (id_tensorUnit_not_mem_thresholdIdeal k hd)
    (algebraMap_end_tensorUnit_linInt_surjective k)]
  exact (scalarTrace_linInt k (𝟙 X)).2

/-- The ideal of threshold `0` contains every identity, and in the quotient by it every object
has dimension zero. -/
theorem dim_quotient_thresholdIdeal_zero (X : LinInt k) :
    dim ((thresholdIdeal k 0).quotientFunctor.obj X) = 0 :=
  dim_quotientFunctor_obj_eq_zero_of_id_mem _
    ((mem_thresholdIdeal_iff k 0 _).2 (Or.inl (by simp)))

/-- The quotient of the linear category of the integers by the ideal of threshold `1`, the
ideal of its negligible morphisms, is non-degenerate. -/
theorem isNonDegenerate_quotient_thresholdIdeal_one :
    IsNonDegenerate (thresholdIdeal k 1).Quotient := by
  have key : ∀ (X Y : LinInt k) (f : X ⟶ Y) (g : Y ⟶ X),
      leftTrace ((thresholdIdeal k 1).quotientFunctor.map f ≫
        (thresholdIdeal k 1).quotientFunctor.map g) = 0 → f.1 * g.1 = 0 := by
    intro X Y f g h
    rw [← Functor.map_comp, leftTrace_quotientFunctor_map] at h
    have h := ((thresholdIdeal k 1).quotientFunctor_map_eq_zero_iff _).1 h
    rw [mem_thresholdIdeal_iff] at h
    rcases h with h | h
    · simp only [HomSystem.tensorUnit_as, zero_add] at h
      omega
    · have := congrArg Subtype.val h
      simpa using this
  have main : ∀ (X Y : LinInt k) (f : X ⟶ Y), (∀ g : Y ⟶ X, f.1 * g.1 = 0) →
      (thresholdIdeal k 1).quotientFunctor.map f = 0 := by
    intro X Y f hf
    by_cases hXY : X.as = Y.as
    · obtain ⟨a⟩ := X
      obtain ⟨b⟩ := Y
      obtain rfl : a = b := hXY
      have h1 := hf (𝟙 _)
      rw [HomSystem.id_val, mul_one] at h1
      rw [show f = 0 from HomSystem.hom_ext h1, Functor.map_zero]
    · exact quotient_thresholdIdeal_map_eq_zero k hXY f
  intro X Y
  constructor
  · intro f hf
    obtain ⟨f, rfl⟩ := (thresholdIdeal k 1).quotientFunctor_map_surjective X.as Y.as f
    exact main _ _ f fun g => key _ _ f g (hf ((thresholdIdeal k 1).quotientFunctor.map g))
  · intro g hg
    obtain ⟨g, rfl⟩ := (thresholdIdeal k 1).quotientFunctor_map_surjective Y.as X.as g
    refine main _ _ g fun f => ?_
    rw [mul_comm]
    exact key _ _ f g (hg ((thresholdIdeal k 1).quotientFunctor.map f))

/-- The quotient of the linear category of the integers by the ideal of threshold `2` is
degenerate: the class of the generator from `0` to `1` is not zero, but its composites with
the morphisms from `1` to `0` all have trace zero, there being no such morphism but zero. -/
theorem not_isNonDegenerate_quotient_thresholdIdeal_two :
    ¬ IsNonDegenerate (thresholdIdeal k 2).Quotient := by
  intro h
  let U : LinInt k := ⟨0⟩
  let V : LinInt k := ⟨1⟩
  let γ : U ⟶ V := LinInt.homOfLE (by simp [U, V]) 1
  have h1 := (h ((thresholdIdeal k 2).quotientFunctor.obj U)
    ((thresholdIdeal k 2).quotientFunctor.obj V)).1
    ((thresholdIdeal k 2).quotientFunctor.map γ) (fun g => by
      obtain ⟨g, rfl⟩ := (thresholdIdeal k 2).quotientFunctor_map_surjective V U g
      rw [HomSystem.eq_zero_of_not_le g (by simp [U, V]), Functor.map_zero, Limits.comp_zero]
      simp [leftTrace])
  rw [(thresholdIdeal k 2).quotientFunctor_map_eq_zero_iff, mem_thresholdIdeal_iff] at h1
  rcases h1 with h1 | h1
  · simp [U, V] at h1
  · have := congrArg Subtype.val h1
    simp [γ, LinInt.homOfLE] at this

end Integers

/-! ### The quotient by the negligible morphisms -/

section Negligible

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Barrett and Westbury, Theorem 2.9: the quotient of an additive spherical category by its
negligible morphisms, with the duals and the pivotal structure of the quotient, is again an
additive spherical category, and it is non-degenerate. -/
theorem isNonDegenerate_quotient_negligible [IsAdditiveSpherical k C] :
    IsAdditiveSpherical k (TensorIdeal.negligible k C).Quotient ∧
      IsNonDegenerate (TensorIdeal.negligible k C).Quotient :=
  ⟨IsAdditiveSpherical.negligible_quotient k C,
    IsAdditiveSpherical.negligible_quotient_isNonDegenerate k C⟩

/-- A non-degenerate spherical category has no negligible morphism but zero. -/
theorem negligible_eq_bot_of_isNonDegenerate [IsSpherical C] (h : IsNonDegenerate C) :
    TensorIdeal.negligible k C = ⊥ := by
  refine TensorIdeal.ext' fun X Y => ?_
  ext f
  rw [TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero, TensorIdeal.mem_bot_iff]
  refine ⟨(h X Y).1 f, fun hf g => ?_⟩
  rw [hf, Limits.zero_comp]
  simp [leftTrace]

/-- Etingof and Ostrik, Example 2.7(1): dividing a non-degenerate spherical category by its
negligible morphisms does not change it. The quotient functor, which is bijective on objects
and commutes with duals, pivotal isomorphisms and traces, is bijective on morphisms. -/
theorem quotientFunctor_negligible_map_bijective [IsSpherical C] (h : IsNonDegenerate C)
    (X Y : C) :
    Function.Bijective ((TensorIdeal.negligible k C).quotientFunctor.map : (X ⟶ Y) → _) := by
  refine ⟨fun f g hfg => ?_, (TensorIdeal.negligible k C).quotientFunctor_map_surjective X Y⟩
  rw [TensorIdeal.quotientFunctor_map_eq_iff, negligible_eq_bot_of_isNonDegenerate k C h,
    TensorIdeal.mem_bot_iff] at hfg
  exact sub_eq_zero.1 hfg

/-- The passage to the quotient by the negligible morphisms is idempotent: the quotient of an
additive spherical category by its negligible morphisms has no negligible morphism but
zero. -/
theorem negligible_quotient_negligible_eq_bot [IsAdditiveSpherical k C] :
    TensorIdeal.negligible k (TensorIdeal.negligible k C).Quotient = ⊥ :=
  haveI := IsAdditiveSpherical.negligible_quotient k C
  negligible_eq_bot_of_isNonDegenerate k _
    (IsAdditiveSpherical.negligible_quotient_isNonDegenerate k C)

end Negligible

/-! ### Pivotal structures given by units -/

section Units

variable {k : Type w} [Field k] {S : Type v} [CommRing S] [Algebra k S] {A : Type u} [AddGroup A]
  {H : HomSystem k S A}

/-- In the quotient of the category of a system of morphism spaces with the pivotal structure of
a family of units `χ`, the left trace of the class of `f` has value `χ⁻¹ * f` and the right trace
has value `χ * f`. -/
theorem leftTrace_quotient_pivotalOfUnits (χ : A → Sˣ) (hmul : ∀ a b, χ (a + b) = χ a * χ b)
    (hmem : ∀ a, (χ a : S) ∈ H.hom a a) (hinv : ∀ a, (((χ a)⁻¹ : Sˣ) : S) ∈ H.hom a a)
    (hnat : ∀ {a b : A} {x : S}, x ∈ H.hom a b → x * χ b = χ a * x)
    (I : TensorIdeal k H.Cat) {X : H.Cat} (f : X ⟶ X)
    (h : (((χ X.as)⁻¹ : Sˣ) : S) * f.1 ∈ H.hom (𝟙_ H.Cat).as (𝟙_ H.Cat).as)
    (h' : (χ X.as : S) * f.1 ∈ H.hom (𝟙_ H.Cat).as (𝟙_ H.Cat).as) :
    letI : PivotalCategoryB H.Cat := HomSystem.pivotalOfUnits χ hmul hmem hinv hnat
    leftTrace (I.quotientFunctor.map f) =
        I.quotientFunctor.map (HomSystem.homMk ((((χ X.as)⁻¹ : Sˣ) : S) * f.1) h) ∧
      rightTrace (I.quotientFunctor.map f) =
        I.quotientFunctor.map (HomSystem.homMk ((χ X.as : S) * f.1) h') := by
  let _ : PivotalCategoryB H.Cat := HomSystem.pivotalOfUnits χ hmul hmem hinv hnat
  rw [leftTrace_quotientFunctor_map, rightTrace_quotientFunctor_map]
  exact ⟨congrArg _ (HomSystem.hom_ext (HomSystem.leftTrace_pivotalOfUnits_val χ hmul hmem hinv
      hnat f)),
    congrArg _ (HomSystem.hom_ext (HomSystem.rightTrace_pivotalOfUnits_val χ hmul hmem hinv
      hnat f))⟩

/-- The quotient of a pivotal category need not be spherical: with the multiplication by
`2 ^ n` as pivotal isomorphism of the object labelled `n` of the discrete system of morphism
spaces on the integers over the rational numbers, the quotient by the zero ideal has an object
whose two traces of the identity differ. -/
theorem not_isSpherical_quotient_pivotalOfUnits :
    ∃ P : PivotalCategoryB (HomSystem.discrete ℚ ℚ ℤ).Cat,
      letI := P
      ¬ IsSpherical (⊥ : TensorIdeal ℚ (HomSystem.discrete ℚ ℚ ℤ).Cat).Quotient := by
  let H := HomSystem.discrete ℚ ℚ ℤ
  let χ : ℤ → ℚˣ := fun a => Units.mk0 2 two_ne_zero ^ a
  let P : PivotalCategoryB H.Cat := HomSystem.pivotalOfUnits χ
    (fun a b => zpow_add _ a b) (fun a h => absurd rfl h) (fun a h => absurd rfl h)
    (fun {a b x} hx => by
      rcases eq_or_ne a b with rfl | hab
      · exact mul_comm _ _
      · rw [hx hab, zero_mul, mul_zero])
  refine ⟨P, fun hs => ?_⟩
  let _ := P
  have e := ((isSpherical_quotient_iff (⊥ : TensorIdeal ℚ H.Cat) rfl).1 hs).leftTrace_eq_rightTrace
    (𝟙 (⟨1⟩ : H.Cat))
  have e' := congrArg Subtype.val e
  rw [show (leftTrace (𝟙 (⟨1⟩ : H.Cat))).1 = _ from
      HomSystem.leftTrace_pivotalOfUnits_val _ _ _ _ _ (𝟙 (⟨1⟩ : H.Cat)),
    show (rightTrace (𝟙 (⟨1⟩ : H.Cat))).1 = _ from
      HomSystem.rightTrace_pivotalOfUnits_val _ _ _ _ _ (𝟙 (⟨1⟩ : H.Cat))] at e'
  norm_num [χ] at e'

end Units

/-! ### Representations of a Hopf algebra -/

section Hopf

open _root_.Hopf HopfAlgebra

/-- Etingof and Ostrik, Remark 2.9(1): for the pivotal structure of a pivotal element `g` of a
Hopf algebra, in the quotient of its representations by any tensor ideal the left trace of the
class of `f` is the quantum trace at `g⁻¹` and the right trace is the one at `g`. -/
theorem leftTrace_quotient_fdRep {k : Type u} [Field k] {A : Type v} [Ring A] [HopfAlgebra k A]
    {g : A} (hg : IsPivotalElem k g) (I : TensorIdeal k (FDRep k A)) {M : FDRep k A}
    (f : M ⟶ M) :
    letI : PivotalCategoryB (FDRep k A) := FDRep.pivotalCategory hg
    leftTrace (I.quotientFunctor.map f) =
        Hopf.quantumTraceB M.ρ (antipode k g) f.1 • 𝟙 (𝟙_ I.Quotient) ∧
      rightTrace (I.quotientFunctor.map f) =
        Hopf.quantumTraceB M.ρ g f.1 • 𝟙 (𝟙_ I.Quotient) := by
  let _ : PivotalCategoryB (FDRep k A) := FDRep.pivotalCategory hg
  rw [leftTrace_quotientFunctor_map, rightTrace_quotientFunctor_map, FDRep.leftTrace_eq hg f,
    FDRep.rightTrace_eq hg f, Functor.map_smul, Functor.map_smul, Functor.map_id]
  exact ⟨rfl, rfl⟩

/-- Etingof and Ostrik, Remark 2.9(1): for a finite-dimensional complex Hopf algebra and any of
its pivotal elements, the left dimension of a representation in the quotient by a tensor ideal
without the identity of the unit object vanishes exactly when the right dimension does. -/
theorem dim_quotient_fdRep_eq_zero_iff {A : Type v} [Ring A] [HopfAlgebra ℂ A]
    [Module.Finite ℂ A] {g : A} (hg : IsPivotalElem ℂ g) (I : TensorIdeal ℂ (FDRep ℂ A))
    (h1 : 𝟙 (𝟙_ (FDRep ℂ A)) ∉ I.hom (𝟙_ (FDRep ℂ A)) (𝟙_ (FDRep ℂ A))) (M : FDRep ℂ A) :
    letI : PivotalCategoryB (FDRep ℂ A) := FDRep.pivotalCategory hg
    dim (I.quotientFunctor.obj M) = 0 ↔ rightTrace (𝟙 (I.quotientFunctor.obj M)) = 0 := by
  let _ : PivotalCategoryB (FDRep ℂ A) := FDRep.pivotalCategory hg
  have h0 : 𝟙 (𝟙_ I.Quotient) ≠ 0 := fun h =>
    h1 ((I.quotientFunctor_map_eq_zero_iff _).1 ((I.quotientFunctor.map_id _).trans h))
  have h := leftTrace_quotient_fdRep hg I (𝟙 M)
  rw [Functor.map_id] at h
  rw [dim, h.1, h.2, smul_eq_zero, smul_eq_zero, or_iff_left h0, or_iff_left h0]
  exact quantumTraceB_one_eq_zero_iff hg.isGroupLikeElem M.ρ

end Hopf

/-! ### The semisimplification -/

section Semisimplification

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- Etingof and Ostrik, Lemma 2.2: when nilpotent endomorphisms have trace zero, a morphism
between objects without non-trivial idempotents becomes zero in the semisimplification exactly
when it is not an isomorphism or the dimension of its source is zero. -/
theorem quotientFunctor_negligible_map_eq_zero_iff
    (hnil : ∀ (X : C) (ν : End X), IsNilpotent ν → leftTrace (ν : X ⟶ X) = 0)
    {X Y : C} (hX₀ : 𝟙 X ≠ 0) (hX : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X)
    (hY : ∀ e : Y ⟶ Y, e ≫ e = e → e = 0 ∨ e = 𝟙 Y) (f : X ⟶ Y) :
    (TensorIdeal.negligible k C).quotientFunctor.map f = 0 ↔ ¬ IsIso f ∨ dim X = 0 :=
  Semisimplification.map_eq_zero_iff hnil hX₀ hX hY f

/-- Etingof and Ostrik, Proposition 2.4: when moreover idempotents split, the semisimplification
is semisimple, its simple objects are the classes of the objects without non-trivial idempotents
of non-zero dimension, and each of these has only scalar endomorphisms. -/
theorem isSemisimple_quotient_negligible [IsIdempotentComplete C]
    (hnil : ∀ (X : C) (ν : End X), IsNilpotent ν → leftTrace (ν : X ⟶ X) = 0) :
    TensorCat.IsSemisimple (TensorIdeal.negligible k C).Quotient ∧
      (∀ S : (TensorIdeal.negligible k C).Quotient, Simple S ↔
        ∃ X : C, (∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) ∧ dim X ≠ 0 ∧
          Nonempty ((TensorIdeal.negligible k C).quotientFunctor.obj X ≅ S)) ∧
      ∀ X : C, (∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) → dim X ≠ 0 →
        ∀ φ : (TensorIdeal.negligible k C).quotientFunctor.obj X ⟶
          (TensorIdeal.negligible k C).quotientFunctor.obj X, ∃ c : k, φ = c • 𝟙 _ :=
  ⟨Semisimplification.isSemisimple hnil, Semisimplification.simple_iff hnil,
    fun _ hX hd φ => Semisimplification.exists_eq_smul_id hnil
      (fun h => hd (by rw [dim, h, leftTrace_zero])) hX φ⟩

end Semisimplification

end QuotientPivotalSanity

end CategoryTheory
