import Canon.Lemmas.TensorCat.GCrossed.TrivialComponent
import Canon.TensorCat.GCentre
import Canon.Lemmas.TensorCat.GradingDual

/-!
# The constructed crossing and braiding of the centre of a graded category

For an object `V` of degree `g` with invertible left dimension the objects `Vᘁ ⊗ A ⊗ V` of a
pivotal graded category carry idempotents made of the half-braiding of `A`; their images, glued
over all such `V`, are the values of the crossing by `g` on the centre.

* `DefectTQFT.GCentre.CrossingFunctor`: the monoidal endofunctor at one such object, for a
  choice of splittings.
* `DefectTQFT.GCentre.CrossingLimit`: a monoidal endofunctor is the projective limit of these.
* `DefectTQFT.IsGCentreConstruction`: a braided crossed structure on the centre is the constructed
  one.
-/

universe w w' v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

namespace GCentre

/-- The right coevaluation `𝟙 ⟶ Vᘁ ⊗ V` of an object of a pivotal category. -/
def rcoev (V : C) : 𝟙_ C ⟶ (Vᘁ : C) ⊗ V :=
  η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ (PivotalCategoryB.pivotalIso V).inv

/-- The right evaluation `V ⊗ Vᘁ ⟶ 𝟙` of an object of a pivotal category. -/
def rev (V : C) : V ⊗ (Vᘁ : C) ⟶ 𝟙_ C :=
  (PivotalCategoryB.pivotalIso V).hom ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C)

/-- A morphism multiplied by the inverse of the left dimension of `V`. -/
def divDim (V : C) (hd : IsIso (PivotalCategoryB.dim V)) {X Y : C} (f : X ⟶ Y) : X ⟶ Y :=
  f ≫ (λ_ Y).inv ≫ inv (PivotalCategoryB.dim V) ▷ Y ≫ (λ_ Y).hom

/-- A morphism with values in `V ⊗ Z`, closed on the left by the evaluation `Vᘁ ⊗ V ⟶ 𝟙`. -/
def closeLeft (V : C) {Y Z : C} (f : Y ⟶ V ⊗ Z) : (Vᘁ : C) ⊗ Y ⟶ Z :=
  (Vᘁ : C) ◁ f ≫ (α_ (Vᘁ : C) V Z).inv ≫ ε_ V (Vᘁ : C) ▷ Z ≫ (λ_ Z).hom

/-- The morphism `(Vᘁ ⊗ A ⊗ V) ⊗ (Vᘁ ⊗ B ⊗ V) ⟶ Vᘁ ⊗ (A ⊗ B) ⊗ V` that contracts the inner
`V ⊗ Vᘁ` by the right evaluation. -/
def tensorContraction (V A B : C) :
    ((Vᘁ : C) ⊗ (A ⊗ V)) ⊗ ((Vᘁ : C) ⊗ (B ⊗ V)) ⟶ (Vᘁ : C) ⊗ ((A ⊗ B) ⊗ V) :=
  (α_ _ _ _).hom ≫ (Vᘁ : C) ◁ ((α_ A V _).hom ≫
    A ◁ ((α_ V (Vᘁ : C) (B ⊗ V)).inv ≫ rev V ▷ (B ⊗ V) ≫ (λ_ (B ⊗ V)).hom) ≫ (α_ A B V).inv)

variable [Preadditive C] [MonoidalPreadditive C] {γ : Grading G C}

omit [PivotalCategoryB C] in
/-- An object of degree `g` tensored with the dual of another has degree `1`. -/
theorem tensor_dual_mem {g : G} {U X : C} (hU : γ.component g U) (hX : γ.component g X) :
    γ.component 1 (X ⊗ (Uᘁ : C)) := by
  simpa using γ.tensor_mem hX (γ.of_exactPairing_right U (Uᘁ : C) hU)

/-- For `U` and `X` of one degree, the morphism `A ⊗ X ⟶ X ⊗ (Uᘁ ⊗ A ⊗ U)`: the right
coevaluation of `U` followed by the half-braiding of `A` with `X ⊗ Uᘁ`. -/
def preBraiding {g : G} {U X : C} (hU : γ.component g U) (hX : γ.component g X) (A : γ.GCentre) :
    A.1 ⊗ X ⟶ X ⊗ ((Uᘁ : C) ⊗ (A.1 ⊗ U)) :=
  A.1 ◁ ((ρ_ X).inv ≫ X ◁ rcoev U ≫ (α_ X (Uᘁ : C) U).inv) ≫
    (α_ A.1 (X ⊗ (Uᘁ : C)) U).inv ≫ (A.2.β _ (tensor_dual_mem hU hX)).hom ▷ U ≫
      (α_ (X ⊗ (Uᘁ : C)) A.1 U).hom ≫ (α_ X (Uᘁ : C) (A.1 ⊗ U)).hom

/-- For `U` and `V` of one degree, `d_V⁻¹` times the morphism `Vᘁ ⊗ A ⊗ V ⟶ Uᘁ ⊗ A ⊗ U` made
of the half-braiding with `V ⊗ Uᘁ`. For `U = V` it is the idempotent that is split. -/
def transition {g : G} {U V : C} (hU : γ.component g U) (hV : γ.component g V)
    (hd : IsIso (PivotalCategoryB.dim V)) (A : γ.GCentre) :
    (Vᘁ : C) ⊗ (A.1 ⊗ V) ⟶ (Uᘁ : C) ⊗ (A.1 ⊗ U) :=
  divDim V hd (closeLeft V (preBraiding hU hV A))

/-- For `V` of degree `g` and `X` of degree `1`, `d_V⁻¹` times the morphism
`(Vᘁ ⊗ A ⊗ V) ⊗ X ⟶ X ⊗ (Vᘁ ⊗ A ⊗ V)` made of the half-braiding with `V ⊗ X ⊗ Vᘁ`. -/
def conjugateHalfBraiding {g : G} {V X : C} (hV : γ.component g V)
    (hd : IsIso (PivotalCategoryB.dim V)) (hX : γ.component 1 X) (A : γ.GCentre) :
    ((Vᘁ : C) ⊗ (A.1 ⊗ V)) ⊗ X ⟶ X ⊗ ((Vᘁ : C) ⊗ (A.1 ⊗ V)) :=
  divDim V hd ((α_ _ _ _).hom ≫ (Vᘁ : C) ◁ (α_ A.1 V X).hom ≫
    closeLeft V (preBraiding hV (show γ.component g (V ⊗ X) by
      simpa using γ.tensor_mem hV hX) A ≫ (α_ V X _).hom))

/-- For `U`, `V`, `W` of degrees `g`, `h`, `h * g`, `d_U⁻¹ d_V⁻¹` times the morphism
`Uᘁ ⊗ (Vᘁ ⊗ A ⊗ V) ⊗ U ⟶ Wᘁ ⊗ A ⊗ W` made of the half-braiding with `V ⊗ U ⊗ Wᘁ`. -/
def composition {g h : G} {U V W : C} (hU : γ.component g U) (hV : γ.component h V)
    (hW : γ.component (h * g) W) (hdU : IsIso (PivotalCategoryB.dim U))
    (hdV : IsIso (PivotalCategoryB.dim V)) (A : γ.GCentre) :
    (Uᘁ : C) ⊗ (((Vᘁ : C) ⊗ (A.1 ⊗ V)) ⊗ U) ⟶ (Wᘁ : C) ⊗ (A.1 ⊗ W) :=
  (Uᘁ : C) ◁ ((α_ _ _ _).hom ≫ (Vᘁ : C) ◁ (α_ A.1 V U).hom) ≫
    divDim U hdU (divDim V hdV (closeLeft U (closeLeft V
      (preBraiding hW (γ.tensor_mem hV hU) A ≫ (α_ V U _).hom))))

/-- For `U` of degree `1`, the morphism `A ⟶ Uᘁ ⊗ A ⊗ U` made of the right coevaluation and
the half-braiding with `Uᘁ`. -/
def unitMap {U : C} (hU : γ.component 1 U) (A : γ.GCentre) :
    A.1 ⟶ (Uᘁ : C) ⊗ (A.1 ⊗ U) :=
  (ρ_ A.1).inv ≫ A.1 ◁ rcoev U ≫ (α_ A.1 (Uᘁ : C) U).inv ≫
    (A.2.β (Uᘁ : C) (by simpa using γ.of_exactPairing_right U (Uᘁ : C) hU)).hom ▷ U ≫
      (α_ (Uᘁ : C) A.1 U).hom

/-- The objects of degree `g` with invertible left dimension. -/
abbrev DimensionedObject (γ : Grading G C) (g : G) : Type _ :=
  {V : C // γ.component g V ∧ IsIso (PivotalCategoryB.dim V)}

/-- The monoidal endofunctor `φ_V` of the centre at an object `V` of degree `g` with invertible left
dimension, for one choice of splittings.  For each `A` the value `φ_V A` is an object of the centre
with `proj : Vᘁ ⊗ A ⊗ V ⟶ φ_V A` and `incl` back that split the idempotent `π^V` of `A`; its
half-braiding is `d_V⁻¹` times that of `A` with `V ⊗ X ⊗ Vᘁ`, cut to the image; morphisms and
monoidal constraints are those that the splittings induce.

See more: turaev-virelizier-3-dimensional-homotopy p.48 -/
structure CrossingFunctor (γ : Grading G C) {g : G} (V : DimensionedObject γ g) where
  /-- The endofunctor. -/
  functor : γ.GCentre ⥤ γ.GCentre
  /-- Its monoidal structure. -/
  monoidal : functor.Monoidal
  /-- The projection of the splitting. -/
  proj (A : γ.GCentre) : (V.1ᘁ : C) ⊗ (A.1 ⊗ V.1) ⟶ (functor.obj A).1
  /-- The inclusion of the splitting. -/
  incl (A : γ.GCentre) : (functor.obj A).1 ⟶ (V.1ᘁ : C) ⊗ (A.1 ⊗ V.1)
  /-- The value is a retract. -/
  incl_proj (A : γ.GCentre) : incl A ≫ proj A = 𝟙 _
  /-- It is the image of the idempotent. -/
  proj_incl (A : γ.GCentre) : proj A ≫ incl A = transition V.2.1 V.2.1 V.2.2 A
  /-- The half-braiding of the value. -/
  halfBraiding_eq (A : γ.GCentre) (X : C) (hX : γ.component 1 X) :
    ((functor.obj A).2.β X hX).hom =
      incl A ▷ X ≫ conjugateHalfBraiding V.2.1 V.2.2 hX A ≫ X ◁ proj A
  /-- The functor on morphisms. -/
  map_eq (A B : γ.GCentre) (f : A ⟶ B) :
    (functor.map f).f = incl A ≫ (V.1ᘁ : C) ◁ f.f ▷ V.1 ≫ proj B
  /-- The monoidal constraint. -/
  μ_eq (A B : γ.GCentre) : letI := monoidal
    (μ functor A B).f =
      (incl A ⊗ₘ incl B) ≫ tensorContraction V.1 A.1 B.1 ≫ proj (A ⊗ B)
  /-- The unit constraint. -/
  ε_eq : letI := monoidal
    (ε functor).f = rcoev V.1 ≫ (V.1ᘁ : C) ◁ (λ_ V.1).inv ≫ proj (𝟙_ γ.GCentre)

/-- The component `δ^{U,V} : φ_V A ⟶ φ_U A`, made of the half-braiding of `A` with `V ⊗ Uᘁ`. -/
def CrossingFunctor.connecting {g : G} {U V : DimensionedObject γ g} (ΦU : CrossingFunctor γ U)
    (ΦV : CrossingFunctor γ V) (A : γ.GCentre) : (ΦV.functor.obj A).1 ⟶ (ΦU.functor.obj A).1 :=
  ΦV.incl A ≫ transition U.2.1 V.2.1 V.2.2 A ≫ ΦU.proj A

/-- The crossing by `g` as a projective limit: a monoidal endofunctor `φ` of the centre is the
limit of the system of the endofunctors `φ_V`, for `V` of degree `g` with invertible left
dimension and a choice of splittings, and the isomorphisms `δ^{U,V}`.  The universal cone consists
of monoidal natural isomorphisms `φ ≅ φ_V` of endofunctors of the centre.

See more: turaev-virelizier-3-dimensional-homotopy p.48
See more: turaev-virelizier-3-dimensional-homotopy p.49
Convention: the limit is a universal property of `φ`, so fixes it up to a unique isomorphism; it is taken among monoidal endofunctors with monoidal natural transformations, of which the source's pivotal linear ones form a full part. -/
structure CrossingLimit (γ : Grading G C) (g : G) (φ : γ.GCentre ⥤ γ.GCentre) [φ.Monoidal] where
  /-- The endofunctors of the system. -/
  system (V : DimensionedObject γ g) : CrossingFunctor γ V
  /-- The universal cone. -/
  cone (V : DimensionedObject γ g) : φ ≅ (system V).functor
  /-- The cone is monoidal. -/
  cone_isMonoidal (V : DimensionedObject γ g) : letI := (system V).monoidal
    NatTrans.IsMonoidal (cone V).hom
  /-- The cone commutes with the isomorphisms of the system. -/
  cone_connecting (U V : DimensionedObject γ g) (A : γ.GCentre) :
    ((cone V).hom.app A).f ≫ (system U).connecting (system V) A = ((cone U).hom.app A).f
  /-- Every other cone factors uniquely through it. -/
  isLimit (ψ : γ.GCentre ⥤ γ.GCentre) [ψ.Monoidal]
    (c : ∀ V : DimensionedObject γ g, ψ ⟶ (system V).functor)
    (hc : ∀ V, letI := (system V).monoidal; NatTrans.IsMonoidal (c V))
    (hδ : ∀ U V A, ((c V).app A).f ≫ (system U).connecting (system V) A = ((c U).app A).f) :
    ∃! u : ψ ⟶ φ, NatTrans.IsMonoidal u ∧ ∀ V, u ≫ (cone V).hom = c V

end GCentre

variable [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]

/-- A braided `G`-crossed structure on the `G`-centre of a non-singular pivotal graded category is
the one constructed by Turaev and Virelizier: a half-braiding has the degree of its object, the
crossing by `g` is the limit of the endofunctors at the objects of degree `g` with invertible left
dimension, and the isomorphisms `φ_g φ_h ≅ φ_{hg}` and `id ≅ φ_1` and the braiding are those that
the transformations `ζ`, `η` and `Γ` induce through the universal cones.

See more: turaev-virelizier-3-dimensional-homotopy p.47
See more: turaev-virelizier-3-dimensional-homotopy p.49
See more: turaev-virelizier-3-dimensional-homotopy p.50
Convention: in the terms of `BraidedGCrossed` the crossing is `φ_g = T_{g⁻¹}` and the braiding moves the first factor over, so is inverse to the source's; of non-singularity every degree having an object of invertible left dimension is asked, the splittings are part of the data. -/
def IsGCentreConstruction (γ : Grading G C) (S : BraidedGCrossed k G γ.GCentre) : Prop :=
  (∀ g, Nonempty (GCentre.DimensionedObject γ g)) ∧
  (∀ g (A : γ.GCentre), S.grading.component g A ↔ γ.component g A.1) ∧
  ∃ L : ∀ g, GCentre.CrossingLimit γ g (S.action.F g⁻¹),
    (∀ g h (U : GCentre.DimensionedObject γ g) (V : GCentre.DimensionedObject γ h)
        (W : GCentre.DimensionedObject γ (h * g)) (A : γ.GCentre),
      ((S.action.γ g⁻¹ h⁻¹).hom.app A ≫
          eqToHom (congrArg (fun m => (S.action.F m).obj A) (mul_inv_rev h g).symm)).f ≫
          (((L (h * g)).cone W).hom.app A).f =
        ((((L g).cone U).hom.app ((S.action.F h⁻¹).obj A)).f ≫
            (((L g).system U).functor.map (((L h).cone V).hom.app A)).f) ≫
          ((L g).system U).incl _ ≫ (U.1ᘁ : C) ◁ (((L h).system V).incl A ▷ U.1) ≫
            GCentre.composition U.2.1 V.2.1 W.2.1 U.2.2 V.2.2 A ≫
              ((L (h * g)).system W).proj A) ∧
    (∀ (U : GCentre.DimensionedObject γ 1) (A : γ.GCentre),
      (S.action.unitIso.inv.app A ≫
          eqToHom (congrArg (fun m => (S.action.F m).obj A) (inv_one (G := G)).symm)).f ≫
          (((L 1).cone U).hom.app A).f =
        GCentre.unitMap U.2.1 A ≫ ((L 1).system U).proj A) ∧
    ∀ g (B : γ.GCentre) (hB : S.grading.component g B) (hB' : γ.component g B.1)
        (V : GCentre.DimensionedObject γ g) (A : γ.GCentre),
      GCentre.preBraiding V.2.1 hB' A ≫ B.1 ◁ ((L g).system V).proj A ≫
          B.1 ◁ (((L g).cone V).inv.app A).f ≫
            (S.braiding g B hB ((S.action.F g⁻¹).obj A)).hom.f ≫
              ((S.action.invCompIso g).hom.app A).f ▷ B.1 =
        𝟙 (A.1 ⊗ B.1)

end DefectTQFT
