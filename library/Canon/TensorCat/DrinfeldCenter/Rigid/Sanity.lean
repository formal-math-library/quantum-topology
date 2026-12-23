import Canon.TensorCat.DrinfeldCenter.Rigid
import Canon.TensorCat.DrinfeldCenter.Embedding
import Canon.Lemmas.DrinfeldCenter.PointedCenter
import Canon.Lemmas.DrinfeldCenter.PivotalCategory
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the duals of the Drinfeld centre

* The right dual and the left dual of an object of the centre, read in `C`: the underlying
  objects, the half-braidings, and the evaluations and coevaluations.
* The evaluation and the coevaluation of `C` intertwine the half-braidings, written out in `C`.
* The forgetful functor sends mates to mates.
* The half-braiding of a dual at the unit object.
* The half-braidings of the duals are forced: they are the only half-braidings of the duals of
  the underlying object for which the evaluations of `C` are morphisms of the centre.  Every
  dual of an object of the centre is isomorphic to the chosen one.
* The centre of a spherical category is spherical.
* A braided category: the duals of an object with the braiding as half-braiding carry the
  braiding again.
* The comparison of the dual of a tensor product with the tensor product of the duals lies over
  that of `C`.
* The pointed category of an abelian group: the duals of the object of the centre given by an
  element `g` and a character `χ` have degree `-g` and the inverse character, their evaluations
  and coevaluations are the scalar one, and the double dual has the character `χ` again.
* The group `ℤ/3` over the field `ℤ/7`: a half-braiding of the dual of scalar `4`, and an object
  of the same degree as the dual that is not isomorphic to it.
-/

namespace TensorCat

namespace DrinfeldCenterRigidSanity

open CategoryTheory MonoidalCategory DrinfeldCenter

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The right dual of the object of the centre given by an object `A` of `C` and a half-braiding
`b`, read in `C`: it lies over the right dual of `A`; its half-braiding at `U` creates `A` and
its dual on the right by the coevaluation, applies the inverse of `b` at `U` in the middle, and
removes a pair on the left by the evaluation; and the coevaluation and the evaluation of the
centre lie over those of `C`. -/
theorem forget_rightDual_mk (A : C) (b : HalfBraiding A) (U : C) :
    (forget C).obj ((mk A b)ᘁ : DrinfeldCenter C) = Aᘁ ∧
      (halfBraiding ((mk A b)ᘁ : DrinfeldCenter C) U).hom =
        (𝟙 _ ⊗≫ (Aᘁ ⊗ U) ◁ η_ A Aᘁ ⊗≫ Aᘁ ◁ (b.β U).inv ▷ Aᘁ ⊗≫
          ε_ A Aᘁ ▷ (U ⊗ Aᘁ) ⊗≫ 𝟙 _ : Aᘁ ⊗ U ⟶ U ⊗ Aᘁ) ∧
      (forget C).map (η_ (mk A b) ((mk A b)ᘁ : DrinfeldCenter C)) = η_ A Aᘁ ∧
      (forget C).map (ε_ (mk A b) ((mk A b)ᘁ : DrinfeldCenter C)) = ε_ A Aᘁ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The left dual of the object of the centre given by an object `A` of `C` and a half-braiding
`b`, read in `C`: it lies over the left dual of `A`; the inverse of its half-braiding at `U`
creates the dual of `A` and `A` on the left by the coevaluation, applies `b` at `U` in the
middle, and removes a pair on the right by the evaluation; and the coevaluation and the
evaluation of the centre lie over those of `C`. -/
theorem forget_leftDual_mk (A : C) (b : HalfBraiding A) (U : C) :
    (forget C).obj (ᘁ(mk A b) : DrinfeldCenter C) = (ᘁA : C) ∧
      (halfBraiding (ᘁ(mk A b) : DrinfeldCenter C) U).inv =
        (𝟙 _ ⊗≫ η_ (ᘁA : C) A ▷ (U ⊗ (ᘁA : C)) ⊗≫ (ᘁA : C) ◁ (b.β U).hom ▷ (ᘁA : C) ⊗≫
          ((ᘁA : C) ⊗ U) ◁ ε_ (ᘁA : C) A ⊗≫ 𝟙 _ : U ⊗ (ᘁA : C) ⟶ (ᘁA : C) ⊗ U) ∧
      (forget C).map (η_ (ᘁ(mk A b) : DrinfeldCenter C) (mk A b)) = η_ (ᘁA : C) A ∧
      (forget C).map (ε_ (ᘁ(mk A b) : DrinfeldCenter C) (mk A b)) = ε_ (ᘁA : C) A :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The evaluation of `C` intertwines the half-braidings, written out in `C` for the object of
the centre given by an object `A` and a half-braiding `b`: moving `U` across `Aᘁ ⊗ A` by `b`
and then by the half-braiding of the right dual, and then evaluating, is evaluating first. -/
theorem evaluation_comm_halfBraiding_rightDual (A : C) (b : HalfBraiding A) (U : C) :
    ε_ A Aᘁ ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv =
      ((α_ Aᘁ A U).hom ≫ Aᘁ ◁ (b.β U).hom ≫ (α_ Aᘁ U A).inv ≫
        (halfBraiding ((mk A b)ᘁ : DrinfeldCenter C) U).hom ▷ A ≫ (α_ U Aᘁ A).hom) ≫
          U ◁ ε_ A Aᘁ :=
  halfBraiding_comm (ε_ (mk A b) ((mk A b)ᘁ : DrinfeldCenter C)) U

/-- The coevaluation of `C` intertwines the half-braidings, written out in `C` for the object
of the centre given by an object `A` and a half-braiding `b`: creating `A ⊗ Aᘁ` by the
coevaluation and then moving `U` across it by the half-braiding of the right dual and then by
`b` is moving `U` across the unit and then creating. -/
theorem coevaluation_comm_halfBraiding_rightDual (A : C) (b : HalfBraiding A) (U : C) :
    η_ A Aᘁ ▷ U ≫ (α_ A Aᘁ U).hom ≫
        A ◁ (halfBraiding ((mk A b)ᘁ : DrinfeldCenter C) U).hom ≫ (α_ A U Aᘁ).inv ≫
          (b.β U).hom ▷ Aᘁ ≫ (α_ U A Aᘁ).hom =
      ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ η_ A Aᘁ :=
  halfBraiding_comm (η_ (mk A b) ((mk A b)ᘁ : DrinfeldCenter C)) U

/-- The forgetful functor sends the mate of a morphism of the centre, for the right duals and
for the left duals, to the mate of the underlying morphism. -/
theorem forget_map_rightAdjointMate_and_leftAdjointMate {X Y : DrinfeldCenter C} (f : X ⟶ Y) :
    (forget C).map (fᘁ) = ((forget C).map f)ᘁ ∧ (forget C).map (ᘁf) = (ᘁ((forget C).map f)) := by
  refine ⟨forget_map_rightAdjointMate f, ?_⟩
  simp only [leftAdjointMate, Functor.map_comp, forget_map_whiskerLeft, forget_map_whiskerRight,
    forget_map_associator_hom, forget_map_leftUnitor_inv, forget_map_rightUnitor_hom]
  rfl

/-- The half-braiding of the right dual of `X` at the right dual of `U` is the mate of the
half-braiding of `X` at `U`, a morphism between tensor products, for the pairings of the tensor
products with the tensor products of the duals in the opposite order. -/
theorem halfBraiding_rightDual_rightDual_hom_eq_rightMate (X : DrinfeldCenter C) (U : C) :
    (halfBraiding (Xᘁ : DrinfeldCenter C) (Uᘁ : C)).hom =
      Pivotal.rightMate ((forget C).obj X ⊗ U) ((Uᘁ : C) ⊗ (((forget C).obj X)ᘁ : C))
        (U ⊗ (forget C).obj X) ((((forget C).obj X)ᘁ : C) ⊗ (Uᘁ : C)) (halfBraiding X U).hom :=
  (HalfBraiding.rightMate_tensor (X := (forget C).obj X) (Sigma.snd X)
    (((forget C).obj X)ᘁ : C) U (Uᘁ : C)).symm

/-- The comparison of the right dual of a tensor product of two objects of the centre with the
tensor product of their right duals in the opposite order lies over the comparison of `C`. -/
theorem forget_map_rightDualTensorIso_hom_eq (X Y : DrinfeldCenter C) :
    (forget C).map (rightDualTensorIso X Y).hom =
      (rightDualTensorIso ((forget C).obj X) ((forget C).obj Y)).hom :=
  forget_map_rightDualTensorIso_hom X Y

/-- The half-braiding of the right dual at the unit object is the canonical isomorphism, the
right unit constraint followed by the inverse of the left one. -/
theorem halfBraiding_rightDual_tensorUnit_hom (X : DrinfeldCenter C) :
    (halfBraiding (Xᘁ : DrinfeldCenter C) (𝟙_ C)).hom =
      (ρ_ (((forget C).obj X)ᘁ : C)).hom ≫ (λ_ (((forget C).obj X)ᘁ : C)).inv :=
  halfBraiding_rightDual_hom_unit X

/-- The half-braiding of the right dual is forced by the evaluation of `C`.  Let `A` be an
object of `C` with a half-braiding `b`, and let `b'` be any half-braiding of `Aᘁ` for which the
evaluation `Aᘁ ⊗ A ⟶ 𝟙_ C` of `C` is a morphism of the centre: moving `U` across `Aᘁ ⊗ A` by
`b` and then by `b'`, and then evaluating, is evaluating first.  Then `b'` is the half-braiding
of the right dual of the object of the centre given by `A` and `b`. -/
theorem β_hom_eq_halfBraiding_rightDual_hom (A : C) (b : HalfBraiding A) (b' : HalfBraiding Aᘁ)
    (h : ∀ U : C,
      ε_ A Aᘁ ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv =
        ((α_ Aᘁ A U).hom ≫ Aᘁ ◁ (b.β U).hom ≫ (α_ Aᘁ U A).inv ≫
          (b'.β U).hom ▷ A ≫ (α_ U Aᘁ A).hom) ≫ U ◁ ε_ A Aᘁ) (U : C) :
    (b'.β U).hom = (halfBraiding ((mk A b)ᘁ : DrinfeldCenter C) U).hom := by
  let X : DrinfeldCenter C := mk A b
  let Y : DrinfeldCenter C := mk Aᘁ b'
  let e : Y ⊗ X ⟶ 𝟙_ (DrinfeldCenter C) :=
    homMk (X := Y ⊗ X) (Y := 𝟙_ (DrinfeldCenter C)) (ε_ A Aᘁ) h
  let φ : Y ⟶ (Xᘁ : DrinfeldCenter C) :=
    (ρ_ Y).inv ≫ Y ◁ η_ X (Xᘁ : DrinfeldCenter C) ≫ (α_ Y X (Xᘁ : DrinfeldCenter C)).inv ≫
      e ▷ (Xᘁ : DrinfeldCenter C) ≫ (λ_ (Xᘁ : DrinfeldCenter C)).hom
  have hφ : (forget C).map φ = 𝟙 Aᘁ := by
    simp only [φ, Functor.map_comp, forget_map_whiskerLeft, forget_map_whiskerRight,
      forget_map_associator_inv, forget_map_leftUnitor_hom, forget_map_rightUnitor_inv]
    change (ρ_ _).inv ≫ _ ◁ η_ A Aᘁ ≫ (α_ _ _ _).inv ≫ ε_ A Aᘁ ▷ _ ≫ (λ_ _).hom = 𝟙 _
    rw [ExactPairing.coevaluation_evaluation_assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id]
  have hc : 𝟙 Aᘁ ▷ U ≫ (halfBraiding (Xᘁ : DrinfeldCenter C) U).hom =
      (b'.β U).hom ≫ U ◁ 𝟙 Aᘁ := by
    rw [← hφ]
    exact halfBraiding_comm φ U
  have h1 : (b'.β U).hom ≫ U ◁ 𝟙 Aᘁ = (b'.β U).hom := by
    rw [whiskerLeft_id, Category.comp_id]
  have h2 : 𝟙 Aᘁ ▷ U ≫ (halfBraiding (Xᘁ : DrinfeldCenter C) U).hom =
      (halfBraiding (Xᘁ : DrinfeldCenter C) U).hom :=
    (congrArg (· ≫ (halfBraiding (Xᘁ : DrinfeldCenter C) U).hom)
      (id_whiskerRight Aᘁ U)).trans (Category.id_comp _)
  exact h1.symm.trans (hc.symm.trans h2)

/-- The half-braiding of the left dual is forced by the evaluation of `C`.  Let `A` be an
object of `C` with a half-braiding `b`, and let `b'` be any half-braiding of the left dual `ᘁA`
for which the evaluation `A ⊗ ᘁA ⟶ 𝟙_ C` of `C` is a morphism of the centre: moving `U` across
`A ⊗ ᘁA` by `b'` and then by `b`, and then evaluating, is evaluating first.  Then `b'` is the
half-braiding of the left dual of the object of the centre given by `A` and `b`. -/
theorem β_hom_eq_halfBraiding_leftDual_hom (A : C) (b : HalfBraiding A)
    (b' : HalfBraiding (ᘁA : C))
    (h : ∀ U : C,
      ε_ (ᘁA : C) A ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv =
        ((α_ A (ᘁA : C) U).hom ≫ A ◁ (b'.β U).hom ≫ (α_ A U (ᘁA : C)).inv ≫
          (b.β U).hom ▷ (ᘁA : C) ≫ (α_ U A (ᘁA : C)).hom) ≫ U ◁ ε_ (ᘁA : C) A) (U : C) :
    (b'.β U).hom = (halfBraiding (ᘁ(mk A b) : DrinfeldCenter C) U).hom := by
  let X : DrinfeldCenter C := mk A b
  let Y : DrinfeldCenter C := mk (ᘁA : C) b'
  let e : X ⊗ Y ⟶ 𝟙_ (DrinfeldCenter C) :=
    homMk (X := X ⊗ Y) (Y := 𝟙_ (DrinfeldCenter C)) (ε_ (ᘁA : C) A) h
  let φ : Y ⟶ (ᘁX : DrinfeldCenter C) :=
    (λ_ Y).inv ≫ η_ (ᘁX : DrinfeldCenter C) X ▷ Y ≫ (α_ (ᘁX : DrinfeldCenter C) X Y).hom ≫
      (ᘁX : DrinfeldCenter C) ◁ e ≫ (ρ_ (ᘁX : DrinfeldCenter C)).hom
  have hφ : (forget C).map φ = 𝟙 (ᘁA : C) := by
    simp only [φ, Functor.map_comp, forget_map_whiskerLeft, forget_map_whiskerRight,
      forget_map_associator_hom, forget_map_leftUnitor_inv, forget_map_rightUnitor_hom]
    change (λ_ _).inv ≫ η_ (ᘁA : C) A ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ ε_ (ᘁA : C) A ≫ (ρ_ _).hom =
      𝟙 _
    rw [ExactPairing.evaluation_coevaluation_assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id]
  have hc : 𝟙 (ᘁA : C) ▷ U ≫ (halfBraiding (ᘁX : DrinfeldCenter C) U).hom =
      (b'.β U).hom ≫ U ◁ 𝟙 (ᘁA : C) := by
    rw [← hφ]
    exact halfBraiding_comm φ U
  have h1 : (b'.β U).hom ≫ U ◁ 𝟙 (ᘁA : C) = (b'.β U).hom := by
    rw [whiskerLeft_id, Category.comp_id]
  have h2 : 𝟙 (ᘁA : C) ▷ U ≫ (halfBraiding (ᘁX : DrinfeldCenter C) U).hom =
      (halfBraiding (ᘁX : DrinfeldCenter C) U).hom :=
    (congrArg (· ≫ (halfBraiding (ᘁX : DrinfeldCenter C) U).hom)
      (id_whiskerRight (ᘁA : C) U)).trans (Category.id_comp _)
  exact h1.symm.trans (hc.symm.trans h2)

/-- The duals of the centre do not depend on choices, up to isomorphism: every right dual of an
object `X` of the centre, for instance the one made from other duals of `C`, is isomorphic to
`Xᘁ`, and every left dual of `X` is isomorphic to `ᘁX`. -/
theorem nonempty_iso_rightDual_and_leftDual (X Y Y' : DrinfeldCenter C) [ExactPairing X Y]
    [ExactPairing Y' X] :
    Nonempty (Y ≅ (Xᘁ : DrinfeldCenter C)) ∧ Nonempty (Y' ≅ (ᘁX : DrinfeldCenter C)) :=
  ⟨⟨rightDualIso (X := X) (Y₁ := Y) (Y₂ := (Xᘁ : DrinfeldCenter C)) inferInstance inferInstance⟩,
    ⟨leftDualIso (X₁ := Y') (X₂ := (ᘁX : DrinfeldCenter C)) (Y := X) inferInstance inferInstance⟩⟩

end General

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C]

/-- For a braided category and the object of the centre given by an object `X` with the
braiding as half-braiding: the right dual carries the braiding of `Xᘁ` as half-braiding, and
the left dual the braiding of the left dual of `X`. -/
theorem halfBraiding_rightDual_and_leftDual_ofBraided (X U : C) :
    (halfBraiding (((ofBraided C).obj X)ᘁ : DrinfeldCenter C) U).hom = (β_ Xᘁ U).hom ∧
      (halfBraiding (ᘁ((ofBraided C).obj X) : DrinfeldCenter C) U).inv = (β_ (ᘁX : C) U).inv :=
  ⟨ExactPairing.rotate_braiding_inv X Xᘁ U,
    (halfBraiding_leftDual_inv_eq_rotateLeft ((ofBraided C).obj X) U).trans
      (ExactPairing.rotateLeft_braiding X (ᘁX : C) U)⟩

end Braided

section Spherical

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C]

/-- If `C` is spherical then so is its centre, with these duals and the pivotal isomorphisms
lying over those of `C`: the left and the right trace of every endomorphism of the centre
agree. -/
theorem isSpherical_drinfeldCenter [IsSpherical C] : IsSpherical (DrinfeldCenter C) :=
  inferInstance

end Spherical

section PointedCategory

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

attribute [local instance] Pointed.rigidCategory

/-- In the centre of the pointed category, the right dual of the object given by an element `g`
and a character `χ`, the object of degree `g` whose half-braiding at an object of degree `u` is
the scalar `χ u`: it has degree `-g` and its half-braiding at an object of degree `u` is the
scalar `(χ u)⁻¹`.  The left dual has the same degree and the same half-braiding.  These are
the duals of the one-dimensional Yetter-Drinfeld modules over a group algebra: the grading is
inverted and the action is composed with the inverse. -/
theorem rightDual_and_leftDual_charObj (g : G) (χ : G → Rˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v)
    (u : Pointed b) :
    ((forget (Pointed b)).obj ((Pointed.charObj g χ hχ : DrinfeldCenter (Pointed b))ᘁ)).deg = -g ∧
      Pointed.scalar (halfBraiding
        ((Pointed.charObj g χ hχ : DrinfeldCenter (Pointed b))ᘁ) u).hom = ↑(χ u.deg)⁻¹ ∧
      ((forget (Pointed b)).obj (ᘁ(Pointed.charObj g χ hχ) : DrinfeldCenter (Pointed b))).deg =
        -g ∧
      Pointed.scalar (halfBraiding
        (ᘁ(Pointed.charObj g χ hχ) : DrinfeldCenter (Pointed b)) u).inv = χ u.deg :=
  ⟨rfl, (Pointed.scalar_rotate _ _).trans (Pointed.scalar_halfBraiding_charObj_inv g χ hχ u),
    rfl, ((congrArg Pointed.scalar (halfBraiding_leftDual_inv_eq_rotateLeft _ u)).trans
      (Pointed.scalar_rotateLeft _ _)).trans (Pointed.scalar_halfBraiding_charObj_hom g χ hχ u)⟩

/-- In the centre of the pointed category, the coevaluation and the evaluation of the object
given by an element `g` and a character `χ` with its right dual are the scalar one, whatever
`χ` is. -/
theorem scalar_coevaluation_and_evaluation_rightDual_charObj (g : G) (χ : G → Rˣ)
    (hχ : ∀ u v, χ (u + v) = χ u * χ v) :
    Pointed.scalar ((forget (Pointed b)).map
        (η_ (Pointed.charObj g χ hχ : DrinfeldCenter (Pointed b))
          ((Pointed.charObj g χ hχ : DrinfeldCenter (Pointed b))ᘁ))) = 1 ∧
      Pointed.scalar ((forget (Pointed b)).map
        (ε_ (Pointed.charObj g χ hχ : DrinfeldCenter (Pointed b))
          ((Pointed.charObj g χ hχ : DrinfeldCenter (Pointed b))ᘁ))) = 1 :=
  ⟨rfl, rfl⟩

/-- In the centre of the pointed category, the coevaluation and the evaluation of the left dual
of the object given by an element `g` and a character `χ` with that object are the scalar one,
whatever `χ` is. -/
theorem scalar_coevaluation_and_evaluation_leftDual_charObj (g : G) (χ : G → Rˣ)
    (hχ : ∀ u v, χ (u + v) = χ u * χ v) :
    Pointed.scalar ((forget (Pointed b)).map
        (η_ (ᘁ(Pointed.charObj g χ hχ) : DrinfeldCenter (Pointed b))
          (Pointed.charObj g χ hχ : DrinfeldCenter (Pointed b)))) = 1 ∧
      Pointed.scalar ((forget (Pointed b)).map
        (ε_ (ᘁ(Pointed.charObj g χ hχ) : DrinfeldCenter (Pointed b))
          (Pointed.charObj g χ hχ : DrinfeldCenter (Pointed b)))) = 1 :=
  ⟨rfl, rfl⟩

/-- In the centre of the pointed category, the double right dual of the object given by an
element `g` and a character `χ` has degree `g` again, and its half-braiding at an object of
degree `u` is the scalar `χ u` again. -/
theorem rightDual_rightDual_charObj (g : G) (χ : G → Rˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v)
    (u : Pointed b) :
    ((forget (Pointed b)).obj
        (((Pointed.charObj g χ hχ : DrinfeldCenter (Pointed b))ᘁ : DrinfeldCenter (Pointed b))ᘁ :
          DrinfeldCenter (Pointed b))).deg = g ∧
      Pointed.scalar (halfBraiding
        (((Pointed.charObj g χ hχ : DrinfeldCenter (Pointed b))ᘁ : DrinfeldCenter (Pointed b))ᘁ :
          DrinfeldCenter (Pointed b)) u).hom = χ u.deg := by
  refine ⟨neg_neg g, (Pointed.scalar_rotate _ _).trans ?_⟩
  have h1 := (rightDual_and_leftDual_charObj (b := b) g χ hχ u).2.1
  have h2 := congrArg Pointed.scalar
    (halfBraiding ((Pointed.charObj g χ hχ : DrinfeldCenter (Pointed b))ᘁ) u).hom_inv_id
  rw [Pointed.scalar_comp] at h2
  have h3 := congrArg (fun r : R => (χ u.deg : R) * r) ((congrArg (· * _) h1).symm.trans h2)
  simpa using h3

end PointedCategory

section CyclicGroup

attribute [local instance] Pointed.rigidCategory

/-- The character of `ℤ/3` with values in `ℤ/7` that sends the generator to `2`. -/
def chi (u : ZMod 3) : (ZMod 7)ˣ :=
  Pointed.cubeRootSeven ^ u.val

/-- The map `chi` is a character. -/
theorem chi_add (u v : ZMod 3) : chi (u + v) = chi u * chi v := by
  revert u v; decide

/-- In the centre of the pointed category of `ℤ/3` over `ℤ/7` with the bicharacter
`2 ^ (x y)`, the right dual of the object given by the element `1` and the character `chi` has
degree `2`, and its half-braiding at the object of degree `1` is the scalar `4`. -/
theorem rightDual_charObj_chi :
    ((forget (Pointed Pointed.bicharThree)).obj
        ((Pointed.charObj 1 chi chi_add : DrinfeldCenter (Pointed Pointed.bicharThree))ᘁ)).deg =
        2 ∧
      Pointed.scalar (halfBraiding
        ((Pointed.charObj 1 chi chi_add : DrinfeldCenter (Pointed Pointed.bicharThree))ᘁ)
        ⟨1⟩).hom = 4 :=
  ⟨by decide, (rightDual_and_leftDual_charObj 1 chi chi_add ⟨1⟩).2.1.trans (by decide)⟩

/-- In the centre of the pointed category of `ℤ/3` over `ℤ/7`, the object given by the element
`2` and the character `chi` has the degree of the right dual of the object given by `1` and
`chi`, and it is not isomorphic to that dual: its half-braiding at the object of degree `1` is
the scalar `2` and not `4`. -/
theorem isEmpty_rightDual_charObj_chi_iso :
    IsEmpty (((Pointed.charObj 1 chi chi_add : DrinfeldCenter (Pointed Pointed.bicharThree))ᘁ :
      DrinfeldCenter (Pointed Pointed.bicharThree)) ≅ Pointed.charObj 2 chi chi_add) := by
  refine ⟨fun e => ?_⟩
  have h1 := congrArg Pointed.scalar (halfBraiding_comm e.hom (⟨1⟩ : Pointed Pointed.bicharThree))
  have h2 := congrArg (fun f => Pointed.scalar ((forget (Pointed Pointed.bicharThree)).map f))
    e.hom_inv_id
  have h3 : Pointed.scalar (halfBraiding
      ((Pointed.charObj 1 chi chi_add : DrinfeldCenter (Pointed Pointed.bicharThree))ᘁ)
      ⟨1⟩).hom = 4 := rightDual_charObj_chi.2
  have h4 : Pointed.scalar (halfBraiding
      (Pointed.charObj 2 chi chi_add : DrinfeldCenter (Pointed Pointed.bicharThree)) ⟨1⟩).hom =
      2 := by
    rw [Pointed.scalar_halfBraiding_charObj_hom]
    decide
  simp only [Pointed.scalar_comp, Pointed.scalar_whiskerRight, Pointed.scalar_whiskerLeft,
    Functor.map_comp, h3, h4] at h1 h2
  generalize Pointed.scalar ((forget (Pointed Pointed.bicharThree)).map e.hom) = s at h1 h2
  generalize Pointed.scalar ((forget (Pointed Pointed.bicharThree)).map e.inv) = t at h2
  revert h1 h2
  revert s t
  decide

/-- In the centre of the pointed category of `ℤ/3` over `ℤ/7` with the bicharacter
`2 ^ (x y)`, the left dual of the object given by the element `1` and the character `chi` has
degree `2`, and the inverse of its half-braiding at the object of degree `1` is the scalar `2`,
the value of `chi` at `1`: the half-braiding itself is the scalar `4`, as for the right dual. -/
theorem leftDual_charObj_chi :
    ((forget (Pointed Pointed.bicharThree)).obj
        (ᘁ(Pointed.charObj 1 chi chi_add) : DrinfeldCenter (Pointed Pointed.bicharThree))).deg =
        2 ∧
      Pointed.scalar (halfBraiding
        (ᘁ(Pointed.charObj 1 chi chi_add) : DrinfeldCenter (Pointed Pointed.bicharThree))
        ⟨1⟩).inv = 2 :=
  ⟨by decide, (rightDual_and_leftDual_charObj 1 chi chi_add ⟨1⟩).2.2.2.trans (by decide)⟩

end CyclicGroup

end DrinfeldCenterRigidSanity

end TensorCat
