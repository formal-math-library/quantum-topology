import Canon.Lemmas.CategoryTheory.BraidedGradedLines
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.DrinfeldCenter.Forgetful
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for the forgetful tensor functor from the Drinfeld centre

The functor discards the half-braiding of an object given by its data and keeps a morphism given
by its data; its structure isomorphisms are identities, it sends the associator, the unitors and
the tensor product of morphisms of the centre to those of `C` and the braiding of the centre to
the half-braiding, it is faithful and reflects isomorphisms, and a morphism between underlying
objects lifts exactly when it commutes with the half-braidings. Its underlying functor is
`DrinfeldCenter.forget`, with the tensor structure of that functor. In a braided category every
object is the image of the object of the centre that the braiding gives; the fusion category of
finite-dimensional vector spaces is a case. For the monoidal category of a monoid, with the
elements as objects and the product as tensor product, the images are central elements: over the
non-trivial element of the group with two elements there is an object of the centre, and over a
transposition of three letters there is none. On the `ℤ`-graded complex lines with the braiding
`2 ^ (a c)` the structure isomorphism at a pair with non-trivial double braiding is computed.
-/

namespace TensorCat.DrinfeldCenter

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The functor sends the object of the centre given by an object `X` and a half-braiding to
`X`. -/
theorem forgetful_obj_mk (X : C) (b : HalfBraiding X) : (forgetful C).obj (mk X b) = X :=
  rfl

/-- The functor sends the morphism of the centre given by a morphism `f` of `C` to `f`. -/
theorem forgetful_map_homMk {X Y : DrinfeldCenter C}
    (f : (forgetful C).obj X ⟶ (forgetful C).obj Y)
    (comm : ∀ U : C, f ▷ U ≫ (halfBraiding Y U).hom = (halfBraiding X U).hom ≫ U ◁ f) :
    (forgetful C).map (homMk f comm) = f :=
  rfl

/-- The underlying functor is `DrinfeldCenter.forget`, the forgetful functor on which the linear
structure of the centre is built. -/
theorem forgetful_toFunctor_eq_forget : (forgetful C).toFunctor = forget C :=
  rfl

/-- The tensor structure of the functor is that of `DrinfeldCenter.forget`: the two have the same
structure morphisms, in both directions. -/
theorem forgetful_μ_ε_eq_forget (X Y : DrinfeldCenter C) :
    ((forgetful C).core.μIso X Y).hom = Functor.LaxMonoidal.μ (forget C) X Y ∧
      (forgetful C).core.εIso.hom = Functor.LaxMonoidal.ε (forget C) ∧
      ((forgetful C).core.μIso X Y).inv = Functor.OplaxMonoidal.δ (forget C) X Y ∧
      (forgetful C).core.εIso.inv = Functor.OplaxMonoidal.η (forget C) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The functor is a tensor functor whose structure isomorphisms are identities: it sends tensor
products and the unit of the centre to those of `C`, on the nose. -/
theorem forgetful_tensor (X Y : DrinfeldCenter C) :
    (forgetful C).obj (X ⊗ Y) = (forgetful C).obj X ⊗ (forgetful C).obj Y ∧
      (forgetful C).obj (𝟙_ (DrinfeldCenter C)) = 𝟙_ C ∧
      (forgetful C).core.μIso X Y = Iso.refl _ ∧
      (forgetful C).core.εIso = Iso.refl _ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The functor sends the associator and the unitors of the centre to those of `C`. -/
theorem forgetful_map_associator_unitors (X Y Z : DrinfeldCenter C) :
    (forgetful C).map (α_ X Y Z).hom =
        (α_ ((forgetful C).obj X) ((forgetful C).obj Y) ((forgetful C).obj Z)).hom ∧
      (forgetful C).map (λ_ X).hom = (λ_ ((forgetful C).obj X)).hom ∧
      (forgetful C).map (ρ_ X).hom = (ρ_ ((forgetful C).obj X)).hom :=
  ⟨rfl, rfl, rfl⟩

/-- The functor sends the braiding of the centre to the half-braiding: the image of
`β_{X,Y} : X ⊗ Y ≅ Y ⊗ X` is the half-braiding of `X` at the underlying object of `Y`. -/
theorem forgetful_map_braiding (X Y : DrinfeldCenter C) :
    (forgetful C).map (β_ X Y).hom = (halfBraiding X ((forgetful C).obj Y)).hom :=
  rfl

/-- The functor sends the tensor product of two morphisms to the tensor product of their
images. -/
theorem forgetful_map_tensorHom {X X' Y Y' : DrinfeldCenter C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (forgetful C).map (f ⊗ₘ g) = (forgetful C).map f ⊗ₘ (forgetful C).map g :=
  rfl

/-- The functor is injective on the morphisms between two objects of the centre. -/
theorem forgetful_map_injective (X Y : DrinfeldCenter C) :
    Function.Injective fun g : X ⟶ Y => (forgetful C).map g :=
  fun _ _ h => hom_ext h

/-- A morphism between the underlying objects is the image of a morphism of the centre exactly
when it commutes with the half-braidings. -/
theorem exists_map_eq_iff {X Y : DrinfeldCenter C}
    (f : (forgetful C).obj X ⟶ (forgetful C).obj Y) :
    (∃ g : X ⟶ Y, (forgetful C).map g = f) ↔
      ∀ U : C, f ▷ U ≫ (halfBraiding Y U).hom = (halfBraiding X U).hom ≫ U ◁ f := by
  constructor
  · rintro ⟨g, rfl⟩ U
    exact halfBraiding_comm g U
  · intro h
    exact ⟨homMk f h, rfl⟩

/-- A morphism of the centre whose image is an isomorphism is an isomorphism. -/
theorem isIso_of_isIso_map {X Y : DrinfeldCenter C} (g : X ⟶ Y)
    [h : IsIso ((forgetful C).map g)] : IsIso g :=
  haveI : IsIso ((forget C).map g) := h
  isIso_of_reflects_iso g (forget C)

/-- In a braided category every object is the image of an object of the centre: the object
with the braiding as half-braiding. -/
theorem forgetful_obj_ofBraided [BraidedCategory C] (X : C) :
    (forgetful C).obj (show DrinfeldCenter C from (Center.ofBraided C).obj X) = X :=
  rfl

/-- Finite-dimensional vector spaces over a field form a fusion category, and each of them is
the image of an object of the centre of that category. -/
theorem fgModuleCat_exists_forgetful_obj_eq (k : Type u) [Field k] (V : FGModuleCat.{u} k) :
    IsFusion k (FGModuleCat.{u} k) ∧
      ∃ X : DrinfeldCenter (FGModuleCat.{u} k), (forgetful (FGModuleCat.{u} k)).obj X = V :=
  ⟨fgModuleCat_isFusion, (Center.ofBraided (FGModuleCat.{u} k)).obj V, rfl⟩

/-- In the monoidal category of a monoid the image of an object of the centre is a central
element. -/
theorem forgetful_obj_mul_comm {M : Type u} [Monoid M] (X : DrinfeldCenter (Discrete M))
    (m : M) : ((forgetful (Discrete M)).obj X).as * m = m * ((forgetful (Discrete M)).obj X).as :=
  Discrete.eq_of_hom (halfBraiding X ⟨m⟩).hom

/-- Over the non-trivial element of the group with two elements there is an object of the
centre: some object of the centre has an image other than the unit. -/
theorem exists_forgetful_obj_ne_unit :
    ∃ X : DrinfeldCenter (Discrete (Multiplicative (ZMod 2))),
      (forgetful (Discrete (Multiplicative (ZMod 2)))).obj X ≠ 𝟙_ _ := by
  refine ⟨mk ⟨Multiplicative.ofAdd 1⟩
    { β := fun U => Discrete.eqToIso (mul_comm _ _)
      monoidal := fun _ _ => Subsingleton.elim _ _
      naturality := fun _ => Subsingleton.elim _ _ }, ?_⟩
  intro h
  exact absurd (congrArg Discrete.as h) (by decide)

/-- Over a transposition of three letters, which is not central, there is no object of the
centre: the functor is not surjective on objects. -/
theorem not_exists_forgetful_obj_eq_swap :
    ¬∃ X : DrinfeldCenter (Discrete (Equiv.Perm (Fin 3))),
      (forgetful (Discrete (Equiv.Perm (Fin 3)))).obj X = ⟨Equiv.swap 0 1⟩ := by
  rintro ⟨X, h⟩
  have h1 := forgetful_obj_mul_comm X (Equiv.swap 1 2)
  rw [h] at h1
  exact absurd h1 (by decide)

section lines

open CategoryTheory.RibbonBalancedSanity

/-- The line of degree `1` of the `ℤ`-graded complex lines, with the braiding `2 ^ (a c)` as
half-braiding: an object of the centre of the graded lines. -/
noncomputable def lineOne : DrinfeldCenter (Ln ℤ) :=
  mk ⟨1⟩ ((Center.ofBraided (Ln ℤ)).obj ⟨1⟩).2

/-- Value: the double braiding of `lineOne` with itself is not trivial; the functor sends it to
the scalar `4`. -/
theorem forgetful_map_doubleBraiding_lineOne :
    v ((forgetful (Ln ℤ)).map ((β_ lineOne lineOne).hom ≫ (β_ lineOne lineOne).hom)) = 4 := by
  change v ((β_ (⟨1⟩ : Ln ℤ) ⟨1⟩).hom ≫ (β_ (⟨1⟩ : Ln ℤ) ⟨1⟩).hom) = 4
  simp only [v_comp, v_braidingZ]
  norm_num

/-- Value: at the pair `(lineOne, lineOne)` the structure isomorphism `F X ⊗ F Y ≅ F (X ⊗ Y)` of
the functor is the scalar `1`: the tensor structure is the identity, not the double braiding,
which is `4` there. -/
theorem forgetful_μIso_lineOne :
    v ((forgetful (Ln ℤ)).core.μIso lineOne lineOne).hom = 1 :=
  rfl

end lines

end TensorCat.DrinfeldCenter
