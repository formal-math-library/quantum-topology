import Canon.TensorCat.RibbonStructure
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.RibbonSpherical
import Canon.Lemmas.TensorCat.VecG.Ribbon
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.VecRibbon

/-!
# Tests for ribbon structures and for the twist of a ribbon category

* The notion is linked to `TensorCat.IsRibbon`: an automorphism `θ` of the identity functor is
  the twist of a ribbon structure exactly when `IsRibbon θ`, and the structure is then unique.
  The two displayed equations of the source are proved for every ribbon structure.
* Examples: vector spaces, and any symmetric category with duals, with the trivial twist; the
  two super lines with the Koszul braiding and the parity twist `θ_odd = -1`, and the whole
  category of super vector spaces with the same twist; the pointed category of the bicharacter
  `2^(xy)` on `ℤ/3` over `ℤ/7` with the twist of its quadratic form, with values `1, 2, 2`.
* Non-examples: on the last category the trivial automorphism is not the twist of a ribbon
  structure, since the braiding is not symmetric; the quadratic form times a character of order
  three is a balancing transformation but not the twist of a ribbon structure, since it does
  not commute with duals; the ribbon structure of that category is unique.
* Properties: the twist of the unit object is the identity; left and right traces agree
  (a ribbon category is spherical); ribbon structures are carried to ribbon structures by the
  monoidal automorphisms of the identity functor that commute with duals.
* The twist as a family of automorphisms: naturality, centrality in `Aut X`, the ribbon
  condition on tensor products in its two orders, compatibility with duals, and its values in
  the examples; in the example on `ℤ/3` the inverse family violates the ribbon condition.
  The family is the family of components of a natural automorphism with `IsRibbon`.
-/

namespace TensorCat

namespace RibbonStructureSanity

open CategoryTheory MonoidalCategory Pointed

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The twists of ribbon structures are the automorphisms `θ` with `IsRibbon θ`. -/
theorem exists_twist_eq_iff (θ : 𝟭 C ≅ 𝟭 C) :
    (∃ r : RibbonStructure C, r.twist = θ) ↔ IsRibbon θ :=
  ⟨fun ⟨r, h⟩ => h ▸ r.isRibbon, fun h => ⟨⟨θ, h⟩, rfl⟩⟩

/-- A ribbon structure is determined by its twist. -/
theorem eq_of_twist_eq {r s : RibbonStructure C} (h : r.twist = s.twist) : r = s := by
  cases r
  cases s
  cases h
  rfl

/-- The balancing equation of the source: `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`. -/
theorem twist_tensor (r : RibbonStructure C) (X Y : C) :
    r.twist.hom.app (X ⊗ Y) =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ (r.twist.hom.app X ⊗ₘ r.twist.hom.app Y) :=
  r.isRibbon.1 X Y

/-- The equation of the source for duals: `(θ_X)^* = θ_{X^*}`. -/
theorem twist_rightDual (r : RibbonStructure C) (X : C) :
    (r.twist.hom.app X)ᘁ = r.twist.hom.app Xᘁ :=
  r.isRibbon.2 X

/-- A natural automorphism of the identity functor that satisfies the two equations of the
source is the twist of a ribbon structure. -/
theorem exists_twist_eq_of_forall (θ : 𝟭 C ≅ 𝟭 C)
    (h₁ : ∀ X Y : C, θ.hom.app (X ⊗ Y) =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y))
    (h₂ : ∀ X : C, (θ.hom.app X)ᘁ = θ.hom.app Xᘁ) : ∃ r : RibbonStructure C, r.twist = θ :=
  ⟨⟨θ, h₁, h₂⟩, rfl⟩

/-- The twist of the unit object is the identity. -/
theorem twist_app_unit (r : RibbonStructure C) : r.twist.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) :=
  r.isRibbon.1.app_unit

/-- A ribbon category is spherical: for the two-sided dual of `X` that the braiding and the
twist provide, the left and the right trace of an endomorphism of `X` agree. -/
theorem leftTrace_eq_rightTrace (r : RibbonStructure C) (X X' : C) [ExactPairing X X']
    (f : X ⟶ X) :
    @Pivotal.leftTrace C _ _ X X' _ (Pivotal.twistedSwap X X' (r.twist.app X)) f =
      @Pivotal.rightTrace C _ _ X X' _ (Pivotal.twistedSwap X X' (r.twist.app X)) f :=
  r.isRibbon.leftTrace_eq_rightTrace X X' f

/-- The twist of a ribbon structure composed with a monoidal automorphism of the identity
functor that commutes with duals is again the twist of a ribbon structure. -/
theorem exists_twist_eq_trans (r : RibbonStructure C) (φ : 𝟭 C ≅ 𝟭 C)
    (hφ : ∀ X Y : C, φ.hom.app (X ⊗ Y) = φ.hom.app X ⊗ₘ φ.hom.app Y)
    (hφ' : ∀ X : C, (φ.hom.app X)ᘁ = φ.hom.app Xᘁ) :
    ∃ s : RibbonStructure C, s.twist = r.twist ≪≫ φ :=
  ⟨⟨r.twist ≪≫ φ, r.isRibbon.trans hφ hφ'⟩, rfl⟩

/-- The component of the twist, as a morphism. -/
theorem twistAut_hom (r : RibbonStructure C) (X : C) :
    (r.twistAut X).hom = r.twist.hom.app X :=
  rfl

/-- The twist is natural: `f ∘ θ_X = θ_Y ∘ f` for every morphism `f : X ⟶ Y`. -/
theorem twistAut_naturality (r : RibbonStructure C) {X Y : C} (f : X ⟶ Y) :
    (r.twistAut X).hom ≫ f = f ≫ (r.twistAut Y).hom :=
  (r.twist.hom.naturality f).symm

/-- The twist of `X` is central in the group of automorphisms of `X`. -/
theorem twistAut_mul_comm (r : RibbonStructure C) (X : C) (g : Aut X) :
    g * r.twistAut X = r.twistAut X * g :=
  Iso.ext (twistAut_naturality r g.hom)

/-- The twist of an object isomorphic to `X` is the conjugate of the twist of `X`. -/
theorem twistAut_conj (r : RibbonStructure C) {X Y : C} (e : X ≅ Y) :
    e.symm ≪≫ r.twistAut X ≪≫ e = r.twistAut Y :=
  Iso.ext (by
    change e.inv ≫ (r.twistAut X).hom ≫ e.hom = (r.twistAut Y).hom
    rw [twistAut_naturality r e.hom, Iso.inv_hom_id_assoc])

/-- The ribbon condition on tensor products, first form:
`θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_M(X, Y)` with the monodromy `c_M(X, Y) = c_{Y,X} ∘ c_{X,Y}`. -/
theorem twistAut_tensor (r : RibbonStructure C) (X Y : C) :
    (r.twistAut (X ⊗ Y)).hom =
      ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ ((r.twistAut X).hom ⊗ₘ (r.twistAut Y).hom) := by
  rw [Category.assoc]
  exact r.isRibbon.1 X Y

/-- The ribbon condition on tensor products, second form:
`θ_{X ⊗ Y} = c_M(X, Y) ∘ (θ_X ⊗ θ_Y)`. -/
theorem twistAut_tensor' (r : RibbonStructure C) (X Y : C) :
    (r.twistAut (X ⊗ Y)).hom =
      ((r.twistAut X).hom ⊗ₘ (r.twistAut Y).hom) ≫ (β_ X Y).hom ≫ (β_ Y X).hom := by
  rw [twistAut_tensor, Category.assoc, BraidedCategory.braiding_naturality_assoc,
    BraidedCategory.braiding_naturality]

/-- The twist of the unit object is the identity. -/
theorem twistAut_unit (r : RibbonStructure C) : r.twistAut (𝟙_ C) = 1 :=
  Iso.ext (twist_app_unit r)

/-- The twist of the dual of `X` is the dual of the twist of `X`. -/
theorem twistAut_rightDual (r : RibbonStructure C) (X : C) :
    (r.twistAut Xᘁ).hom = ((r.twistAut X).hom)ᘁ :=
  (r.isRibbon.2 X).symm

/-- The twists of the objects are the components of one natural automorphism of the identity
functor, and this automorphism satisfies the two conditions of a ribbon structure. -/
theorem exists_isRibbon_app_eq_twistAut (r : RibbonStructure C) :
    ∃ θ : 𝟭 C ≅ 𝟭 C, IsRibbon θ ∧ ∀ X : C, θ.app X = r.twistAut X :=
  ⟨r.twist, r.isRibbon, fun _ => rfl⟩

end General

section Symmetric

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [RightRigidCategory C]

/-- A symmetric monoidal category with duals is a ribbon category with the trivial twist. -/
def ofSymmetric : RibbonStructure C :=
  ⟨Iso.refl (𝟭 C), isRibbon_refl_of_symmetric⟩

/-- For the trivial ribbon structure of a symmetric category every twist is the identity. -/
theorem twistAut_ofSymmetric (X : C) : (ofSymmetric C).twistAut X = 1 :=
  rfl

/-- Finite-dimensional vector spaces, with the trivial twist, are a ribbon category. -/
noncomputable def vec (k : Type u) [Field k] : RibbonStructure (FGModuleCat.{u} k) :=
  ofSymmetric (FGModuleCat.{u} k)

/-- On vector spaces the trivial automorphism is the twist of a ribbon structure. -/
theorem exists_twist_eq_refl_fgModuleCat (k : Type u) [Field k] :
    ∃ r : RibbonStructure (FGModuleCat.{u} k), r.twist = Iso.refl (𝟭 (FGModuleCat.{u} k)) :=
  ⟨vec k, rfl⟩

end Symmetric

section SuperLines

variable (k : Type) [Field k]

/-- The two super lines, the pointed category of the bicharacter `(-1)^(xy)` on `ℤ/2` (the
Koszul braiding), with the parity twist of the quadratic form. -/
def superLines : RibbonStructure (Pointed (superBicharacter k)) :=
  ⟨quadraticTwist (superBicharacter k), isRibbon_quadraticTwist (superBicharacter k)⟩

/-- The parity twist is the twist of a ribbon structure on the super lines. -/
theorem exists_twist_eq_quadraticTwist_super :
    ∃ r : RibbonStructure (Pointed (superBicharacter k)),
      r.twist = quadraticTwist (superBicharacter k) :=
  ⟨superLines k, rfl⟩

/-- For a ribbon structure on the super lines whose twist is the parity twist, the twist of
the even line is `1` and the twist of the odd line is `-1`. -/
theorem scalar_twistAut_super (r : RibbonStructure (Pointed (superBicharacter k)))
    (h : r.twist = quadraticTwist (superBicharacter k)) :
    scalar (r.twistAut (⟨0⟩ : Pointed (superBicharacter k))).hom = 1 ∧
      scalar (r.twistAut (⟨1⟩ : Pointed (superBicharacter k))).hom = -1 := by
  rw [twistAut_hom, twistAut_hom, h]
  constructor
  · change ((superBicharacter k).quadratic 0 : k) = 1
    simp [superBicharacter, Bicharacter.ofSign_quadratic, superSign]
  · change ((superBicharacter k).quadratic 1 : k) = -1
    simp [superBicharacter, Bicharacter.ofSign_quadratic, superSign]

/-- The braiding of the super lines is symmetric, so the trivial automorphism is the twist of
a second ribbon structure on them. -/
theorem exists_twist_eq_refl_super :
    ∃ r : RibbonStructure (Pointed (superBicharacter k)),
      r.twist = autOfUnits (b := superBicharacter k) fun _ => 1 := by
  have hT : IsTwist (autOfUnits (b := superBicharacter k) fun _ => 1) := by
    refine (isTwist_autOfUnits_iff _).2 fun x y => Units.ext ?_
    have h : ∀ x y : ZMod 2, superSign x y * superSign y x = 1 := by decide
    have h' := congrArg (fun u : ℤˣ => ((u : ℤ) : k)) (h x y)
    simp only [Units.val_mul, Int.cast_mul, Units.val_one, Int.cast_one] at h'
    simp only [Units.val_one, Units.val_mul, mul_one, superBicharacter, Bicharacter.ofSign_toFun]
    exact h'.symm
  exact ⟨⟨_, (isRibbon_autOfUnits_iff _).2 ⟨hT, fun _ => rfl⟩⟩, rfl⟩

end SuperLines

section SuperVectorSpaces

open groupCohomology

variable (k : Type) [Field k]

/-- The category of super vector spaces, `ℤ/2`-graded vector spaces with the Koszul braiding,
with the parity twist. -/
def sVec : RibbonStructure (VecG k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))) :=
  ⟨VecG.twist (VecG.sVecCocycle k), VecG.isRibbon_twist (VecG.sVecCocycle k)⟩

/-- The parity twist is the twist of a ribbon structure on super vector spaces. -/
theorem exists_twist_eq_twist_sVec :
    ∃ r : RibbonStructure (VecG k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))),
      r.twist = VecG.twist (VecG.sVecCocycle k) :=
  ⟨sVec k, rfl⟩

/-- In super vector spaces with the parity twist, the twist of the odd line is `-1` and the
twist of the even line is `1`. -/
theorem twistAut_sVec_single
    (r : RibbonStructure (VecG k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))))
    (h : r.twist = VecG.twist (VecG.sVecCocycle k)) :
    (r.twistAut (VecG.single k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))
        (Multiplicative.ofAdd 1))).hom = (-1 : k) • 𝟙 _ ∧
      (r.twistAut (VecG.single k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))
        (Multiplicative.ofAdd 0))).hom = 𝟙 _ := by
  rw [twistAut_hom, twistAut_hom, h, VecG.twist_hom_app_single, VecG.twist_hom_app_single,
    VecG.sVecCocycle_braid, VecG.sVecCocycle_braid]
  constructor
  · have : VecG.zsign k ((Multiplicative.ofAdd (1 : ZMod 2)).toAdd *
        (Multiplicative.ofAdd (1 : ZMod 2)).toAdd) = -1 := VecG.zsign_one k
    rw [this, Units.val_neg, Units.val_one]
  · have : VecG.zsign k ((Multiplicative.ofAdd (0 : ZMod 2)).toAdd *
        (Multiplicative.ofAdd (0 : ZMod 2)).toAdd) = 1 := VecG.zsign_zero k
    rw [this, Units.val_one, one_smul]

end SuperVectorSpaces

section PointedThree

/-- The pointed category of the bicharacter `2^(xy)` on `ℤ/3` over `ℤ/7`, with the twist of
its quadratic form. -/
def pointedThree : RibbonStructure (Pointed bicharThree) :=
  ⟨quadraticTwist bicharThree, isRibbon_quadraticTwist bicharThree⟩

/-- The twist of the quadratic form is the twist of a ribbon structure of the example. -/
theorem exists_twist_eq_twistThree :
    ∃ r : RibbonStructure (Pointed bicharThree), r.twist = twistThree :=
  ⟨pointedThree, rfl⟩

/-- The quadratic form times a character of order three is a balancing transformation. -/
theorem isTwist_charTwistThree : IsTwist charTwistThree :=
  (isTwist_autOfUnits_iff _).2 (by decide)

/-- A balancing transformation that is not the twist of a ribbon structure: the quadratic form
times a character of order three does not commute with duals. -/
theorem not_exists_twist_eq_charTwistThree :
    ¬ ∃ r : RibbonStructure (Pointed bicharThree), r.twist = charTwistThree := by
  rintro ⟨r, h⟩
  have h1 := r.isRibbon
  rw [h] at h1
  have h2 := ((isRibbon_autOfUnits_iff _).1 h1).2 1
  revert h2
  decide

/-- The trivial automorphism is not the twist of a ribbon structure of the example, whose
braiding is not symmetric. -/
theorem not_exists_twist_eq_refl_three :
    ¬ ∃ r : RibbonStructure (Pointed bicharThree), r.twist = Iso.refl (𝟭 (Pointed bicharThree)) := by
  rintro ⟨r, h⟩
  have h1 := r.isRibbon.1 (⟨1⟩ : Pointed bicharThree) (⟨1⟩ : Pointed bicharThree)
  rw [h] at h1
  have h2 := congrArg scalar h1
  revert h2
  decide

/-- The values of the twist of the example: `θ_0 = 1`, `θ_1 = 2`, `θ_2 = 2`. -/
theorem scalar_twistAut_three (r : RibbonStructure (Pointed bicharThree))
    (h : r.twist = twistThree) :
    scalar (r.twistAut (⟨0⟩ : Pointed bicharThree)).hom = 1 ∧
      scalar (r.twistAut (⟨1⟩ : Pointed bicharThree)).hom = 2 ∧
      scalar (r.twistAut (⟨2⟩ : Pointed bicharThree)).hom = 2 := by
  rw [twistAut_hom, twistAut_hom, twistAut_hom, h]
  decide

/-- In the example the twist of the object of degree `1` is not its own inverse, and the
inverses of the twists do not satisfy the ribbon condition on tensor products. -/
theorem twistAut_three_inv (r : RibbonStructure (Pointed bicharThree))
    (h : r.twist = twistThree) :
    scalar (r.twistAut (⟨1⟩ : Pointed bicharThree)).inv = 4 ∧
      scalar (r.twistAut ((⟨1⟩ : Pointed bicharThree) ⊗ (⟨1⟩ : Pointed bicharThree))).inv ≠
        scalar (((β_ (⟨1⟩ : Pointed bicharThree) (⟨1⟩ : Pointed bicharThree)).hom ≫
          (β_ (⟨1⟩ : Pointed bicharThree) (⟨1⟩ : Pointed bicharThree)).hom) ≫
          ((r.twistAut (⟨1⟩ : Pointed bicharThree)).inv ⊗ₘ
            (r.twistAut (⟨1⟩ : Pointed bicharThree)).inv)) := by
  have e : ∀ X : Pointed bicharThree, (r.twistAut X).inv = twistThree.inv.app X := fun X => by
    rw [← h]
    rfl
  rw [e, e]
  decide

end PointedThree

end RibbonStructureSanity

end TensorCat
