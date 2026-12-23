import Canon.TensorCat.Ribbon
import Canon.Lemmas.Pivotal.Cabling
import Canon.Lemmas.TensorCat.DrinfeldMorphism
import Canon.Lemmas.TensorCat.Pointed
import Canon.Lemmas.TensorCat.PointedToUnit
import Canon.Lemmas.TensorCat.RibbonSpherical
import Canon.Lemmas.TensorCat.TwistPivotalTrace
import Canon.Lemmas.TensorCat.TwistedPairing
import Canon.Lemmas.TensorCat.VecG.ToricSMatrix
import Canon.Lemmas.TensorCat.VecTrace
import Canon.TensorCat.Witnesses.PointedPushforward
import Canon.TensorCat.Witnesses.PointedToric
import Mathlib.Tactic.Ring

/-!
# Tests for twists, ribbon structures and the ribbon trace

The notions of `Canon.TensorCat.Ribbon` are tested on

* the pointed braided category `TensorCat.Pointed b` of an arbitrary bicharacter `b` on an
  abelian group, where every notion is a formula in `b`: twists are the functions `t` with
  `t (x + y) = b(x, y) b(y, x) t x t y`, ribbon structures the even ones, the Drinfeld
  morphism is `b(x, -x)`, the dimension `t x · b(x, -x)` and the pairing
  `s(x, y) = b(x, y) b(y, x) · dim (x + y)`;
* the case `b(x, y) = 2^(xy)` on `ℤ/3` with values in `(ℤ/7)ˣ`
  (`TensorCat.Pointed.bicharThree`), with the ribbon structure `twistThree` of the quadratic
  form and the twist `charTwistThree`, which is not a ribbon structure;
* finite-dimensional vector spaces with the trivial twist, where the trace is the trace of
  a linear map and the dimension is the dimension of a vector space;
* arbitrary braided categories with duals, for the general properties: the Drinfeld morphism
  is an isomorphism determined by the braiding, the trace is cyclic, the dimension is
  invariant under isomorphism and is one on the unit, the pairing is symmetric.

Ribbon functors are tested on braided functors that are not the identity: the functor
`x ↦ -x` of a pointed category, which is a ribbon functor exactly for the ribbon structures,
the inclusion of the pointed category of `ℤ/3` into that of `ℤ/6`, and the constant functor at
the unit object, which is not faithful and shows that the ribbon structures of the source and
of the target are both asked for.

Two further examples come from the group `ℤ/2`: the Drinfeld centre of the `ℤ/2`-graded vector
spaces, with its twist, and the pointed category on `ℤ/2 × ℤ/2` with the fusion rules and the
braiding of its four simple objects, where the pairing is the matrix of signs of the toric code.

The last section states the identities of the source for arbitrary objects of an arbitrary
braided category with duals: the correspondence between twists and pivotal structures, the
Drinfeld morphism of a tensor product, the trace of a tensor product and the partial trace,
the two ways of closing a loop for a ribbon structure, and the formulas for the pairing.
-/

namespace TensorCat

namespace RibbonSanity

open CategoryTheory MonoidalCategory Pointed

universe v u

/-! ### Notation for the examples

Lean prints neither the category of an object `⟨x⟩` of a pointed category nor an instance
argument.  The following abbreviations keep the bicharacter, and the pivotal structure of a
trace, visible in the statements below. -/

/-- The object of degree `x` of the pointed category of the bicharacter `b`. -/
def ob {G : Type} {R : Type} [AddCommGroup G] [CommRing R] (b : Bicharacter G R) (x : G) :
    Pointed b :=
  ⟨x⟩

/-- The component at `X` of the pivotal structure `P`, a morphism from `X` to `X^**`. -/
def pivotalHomOf {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (P : PivotalCategoryB C) (X : C) : X ⟶ ((Xᘁ : C)ᘁ : C) :=
  (@PivotalCategoryB.pivotalIso C _ _ _ P X).hom

/-- The right trace of an endomorphism for the pivotal structure `P`. -/
def rightTraceOf {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (P : PivotalCategoryB C) {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  @PivotalCategoryB.rightTrace C _ _ _ P X f

/-- The left trace of an endomorphism for the pivotal structure `P`. -/
def leftTraceOf {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (P : PivotalCategoryB C) {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  @PivotalCategoryB.leftTrace C _ _ _ P X f

/-- The dimension of an object for the pivotal structure `P`: the left trace of its identity. -/
def dimOf {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (P : PivotalCategoryB C) (X : C) : 𝟙_ C ⟶ 𝟙_ C :=
  @PivotalCategoryB.dim C _ _ _ P X

/-! ### Bicharacters -/

/-- A bicharacter inverts on negation of the second argument. -/
theorem toFun_neg_right {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    (b : Bicharacter G R) (x y : G) : b.toFun x (-y) = (b.toFun x y)⁻¹ := by
  have h := b.map_add_right x y (-y)
  rw [add_neg_cancel, Pointed.Bicharacter.zero_right] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- A bicharacter inverts on negation of the first argument. -/
theorem toFun_neg_left {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    (b : Bicharacter G R) (x y : G) : b.toFun (-x) y = (b.toFun x y)⁻¹ := by
  have h := b.map_add_left x (-x) y
  rw [add_neg_cancel, Pointed.Bicharacter.zero_left] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-! ### The pointed category in formulas -/

/-- The pointed category of a bicharacter `b`, as the tests below use it: the objects are the
elements of the group, a morphism is determined by its scalar, composition and tensor product
multiply scalars; the tensor product adds degrees, the unit has degree `0` and the dual of `x`
has degree `-x`; the associator, the unitors, the coevaluation and the evaluation have scalar
`1`, and the braiding of `x` and `y` has scalar `b(x, y)`.  In this category the Drinfeld
morphism of `x` has scalar `b(x, -x)`.  The bicharacter and the automorphisms `autOfUnits t`
of the identity functor are described in `pointed_autOfUnits_formulas`. -/
theorem pointed_formulas {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    (b : Bicharacter G R) (x y z : Pointed b) :
    (x ⊗ y).deg = x.deg + y.deg ∧ (𝟙_ (Pointed b)).deg = 0 ∧ (xᘁ : Pointed b).deg = -x.deg ∧
      scalar (𝟙 x) = 1 ∧ (∀ (f : x ⟶ y) (g : y ⟶ z), scalar (f ≫ g) = scalar f * scalar g) ∧
      (∀ f g : x ⟶ y, scalar f = scalar g → f = g) ∧
      (∀ (f : x ⟶ y) (g : z ⟶ z), scalar (f ⊗ₘ g) = scalar f * scalar g) ∧
      scalar (α_ x y z).hom = 1 ∧ scalar (λ_ x).hom = 1 ∧ scalar (ρ_ x).hom = 1 ∧
      scalar (η_ x (xᘁ : Pointed b)) = 1 ∧ scalar (ε_ x (xᘁ : Pointed b)) = 1 ∧
      scalar (β_ x y).hom = b.toFun x.deg y.deg ∧
      scalar (drinfeldMorphism x) = b.toFun x.deg (-x.deg) :=
  ⟨rfl, rfl, rfl, rfl, fun f g => scalar_comp f g, fun _ _ h => hom_ext h,
    fun f g => scalar_tensorHom f g, rfl, rfl, rfl, rfl, rfl, rfl, by simp [drinfeldMorphism]⟩

/-! ### Twists -/

/-- In the pointed category, the automorphism with scalars `t` is a twist exactly when
`t (x + y) = b(x, y) b(y, x) t x t y`. -/
theorem isTwist_autOfUnits_iff {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    (b : Bicharacter G R) (t : G → Rˣ) :
    IsTwist (autOfUnits (b := b) t) ↔
      ∀ x y : G, t (x + y) = b.toFun x y * b.toFun y x * (t x * t y) := by
  constructor
  · intro h x y
    have := congrArg scalar (h ⟨x⟩ ⟨y⟩)
    apply Units.ext
    simpa [mul_assoc] using this
  · intro h X Y
    apply hom_ext
    simp [h X.deg Y.deg, mul_assoc]

/-- The quadratic form `x ↦ b(x, x)` of any bicharacter is a twist of its pointed category
(Remark 8.10.4). -/
theorem isTwist_quadratic {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    (b : Bicharacter G R) : IsTwist (autOfUnits (b := b) fun x => b.toFun x x) :=
  (isTwist_autOfUnits_iff b _).2 fun x y => by
    rw [b.map_add_left, b.map_add_right, b.map_add_right]
    ac_rfl

/-- The quadratic form of the example bicharacter on `ℤ/3` is a twist. -/
theorem isTwist_twistThree : IsTwist twistThree :=
  isTwist_quadratic bicharThree

/-- The example in full: the bicharacter on `ℤ/3` is `b(x, y) = 2^(xy)` in `ℤ/7`, and the
twist of its quadratic form has the values `θ_0 = 1`, `θ_1 = 2`, `θ_2 = 2`. -/
theorem isTwist_twistThree_values :
    IsTwist twistThree ∧ (twistThree = autOfUnits fun x => bicharThree.toFun x x) ∧
      (∀ x y : ZMod 3, ((bicharThree.toFun x y : (ZMod 7)ˣ) : ZMod 7) = 2 ^ (x.val * y.val)) ∧
      scalar (twistThree.hom.app (ob bicharThree 0)) = 1 ∧
      scalar (twistThree.hom.app (ob bicharThree 1)) = 2 ∧
      scalar (twistThree.hom.app (ob bicharThree 2)) = 2 :=
  ⟨isTwist_twistThree, rfl, by decide, by decide⟩

/-- The trivial automorphism is not a twist of the example category, whose braiding is not
symmetric. -/
theorem not_isTwist_refl : ¬ IsTwist (Iso.refl (𝟭 (Pointed bicharThree))) := by
  intro h
  have := congrArg scalar (h (⟨1⟩ : Pointed bicharThree) (⟨1⟩ : Pointed bicharThree))
  revert this
  decide

/-- The trivial automorphism of the identity functor is a twist exactly when the double
braiding is trivial, that is when the braiding is symmetric. -/
theorem isTwist_refl_iff {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] :
    IsTwist (Iso.refl (𝟭 C)) ↔ ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  constructor
  · intro h X Y
    have := h X Y
    simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj] at this
    rw [MonoidalCategory.id_tensorHom_id, Category.comp_id] at this
    exact this.symm
  · intro h X Y
    simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj]
    rw [MonoidalCategory.id_tensorHom_id, Category.comp_id, h]

/-- The trivial twist of the category of finite-dimensional vector spaces. -/
theorem isTwist_refl_fgModuleCat (k : Type u) [Field k] :
    IsTwist (Iso.refl (𝟭 (FGModuleCat.{u} k))) :=
  isTwist_refl_iff.2 fun X Y => SymmetricCategory.symmetry X Y

/-- A twist is the identity on the unit object. -/
theorem isTwist_app_unit {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ) : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
  have aux : ∀ t : 𝟙_ C ⟶ 𝟙_ C, (ρ_ (𝟙_ C)).hom ≫ t ≫ (ρ_ (𝟙_ C)).inv = t ⊗ₘ t → t = t ≫ t := by
    intro t ht
    have h4 : 𝟙_ C ◁ t = t ▷ 𝟙_ C := by
      rw [← cancel_mono (λ_ (𝟙_ C)).hom, leftUnitor_naturality, unitors_equal,
        rightUnitor_naturality]
    rw [tensorHom_def, h4, ← comp_whiskerRight] at ht
    have := congrArg (fun f => (ρ_ (𝟙_ C)).inv ≫ f ≫ (ρ_ (𝟙_ C)).hom) ht
    simpa using this
  have h1 := h (𝟙_ C) (𝟙_ C)
  have h2 : θ.hom.app (𝟙_ C ⊗ 𝟙_ C) =
      (ρ_ (𝟙_ C)).hom ≫ θ.hom.app (𝟙_ C) ≫ (ρ_ (𝟙_ C)).inv := by
    have := θ.hom.naturality (ρ_ (𝟙_ C)).hom
    simp only [Functor.id_obj, Functor.id_map] at this
    rw [← Category.assoc, this, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h3 : (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
    simp [← unitors_equal]
  rw [h2, reassoc_of% h3] at h1
  have h5 := aux _ h1
  rw [← cancel_epi (θ.hom.app (𝟙_ C))]
  exact h5.symm.trans (Category.comp_id _).symm

/-- Twists form a torsor over the monoidal automorphisms of the identity functor: for a twist
`θ`, the composite of `θ` with `ψ` is a twist exactly when `ψ_{X ⊗ Y} = ψ_X ⊗ ψ_Y`. -/
theorem isTwist_trans_iff {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {θ ψ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ) :
    IsTwist (θ ≪≫ ψ) ↔ ∀ X Y : C, ψ.hom.app (X ⊗ Y) = ψ.hom.app X ⊗ₘ ψ.hom.app Y := by
  have key : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom ≫
      ((θ.hom.app X ≫ ψ.hom.app X) ⊗ₘ (θ.hom.app Y ≫ ψ.hom.app Y)) =
        θ.hom.app (X ⊗ Y) ≫ (ψ.hom.app X ⊗ₘ ψ.hom.app Y) := by
    intro X Y
    rw [h X Y, ← tensorHom_comp_tensorHom]
    simp only [Category.assoc]
  refine forall₂_congr fun X Y => ?_
  simp only [Iso.trans_hom, NatTrans.comp_app]
  rw [key, cancel_epi]

/-! ### Ribbon structures -/

/-- In the pointed category the dual of a morphism has the same scalar. -/
theorem scalar_rightAdjointMate {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    {b : Bicharacter G R} {x y : Pointed b} (f : x ⟶ y) : scalar (fᘁ) = scalar f := by
  simp [rightAdjointMate]

/-- In the pointed category, the automorphism with scalars `t` is a ribbon structure exactly
when it is a twist and `t (-x) = t x`. -/
theorem isRibbon_autOfUnits_iff {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    (b : Bicharacter G R) (t : G → Rˣ) :
    IsRibbon (autOfUnits (b := b) t) ↔
      IsTwist (autOfUnits (b := b) t) ∧ ∀ x : G, t (-x) = t x := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro h x
    have := congrArg scalar (h ⟨x⟩)
    rw [scalar_rightAdjointMate] at this
    apply Units.ext
    simpa using this.symm
  · intro h X
    apply hom_ext
    rw [scalar_rightAdjointMate]
    simp [h X.deg]

/-- The quadratic form `x ↦ b(x, x)` of any bicharacter is a ribbon structure of its pointed
category (Remark 8.10.4). -/
theorem isRibbon_quadratic {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    (b : Bicharacter G R) : IsRibbon (autOfUnits (b := b) fun x => b.toFun x x) :=
  (isRibbon_autOfUnits_iff b _).2 ⟨isTwist_quadratic b, fun x => by
    rw [toFun_neg_left, toFun_neg_right, inv_inv]⟩

/-- The quadratic form of the example bicharacter on `ℤ/3` is a ribbon structure. -/
theorem isRibbon_twistThree : IsRibbon twistThree :=
  isRibbon_quadratic bicharThree

/-- The quadratic form times a character of order three is a twist of the example. -/
theorem isTwist_charTwistThree : IsTwist charTwistThree :=
  (isTwist_autOfUnits_iff bicharThree _).2 (by decide)

/-- A twist that is not a ribbon structure: the quadratic form times a character of order
three, whose values at `1` and at `-1` differ. -/
theorem not_isRibbon_charTwistThree : ¬ IsRibbon charTwistThree := by
  intro h
  have := ((isRibbon_autOfUnits_iff bicharThree _).1 h).2 1
  revert this
  decide

/-- The trivial automorphism of the identity functor of a braided category with duals is a
ribbon structure exactly when the braiding is symmetric. -/
theorem isRibbon_refl_iff {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] :
    IsRibbon (Iso.refl (𝟭 C)) ↔ ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  rw [← isTwist_refl_iff]
  refine ⟨fun h => h.1, fun h => ⟨h, fun X => ?_⟩⟩
  simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj]
  exact rightAdjointMate_id

/-- Finite-dimensional vector spaces with the trivial twist are a ribbon category. -/
theorem isRibbon_refl_fgModuleCat (k : Type u) [Field k] :
    IsRibbon (Iso.refl (𝟭 (FGModuleCat.{u} k))) :=
  isRibbon_refl_iff.2 fun X Y => SymmetricCategory.symmetry X Y

/-- Ribbon structures form a torsor (Remark 8.10.16): for a ribbon structure `θ`, the
composite of `θ` with `ψ` is a ribbon structure exactly when `ψ` is monoidal and commutes
with duals, `(ψ_X)^* = ψ_{X^*}`. -/
theorem isRibbon_trans_iff {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ ψ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) :
    IsRibbon (θ ≪≫ ψ) ↔
      (∀ X Y : C, ψ.hom.app (X ⊗ Y) = ψ.hom.app X ⊗ₘ ψ.hom.app Y) ∧
        ∀ X : C, let g := ψ.hom.app X; rightAdjointMate g = ψ.hom.app Xᘁ := by
  refine and_congr (isTwist_trans_iff h.1) (forall_congr' fun X => ?_)
  change _ ↔ rightAdjointMate (ψ.hom.app X) = ψ.hom.app Xᘁ
  have hnat : rightAdjointMate (ψ.hom.app X) ≫ θ.hom.app Xᘁ =
      θ.hom.app Xᘁ ≫ rightAdjointMate (ψ.hom.app X) := by
    simpa using θ.hom.naturality (rightAdjointMate (ψ.hom.app X))
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.id_obj]
  rw [comp_rightAdjointMate, h.2 X, hnat, cancel_epi]

/-- In the pointed category of the example, multiplying the ribbon structure of the quadratic
form by a character `χ` gives a ribbon structure only for `χ = 1`: the group `ℤ/3` has no
character of order two. -/
theorem isRibbon_twistThree_mul_iff (χ : ZMod 3 → (ZMod 7)ˣ)
    (hχ : ∀ x y, χ (x + y) = χ x * χ y) :
    IsRibbon (autOfUnits (b := bicharThree) fun x => bicharThree.toFun x x * χ x) ↔
      ∀ x, χ x = 1 := by
  have h3 : ∀ z : ZMod 3, z + z + z = 0 := by decide
  constructor
  · intro hR x
    have h := ((isRibbon_autOfUnits_iff bicharThree _).1 hR).2 x
    have h0 : χ 0 = 1 := by
      have := hχ 0 0
      rw [add_zero] at this
      exact (mul_eq_left.mp this.symm)
    have h1 : χ (-x) = χ x := by
      rw [toFun_neg_left, toFun_neg_right, inv_inv] at h
      exact mul_left_cancel h
    have h2 : χ x * χ x = 1 := by
      rw [← h0, ← add_neg_cancel x, hχ, h1]
    have h4 : χ x * χ x * χ x = 1 := by
      rw [← hχ, ← hχ, ← h0, h3]
    rw [h2, one_mul] at h4
    exact h4
  · intro h
    have h' : (fun x => bicharThree.toFun x x * χ x) = fun x => bicharThree.toFun x x :=
      funext fun x => by rw [h x, mul_one]
    rw [h']
    exact isRibbon_quadratic bicharThree

/-! ### The Drinfeld morphism -/

/-- The Drinfeld morphism is determined by the braiding: the evaluation of `X^*` after `u_X`
is the evaluation of `X` after the braiding, `ev_{X^*} ∘ (u_X ⊗ id) = ev_X ∘ c_{X,X^*}`. -/
theorem drinfeldMorphism_whiskerRight_evaluation {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (X : C) :
    drinfeldMorphism X ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) =
      (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) := by
  have h := ExactPairing.evaluation_coevaluation'' (Xᘁ : C) ((Xᘁ : C)ᘁ : C)
  calc drinfeldMorphism X ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)
      = 𝟙 _ ⊗≫ X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ (Xᘁ : C) ⊗≫
          (((β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C)) ▷ (((Xᘁ : C)ᘁ : C) ⊗ (Xᘁ : C)) ≫
            𝟙_ C ◁ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ⊗≫ 𝟙 _ := by
        simp only [drinfeldMorphism]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ (Xᘁ : C) ⊗≫
          (Xᘁ : C) ◁ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ⊗≫
          ((β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C)) := by
        rw [← whisker_exchange]
        monoidal
    _ = (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) := by
        rw [h]
        monoidal

/-- The Drinfeld morphism is an isomorphism: it compares the two duals `X` and `X^**` of
`X^*`, the first through the braiding. -/
theorem isIso_drinfeldMorphism {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (X : C) : IsIso (drinfeldMorphism X) := by
  have h : drinfeldMorphism X =
      (rightDualIso (BraidedCategory.exactPairing_swap X (Xᘁ : C))
        (inferInstance : ExactPairing (Xᘁ : C) ((Xᘁ : C)ᘁ : C))).hom := by
    simp only [drinfeldMorphism, rightDualIso, rightAdjointMate]
    rw [← comp_whiskerRight_assoc]
    erw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rfl
  rw [h]
  infer_instance

/-- A morphism into a dual object is determined by its pairing with the evaluation. -/
theorem eq_of_whiskerRight_evaluation_eq {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X Z : C} [HasRightDual Z] {a b : X ⟶ (Zᘁ : C)}
    (h : a ▷ Z ≫ ε_ Z (Zᘁ : C) = b ▷ Z ≫ ε_ Z (Zᘁ : C)) : a = b := by
  have key : ∀ c : X ⟶ (Zᘁ : C), c = (ρ_ X).inv ≫ X ◁ η_ Z (Zᘁ : C) ≫
      (α_ X Z (Zᘁ : C)).inv ≫ (c ▷ Z ≫ ε_ Z (Zᘁ : C)) ▷ (Zᘁ : C) ≫ (λ_ (Zᘁ : C)).hom := by
    intro c
    have hz := ExactPairing.coevaluation_evaluation Z (Zᘁ : C)
    calc c = c ≫ (ρ_ (Zᘁ : C)).inv ≫ ((Zᘁ : C) ◁ η_ Z (Zᘁ : C) ≫
          (α_ (Zᘁ : C) Z (Zᘁ : C)).inv ≫ ε_ Z (Zᘁ : C) ▷ (Zᘁ : C)) ≫ (λ_ (Zᘁ : C)).hom := by
          rw [hz]
          simp
      _ = 𝟙 _ ⊗≫ (c ▷ 𝟙_ C ≫ (Zᘁ : C) ◁ η_ Z (Zᘁ : C)) ⊗≫ ε_ Z (Zᘁ : C) ▷ (Zᘁ : C) ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ η_ Z (Zᘁ : C) ≫ c ▷ (Z ⊗ (Zᘁ : C))) ⊗≫ ε_ Z (Zᘁ : C) ▷ (Zᘁ : C) ⊗≫
          𝟙 _ := by
          rw [whisker_exchange]
      _ = (ρ_ X).inv ≫ X ◁ η_ Z (Zᘁ : C) ≫ (α_ X Z (Zᘁ : C)).inv ≫
          (c ▷ Z ≫ ε_ Z (Zᘁ : C)) ▷ (Zᘁ : C) ≫ (λ_ (Zᘁ : C)).hom := by
          monoidal
  rw [key a, key b, h]

/-- The Drinfeld morphism is natural: `u_Y ∘ f = f^** ∘ u_X` for `f : X ⟶ Y`. -/
theorem drinfeldMorphism_naturality {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {X Y : C} (f : X ⟶ Y) :
    f ≫ drinfeldMorphism Y = drinfeldMorphism X ≫ rightAdjointMate (rightAdjointMate f) := by
  apply eq_of_whiskerRight_evaluation_eq
  rw [comp_whiskerRight, Category.assoc, drinfeldMorphism_whiskerRight_evaluation,
    comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, drinfeldMorphism_whiskerRight_evaluation,
    BraidedCategory.braiding_naturality_right_assoc, rightAdjointMate_comp_evaluation,
    BraidedCategory.braiding_naturality_left_assoc]

/-- The Drinfeld morphism of the pointed category: `u_x` is the scalar `b(x, -x)`. -/
theorem scalar_drinfeldMorphism {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    {b : Bicharacter G R} (x : Pointed b) :
    scalar (drinfeldMorphism x) = b.toFun x.deg (-x.deg) := by
  simp [drinfeldMorphism]

/-- The Drinfeld morphisms of the example: `u_0 = 1`, `u_1 = 4`, `u_2 = 4`. -/
theorem scalar_drinfeldMorphism_values :
    scalar (drinfeldMorphism (ob bicharThree 0)) = 1 ∧
      scalar (drinfeldMorphism (ob bicharThree 1)) = 4 ∧
      scalar (drinfeldMorphism (ob bicharThree 2)) = 4 := by
  decide

/-- Formula (8.31) in the pointed category: `u_x ⊗ u_y` is `u_{x ⊗ y}` times the double
braiding `c_{y,x} ∘ c_{x,y}`. -/
theorem scalar_drinfeldMorphism_tensor {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    {b : Bicharacter G R} (x y : Pointed b) :
    scalar (drinfeldMorphism x ⊗ₘ drinfeldMorphism y) =
      scalar (drinfeldMorphism (x ⊗ y)) * scalar ((β_ x y).hom ≫ (β_ y x).hom) := by
  simp only [scalar_tensorHom, scalar_drinfeldMorphism, scalar_comp, scalar_braiding_hom,
    deg_tensorObj, neg_add, b.map_add_left, b.map_add_right, toFun_neg_right, Units.val_mul]
  rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
    ← Units.val_mul]
  congr 1
  have e : ∀ p q r s : Rˣ, p⁻¹ * s⁻¹ = p⁻¹ * q⁻¹ * (r⁻¹ * s⁻¹) * (q * r) := by
    intro p q r s
    rw [mul_comm r⁻¹ s⁻¹, mul_mul_mul_comm p⁻¹ q⁻¹ s⁻¹ r⁻¹, mul_assoc (p⁻¹ * s⁻¹),
      mul_mul_mul_comm q⁻¹ r⁻¹ q r, inv_mul_cancel, inv_mul_cancel, mul_one, mul_one]
  exact e _ _ _ _

/-- The Drinfeld morphism is not monoidal when the braiding is not symmetric: in the example
`u_1 ⊗ u_1 = 2` and `u_{1 ⊗ 1} = 4`. -/
theorem scalar_drinfeldMorphism_not_monoidal :
    scalar (drinfeldMorphism (ob bicharThree 1) ⊗ₘ drinfeldMorphism (ob bicharThree 1)) = 2 ∧
      scalar (drinfeldMorphism (ob bicharThree 1 ⊗ ob bicharThree 1)) = 4 := by
  decide

/-! ### Trace -/

/-- Formula (8.41) for any endomorphism: the trace without double duals, the composite
`𝟙 ⟶ X ⊗ X^* ⟶ X ⊗ X^* ⟶ X^* ⊗ X ⟶ 𝟙` of the coevaluation, `(θ_X ∘ f) ⊗ id`, the
braiding `c_{X,X^*}` and the evaluation. -/
theorem ribbonTrace_eq_braiding {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) {X : C} (f : X ⟶ X) :
    ribbonTrace θ f =
      η_ X (Xᘁ : C) ≫ (f ≫ θ.hom.app X) ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) := by
  have h := drinfeldMorphism_whiskerRight_evaluation X
  simp only [ribbonTrace, quantumTraceB, comp_whiskerRight, Category.assoc]
  exact congrArg (fun g => η_ X (Xᘁ : C) ≫ f ▷ (Xᘁ : C) ≫ θ.hom.app X ▷ (Xᘁ : C) ≫ g) h

/-- The trace is cyclic: `Tr (g ∘ f) = Tr (f ∘ g)` for `f : X ⟶ Y` and `g : Y ⟶ X`. -/
theorem ribbonTrace_comp_comm {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} (f : X ⟶ Y)
    (g : Y ⟶ X) : ribbonTrace θ (f ≫ g) = ribbonTrace θ (g ≫ f) := by
  have hθ : g ≫ θ.hom.app X = θ.hom.app Y ≫ g := by
    simpa using θ.hom.naturality g
  have h1 : η_ X (Xᘁ : C) ≫ f ▷ (Xᘁ : C) = η_ Y (Yᘁ : C) ≫ Y ◁ rightAdjointMate f :=
    (coevaluation_comp_rightAdjointMate f).symm
  have h2 : (Xᘁ : C) ◁ g ≫ ε_ X (Xᘁ : C) = rightAdjointMate g ▷ Y ≫ ε_ Y (Yᘁ : C) :=
    (rightAdjointMate_comp_evaluation g).symm
  have h3 : η_ Y (Yᘁ : C) ≫ Y ◁ rightAdjointMate (g ≫ f) = η_ Y (Yᘁ : C) ≫ (g ≫ f) ▷ (Yᘁ : C) :=
    coevaluation_comp_rightAdjointMate (g ≫ f)
  calc ribbonTrace θ (f ≫ g)
      = η_ X (Xᘁ : C) ≫ (f ≫ g ≫ θ.hom.app X) ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫
          ε_ X (Xᘁ : C) := by
        rw [ribbonTrace_eq_braiding, Category.assoc]
    _ = (η_ X (Xᘁ : C) ≫ f ▷ (Xᘁ : C)) ≫ θ.hom.app Y ▷ (Xᘁ : C) ≫ (β_ Y (Xᘁ : C)).hom ≫
          (Xᘁ : C) ◁ g ≫ ε_ X (Xᘁ : C) := by
        rw [hθ]
        simp only [comp_whiskerRight, Category.assoc, Functor.id_obj]
        rw [BraidedCategory.braiding_naturality_left_assoc]
    _ = η_ Y (Yᘁ : C) ≫ Y ◁ rightAdjointMate f ≫ θ.hom.app Y ▷ (Xᘁ : C) ≫ (β_ Y (Xᘁ : C)).hom ≫
          rightAdjointMate g ▷ Y ≫ ε_ Y (Yᘁ : C) := by
        rw [h1, h2, Category.assoc]
    _ = (η_ Y (Yᘁ : C) ≫ Y ◁ rightAdjointMate (g ≫ f)) ≫ θ.hom.app Y ▷ (Yᘁ : C) ≫
          (β_ Y (Yᘁ : C)).hom ≫ ε_ Y (Yᘁ : C) := by
        rw [comp_rightAdjointMate, ← BraidedCategory.braiding_naturality_right_assoc,
          MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc, whisker_exchange_assoc, Functor.id_obj]
    _ = ribbonTrace θ (g ≫ f) := by
        rw [h3, ribbonTrace_eq_braiding]
        simp only [comp_whiskerRight, Category.assoc]

/-- The trace is additive. -/
theorem ribbonTrace_add {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) {X : C}
    (f g : X ⟶ X) : ribbonTrace θ (f + g) = ribbonTrace θ f + ribbonTrace θ g := by
  simp only [ribbonTrace, quantumTraceB, Preadditive.add_comp, Preadditive.comp_add,
    MonoidalPreadditive.add_whiskerRight]

/-- The trace in the pointed category: the scalar of `f : x ⟶ x` times `t x · b(x, -x)`. -/
theorem scalar_ribbonTrace {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    {b : Bicharacter G R} (t : G → Rˣ) {x : Pointed b} (f : x ⟶ x) :
    scalar (ribbonTrace (autOfUnits t) f) = scalar f * t x.deg * b.toFun x.deg (-x.deg) := by
  rw [ribbonTrace_eq_braiding]
  simp only [scalar_comp, scalar_coevaluation, scalar_whiskerRight,
    scalar_autOfUnits_hom_app, scalar_braiding_hom, scalar_evaluation, deg_rightDual]
  ring

/-- In the example the trace of the endomorphism `3` of the object of degree one is `3`. -/
theorem scalar_ribbonTrace_three :
    scalar (ribbonTrace twistThree
      (ofScalar 3 rfl : ob bicharThree 1 ⟶ ob bicharThree 1)) = 3 := by
  decide

/-- For finite-dimensional vector spaces with the trivial twist, the trace of an
endomorphism is the trace of the linear map. -/
theorem ribbonTrace_refl_fgModuleCat (k : Type u) [Field k] (V : FGModuleCat.{u} k)
    (f : V ⟶ V) :
    ribbonTrace (Iso.refl (𝟭 (FGModuleCat.{u} k))) f =
      (LinearMap.trace k V f.hom.hom) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  rw [ribbonTrace_eq_braiding]
  simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj, Category.comp_id]
  exact fgModuleCat_loop_braiding k V f

/-- Exercise 8.10.15 in the example: `Tr (c_{x,x}⁻¹) = θ_x⁻¹ · dim x`. -/
theorem scalar_ribbonTrace_braiding_inv :
    ∀ x : ZMod 3,
      scalar (ribbonTrace twistThree (β_ (ob bicharThree x) (ob bicharThree x)).inv) =
        scalar (twistThree.inv.app (ob bicharThree x)) *
          scalar (ribbonDim twistThree (ob bicharThree x)) := by
  decide

/-! ### Dimension -/

/-- The dimension in the pointed category: `dim x = t x · b(x, -x)`. -/
theorem scalar_ribbonDim {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    {b : Bicharacter G R} (t : G → Rˣ) (x : Pointed b) :
    scalar (ribbonDim (autOfUnits t) x) = t x.deg * b.toFun x.deg (-x.deg) := by
  rw [ribbonDim, scalar_ribbonTrace, scalar_id, one_mul]

/-- The data of the formulas for the pointed category: the bicharacter `b` is multiplicative in
each variable, and `autOfUnits t` is the automorphism of the identity functor with scalar `t x`
on the object `x`; with these, the dimension of `x` has scalar `t x · b(x, -x)`. -/
theorem pointed_autOfUnits_formulas {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    (b : Bicharacter G R) (t : G → Rˣ) (x : Pointed b) :
    (∀ u v w : G, b.toFun (u + v) w = b.toFun u w * b.toFun v w) ∧
      (∀ u v w : G, b.toFun u (v + w) = b.toFun u v * b.toFun u w) ∧
      scalar ((autOfUnits t).hom.app x) = t x.deg ∧
      scalar (ribbonDim (autOfUnits t) x) = t x.deg * b.toFun x.deg (-x.deg) :=
  ⟨b.map_add_left, b.map_add_right, rfl, scalar_ribbonDim t x⟩

/-- For the twist of the quadratic form every object of the example has dimension one. -/
theorem scalar_ribbonDim_twistThree :
    scalar (ribbonDim twistThree (ob bicharThree 0)) = 1 ∧
      scalar (ribbonDim twistThree (ob bicharThree 1)) = 1 ∧
      scalar (ribbonDim twistThree (ob bicharThree 2)) = 1 := by
  decide

/-- For the twist by a character the dimensions are the values `1, 2, 4` of the character:
the objects of degree `1` and `-1`, dual to each other, have different dimensions. -/
theorem scalar_ribbonDim_charTwistThree :
    scalar (ribbonDim charTwistThree (ob bicharThree 0)) = 1 ∧
      scalar (ribbonDim charTwistThree (ob bicharThree 1)) = 2 ∧
      scalar (ribbonDim charTwistThree (ob bicharThree 2)) = 4 := by
  decide

/-- The dimension of an object of the pointed category is invertible. -/
theorem isUnit_scalar_ribbonDim {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    {b : Bicharacter G R} (t : G → Rˣ) (x : Pointed b) :
    IsUnit (scalar (ribbonDim (autOfUnits t) x)) := by
  rw [scalar_ribbonDim, ← Units.val_mul]
  exact Units.isUnit _

/-- Isomorphic objects have the same dimension. -/
theorem ribbonDim_congr {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} (e : X ≅ Y) :
    ribbonDim θ X = ribbonDim θ Y := by
  unfold ribbonDim
  rw [← e.hom_inv_id, ribbonTrace_comp_comm, e.inv_hom_id]

/-- The unit object has dimension one with respect to a twist. -/
theorem ribbonDim_unit {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ) :
    ribbonDim θ (𝟙_ C) = 𝟙 (𝟙_ C) := by
  have key : ∀ (D : C) [ExactPairing (𝟙_ C) D],
      η_ (𝟙_ C) D ≫ (β_ (𝟙_ C) D).hom ≫ ε_ (𝟙_ C) D = 𝟙 (𝟙_ C) := by
    intro D _
    have hz := ExactPairing.evaluation_coevaluation (𝟙_ C) D
    calc η_ (𝟙_ C) D ≫ (β_ (𝟙_ C) D).hom ≫ ε_ (𝟙_ C) D
        = (ρ_ (𝟙_ C)).inv ≫ (η_ (𝟙_ C) D ▷ (𝟙_ C) ≫ (α_ (𝟙_ C) D (𝟙_ C)).hom ≫
            (𝟙_ C) ◁ ε_ (𝟙_ C) D) ≫ (λ_ (𝟙_ C)).hom := by
          rw [braiding_tensorUnit_left]
          monoidal
      _ = 𝟙 (𝟙_ C) := by
          rw [hz]
          simp [unitors_equal]
  unfold ribbonDim
  rw [ribbonTrace_eq_braiding, isTwist_app_unit h]
  simp only [Category.id_comp, id_whiskerRight]
  exact key _

/-- For finite-dimensional vector spaces with the trivial twist, the dimension of an object
is its dimension as a vector space. -/
theorem ribbonDim_refl_fgModuleCat (k : Type u) [Field k] (V : FGModuleCat.{u} k) :
    ribbonDim (Iso.refl (𝟭 (FGModuleCat.{u} k))) V =
      (Module.finrank k V : k) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  rw [ribbonDim, ribbonTrace_refl_fgModuleCat]
  congr 1
  exact LinearMap.trace_id k V

/-- The dimension of an object of the pointed category is the scalar of `ψ_x = u_x ∘ θ_x`. -/
theorem scalar_ribbonDim_eq_scalar_comp {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    {b : Bicharacter G R} (t : G → Rˣ) (x : Pointed b) :
    scalar (ribbonDim (autOfUnits t) x) =
      scalar ((autOfUnits t).hom.app x ≫ drinfeldMorphism x) := by
  rw [scalar_ribbonDim, scalar_comp, scalar_autOfUnits_hom_app]
  exact congrArg (fun r => (t x.deg : R) * r) (scalar_drinfeldMorphism x).symm

/-- In a commutative group, `q r a c · (p q r s)⁻¹ = (a p⁻¹) (c s⁻¹)`. -/
theorem mul_mul_inv_mul_inv_eq {M : Type} [CommGroup M] (p q r s a c : M) :
    q * r * (a * c) * (p⁻¹ * q⁻¹ * (r⁻¹ * s⁻¹)) = a * p⁻¹ * (c * s⁻¹) := by
  rw [mul_comm (q * r), mul_comm r⁻¹ s⁻¹, mul_mul_mul_comm p⁻¹ q⁻¹ s⁻¹ r⁻¹,
    mul_mul_mul_comm (a * c), mul_mul_mul_comm q r q⁻¹ r⁻¹, mul_inv_cancel, mul_inv_cancel,
    mul_one, mul_one, mul_mul_mul_comm]

/-- Formula (8.35) in the pointed category: the automorphism with scalars `t` is a twist
exactly when `ψ = u ∘ θ` is monoidal, that is, when the dimension is multiplicative. -/
theorem isTwist_autOfUnits_iff_ribbonDim_tensor {G : Type} {R : Type} [AddCommGroup G]
    [CommRing R] (b : Bicharacter G R) (t : G → Rˣ) :
    IsTwist (autOfUnits (b := b) t) ↔ ∀ x y : Pointed b,
      scalar (ribbonDim (autOfUnits t) (x ⊗ y)) =
        scalar (ribbonDim (autOfUnits t) x) * scalar (ribbonDim (autOfUnits t) y) := by
  rw [isTwist_autOfUnits_iff]
  have key : ∀ x y : G, (t (x + y) = b.toFun x y * b.toFun y x * (t x * t y)) ↔
      t (x + y) * b.toFun (x + y) (-(x + y)) =
        t x * b.toFun x (-x) * (t y * b.toFun y (-y)) := by
    intro x y
    have e := mul_mul_inv_mul_inv_eq (b.toFun x x) (b.toFun x y) (b.toFun y x) (b.toFun y y)
      (t x) (t y)
    simp only [neg_add, b.map_add_left, b.map_add_right, toFun_neg_right]
    constructor
    · intro h
      rw [h]
      exact e
    · intro h
      exact mul_right_cancel (h.trans e.symm)
  constructor
  · intro h x y
    have := congrArg Units.val ((key x.deg y.deg).1 (h x.deg y.deg))
    simpa [scalar_ribbonDim] using this
  · intro h x y
    refine (key x y).2 (Units.ext ?_)
    simpa [scalar_ribbonDim] using h ⟨x⟩ ⟨y⟩

/-- For a twist of the pointed category the dimension is multiplicative. -/
theorem scalar_ribbonDim_tensor {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    {b : Bicharacter G R} {t : G → Rˣ} (h : IsTwist (autOfUnits (b := b) t)) (x y : Pointed b) :
    scalar (ribbonDim (autOfUnits t) (x ⊗ y)) =
      scalar (ribbonDim (autOfUnits t) x) * scalar (ribbonDim (autOfUnits t) y) :=
  (isTwist_autOfUnits_iff_ribbonDim_tensor b t).1 h x y

/-- For a ribbon structure of the pointed category an object and its dual have the same
dimension. -/
theorem scalar_ribbonDim_rightDual {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    {b : Bicharacter G R} {t : G → Rˣ} (h : IsRibbon (autOfUnits (b := b) t)) (x : Pointed b) :
    scalar (ribbonDim (autOfUnits t) xᘁ) = scalar (ribbonDim (autOfUnits t) x) := by
  have ht := ((isRibbon_autOfUnits_iff b t).1 h).2 x.deg
  simp only [scalar_ribbonDim, deg_rightDual, ht, toFun_neg_left, toFun_neg_right, neg_neg]

/-- Proposition 8.10.12 in the pointed category: a twist is a ribbon structure exactly when
every object has the dimension of its dual. -/
theorem isRibbon_autOfUnits_iff_ribbonDim_rightDual {G : Type} {R : Type} [AddCommGroup G]
    [CommRing R] {b : Bicharacter G R} {t : G → Rˣ} (h : IsTwist (autOfUnits (b := b) t)) :
    IsRibbon (autOfUnits (b := b) t) ↔ ∀ x : Pointed b,
      scalar (ribbonDim (autOfUnits t) xᘁ) = scalar (ribbonDim (autOfUnits t) x) := by
  refine ⟨fun hR x => scalar_ribbonDim_rightDual hR x, fun hd => ?_⟩
  refine (isRibbon_autOfUnits_iff b t).2 ⟨h, fun x => ?_⟩
  have := hd ⟨x⟩
  simp only [scalar_ribbonDim, deg_rightDual, toFun_neg_left, toFun_neg_right, neg_neg,
    ← Units.val_mul] at this
  exact mul_right_cancel (Units.ext this)

/-! ### The pairing `s` -/

/-- The pairing of the pointed category: `s(x, y) = b(x, y) b(y, x) · dim (x ⊗ y)`. -/
theorem scalar_sPairing {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    {b : Bicharacter G R} (t : G → Rˣ) (x y : Pointed b) :
    scalar (sPairing (autOfUnits t) x y) =
      b.toFun x.deg y.deg * b.toFun y.deg x.deg * scalar (ribbonDim (autOfUnits t) (x ⊗ y)) := by
  rw [sPairing, scalar_ribbonTrace, scalar_ribbonDim]
  simp only [scalar_comp, scalar_braiding_hom]
  ring

/-- Example 8.13.5: for a twist of the pointed category,
`s(x, y) = b(x, y) b(y, x) · dim x · dim y`. -/
theorem scalar_sPairing_of_isTwist {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    {b : Bicharacter G R} {t : G → Rˣ} (h : IsTwist (autOfUnits (b := b) t)) (x y : Pointed b) :
    scalar (sPairing (autOfUnits t) x y) =
      b.toFun x.deg y.deg * b.toFun y.deg x.deg *
        (scalar (ribbonDim (autOfUnits t) x) * scalar (ribbonDim (autOfUnits t) y)) := by
  rw [scalar_sPairing, scalar_ribbonDim_tensor h]

/-- The pairing of the example is `s(x, y) = b(x, y) b(y, x) = 4^(xy)`. -/
theorem scalar_sPairing_twistThree :
    ∀ x y : ZMod 3,
      scalar (sPairing twistThree (ob bicharThree x) (ob bicharThree y)) =
        4 ^ (x.val * y.val) := by
  decide

/-- The pairing is symmetric. -/
theorem sPairing_symm {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (X Y : C) :
    sPairing θ X Y = sPairing θ Y X :=
  ribbonTrace_comp_comm θ (β_ X Y).hom (β_ Y X).hom

/-- The pairing of `X` with the unit object is the dimension of `X`. -/
theorem sPairing_unit_right {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (X : C) :
    sPairing θ X (𝟙_ C) = ribbonDim θ X := by
  unfold sPairing
  rw [ribbonDim_congr θ (ρ_ X).symm]
  simp [ribbonDim]

/-- The pairing of the unit object with `X` is the dimension of `X`. -/
theorem sPairing_unit_left {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (X : C) :
    sPairing θ (𝟙_ C) X = ribbonDim θ X := by
  rw [sPairing_symm, sPairing_unit_right]

/-- For a ribbon structure of the pointed category the pairing of the duals is the pairing
of the objects. -/
theorem scalar_sPairing_rightDual {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    {b : Bicharacter G R} {t : G → Rˣ} (h : IsRibbon (autOfUnits (b := b) t)) (x y : Pointed b) :
    scalar (sPairing (autOfUnits t) xᘁ yᘁ) = scalar (sPairing (autOfUnits t) x y) := by
  rw [scalar_sPairing_of_isTwist h.1, scalar_sPairing_of_isTwist h.1,
    scalar_ribbonDim_rightDual h, scalar_ribbonDim_rightDual h]
  simp only [deg_rightDual, toFun_neg_left, toFun_neg_right, inv_inv]

/-- In the example the entry with the dual of the first object is `2^(xy)`, the inverse of the
pairing `s(x, y) = 4^(xy)`: the convention with a dual gives another matrix. -/
theorem scalar_sPairing_rightDual_twistThree :
    ∀ x y : ZMod 3,
      scalar (sPairing twistThree (ob bicharThree x)ᘁ (ob bicharThree y)) =
        2 ^ (x.val * y.val) := by
  decide

/-- The pairing and the entry with the dual of the first object differ at `x = y = 1`. -/
theorem scalar_sPairing_rightDual_twistThree_ne :
    scalar (sPairing twistThree (ob bicharThree 1)ᘁ (ob bicharThree 1)) ≠
      scalar (sPairing twistThree (ob bicharThree 1) (ob bicharThree 1)) := by
  decide

/-- Formula (8.48) in the pointed category, where `x ⊗ y` is the only summand: for a twist,
`θ_x θ_y s(x, y) = θ_{x ⊗ y} dim (x ⊗ y)`. -/
theorem scalar_sPairing_mul_twist {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    {b : Bicharacter G R} {t : G → Rˣ} (h : IsTwist (autOfUnits (b := b) t)) (x y : Pointed b) :
    scalar ((autOfUnits t).hom.app x) * scalar ((autOfUnits t).hom.app y) *
        scalar (sPairing (autOfUnits t) x y) =
      scalar ((autOfUnits t).hom.app (x ⊗ y)) * scalar (ribbonDim (autOfUnits t) (x ⊗ y)) := by
  have ht := (isTwist_autOfUnits_iff b t).1 h x.deg y.deg
  rw [scalar_sPairing]
  simp only [scalar_autOfUnits_hom_app, deg_tensorObj, ht, Units.val_mul]
  ring

/-- Formula (8.49) in the pointed category, where `y ⊗ z` is the only summand: for a twist,
`s(x, y) s(x, z) = dim x · s(x, y ⊗ z)`. -/
theorem scalar_sPairing_mul_sPairing {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    {b : Bicharacter G R} {t : G → Rˣ} (h : IsTwist (autOfUnits (b := b) t))
    (x y z : Pointed b) :
    scalar (sPairing (autOfUnits t) x y) * scalar (sPairing (autOfUnits t) x z) =
      scalar (ribbonDim (autOfUnits t) x) * scalar (sPairing (autOfUnits t) x (y ⊗ z)) := by
  rw [scalar_sPairing_of_isTwist h, scalar_sPairing_of_isTwist h, scalar_sPairing_of_isTwist h,
    scalar_ribbonDim_tensor h]
  simp only [deg_tensorObj, b.map_add_left, b.map_add_right, Units.val_mul]
  ring

/-- For finite-dimensional vector spaces with the trivial twist, the pairing of two objects
is the product of their dimensions. -/
theorem sPairing_refl_fgModuleCat (k : Type u) [Field k] (V W : FGModuleCat.{u} k) :
    sPairing (Iso.refl (𝟭 (FGModuleCat.{u} k))) V W =
      ((Module.finrank k V : k) * (Module.finrank k W : k)) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  have h : sPairing (Iso.refl (𝟭 (FGModuleCat.{u} k))) V W =
      ribbonDim (Iso.refl (𝟭 (FGModuleCat.{u} k))) (V ⊗ W) := by
    rw [sPairing, SymmetricCategory.symmetry, ribbonDim]
  rw [h, ribbonDim_refl_fgModuleCat, ← Nat.cast_mul]
  congr 2
  exact Module.finrank_tensorProduct

/-! ### Ribbon functors -/

/-- The identity functor of a braided category with duals is a ribbon functor from `θ` to `θ'`
exactly when `θ` is a ribbon structure and `θ' = θ`. -/
theorem isRibbonFunctor_id_iff {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θ θ' : 𝟭 C ≅ 𝟭 C) :
    IsRibbonFunctor (𝟭 C) θ θ' ↔ IsRibbon θ ∧ θ = θ' := by
  constructor
  · rintro ⟨hθ, -, h⟩
    refine ⟨hθ, ?_⟩
    ext X
    exact h X
  · rintro ⟨hθ, rfl⟩
    exact ⟨hθ, hθ, fun X => rfl⟩

/-- The identity functor of the example is a ribbon functor for the ribbon structure of the
quadratic form. -/
theorem isRibbonFunctor_id_twistThree :
    IsRibbonFunctor (𝟭 (Pointed bicharThree)) twistThree twistThree :=
  (isRibbonFunctor_id_iff _ _).2 ⟨isRibbon_twistThree, rfl⟩

/-- Two ribbon structures on one category. On the pointed category of `ℤ/2` with the trivial
bicharacter the sign, `θ_0 = 1` and `θ_1 = -1`, and the trivial automorphism are both ribbon
structures, and the identity functor is not a ribbon functor from the first to the second: it
does not carry the twist `-1` of the object of degree `1` to the twist `1`. -/
theorem not_isRibbonFunctor_id_signTwistTwo :
    IsRibbon signTwistTwo ∧ IsRibbon (autOfUnits (b := bicharTwo) fun _ => 1) ∧
      ¬ IsRibbonFunctor (𝟭 (Pointed bicharTwo)) signTwistTwo (autOfUnits fun _ => 1) := by
  refine ⟨(isRibbon_autOfUnits_iff bicharTwo _).2
      ⟨(isTwist_autOfUnits_iff bicharTwo _).2 (by decide), by decide⟩,
    (isRibbon_autOfUnits_iff bicharTwo _).2
      ⟨(isTwist_autOfUnits_iff bicharTwo _).2 (by decide), by decide⟩, ?_⟩
  intro h
  have := congrArg scalar (h.2.2 (⟨1⟩ : Pointed bicharTwo))
  revert this
  decide

/-- Ribbon functors compose. -/
theorem isRibbonFunctor_comp {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {D : Type u} [Category.{v} D]
    [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D] {E : Type u}
    [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] [RightRigidCategory E]
    (F : C ⥤ D) [F.Braided] (G : D ⥤ E) [G.Braided] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}
    {θ'' : 𝟭 E ≅ 𝟭 E} (h : IsRibbonFunctor F θ θ') (h' : IsRibbonFunctor G θ' θ'') :
    IsRibbonFunctor (F ⋙ G) θ θ'' := by
  refine ⟨h.1, h'.2.1, fun X => ?_⟩
  show G.map (F.map (θ.hom.app X)) = θ''.hom.app (G.obj (F.obj X))
  rw [h.2.2 X, h'.2.2 (F.obj X)]

/-- The functor `x ↦ -x` of the pointed category of a bicharacter, a braided functor that is
not the identity, carries the automorphism with scalars `t` to itself exactly when `t` is
even. -/
theorem preservesTwist_neg_iff {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    (b : Bicharacter G R) (t : G → Rˣ) :
    PreservesTwist (Pointed.neg b) (autOfUnits t) (autOfUnits t) ↔ ∀ x : G, t (-x) = t x := by
  constructor
  · intro h x
    have := congrArg scalar (h ⟨x⟩)
    apply Units.ext
    simpa using this.symm
  · intro h X
    apply hom_ext
    simp [h X.deg]

/-- The functor `x ↦ -x` of the pointed category of a bicharacter is a ribbon functor from the
automorphism with scalars `t` to itself exactly when `t` is a ribbon structure. -/
theorem isRibbonFunctor_neg_iff {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    (b : Bicharacter G R) (t : G → Rˣ) :
    IsRibbonFunctor (Pointed.neg b) (autOfUnits t) (autOfUnits t) ↔
      IsRibbon (autOfUnits (b := b) t) :=
  ⟨fun h => h.1, fun h =>
    ⟨h, h, (preservesTwist_neg_iff b t).2 ((isRibbon_autOfUnits_iff b t).1 h).2⟩⟩

/-- On the example, the functor `x ↦ -x` is a ribbon functor for the ribbon structure of the
quadratic form. -/
theorem isRibbonFunctor_neg_twistThree :
    IsRibbonFunctor (Pointed.neg bicharThree) twistThree twistThree :=
  (isRibbonFunctor_neg_iff bicharThree _).2 isRibbon_twistThree

/-- On the example, the functor `x ↦ -x` does not carry the twist by a character to itself:
its values at `1` and at `-1` are `4` and `1`. -/
theorem not_preservesTwist_neg_charTwistThree :
    ¬ PreservesTwist (Pointed.neg bicharThree) charTwistThree charTwistThree := by
  intro h
  have := (preservesTwist_neg_iff bicharThree _).1 h 1
  revert this
  decide

/-- The quadratic form of the bicharacter `5^(xy)` on `ℤ/6` is a ribbon structure; its values
`θ_x = 5 ^ (x^2)` are `1, 5, 2, 6, 2, 5`. -/
theorem isRibbon_twistSix :
    IsRibbon twistSix ∧
      scalar (twistSix.hom.app (ob bicharSix 0)) = 1 ∧
      scalar (twistSix.hom.app (ob bicharSix 1)) = 5 ∧
      scalar (twistSix.hom.app (ob bicharSix 2)) = 2 ∧
      scalar (twistSix.hom.app (ob bicharSix 3)) = 6 ∧
      scalar (twistSix.hom.app (ob bicharSix 4)) = 2 ∧
      scalar (twistSix.hom.app (ob bicharSix 5)) = 5 :=
  ⟨isRibbon_quadratic bicharSix, by decide⟩

/-- The inclusion of the pointed category of `ℤ/3` into that of `ℤ/6`, along `x ↦ 2 x`, is a
ribbon functor between different categories, for the ribbon structures of the quadratic forms:
`5 ^ ((2 x)^2) = 2 ^ (x^2)` in `ℤ/7`. -/
theorem isRibbonFunctor_inclThreeSix : IsRibbonFunctor inclThreeSix twistThree twistSix := by
  refine ⟨isRibbon_twistThree, isRibbon_twistSix.1, fun X => ?_⟩
  apply hom_ext
  obtain ⟨x⟩ := X
  revert x
  decide

/-- The inclusion of the pointed category of `ℤ/3` into that of `ℤ/6` does not carry the
twist by a character to the ribbon structure of the quadratic form. -/
theorem not_preservesTwist_inclThreeSix_charTwistThree :
    ¬ PreservesTwist inclThreeSix charTwistThree twistSix := by
  intro h
  have := congrArg scalar (h (⟨1⟩ : Pointed bicharThree))
  revert this
  decide

/-- A ribbon functor that is not faithful. The constant functor at the unit object between the
pointed categories of two bicharacters carries every automorphism of the identity functor to
every twist, because the twist of the unit object is the identity; so it is a ribbon functor
from `θ` to `θ'` exactly when both are ribbon structures. -/
theorem isRibbonFunctor_toUnit_iff {G H : Type} {R : Type} [AddCommGroup G] [AddCommGroup H]
    [CommRing R] (b : Bicharacter G R) (b' : Bicharacter H R) (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b))
    (θ' : 𝟭 (Pointed b') ≅ 𝟭 (Pointed b')) :
    IsRibbonFunctor (Pointed.toUnit b b') θ θ' ↔ IsRibbon θ ∧ IsRibbon θ' :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun _ => h.2.1.app_unit.symm⟩⟩

/-- The source must be a ribbon category: on the example, the constant functor at the unit
object carries the twist by a character, which is a twist and not a ribbon structure, to the
ribbon structure of the quadratic form, and it is not a ribbon functor between them. -/
theorem not_isRibbonFunctor_toUnit_charTwistThree_twistThree :
    IsTwist charTwistThree ∧ IsRibbon twistThree ∧
      PreservesTwist (Pointed.toUnit bicharThree bicharThree) charTwistThree twistThree ∧
      ¬ IsRibbonFunctor (Pointed.toUnit bicharThree bicharThree) charTwistThree twistThree :=
  ⟨isTwist_charTwistThree, isRibbon_twistThree, fun _ => isTwist_twistThree.app_unit.symm,
    fun h => not_isRibbon_charTwistThree h.1⟩

/-- The target must be a ribbon category: on the example, the constant functor at the unit
object carries the ribbon structure of the quadratic form to the twist by a character, which
is a twist and not a ribbon structure, and it is not a ribbon functor between them. -/
theorem not_isRibbonFunctor_toUnit_twistThree_charTwistThree :
    IsRibbon twistThree ∧ IsTwist charTwistThree ∧
      PreservesTwist (Pointed.toUnit bicharThree bicharThree) twistThree charTwistThree ∧
      ¬ IsRibbonFunctor (Pointed.toUnit bicharThree bicharThree) twistThree charTwistThree :=
  ⟨isRibbon_twistThree, isTwist_charTwistThree, fun _ => isTwist_charTwistThree.app_unit.symm,
    fun h => not_isRibbon_charTwistThree h.2.1⟩

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- A faithful braided functor that carries `θ` to a twist `θ'` forces `θ` to be a twist: the
balancing axiom is reflected, because the functor preserves the braiding. -/
theorem isTwist_of_preservesTwist {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] [F.Faithful] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}
    (h : PreservesTwist F θ θ') (hθ' : IsTwist θ') : IsTwist θ := by
  intro X Y
  apply F.map_injective
  have hnat : θ'.hom.app (F.obj X ⊗ F.obj Y) ≫ μ F X Y = μ F X Y ≫ θ'.hom.app (F.obj (X ⊗ Y)) := by
    simpa using (θ'.hom.naturality (μ F X Y)).symm
  have h1 : θ'.hom.app (F.obj (X ⊗ Y)) = δ F X Y ≫ θ'.hom.app (F.obj X ⊗ F.obj Y) ≫ μ F X Y := by
    rw [hnat, Functor.Monoidal.δ_μ_assoc]
  rw [h (X ⊗ Y), h1, hθ' (F.obj X) (F.obj Y), F.map_comp, F.map_comp, F.map_braiding,
    F.map_braiding, Functor.Monoidal.map_tensor, ← h X, ← h Y]
  simp

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- A braided functor that carries a twist `θ` to `θ'` makes `θ'` satisfy the balancing axiom
on the objects of its image. -/
theorem preservesTwist_twist_tensor_obj {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}
    (h : PreservesTwist F θ θ') (hθ : IsTwist θ) (X Y : C) :
    θ'.hom.app (F.obj X ⊗ F.obj Y) =
      (β_ (F.obj X) (F.obj Y)).hom ≫ (β_ (F.obj Y) (F.obj X)).hom ≫
        (θ'.hom.app (F.obj X) ⊗ₘ θ'.hom.app (F.obj Y)) := by
  have hnat : θ'.hom.app (F.obj X ⊗ F.obj Y) ≫ μ F X Y =
      μ F X Y ≫ θ'.hom.app (F.obj (X ⊗ Y)) := by
    simpa using (θ'.hom.naturality (μ F X Y)).symm
  have h1 : θ'.hom.app (F.obj X ⊗ F.obj Y) =
      μ F X Y ≫ θ'.hom.app (F.obj (X ⊗ Y)) ≫ δ F X Y := by
    rw [← Category.assoc, ← hnat, Category.assoc, Functor.Monoidal.μ_δ]
    exact (Category.comp_id _).symm
  rw [h1, ← h (X ⊗ Y), hθ X Y, F.map_comp, F.map_comp, F.map_braiding, F.map_braiding,
    Functor.Monoidal.map_tensor, h X, h Y]
  simp

/-! ### The toric code -/

/-- Example. On `ℤ/2 × ℤ/2` with the bicharacter `b((a₁, a₂), (c₁, c₂)) = (-1)^(a₁ c₂)`, which
gives the fusion rules and the braiding of the four simple objects of the toric code (the
centre of the `ℤ/2`-graded vector spaces), the quadratic form `θ_x = b(x, x)` is a ribbon
structure; its values are `1` on `(0, 0)`, `(1, 0)`, `(0, 1)` and `-1` on `(1, 1)`. -/
theorem isRibbon_twistToric :
    IsRibbon twistToric ∧
      ∀ x : ZMod 2 × ZMod 2,
        scalar (twistToric.hom.app (ob bicharToric x)) = (-1) ^ (x.1.val * x.2.val) :=
  ⟨isRibbon_quadratic bicharToric, by decide⟩

/-- In the toric code example every object has dimension `1`. -/
theorem scalar_ribbonDim_twistToric :
    ∀ x : ZMod 2 × ZMod 2, scalar (ribbonDim twistToric (ob bicharToric x)) = 1 := by
  decide

/-- The pairing of the toric code example is `s(x, y) = (-1)^(x₁ y₂ + x₂ y₁)`: in the order
`(0, 0)`, `(1, 0)`, `(0, 1)`, `(1, 1)` its rows are `(1, 1, 1, 1)`, `(1, 1, -1, -1)`,
`(1, -1, 1, -1)`, `(1, -1, -1, 1)`. -/
theorem scalar_sPairing_twistToric :
    ∀ x y : ZMod 2 × ZMod 2,
      scalar (sPairing twistToric (ob bicharToric x) (ob bicharToric y)) =
        (-1) ^ (x.1.val * y.2.val + x.2.val * y.1.val) := by
  decide

/-- The pairing of the toric code example squares to four times the identity matrix:
`∑ z, s(x, z) s(z, y)` is `4` when `x = y` and `0` otherwise, so the matrix of the pairing is
invertible over the rational numbers. -/
theorem sum_scalar_sPairing_twistToric :
    ∀ x y : ZMod 2 × ZMod 2,
      ∑ z : ZMod 2 × ZMod 2,
        scalar (sPairing twistToric (ob bicharToric x) (ob bicharToric z)) *
            scalar (sPairing twistToric (ob bicharToric z) (ob bicharToric y)) =
          if x = y then 4 else 0 := by
  decide

/-! ### The quantum double of the group with two elements -/

/-- Example (the quantum double `D(G)` of the group `G = ℤ/2`). The Drinfeld centre of the
`ℤ/2`-graded vector spaces over a field in which `2` is invertible, the category of modules
over `D(ℤ/2)`, has four simple objects `X t`, `t ∈ ℤ/2 × ℤ/2`, up to isomorphism, with
`X (s + t) ≅ X s ⊗ X t`, and it has a twist `θ` with `θ_{X t} = (-1)^(t₁ t₂)`: the values
`1, 1, 1, -1`. -/
theorem exists_isTwist_drinfeldCenter_zmodTwo (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ (X : ZMod 2 × ZMod 2 →
        DrinfeldCenter (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)))
      (θ : 𝟭 (DrinfeldCenter
        (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ))) ≅ 𝟭 _),
      IsTwist θ ∧ (∀ t, Simple (X t)) ∧
      (∀ Y : DrinfeldCenter
          (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)),
        Simple Y → ∃! t, Nonempty (Y ≅ X t)) ∧
      (∀ s t, Nonempty (X (s + t) ≅ X s ⊗ X t)) ∧
      ∀ t, θ.hom.app (X t) = ((-1 : k) ^ (t.1.val * t.2.val)) • 𝟙 (X t) := by
  obtain ⟨X, h₁, h₂, h₃, ⟨θ, hθ, hv⟩, -, -⟩ := VecG.exists_toric_simples_drinfeldCenter k h2
  exact ⟨X, θ, hθ, h₁, h₂, h₃, hv⟩

/-- In the Drinfeld centre of the `ℤ/2`-graded vector spaces the twist law forces the twist
of the simple object `X (1, 1) ≅ X (1, 0) ⊗ X (0, 1)`: for every twist `θ` with
`θ_{X (1, 0)} = x` and `θ_{X (0, 1)} = y`, it is `θ_{X (1, 1)} = -(x y)`, because the double
braiding of `X (1, 0)` and `X (0, 1)` is `-1`. In particular a twist that is trivial on
`X (1, 0)` and `X (0, 1)` is `-1` on `X (1, 1)`. -/
theorem isTwist_drinfeldCenter_zmodTwo_app (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ X : ZMod 2 × ZMod 2 →
        DrinfeldCenter (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)),
      (∀ t, Simple (X t)) ∧
      (∀ Y : DrinfeldCenter
          (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)),
        Simple Y → ∃! t, Nonempty (Y ≅ X t)) ∧
      ∀ θ : 𝟭 (DrinfeldCenter
          (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ))) ≅ 𝟭 _,
        IsTwist θ → ∀ x y : k, θ.hom.app (X (1, 0)) = x • 𝟙 (X (1, 0)) →
          θ.hom.app (X (0, 1)) = y • 𝟙 (X (0, 1)) →
          θ.hom.app (X (1, 1)) = (-(x * y)) • 𝟙 (X (1, 1)) := by
  obtain ⟨X, h₁, h₂, h₃, -, -, h₆⟩ := VecG.exists_toric_simples_drinfeldCenter k h2
  refine ⟨X, h₁, h₂, fun θ hθ x y hx hy => ?_⟩
  obtain ⟨i⟩ := h₃ (1, 0) (0, 1)
  have h := ToricCenter.app_eq_smul_of_iso_tensor hθ i hx hy h₆
  rwa [neg_one_mul] at h

/-! ### The centre of the `ℤ/2`-graded vector spaces: dimensions and the matrix `s` -/

/-- The matrix `s` of `Z(Vec_G)` for `G = ℤ/2`. In the Drinfeld centre of the `ℤ/2`-graded
vector spaces over a field in which `2` is invertible, with its four simple objects `X t`,
`t ∈ ℤ/2 × ℤ/2`, and its twist `θ` with values `1, 1, 1, -1`: every `X t` has dimension `1`,
and `s_{X s, X t} = (-1)^(s₁ t₂ + s₂ t₁)`. In the order `(0, 0)`, `(1, 0)`, `(0, 1)`, `(1, 1)`
the rows of the matrix are `(1, 1, 1, 1)`, `(1, 1, -1, -1)`, `(1, -1, 1, -1)`,
`(1, -1, -1, 1)`. -/
theorem exists_sPairing_drinfeldCenter_zmodTwo (k : Type) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ (X : ZMod 2 × ZMod 2 →
        DrinfeldCenter (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)))
      (θ : 𝟭 (DrinfeldCenter
        (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ))) ≅ 𝟭 _),
      IsTwist θ ∧ (∀ t, Simple (X t)) ∧
      (∀ Y : DrinfeldCenter
          (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)),
        Simple Y → ∃! t, Nonempty (Y ≅ X t)) ∧
      (∀ t, θ.hom.app (X t) = ((-1 : k) ^ (t.1.val * t.2.val)) • 𝟙 (X t)) ∧
      (∀ t, ribbonDim θ (X t) = 𝟙 (𝟙_ _)) ∧
      ∀ s t, sPairing θ (X s) (X t) =
        ((-1 : k) ^ (s.1.val * t.2.val + s.2.val * t.1.val)) • 𝟙 (𝟙_ _) := by
  obtain ⟨X, θ, h₁, h₂, h₃, hθ, hv, hb, hd⟩ :=
    VecG.exists_toric_modular_data_drinfeldCenter k h2
  have hdim : ∀ t, ribbonDim θ (X t) = 𝟙 (𝟙_ _) := by
    intro t
    unfold ribbonDim
    rw [ribbonTrace_eq_braiding, Category.id_comp]
    exact hd t
  refine ⟨X, θ, hθ, h₁, h₂, hv, hdim, fun s t => ?_⟩
  obtain ⟨i⟩ := h₃ s t
  unfold sPairing
  rw [hb s t, ribbonTrace_smul]
  change _ • ribbonDim θ (X s ⊗ X t) = _
  rw [← ribbonDim_congr θ i, hdim]

/-- The Drinfeld morphism of `Z(Vec_G)` for `G = ℤ/2`. In the Drinfeld centre of the
`ℤ/2`-graded vector spaces, the category of modules over the quantum double `D(ℤ/2)`, the
quantum trace of the Drinfeld morphism of the simple object `X t` is the sign
`(-1)^(t₁ t₂)`: the values `1, 1, 1, -1`, by which the Drinfeld element of the quantum double
acts on the four simple modules. -/
theorem exists_quantumTrace_drinfeldMorphism_drinfeldCenter_zmodTwo (k : Type) [Field k]
    (h2 : (2 : k) ≠ 0) :
    ∃ X : ZMod 2 × ZMod 2 →
        DrinfeldCenter (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)),
      (∀ t, Simple (X t)) ∧
      (∀ Y : DrinfeldCenter
          (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)),
        Simple Y → ∃! t, Nonempty (Y ≅ X t)) ∧
      ∀ t, quantumTraceB (drinfeldMorphism (X t)) =
        ((-1 : k) ^ (t.1.val * t.2.val)) • 𝟙 (𝟙_ _) := by
  obtain ⟨X, θ, h₁, h₂, -, -, hv, -, hd⟩ := VecG.exists_toric_modular_data_drinfeldCenter k h2
  refine ⟨X, h₁, h₂, fun t => ?_⟩
  have hq : quantumTraceB (drinfeldMorphism (X t)) =
      η_ (X t) (X t)ᘁ ≫ (β_ (X t) (X t)ᘁ).hom ≫ ε_ (X t) (X t)ᘁ := by
    have h := ribbonTrace_eq_braiding (Iso.refl (𝟭 _)) (𝟙 (X t))
    simpa [ribbonTrace] using h
  have h4 : ((-1 : k) ^ (t.1.val * t.2.val)) •
      (η_ (X t) (X t)ᘁ ≫ (β_ (X t) (X t)ᘁ).hom ≫ ε_ (X t) (X t)ᘁ) = 𝟙 (𝟙_ _) := by
    have h := hd t
    rw [hv t] at h
    simpa [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul] using h
  have hσ : ((-1 : k) ^ (t.1.val * t.2.val)) * ((-1 : k) ^ (t.1.val * t.2.val)) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [hq]
  calc η_ (X t) (X t)ᘁ ≫ (β_ (X t) (X t)ᘁ).hom ≫ ε_ (X t) (X t)ᘁ
      = (((-1 : k) ^ (t.1.val * t.2.val)) * ((-1 : k) ^ (t.1.val * t.2.val))) •
          (η_ (X t) (X t)ᘁ ≫ (β_ (X t) (X t)ᘁ).hom ≫ ε_ (X t) (X t)ᘁ) := by
        rw [hσ, one_smul]
    _ = ((-1 : k) ^ (t.1.val * t.2.val)) • 𝟙 (𝟙_ _) := by rw [mul_smul, h4]

/-! ### General identities of the source, in any braided monoidal category with duals -/

/-- The decomposition `ψ = u ∘ θ` of (8.35): an automorphism `θ` of the identity functor is a
twist exactly when the isomorphisms `ψ_X = u_X ∘ θ_X : X ⟶ X^**` are the components of a
pivotal structure, that is, are natural and compatible with the tensor product.  So twists
correspond to pivotal structures through the Drinfeld morphism `u`. -/
theorem isTwist_iff_exists_pivotalCategory_eq {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) :
    IsTwist θ ↔ ∃ P : PivotalCategoryB C, ∀ X : C,
      pivotalHomOf P X = θ.hom.app X ≫ drinfeldMorphism X :=
  isTwist_iff_exists_pivotalCategory θ

/-- A twist is determined by what it does to the double braiding: for a twist `θ` the double
braiding `c_{Y,X} ∘ c_{X,Y}` is `θ_{X ⊗ Y} ∘ (θ_X⁻¹ ⊗ θ_Y⁻¹)`. -/
theorem isTwist_braiding_comp_braiding {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ) (X Y : C) :
    (β_ X Y).hom ≫ (β_ Y X).hom = θ.hom.app (X ⊗ Y) ≫ (θ.inv.app X ⊗ₘ θ.inv.app Y) := by
  rw [h X Y]
  simp

/-- The inverse of the Drinfeld morphism, formula (8.31) read backwards: the composite
`X^** ⟶ X^** ⊗ X^* ⊗ X ⟶ X` of the coevaluation of `X`, the inverse braiding and the
evaluation of `X^*` is a right inverse of `u_X`. -/
theorem drinfeldMorphism_comp_inverse {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (X : C) :
    drinfeldMorphism X ≫ (ρ_ ((Xᘁ : C)ᘁ : C)).inv ≫
        ((Xᘁ : C)ᘁ : C) ◁ (η_ X (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv) ≫
          (α_ ((Xᘁ : C)ᘁ : C) (Xᘁ : C) X).inv ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ X ≫ (λ_ X).hom =
      𝟙 X :=
  drinfeldMorphism_hom_inv_id X

/-- The same composite is a left inverse of `u_X`. -/
theorem inverse_comp_drinfeldMorphism {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (X : C) :
    ((ρ_ ((Xᘁ : C)ᘁ : C)).inv ≫ ((Xᘁ : C)ᘁ : C) ◁ (η_ X (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv) ≫
        (α_ ((Xᘁ : C)ᘁ : C) (Xᘁ : C) X).inv ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ X ≫ (λ_ X).hom) ≫
      drinfeldMorphism X = 𝟙 ((Xᘁ : C)ᘁ : C) :=
  drinfeldMorphism_inv_hom_id X

/-- Proposition 8.9.3 for arbitrary objects: `u_X ⊗ u_Y = u_{X ⊗ Y} ∘ c_{Y,X} ∘ c_{X,Y}`,
through the canonical comparison of `(X ⊗ Y)^**` with `X^** ⊗ Y^**`.  The Drinfeld morphism
is monoidal only up to the double braiding. -/
theorem drinfeldMorphism_tensor {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (X Y : C) :
    ((β_ X Y).hom ≫ (β_ Y X).hom ≫ drinfeldMorphism (X ⊗ Y)) ≫ doubleDualTensorHom X Y =
      drinfeldMorphism X ⊗ₘ drinfeldMorphism Y :=
  monodromy_comp_drinfeldMorphism_tensor X Y

/-- For a twist, the trace is multiplicative on tensor products: `Tr (f ⊗ g) = Tr f · Tr g`,
the product in the endomorphisms of the unit being the composition. -/
theorem ribbonTrace_tensorHom_eq {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ) {X Y : C}
    (f : X ⟶ X) (g : Y ⟶ Y) : ribbonTrace θ (f ⊗ₘ g) = ribbonTrace θ f ≫ ribbonTrace θ g :=
  ribbonTrace_tensorHom h f g

/-- The partial trace of the source, `Tr (id_X ⊗ Tr) (f) = Tr f`: for a twist `θ`, the trace of
an endomorphism `f` of `X ⊗ Y` is the trace of the endomorphism of `X` obtained by closing
the factor `Y`: the coevaluation of `Y`, then `f ⊗ id`, then on `Y ⊗ Y^*` the morphism
`θ_Y ⊗ id`, the braiding and the evaluation (which is `ev_{Y^*} ∘ (ψ_Y ⊗ id)`). -/
theorem ribbonTrace_eq_ribbonTrace_partialTrace {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsTwist θ) {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) :
    ribbonTrace θ f = ribbonTrace θ
      ((ρ_ X).inv ≫ X ◁ η_ Y (Yᘁ : C) ≫ (α_ X Y (Yᘁ : C)).inv ≫ f ▷ (Yᘁ : C) ≫
        (α_ X Y (Yᘁ : C)).hom ≫
          X ◁ (θ.hom.app Y ▷ (Yᘁ : C) ≫ (β_ Y (Yᘁ : C)).hom ≫ ε_ Y (Yᘁ : C)) ≫ (ρ_ X).hom) :=
  ribbonTrace_eq_ribbonTrace_rightPartialTrace h f

/-- A ribbon structure is spherical, `Tr^L (ψ f) = Tr^R (f ψ⁻¹)`: for a ribbon structure `θ`
and any isomorphism `ψ : X ≅ X^**` with `ψ = u_X ∘ θ_X`, the trace of `f : X ⟶ X`, which
closes `ψ ∘ f` with the coevaluation of `X` and the evaluation of `X^*`, also closes
`f ∘ ψ⁻¹` with the coevaluation of `X^*` and the evaluation of `X`. -/
theorem ribbonTrace_eq_rightQuantumTrace {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) {X : C}
    (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) (hψ : ψ.hom = θ.hom.app X ≫ drinfeldMorphism X) (f : X ⟶ X) :
    ribbonTrace θ f =
      η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (ψ.inv ≫ f) ≫ ε_ X (Xᘁ : C) := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← Category.assoc (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)),
    coevaluation_comp_whiskerLeft_inv_of_hom_eq θ ψ hψ]
  exact (h.leftTrace_eq_ribbonTrace X (Xᘁ : C) f).symm

/-- The trace with respect to a twist `θ` is the right trace of the pivotal structure
`ψ = u ∘ θ` that the twist determines. -/
theorem rightTraceOf_twistPivotal_eq_ribbonTrace {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsTwist θ) {X : C} (f : X ⟶ X) :
    rightTraceOf (twistPivotal θ h) f = ribbonTrace θ f :=
  rightTrace_twistPivotal θ h f

/-- A ribbon structure is spherical, in terms of the pivotal structure `ψ = u ∘ θ` of the twist:
for a ribbon structure `θ`, the right trace and the left trace of an endomorphism for this
pivotal structure are both its trace with respect to `θ`. -/
theorem rightTrace_eq_and_leftTrace_eq_ribbonTrace {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsRibbon θ) {X : C} (f : X ⟶ X) :
    rightTraceOf (twistPivotal θ h.1) f = ribbonTrace θ f ∧
      leftTraceOf (twistPivotal θ h.1) f = ribbonTrace θ f :=
  ⟨rightTrace_twistPivotal θ h.1 f, (h.ribbonTrace_eq_leftTrace_twistPivotal f).symm⟩

/-- The left trace of the pivotal structure `ψ = u ∘ θ` of a twist is the trace with respect to
`θ` of the dual morphism; in particular the dimension of `X` for this pivotal structure, which
is a left trace, is the dimension of `X^*` with respect to `θ`. -/
theorem leftTraceOf_twistPivotal_eq_ribbonTrace_rightAdjointMate {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsTwist θ) {X : C} (f : X ⟶ X) :
    leftTraceOf (twistPivotal θ h) f = ribbonTrace θ (rightAdjointMate f) ∧
      dimOf (twistPivotal θ h) X = ribbonDim θ (Xᘁ : C) := by
  refine ⟨leftTrace_twistPivotal θ h f, ?_⟩
  have h1 := leftTrace_twistPivotal θ h (𝟙 X)
  rw [rightAdjointMate_id] at h1
  exact h1

/-- For a ribbon structure `θ` the dimension of an object for the pivotal structure
`ψ = u ∘ θ` is its dimension with respect to `θ`. -/
theorem dimOf_twistPivotal_eq_ribbonDim {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) (X : C) :
    dimOf (twistPivotal θ h.1) X = ribbonDim θ X :=
  (h.ribbonTrace_eq_leftTrace_twistPivotal (𝟙 X)).symm

/-- For a twist, the dimension is multiplicative: `dim (X ⊗ Y) = dim X · dim Y`. -/
theorem ribbonDim_tensor_eq {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ) (X Y : C) :
    ribbonDim θ (X ⊗ Y) = ribbonDim θ X ≫ ribbonDim θ Y :=
  ribbonDim_tensor h X Y

/-- For a ribbon structure, an object and its dual have the same dimension. -/
theorem ribbonDim_rightDual_eq {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) (X : C) :
    ribbonDim θ (Xᘁ : C) = ribbonDim θ X :=
  ribbonDim_rightDual h X

/-- For a ribbon structure, an endomorphism and its dual have the same trace. -/
theorem ribbonTrace_rightAdjointMate_eq {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) {X : C}
    (f : X ⟶ X) : ribbonTrace θ (rightAdjointMate f) = ribbonTrace θ f :=
  ribbonTrace_rightAdjointMate h f

/-- Remark 8.13.3 (i): for a ribbon structure, `s_{X^*,Y^*} = s_{X,Y}`. -/
theorem sPairing_rightDual_rightDual {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) (X Y : C) :
    sPairing θ (Xᘁ : C) (Yᘁ : C) = sPairing θ X Y := by
  rw [sPairing_symm θ (Xᘁ : C) (Yᘁ : C)]
  exact sPairing_of_exactPairing h X (Xᘁ : C) Y (Yᘁ : C)

/-- The entry with the dual of the first object, which some sources take for the S-matrix
(`tr(c_{Y,X^*} ∘ c_{X^*,Y})`), is the pairing at `(X^*, Y)`; for a ribbon structure it is also
the pairing at `(X, Y^*)`, so that the two conventions differ by the duality of one index. -/
theorem sPairing_rightDual_left {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) (X Y : C) :
    sPairing θ (Xᘁ : C) Y = sPairing θ X (Yᘁ : C) := by
  have : ExactPairing (Yᘁ : C) Y := BraidedCategory.exactPairing_swap Y (Yᘁ : C)
  rw [sPairing_symm θ (Xᘁ : C) Y]
  exact sPairing_of_exactPairing h X (Xᘁ : C) (Yᘁ : C) Y

/-- The step of the proof of (8.48): applying the trace to the balancing axiom (8.32), for a
twist `θ` the trace of `θ_{X ⊗ Y}` is the trace of the double braiding followed by
`θ_X ⊗ θ_Y`; for objects on which the twist is a scalar this reads
`Tr θ_{X ⊗ Y} = θ_X θ_Y s_{X,Y}`. -/
theorem ribbonTrace_twist_tensor {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ) (X Y : C) :
    ribbonTrace θ (θ.hom.app (X ⊗ Y)) =
      ribbonTrace θ (((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y)) := by
  rw [h X Y, Category.assoc]

/-- Formula (8.48) before the decomposition of `X ⊗ Y` into simple objects: if the twist `θ`
acts on `X` by the scalar `a` and on `Y` by the scalar `b`, then
`Tr θ_{X ⊗ Y} = a b s_{X,Y}`. -/
theorem ribbonTrace_twist_tensor_eq_smul_sPairing {k : Type*} [Field k] {C : Type u}
    [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsTwist θ) (X Y : C) (a b : k) (ha : θ.hom.app X = a • 𝟙 X)
    (hb : θ.hom.app Y = b • 𝟙 Y) :
    ribbonTrace θ (θ.hom.app (X ⊗ Y)) = (a * b) • sPairing θ X Y := by
  have hab : ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) =
      (a * b) • ((β_ X Y).hom ≫ (β_ Y X).hom) := by
    rw [ha, hb, tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      id_whiskerRight, MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Linear.comp_smul]
    erw [Category.comp_id]
    rw [smul_smul]
  rw [h X Y, ← Category.assoc, hab, ribbonTrace_smul]
  rfl

/-- Formula (8.49) for arbitrary objects: if every endomorphism of `X` is a scalar multiple of
the identity, then `s_{X,Y ⊗ Z} · dim X = s_{X,Y} · s_{X,Z}`. -/
theorem sPairing_tensor_mul_ribbonDim {k : Type*} [Field k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C]
    [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ)
    (X : C) (hX : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (Y Z : C) :
    sPairing θ X (Y ⊗ Z) ≫ ribbonDim θ X = sPairing θ X Y ≫ sPairing θ X Z :=
  sPairing_tensor_comp_ribbonDim h X hX Y Z

/-- Remark 8.13.3 (ii): with the Drinfeld morphism `u` in the place of `ψ = u ∘ θ`, that is
with the trivial automorphism in the place of `θ` and `u_X ⊗ u_Y = u_{X ⊗ Y} ∘ c ∘ c` on
`X ⊗ Y`, the entry `s_{X,Y}` loses the factor `θ_X ⊗ θ_Y`: for a twist `θ`, `s_{X,Y}` is the
trace for the trivial automorphism of the double braiding followed by the double braiding
and `θ_X ⊗ θ_Y`. -/
theorem sPairing_eq_ribbonTrace_refl {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ) (X Y : C) :
    sPairing θ X Y = ribbonTrace (Iso.refl (𝟭 C))
      (((β_ X Y).hom ≫ (β_ Y X).hom) ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫
        (θ.hom.app X ⊗ₘ θ.hom.app Y)) := by
  simp [sPairing, ribbonTrace, h X Y]

/-- The trace is `k`-linear: `Tr (a f) = a Tr f`. -/
theorem ribbonTrace_smul_eq {k : Type*} [Field k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C]
    [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) {X : C} (a : k)
    (f : X ⟶ X) : ribbonTrace θ (a • f) = a • ribbonTrace θ f :=
  ribbonTrace_smul θ a f

/-- Additivity of the trace along a decomposition, the form used in the proof of (8.48): if
`id_X = ∑ j, q_j ∘ p_j` through objects `Z j`, the trace of `f : X ⟶ X` is the sum of the
traces of the compressions `p_j ∘ f ∘ q_j`. -/
theorem ribbonTrace_eq_sum_of_retracts {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
    (θ : 𝟭 C ≅ 𝟭 C) {X : C} {J : Type*} (s : Finset J) (Z : J → C) (p : ∀ j, X ⟶ Z j)
    (q : ∀ j, Z j ⟶ X) (hpq : ∑ j ∈ s, p j ≫ q j = 𝟙 X) (f : X ⟶ X) :
    ribbonTrace θ f = ∑ j ∈ s, ribbonTrace θ (q j ≫ f ≫ p j) :=
  ribbonTrace_eq_sum_of_decomposition θ s Z p q hpq f

/-- The dimension is additive on direct sums: if `id_X = ∑ j, q_j ∘ p_j` through objects
`Z j` with `p_j ∘ q_j = id`, then `dim X = ∑ j, dim (Z j)`. -/
theorem ribbonDim_eq_sum_of_retracts {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
    (θ : 𝟭 C ≅ 𝟭 C) {X : C} {J : Type*} (s : Finset J) (Z : J → C) (p : ∀ j, X ⟶ Z j)
    (q : ∀ j, Z j ⟶ X) (hpq : ∑ j ∈ s, p j ≫ q j = 𝟙 X)
    (hqp : ∀ j ∈ s, q j ≫ p j = 𝟙 (Z j)) : ribbonDim θ X = ∑ j ∈ s, ribbonDim θ (Z j) :=
  ribbonDim_eq_sum_of_decomposition θ s Z p q hpq hqp

/-- The pairing is additive in the second object on direct sums: if `id_Y = ∑ j, q_j ∘ p_j`
through objects `Z j` with `p_j ∘ q_j = id`, then `s_{X,Y} = ∑ j, s_{X,Z j}`. -/
theorem sPairing_eq_sum_of_retracts {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
    (θ : 𝟭 C ≅ 𝟭 C) (X : C) {Y : C} {J : Type*} (s : Finset J) (Z : J → C)
    (p : ∀ j, Y ⟶ Z j) (q : ∀ j, Z j ⟶ Y) (hpq : ∑ j ∈ s, p j ≫ q j = 𝟙 Y)
    (hqp : ∀ j ∈ s, q j ≫ p j = 𝟙 (Z j)) : sPairing θ X Y = ∑ j ∈ s, sPairing θ X (Z j) :=
  sPairing_eq_sum_of_decomposition θ X s Z p q hpq hqp

/-- Formula (8.48) for arbitrary objects, `θ_X θ_Y s_{X,Y} = ∑_Z N_{XY}^Z θ_Z dim Z`: let `θ`
be a twist that acts on `X` by the scalar `a` and on `Y` by the scalar `b`, and let `X ⊗ Y`
be a direct sum of objects `Z j` (`id = ∑ j, q_j ∘ p_j` and `p_j ∘ q_j = id`) on which `θ` acts
by the scalars `c j`.  Then `a b s_{X,Y} = ∑ j, c_j dim (Z j)`. -/
theorem smul_sPairing_eq_sum_smul_ribbonDim {k : Type*} [Field k] {C : Type u}
    [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsTwist θ) (X Y : C) (a b : k) (ha : θ.hom.app X = a • 𝟙 X)
    (hb : θ.hom.app Y = b • 𝟙 Y) {J : Type*} (s : Finset J) (Z : J → C)
    (p : ∀ j, X ⊗ Y ⟶ Z j) (q : ∀ j, Z j ⟶ X ⊗ Y) (hpq : ∑ j ∈ s, p j ≫ q j = 𝟙 (X ⊗ Y))
    (hqp : ∀ j ∈ s, q j ≫ p j = 𝟙 (Z j)) (c : J → k)
    (hc : ∀ j ∈ s, θ.hom.app (Z j) = c j • 𝟙 (Z j)) :
    (a * b) • sPairing θ X Y = ∑ j ∈ s, c j • ribbonDim θ (Z j) := by
  rw [← ribbonTrace_twist_tensor_eq_smul_sPairing h X Y a b ha hb,
    ribbonTrace_eq_sum_of_decomposition θ s Z p q hpq]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hnat : q j ≫ θ.hom.app (X ⊗ Y) = θ.hom.app (Z j) ≫ q j := θ.hom.naturality (q j)
  have hcomp : q j ≫ θ.hom.app (X ⊗ Y) ≫ p j = c j • 𝟙 (Z j) := by
    rw [← Category.assoc, hnat, Category.assoc, hqp j hj, hc j hj]
    simp
  rw [hcomp, ribbonTrace_smul]
  rfl

/-- Exercise 8.10.15 for the braiding itself and arbitrary objects: for a twist `θ`,
`Tr (c_{X,X}) = Tr (θ_X)`; for an object on which the twist is a scalar this reads
`Tr (c_{X,X}) = θ_X dim X`. -/
theorem ribbonTrace_braiding_self {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ) (X : C) :
    ribbonTrace θ (β_ X X).hom = ribbonTrace θ (θ.hom.app X) := by
  rw [ribbonTrace_eq_ribbonTrace_rightPartialTrace h]
  exact congrArg (ribbonTrace θ) (Pivotal.rightPartialTrace_braiding_self X (Xᘁ : C) (θ.app X))

/-- Exercise 8.10.15 for arbitrary objects: for a ribbon structure `θ`,
`Tr (c_{X,X}⁻¹) = Tr (θ_X⁻¹)`; for an object on which the twist is a scalar this reads
`Tr (c_{X,X}⁻¹) = θ_X⁻¹ dim X`. -/
theorem ribbonTrace_braiding_inv_self {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) (X : C) :
    ribbonTrace θ (β_ X X).inv = ribbonTrace θ (θ.inv.app X) :=
  h.ribbonTrace_braiding_inv_self X

/-! ### Closing the loop on the other side -/

/-- The Drinfeld morphism is determined by the braiding, on the side of the coevaluations:
`(id ⊗ u_X) ∘ c_{X^*,X}⁻¹ ∘ coev_X = coev_{X^*}`. -/
theorem coevaluation_braiding_inv_whiskerLeft_drinfeldMorphism {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (X : C) :
    η_ X (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv ≫ (Xᘁ : C) ◁ drinfeldMorphism X =
      η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
  let _ : ExactPairing (Xᘁ : C) X := BraidedCategory.exactPairing_swap X (Xᘁ : C)
  have h := ExactPairing.evaluation_coevaluation'' (Xᘁ : C) X
  have hη : η_ (Xᘁ : C) X = η_ X (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv := rfl
  have hε : ε_ (Xᘁ : C) X = (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) := rfl
  calc η_ X (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv ≫ (Xᘁ : C) ◁ drinfeldMorphism X
      = 𝟙 _ ⊗≫ (η_ (Xᘁ : C) X ▷ 𝟙_ C ≫ ((Xᘁ : C) ⊗ X) ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ⊗≫
          (Xᘁ : C) ◁ ε_ (Xᘁ : C) X ▷ ((Xᘁ : C)ᘁ : C) ⊗≫ 𝟙 _ := by
        rw [hη, hε]
        simp only [drinfeldMorphism]
        monoidal
    _ = η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ⊗≫
          (η_ (Xᘁ : C) X ▷ (Xᘁ : C) ⊗≫ (Xᘁ : C) ◁ ε_ (Xᘁ : C) X) ▷ ((Xᘁ : C)ᘁ : C) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
        rw [h]
        monoidal

/-- For a ribbon structure, the braiding after the coevaluation of `X` is the inverse braiding
after two inverse twists: `c_{X,X^*} ∘ coev_X = c_{X^*,X}⁻¹ ∘ (θ_X⁻² ⊗ id) ∘ coev_X`. -/
theorem coevaluation_braiding_of_isRibbon {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) (X : C) :
    η_ X (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom =
      η_ X (Xᘁ : C) ≫ (θ.inv.app X ≫ θ.inv.app X) ▷ (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv := by
  have hnat : η_ X (Xᘁ : C) ≫ θ.hom.app (X ⊗ (Xᘁ : C)) = η_ X (Xᘁ : C) := by
    have h1 := θ.hom.naturality (η_ X (Xᘁ : C))
    simp only [Functor.id_obj, Functor.id_map] at h1
    rw [h1, isTwist_app_unit h.1, Category.id_comp]
  rw [h.1 X (Xᘁ : C)] at hnat
  have hmate : rightAdjointMate (θ.inv.app X) = θ.inv.app (Xᘁ : C) := by
    have h2 : rightAdjointMate (θ.inv.app X) ≫ rightAdjointMate (θ.hom.app X) = 𝟙 _ := by
      rw [← comp_rightAdjointMate, Iso.hom_inv_id_app]
      exact rightAdjointMate_id
    have h3 := h.2 X
    simp only at h3
    rw [h3] at h2
    have h4 := congrArg (fun g => g ≫ θ.inv.app (Xᘁ : C)) h2
    simpa using h4
  have hinv : η_ X (Xᘁ : C) ≫ (θ.inv.app X ⊗ₘ θ.inv.app (Xᘁ : C)) =
      η_ X (Xᘁ : C) ≫ (θ.inv.app X ≫ θ.inv.app X) ▷ (Xᘁ : C) := by
    rw [tensorHom_def', ← hmate, coevaluation_comp_rightAdjointMate_assoc, comp_whiskerRight]
    rfl
  have h5 := congrArg (fun g => g ≫ (θ.inv.app X ⊗ₘ θ.inv.app (Xᘁ : C)) ≫ (β_ (Xᘁ : C) X).inv) hnat
  simp only [Category.assoc] at h5
  rw [tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app] at h5
  simp only [Functor.id_obj, id_tensorHom_id, Category.id_comp, Iso.hom_inv_id,
    Category.comp_id] at h5
  rw [h5, ← Category.assoc, hinv, Category.assoc]

/-- For the twist of the example that is not a ribbon structure the two ways of closing the
loop differ.  Let `x` be the object of degree one and `ψ_x = u_x ∘ θ_x`: the trace of the
identity of `x` is `2`, while the loop closed on the other side through `ψ_x⁻¹`, the composite
`𝟙 ⟶ x^* ⊗ x^** ⟶ x^* ⊗ x ⟶ 𝟙`, is `4`, the dimension of the dual object. -/
theorem scalar_rightQuantumTrace_charTwistThree (x : Pointed bicharThree)
    (hx : x = ob bicharThree 1)
    (ψ : x ≅ ((xᘁ : Pointed bicharThree)ᘁ : Pointed bicharThree))
    (hψ : ψ.hom = charTwistThree.hom.app x ≫ drinfeldMorphism x) :
    scalar (ribbonTrace charTwistThree (𝟙 x)) = 2 ∧
      scalar (η_ (xᘁ : Pointed bicharThree) ((xᘁ : Pointed bicharThree)ᘁ : Pointed bicharThree) ≫
        (xᘁ : Pointed bicharThree) ◁ (ψ.inv ≫ 𝟙 x) ≫ ε_ x (xᘁ : Pointed bicharThree)) = 4 := by
  subst hx
  have h1 : scalar ψ.hom = 2 := by
    rw [hψ]
    decide
  have h2 : scalar ψ.inv * scalar ψ.hom = 1 := by
    rw [← scalar_comp, ψ.inv_hom_id, scalar_id]
  have h3 : scalar ψ.inv = 4 := by
    have h4 : (2 : ZMod 7) * 4 = 1 := by decide
    calc scalar ψ.inv = scalar ψ.inv * (2 * 4) := by rw [h4, mul_one]
      _ = 4 := by rw [← mul_assoc, ← h1, h2, one_mul]
  refine ⟨by decide, ?_⟩
  simp only [scalar_comp, scalar_coevaluation, scalar_whiskerLeft, scalar_evaluation, scalar_id,
    h3, one_mul, mul_one]

end RibbonSanity

end TensorCat
