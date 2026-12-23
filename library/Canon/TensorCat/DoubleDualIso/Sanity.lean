import Canon.TensorCat.DoubleDualIso
import Canon.CategoryTheory.Monoidal.Ribbon.Coend
import Canon.Lemmas.DrinfeldCenter.PointedCenter
import Canon.Lemmas.Hopf.FDRepDoubleDual
import Canon.Lemmas.TensorCat.DoubleDualChoice
import Canon.Lemmas.TensorCat.VecTrace
import Canon.TensorCat.CanonicalPivotal
import Canon.TensorCat.TwistPivotal

/-!
# Tests for the isomorphisms of an object of a ribbon category with its double duals

The pair `TensorCat.IsRibbon.doubleDualIso hν a X = (u_a^2, u_a^{-2})` for `a = 1, -1, 0`, where
`ν` is a twist with `ν_{X ⊗ Y} = (ν_X ⊗ ν_Y) ∘ (c_{Y,X} ∘ c_{X,Y})⁻¹` whose inverse is a ribbon
structure.

General properties, in every ribbon category: each of the six morphisms is natural; the four
of index `±1` are the only morphisms to the double dual through which the crossing followed
by the evaluation of `X` factors; `u_0 = u_1 ∘ ν⁻¹` is also `u_{-1} ∘ ν`, on both sides, so
that `u_1` and `u_{-1}` differ by `ν²`; `u_1^{-2}` is the Drinfeld morphism and `u_0^{-2}` is
the pivotal isomorphism of the ribbon structure, which is compatible with tensor products.

Examples: the pointed braided category of the bicharacter `b(x, y) = 2^(xy)` on `ℤ/3` with
values in `(ℤ/7)ˣ`, where at the object of degree `1` the six isomorphisms are the scalars
`4, 4`, `2, 2` and `1, 1`, and where a twist that is not a ribbon structure separates the two
expressions for index `0`; the pointed category of the trivial bicharacter on `ℤ/2` with the
sign twist, where the crossing is trivial and `u_0` is the sign; finite-dimensional vector
spaces with the trivial twist, where all three `u_a^{-2}` are the evaluation map to the double
dual; the representations of a ribbon Hopf algebra `(A, R, w)`, where `u_0^2` and `u_0^{-2}`
are the action of the group-like element `κ = u w⁻¹`.  The last sections identify the six
isomorphisms with the morphisms of the same kind of the class `CategoryTheory.RibbonCategory`,
and show that another choice of duals gives the same isomorphisms up to the canonical
identification of the double duals.
-/

namespace TensorCat

namespace DoubleDualIsoSanity

open CategoryTheory MonoidalCategory BraidedCategory Pointed

universe v u

/-! ### General properties -/

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] {ν : 𝟭 C ≅ 𝟭 C} (hν : IsRibbon ν.symm)

omit [RigidCategory C] in
/-- The convention for the twist: the inverse of `ν` is a twist in the sense of
`TensorCat.IsTwist` exactly when `ν_{X ⊗ Y} = (ν_X ⊗ ν_Y) ∘ (c_{Y,X} ∘ c_{X,Y})⁻¹`, the
inverse of the double braiding followed by `ν_X ⊗ ν_Y`. -/
theorem isTwist_symm_iff (ν : 𝟭 C ≅ 𝟭 C) :
    IsTwist ν.symm ↔ ∀ X Y : C, ν.hom.app (X ⊗ Y) =
      (β_ Y X).inv ≫ (β_ X Y).inv ≫ (ν.hom.app X ⊗ₘ ν.hom.app Y) :=
  ⟨fun h => h.symm_reverseBraiding,
    fun h => @IsTwist.symm_reverseBraiding C _ _ (reverseBraiding C) ν h⟩

/-- `u_1^2` is the only morphism through which the braiding `c_{X∨,X}` followed by the
evaluation of `X` factors: followed by the evaluation of `X∨` it is that composite. -/
theorem whiskerLeft_doubleDualIso_one_fst_comp_evaluation (X : C) :
    (ᘁX : C) ◁ (hν.doubleDualIso 1 X).1.hom ≫ ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C) =
      (β_ (ᘁX : C) X).hom ≫ ε_ (ᘁX : C) X :=
  whiskerLeft_leftDualLoop_comp_evaluation X _

/-- `u_{-1}^2` followed by the evaluation of `X∨` is the inverse braiding `(c_{X,X∨})⁻¹`
followed by the evaluation of `X`. -/
theorem whiskerLeft_doubleDualIso_neg_one_fst_comp_evaluation (X : C) :
    (ᘁX : C) ◁ (hν.doubleDualIso (-1) X).1.hom ≫ ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C) =
      (β_ X (ᘁX : C)).inv ≫ ε_ (ᘁX : C) X :=
  whiskerLeft_leftDualLoop_comp_evaluation X _

/-- `u_1^{-2}` followed by the evaluation of `∨X` is the braiding `c_{X,∨X}` followed by the
evaluation of `X`. -/
theorem doubleDualIso_one_snd_whiskerRight_comp_evaluation (X : C) :
    (hν.doubleDualIso 1 X).2.hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) =
      (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) :=
  rightDualLoop_whiskerRight_comp_evaluation X _

/-- `u_{-1}^{-2}` followed by the evaluation of `∨X` is the inverse braiding `(c_{∨X,X})⁻¹`
followed by the evaluation of `X`. -/
theorem doubleDualIso_neg_one_snd_whiskerRight_comp_evaluation (X : C) :
    (hν.doubleDualIso (-1) X).2.hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) =
      (β_ (Xᘁ : C) X).inv ≫ ε_ X (Xᘁ : C) :=
  rightDualLoop_whiskerRight_comp_evaluation X _

omit [BraidedCategory C] in
/-- A morphism to `X∨∨` is determined by its composite with the evaluation of `X∨`, so the two
statements above determine `u_1^2` and `u_{-1}^2`. -/
theorem eq_of_whiskerLeft_comp_evaluation_leftDual_eq {A X : C} {g g' : A ⟶ (ᘁ(ᘁX : C) : C)}
    (h : (ᘁX : C) ◁ g ≫ ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C) =
      (ᘁX : C) ◁ g' ≫ ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C)) : g = g' :=
  eq_of_whiskerLeft_comp_evaluation_eq h

/-- `u_0^2 = u_1^2 ∘ ν_X⁻¹`. -/
theorem doubleDualIso_zero_fst_hom (X : C) :
    (hν.doubleDualIso 0 X).1.hom = ν.inv.app X ≫ (hν.doubleDualIso 1 X).1.hom :=
  rfl

/-- `u_0^{-2} = u_1^{-2} ∘ ν_X⁻¹`. -/
theorem doubleDualIso_zero_snd_hom (X : C) :
    (hν.doubleDualIso 0 X).2.hom = ν.inv.app X ≫ (hν.doubleDualIso 1 X).2.hom :=
  rfl

/-- The two expressions for `u_0^2` agree: `u_0^2 = u_{-1}^2 ∘ ν_X`. -/
theorem doubleDualIso_zero_fst_hom_eq (X : C) :
    (hν.doubleDualIso 0 X).1.hom = ν.hom.app X ≫ (hν.doubleDualIso (-1) X).1.hom :=
  hν.app_comp_leftDualLoop X

/-- The two expressions for `u_0^{-2}` agree: `u_0^{-2} = u_{-1}^{-2} ∘ ν_X`. -/
theorem doubleDualIso_zero_snd_hom_eq (X : C) :
    (hν.doubleDualIso 0 X).2.hom = ν.hom.app X ≫ (hν.doubleDualIso (-1) X).2.hom :=
  hν.app_comp_rightDualLoop X

/-- The two loops to `X∨∨` differ by the square of the twist: `u_1^2 = u_{-1}^2 ∘ ν_X²`. -/
theorem doubleDualIso_one_fst_hom_eq (X : C) :
    (hν.doubleDualIso 1 X).1.hom =
      ν.hom.app X ≫ ν.hom.app X ≫ (hν.doubleDualIso (-1) X).1.hom := by
  rw [← doubleDualIso_zero_fst_hom_eq hν X, doubleDualIso_zero_fst_hom, Iso.hom_inv_id_app_assoc]

/-- The two loops to `∨∨X` differ by the square of the twist: `u_1^{-2} = u_{-1}^{-2} ∘ ν_X²`. -/
theorem doubleDualIso_one_snd_hom_eq (X : C) :
    (hν.doubleDualIso 1 X).2.hom =
      ν.hom.app X ≫ ν.hom.app X ≫ (hν.doubleDualIso (-1) X).2.hom := by
  rw [← doubleDualIso_zero_snd_hom_eq hν X, doubleDualIso_zero_snd_hom, Iso.hom_inv_id_app_assoc]

/-- The identification of the two duals: there is an isomorphism `d : ∨X ≅ X∨` that carries
the evaluation `ev_X : X ⊗ X∨ ⟶ 𝟙` to the evaluation of `∨∨X` with `∨X` preceded by `u_0^{-2}`,
and whose inverse carries the evaluation `ev'_X : ∨X ⊗ X ⟶ 𝟙` to the evaluation of `X∨∨` with
`X∨` preceded by `u_0^2`: the identifications of `X` with `∨∨X` and with `X∨∨` give one and
the same identification of `∨X` with `X∨`. -/
theorem exists_dualIso (X : C) :
    ∃ d : (Xᘁ : C) ≅ (ᘁX : C),
      X ◁ d.hom ≫ ε_ (ᘁX : C) X =
          (hν.doubleDualIso 0 X).2.hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ∧
        d.inv ▷ X ≫ ε_ X (Xᘁ : C) =
          (ᘁX : C) ◁ (hν.doubleDualIso 0 X).1.hom ≫ ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C) :=
  hν.exists_dualIso X

omit [BraidedCategory C] in
/-- A morphism `∨X ⟶ X∨` is determined by what it makes of the evaluation `ev_X`, so the
isomorphism of `exists_dualIso` is unique. -/
theorem dualHom_eq_of_whiskerLeft_comp_evaluation_eq {X : C} {d d' : (Xᘁ : C) ⟶ (ᘁX : C)}
    (h : X ◁ d ≫ ε_ (ᘁX : C) X = X ◁ d' ≫ ε_ (ᘁX : C) X) : d = d' :=
  eq_of_whiskerLeft_comp_evaluation_eq h

/-- The isomorphisms `u_a^2 : X ≅ X∨∨` are natural in `X`, for each of the three indices: the
double dual acts on a morphism `f` by the dual of the dual of `f`. -/
theorem doubleDualIso_fst_naturality (a : SignType) {X Y : C} (f : X ⟶ Y) :
    f ≫ (hν.doubleDualIso a Y).1.hom =
      (hν.doubleDualIso a X).1.hom ≫ leftAdjointMate (leftAdjointMate f) := by
  cases a
  · have hn : f ≫ ν.inv.app Y = ν.inv.app X ≫ f := ν.inv.naturality f
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans
      ((Category.assoc _ _ _).trans ((congrArg (ν.inv.app X ≫ ·)
        (leftDualLoop_braiding_hom_naturality f)).trans (Category.assoc _ _ _).symm)))
  · exact leftDualLoop_braiding_inv_naturality f
  · exact leftDualLoop_braiding_hom_naturality f

/-- The isomorphisms `u_a^{-2} : X ≅ ∨∨X` are natural in `X`, for each of the three indices. -/
theorem doubleDualIso_snd_naturality (a : SignType) {X Y : C} (f : X ⟶ Y) :
    f ≫ (hν.doubleDualIso a Y).2.hom =
      (hν.doubleDualIso a X).2.hom ≫ rightAdjointMate (rightAdjointMate f) := by
  cases a
  · have hn : f ≫ ν.inv.app Y = ν.inv.app X ≫ f := ν.inv.naturality f
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans
      ((Category.assoc _ _ _).trans ((congrArg (ν.inv.app X ≫ ·)
        (rightDualLoop_braiding_hom_naturality f)).trans (Category.assoc _ _ _).symm)))
  · exact rightDualLoop_braiding_inv_naturality f
  · exact rightDualLoop_braiding_hom_naturality f

/-- `u_1^{-2}` is the Drinfeld morphism. -/
theorem doubleDualIso_one_snd_hom (X : C) :
    (hν.doubleDualIso 1 X).2.hom = drinfeldMorphism X :=
  rfl

/-- `u_{-1}^{-2}` is the Drinfeld morphism of the reverse braiding `c'_{X,Y} = (c_{Y,X})⁻¹`. -/
theorem doubleDualIso_neg_one_snd_hom (X : C) :
    (hν.doubleDualIso (-1) X).2.hom = @drinfeldMorphism C _ _ (reverseBraiding C) _ X :=
  rfl

/-- `u_0^{-2}` is the canonical pivotal structure of the ribbon structure `ν⁻¹`. -/
theorem doubleDualIso_zero_snd_hom_eq_canonicalPivotal (X : C) :
    (hν.doubleDualIso 0 X).2.hom = canonicalPivotal ⟨ν.symm, hν⟩ X :=
  doubleDualIso_zero_snd_hom_eq hν X

/-- `u_0^{-2}` is the pivotal isomorphism of the pivotal structure of the twist `ν⁻¹`. -/
theorem doubleDualIso_zero_snd_eq_pivotalIso (X : C) :
    (hν.doubleDualIso 0 X).2 =
      @PivotalCategoryB.pivotalIso C _ _ _ (twistPivotal ν.symm hν.1) X :=
  Iso.ext rfl

/-- `u_0^{-2}` is compatible with the tensor product, through the canonical comparison of
double duals: it is a monoidal natural isomorphism, while `u_1^{-2}` and `u_{-1}^{-2}` are
not. -/
theorem doubleDualIso_zero_snd_tensor (X Y : C) :
    (hν.doubleDualIso 0 (X ⊗ Y)).2.hom ≫ doubleDualTensorHom X Y =
      (hν.doubleDualIso 0 X).2.hom ⊗ₘ (hν.doubleDualIso 0 Y).2.hom :=
  @PivotalCategoryB.pivotalIso_tensor C _ _ _ (twistPivotal ν.symm hν.1) X Y

end General

/-! ### The pointed braided category of a bicharacter -/

section PointedModel

attribute [local instance] Pointed.rigidCategory

variable {G : Type} {R : Type} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- In the pointed category of a bicharacter `b`, at the object of degree `x`: `u_1^2` is the
scalar `b(-x, x)` and `u_1^{-2}` is the scalar `b(x, -x)`, the crossings that the two loops go
through. -/
theorem scalar_doubleDualIso_one {ν : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)} (hν : IsRibbon ν.symm)
    (x : Pointed b) :
    scalar (hν.doubleDualIso 1 x).1.hom = b.toFun (-x.deg) x.deg ∧
      scalar (hν.doubleDualIso 1 x).2.hom = b.toFun x.deg (-x.deg) := by
  constructor
  · change scalar (leftDualLoop x (β_ (ᘁx : Pointed b) x).hom) = _
    simp only [leftDualLoop, scalar_comp, scalar_whiskerLeft, scalar_whiskerRight,
      scalar_leftUnitor_inv, scalar_associator_hom, scalar_rightUnitor_hom, scalar_braiding_hom]
    change 1 * (1 * (1 * (((b.toFun (-x.deg) x.deg : Rˣ) : R) * (1 * 1)))) = _
    ring
  · change scalar (rightDualLoop x (β_ x (xᘁ : Pointed b)).hom) = _
    simp only [rightDualLoop, scalar_comp, scalar_whiskerLeft, scalar_whiskerRight,
      scalar_rightUnitor_inv, scalar_associator_inv, scalar_leftUnitor_hom, scalar_braiding_hom]
    change 1 * (1 * (1 * (((b.toFun x.deg (-x.deg) : Rˣ) : R) * (1 * 1)))) = _
    ring

/-- In the pointed category of a bicharacter `b`, at the object of degree `x`: `u_{-1}^2` is the
scalar `b(x, -x)⁻¹` and `u_{-1}^{-2}` is the scalar `b(-x, x)⁻¹`. -/
theorem scalar_doubleDualIso_neg_one {ν : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)}
    (hν : IsRibbon ν.symm) (x : Pointed b) :
    scalar (hν.doubleDualIso (-1) x).1.hom = ((b.toFun x.deg (-x.deg))⁻¹ : Rˣ) ∧
      scalar (hν.doubleDualIso (-1) x).2.hom = ((b.toFun (-x.deg) x.deg)⁻¹ : Rˣ) := by
  constructor
  · change scalar (leftDualLoop x (β_ x (ᘁx : Pointed b)).inv) = _
    simp only [leftDualLoop, scalar_comp, scalar_whiskerLeft, scalar_whiskerRight,
      scalar_leftUnitor_inv, scalar_associator_hom, scalar_rightUnitor_hom, scalar_braiding_inv]
    change 1 * (1 * (1 * ((((b.toFun x.deg (-x.deg))⁻¹ : Rˣ) : R) * (1 * 1)))) = _
    ring
  · change scalar (rightDualLoop x (β_ (xᘁ : Pointed b) x).inv) = _
    simp only [rightDualLoop, scalar_comp, scalar_whiskerLeft, scalar_whiskerRight,
      scalar_rightUnitor_inv, scalar_associator_inv, scalar_leftUnitor_hom, scalar_braiding_inv]
    change 1 * (1 * (1 * ((((b.toFun (-x.deg) x.deg)⁻¹ : Rˣ) : R) * (1 * 1)))) = _
    ring

/-- In the pointed category of a bicharacter `b`, at the object of degree `x`: `u_0^2` and
`u_0^{-2}` are the scalars of `u_1^2` and `u_1^{-2}` multiplied by the scalar of `ν_x⁻¹`. -/
theorem scalar_doubleDualIso_zero {ν : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)} (hν : IsRibbon ν.symm)
    (x : Pointed b) :
    scalar (hν.doubleDualIso 0 x).1.hom = scalar (ν.inv.app x) * b.toFun (-x.deg) x.deg ∧
      scalar (hν.doubleDualIso 0 x).2.hom = scalar (ν.inv.app x) * b.toFun x.deg (-x.deg) := by
  rw [← (scalar_doubleDualIso_one hν x).1, ← (scalar_doubleDualIso_one hν x).2]
  exact ⟨rfl, rfl⟩

/-- The quadratic form `θ_x = b(x, x)` of `b(x, y) = 2^(xy)` on `ℤ/3` is a ribbon structure, so
`ν_x = b(x, x)⁻¹` is a twist of the kind considered here. -/
theorem isRibbon_twistThree : IsRibbon (twistThree.symm).symm := by
  refine ⟨fun X Y => hom_ext ?_, fun X => hom_ext ?_⟩
  · obtain ⟨x⟩ := X
    obtain ⟨y⟩ := Y
    revert x y
    decide
  · obtain ⟨x⟩ := X
    revert x
    decide

/-- For `b(x, y) = 2^(xy)` on `ℤ/3` and `ν_x = b(x, x)⁻¹`, at the object of degree `1`:
`u_1^2 = u_1^{-2} = 4`, `u_{-1}^2 = u_{-1}^{-2} = 2` and `u_0^2 = u_0^{-2} = 1`.  The two loops
differ, and the twist `ν_1⁻¹ = 2` carries `4` to `1`. -/
theorem scalar_doubleDualIso_twistThree (h : IsRibbon (twistThree.symm).symm) :
    (scalar (h.doubleDualIso 1 (⟨1⟩ : Pointed bicharThree)).1.hom = 4 ∧
      scalar (h.doubleDualIso 1 (⟨1⟩ : Pointed bicharThree)).2.hom = 4) ∧
    (scalar (h.doubleDualIso (-1) (⟨1⟩ : Pointed bicharThree)).1.hom = 2 ∧
      scalar (h.doubleDualIso (-1) (⟨1⟩ : Pointed bicharThree)).2.hom = 2) ∧
    (scalar (h.doubleDualIso 0 (⟨1⟩ : Pointed bicharThree)).1.hom = 1 ∧
      scalar (h.doubleDualIso 0 (⟨1⟩ : Pointed bicharThree)).2.hom = 1) := by
  rw [(scalar_doubleDualIso_one h _).1, (scalar_doubleDualIso_one h _).2,
    (scalar_doubleDualIso_neg_one h _).1, (scalar_doubleDualIso_neg_one h _).2,
    (scalar_doubleDualIso_zero h _).1, (scalar_doubleDualIso_zero h _).2]
  decide

/-- For `b(x, y) = 2^(xy)` on `ℤ/3` and `ν_x = b(x, x)⁻¹`, the isomorphisms `u_0^2` and
`u_0^{-2}` are the scalar `1` at every object. -/
theorem scalar_doubleDualIso_twistThree_zero (h : IsRibbon (twistThree.symm).symm) (x : ZMod 3) :
    scalar (h.doubleDualIso 0 (⟨x⟩ : Pointed bicharThree)).1.hom = 1 ∧
      scalar (h.doubleDualIso 0 (⟨x⟩ : Pointed bicharThree)).2.hom = 1 := by
  rw [(scalar_doubleDualIso_zero h _).1, (scalar_doubleDualIso_zero h _).2]
  revert x
  decide

/-- The sign twist `θ_0 = 1`, `θ_1 = -1` of the trivial bicharacter on `ℤ/2` is a ribbon
structure, so `ν = θ⁻¹` is a twist of the kind considered here. -/
theorem isRibbon_signTwistTwo : IsRibbon (signTwistTwo.symm).symm := by
  refine ⟨fun X Y => hom_ext ?_, fun X => hom_ext ?_⟩
  · obtain ⟨x⟩ := X
    obtain ⟨y⟩ := Y
    revert x y
    decide
  · obtain ⟨x⟩ := X
    revert x
    decide

/-- For the trivial bicharacter on `ℤ/2` with the sign twist, at the object of degree `1` all
four loops are the scalar `1`, while `u_0^2 = u_0^{-2} = -1`: the isomorphisms of index `0`
depend on the twist and not only on the braiding. -/
theorem scalar_doubleDualIso_signTwistTwo (h : IsRibbon (signTwistTwo.symm).symm) :
    (scalar (h.doubleDualIso 1 (⟨1⟩ : Pointed bicharTwo)).1.hom = 1 ∧
      scalar (h.doubleDualIso (-1) (⟨1⟩ : Pointed bicharTwo)).2.hom = 1) ∧
    (scalar (h.doubleDualIso 0 (⟨1⟩ : Pointed bicharTwo)).1.hom = -1 ∧
      scalar (h.doubleDualIso 0 (⟨1⟩ : Pointed bicharTwo)).2.hom = -1) := by
  rw [(scalar_doubleDualIso_one h _).1, (scalar_doubleDualIso_neg_one h _).2,
    (scalar_doubleDualIso_zero h _).1, (scalar_doubleDualIso_zero h _).2]
  decide

/-- The twist `θ_x = b(x, x) 2^x` is not a ribbon structure. -/
theorem not_isRibbon_charTwistThree : ¬ IsRibbon charTwistThree := by
  intro h
  have := congrArg scalar (h.2 (⟨1⟩ : Pointed bicharThree))
  revert this
  decide

/-- For the twist `θ_x = b(x, x) 2^x`, which is not a ribbon structure, the two expressions for
index `0` differ at the object of degree `1`, on both sides: the loop through the braiding
preceded by `θ` is the scalar `2`, the loop through the inverse braiding preceded by `θ⁻¹` is
the scalar `4`.  They agree for ribbon structures only. -/
theorem scalar_app_comp_dualLoop_charTwistThree :
    (scalar (charTwistThree.hom.app (⟨1⟩ : Pointed bicharThree) ≫
        leftDualLoop (⟨1⟩ : Pointed bicharThree) (β_ _ _).hom) = 2 ∧
      scalar (charTwistThree.inv.app (⟨1⟩ : Pointed bicharThree) ≫
        leftDualLoop (⟨1⟩ : Pointed bicharThree) (β_ _ _).inv) = 4) ∧
    (scalar (charTwistThree.hom.app (⟨1⟩ : Pointed bicharThree) ≫
        rightDualLoop (⟨1⟩ : Pointed bicharThree) (β_ _ _).hom) = 2 ∧
      scalar (charTwistThree.inv.app (⟨1⟩ : Pointed bicharThree) ≫
        rightDualLoop (⟨1⟩ : Pointed bicharThree) (β_ _ _).inv) = 4) := by
  decide

end PointedModel

/-! ### Finite-dimensional vector spaces with the trivial twist -/

section Vec

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory

variable (K : Type u) [Field K]

/-- The trivial automorphism is a twist of the category of finite-dimensional vector spaces,
whose braiding is symmetric, and its inverse is a ribbon structure. -/
theorem isRibbon_refl_fgModuleCat : IsRibbon (Iso.refl (𝟭 (FGModuleCat.{u} K))).symm := by
  refine ⟨fun X Y => ?_, fun _ => rightAdjointMate_id⟩
  simp only [Iso.symm_hom, Iso.refl_inv, NatTrans.id_app, Functor.id_obj]
  rw [MonoidalCategory.id_tensorHom_id, Category.comp_id, SymmetricCategory.symmetry]

/-- On finite-dimensional vector spaces with the trivial twist, `u_0^{-2}` is the evaluation
map from `V` to its double dual, `v ↦ (φ ↦ φ v)`. -/
theorem doubleDualIso_zero_snd_fgModuleCat (V : FGModuleCat.{u} K) :
    ((isRibbon_refl_fgModuleCat K).doubleDualIso 0 V).2.hom.hom.hom = Module.Dual.eval K V := by
  rw [doubleDualIso_zero_snd_eq_pivotalIso]
  exact congrArg (fun e : V ≅ ((Vᘁ : FGModuleCat.{u} K)ᘁ : FGModuleCat.{u} K) => e.hom.hom.hom)
    (fgModuleCat_doubleDualIso_unique K
      (@PivotalCategoryB.pivotalIso _ _ _ _
        (twistPivotal (Iso.refl (𝟭 (FGModuleCat.{u} K))).symm (isRibbon_refl_fgModuleCat K).1))
      (@PivotalCategoryB.pivotalIso_naturality _ _ _ _
        (twistPivotal (Iso.refl (𝟭 (FGModuleCat.{u} K))).symm (isRibbon_refl_fgModuleCat K).1))
      (@PivotalCategoryB.pivotalIso_tensor _ _ _ _
        (twistPivotal (Iso.refl (𝟭 (FGModuleCat.{u} K))).symm (isRibbon_refl_fgModuleCat K).1)) V)

/-- On finite-dimensional vector spaces with the trivial twist, all three isomorphisms
`u_1^{-2}`, `u_{-1}^{-2}` and `u_0^{-2}` are the evaluation map from `V` to its double dual. -/
theorem doubleDualIso_snd_fgModuleCat (a : SignType) (V : FGModuleCat.{u} K) :
    ((isRibbon_refl_fgModuleCat K).doubleDualIso a V).2.hom.hom.hom = Module.Dual.eval K V := by
  rw [← doubleDualIso_zero_snd_fgModuleCat K V]
  cases a
  · rfl
  · rw [doubleDualIso_zero_snd_hom_eq]
    exact congrArg (fun f : V ⟶ ((Vᘁ : FGModuleCat.{u} K)ᘁ : FGModuleCat.{u} K) => f.hom.hom)
      (Category.id_comp _).symm
  · rw [doubleDualIso_zero_snd_hom]
    exact congrArg (fun f : V ⟶ ((Vᘁ : FGModuleCat.{u} K)ᘁ : FGModuleCat.{u} K) => f.hom.hom)
      (Category.id_comp _).symm

end Vec

/-! ### Left duals made by the braiding, and representations of a ribbon Hopf algebra -/

section BraidedDuals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {ν : 𝟭 C ≅ 𝟭 C} (hν : IsRibbon ν.symm)

/-- When the left dual of every object is its right dual, made a left dual by the braiding, so
that `X∨ = ∨X` and `X∨∨ = ∨∨X`, the two isomorphisms of each index are one and the same
morphism: `u_a^2 = u_a^{-2}` for `a = 1, -1, 0`. -/
theorem doubleDualIso_fst_hom_eq_snd_hom_of_braidedDuals (a : SignType) (X : C) :
    (@IsRibbon.doubleDualIso C _ _ _ rigidCategoryOfRightRigidCategory ν hν a X).1.hom =
      (@IsRibbon.doubleDualIso C _ _ _ rigidCategoryOfRightRigidCategory ν hν a X).2.hom :=
  IsRibbon.doubleDualIso_fst_hom_eq_snd_hom_of_braidedDuals hν a X

end BraidedDuals

section RibbonHopf

open Hopf TensorProduct

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {w : A}

/-- The finite-dimensional representations of a ribbon Hopf algebra `(A, R, w)`, braided by
`R`, with the duals of the antipode and with the twist `ν` the action of the ribbon element
`w`: at a representation `M`, both `u_0^2` and `u_0^{-2}` are the action of the group-like
element `κ = u w⁻¹` (`Hopf.balancingElement`), where `u` is the Drinfeld element of `R`,
followed by the canonical map from `M` to its double dual space. -/
theorem doubleDualIso_zero_hom_val_fdRep (hw : IsRibbonElement k R w) (M : Hopf.FDRep k A) :
    ((@IsRibbon.doubleDualIso (Hopf.FDRep k A) _ _ (Hopf.FDRep.ribbonBraiding hw)
        (@rigidCategoryOfRightRigidCategory (Hopf.FDRep k A) _ _ (Hopf.FDRep.ribbonBraiding hw) _)
        (Hopf.FDRep.ribbonTwist hw).1.symm (Hopf.FDRep.ribbonTwist hw).2 0 M).1.hom).1 =
      Module.Dual.eval k M.V ∘ₗ M.ρ (balancingElement k R w) ∧
    ((@IsRibbon.doubleDualIso (Hopf.FDRep k A) _ _ (Hopf.FDRep.ribbonBraiding hw)
        (@rigidCategoryOfRightRigidCategory (Hopf.FDRep k A) _ _ (Hopf.FDRep.ribbonBraiding hw) _)
        (Hopf.FDRep.ribbonTwist hw).1.symm (Hopf.FDRep.ribbonTwist hw).2 0 M).2.hom).1 =
      Module.Dual.eval k M.V ∘ₗ M.ρ (balancingElement k R w) :=
  ⟨Hopf.FDRep.doubleDualIso_zero_fst_hom_val hw M, Hopf.FDRep.doubleDualIso_zero_snd_hom_val hw M⟩

/-- For the representations of a ribbon Hopf algebra `(A, R, w)`, both `u_1^2` and `u_1^{-2}`
are the action of the Drinfeld element `u` of `R` followed by the canonical map to the double
dual space: the loops do not involve the ribbon element. -/
theorem doubleDualIso_one_hom_val_fdRep (hw : IsRibbonElement k R w) (M : Hopf.FDRep k A) :
    ((@IsRibbon.doubleDualIso (Hopf.FDRep k A) _ _ (Hopf.FDRep.ribbonBraiding hw)
        (@rigidCategoryOfRightRigidCategory (Hopf.FDRep k A) _ _ (Hopf.FDRep.ribbonBraiding hw) _)
        (Hopf.FDRep.ribbonTwist hw).1.symm (Hopf.FDRep.ribbonTwist hw).2 1 M).1.hom).1 =
      Module.Dual.eval k M.V ∘ₗ M.ρ (drinfeldElement k R) ∧
    ((@IsRibbon.doubleDualIso (Hopf.FDRep k A) _ _ (Hopf.FDRep.ribbonBraiding hw)
        (@rigidCategoryOfRightRigidCategory (Hopf.FDRep k A) _ _ (Hopf.FDRep.ribbonBraiding hw) _)
        (Hopf.FDRep.ribbonTwist hw).1.symm (Hopf.FDRep.ribbonTwist hw).2 1 M).2.hom).1 =
      Module.Dual.eval k M.V ∘ₗ M.ρ (drinfeldElement k R) :=
  ⟨Hopf.FDRep.doubleDualIso_one_fst_hom_val hw M, Hopf.FDRep.doubleDualIso_one_snd_hom_val hw M⟩

/-- For the representations of a ribbon Hopf algebra `(A, R, w)`, both `u_{-1}^2` and
`u_{-1}^{-2}` are the action of `κ w⁻¹ = u w⁻²` followed by the canonical map to the double
dual space. -/
theorem doubleDualIso_neg_one_hom_val_fdRep (hw : IsRibbonElement k R w) (M : Hopf.FDRep k A) :
    ((@IsRibbon.doubleDualIso (Hopf.FDRep k A) _ _ (Hopf.FDRep.ribbonBraiding hw)
        (@rigidCategoryOfRightRigidCategory (Hopf.FDRep k A) _ _ (Hopf.FDRep.ribbonBraiding hw) _)
        (Hopf.FDRep.ribbonTwist hw).1.symm (Hopf.FDRep.ribbonTwist hw).2 (-1) M).1.hom).1 =
      Module.Dual.eval k M.V ∘ₗ M.ρ (balancingElement k R w * Ring.inverse w) ∧
    ((@IsRibbon.doubleDualIso (Hopf.FDRep k A) _ _ (Hopf.FDRep.ribbonBraiding hw)
        (@rigidCategoryOfRightRigidCategory (Hopf.FDRep k A) _ _ (Hopf.FDRep.ribbonBraiding hw) _)
        (Hopf.FDRep.ribbonTwist hw).1.symm (Hopf.FDRep.ribbonTwist hw).2 (-1) M).2.hom).1 =
      Module.Dual.eval k M.V ∘ₗ M.ρ (balancingElement k R w * Ring.inverse w) :=
  ⟨Hopf.FDRep.doubleDualIso_neg_one_fst_hom_val hw M,
    Hopf.FDRep.doubleDualIso_neg_one_snd_hom_val hw M⟩

end RibbonHopf

/-! ### Ribbon categories as a class -/

section RibbonClass

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] [RibbonCategory C]

/-- The inverse of the twist of a ribbon category, in the class
`CategoryTheory.RibbonCategory`, as an automorphism of the identity functor: the twist `ν` of
this file. -/
def invTwistIso : 𝟭 C ≅ 𝟭 C :=
  (NatIso.ofComponents BalancedCategory.twist fun f => BalancedCategory.twist_naturality f).symm

/-- The twist of a ribbon category of the class is a ribbon structure. -/
theorem isRibbon_invTwistIso_symm : IsRibbon (invTwistIso C).symm :=
  ⟨fun X Y => BalancedCategory.twist_tensor X Y,
    fun X => (RibbonCategory.twist_rightDual X).symm⟩

end RibbonClass

/-! ### The choice of duals is harmless -/

section Choice

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The isomorphisms do not depend on the chosen duals: for two choices `R₁`, `R₂` of duals,
the isomorphism of index `a` to the left double dual for `R₁`, followed by the canonical
identification of the two left double duals, is the one for `R₂`.  The ribbon hypothesis for
`R₂` follows from that for `R₁`. -/
theorem doubleDualIso_fst_trans_leftDoubleDualComparison (R₁ R₂ : RigidCategory C)
    {ν : 𝟭 C ≅ 𝟭 C} (h₁ : letI := R₁; IsRibbon ν.symm) (a : SignType) (X : C) :
    (letI := R₁; (IsRibbon.doubleDualIso h₁ a X).1) ≪≫
        leftDoubleDualComparison (@RigidCategory.toLeftRigidCategory C _ _ R₁)
          (@RigidCategory.toLeftRigidCategory C _ _ R₂) X =
      (letI := R₂; (IsRibbon.doubleDualIso
        (IsRibbon.of_rightRigidCategory (@RigidCategory.toRightRigidCategory C _ _ R₁)
          (@RigidCategory.toRightRigidCategory C _ _ R₂) h₁) a X).1) :=
  IsRibbon.doubleDualIso_fst_trans_leftDoubleDualComparison R₁ R₂ h₁ _ a X

/-- The same for the right double dual. -/
theorem doubleDualIso_snd_trans_rightDoubleDualComparison (R₁ R₂ : RigidCategory C)
    {ν : 𝟭 C ≅ 𝟭 C} (h₁ : letI := R₁; IsRibbon ν.symm) (a : SignType) (X : C) :
    (letI := R₁; (IsRibbon.doubleDualIso h₁ a X).2) ≪≫
        rightDoubleDualComparison (@RigidCategory.toRightRigidCategory C _ _ R₁)
          (@RigidCategory.toRightRigidCategory C _ _ R₂) X =
      (letI := R₂; (IsRibbon.doubleDualIso
        (IsRibbon.of_rightRigidCategory (@RigidCategory.toRightRigidCategory C _ _ R₁)
          (@RigidCategory.toRightRigidCategory C _ _ R₂) h₁) a X).2) :=
  IsRibbon.doubleDualIso_snd_trans_rightDoubleDualComparison R₁ R₂ h₁ _ a X

omit [BraidedCategory C] in
/-- The identification of the left double duals for two choices of left duals is pinned down
by the evaluations: it is the only morphism that carries the evaluation of the first double
dual to that of the second, up to the identification of the duals. -/
theorem whiskerLeft_leftDoubleDualComparison_hom_comp_evaluation (L₁ L₂ : LeftRigidCategory C)
    (X : C) :
    (letI := L₂; (ᘁX : C)) ◁ (leftDoubleDualComparison L₁ L₂ X).hom ≫
        (letI := L₂; ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C)) =
      (leftDualComparison L₁ L₂ X).inv ▷ (letI := L₁; (ᘁ(ᘁX : C) : C)) ≫
        (letI := L₁; ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C)) :=
  TensorCat.whiskerLeft_leftDoubleDualComparison_hom_comp_evaluation L₁ L₂ X

omit [BraidedCategory C] in
/-- For one choice of left duals the identification of the double duals is the identity. -/
theorem leftDoubleDualComparison_self (L : LeftRigidCategory C) (X : C) :
    leftDoubleDualComparison L L X = Iso.refl _ :=
  TensorCat.leftDoubleDualComparison_self X L

end Choice

end DoubleDualIsoSanity

end TensorCat
