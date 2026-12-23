import Canon.TensorCat.CanonicalPivotal
import Canon.TensorCat.TwistPivotal
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Canon.Lemmas.TensorCat.DualKink
import Canon.Lemmas.TensorCat.PivotalTwistBalanced
import Canon.Lemmas.TensorCat.Pointed
import Canon.Lemmas.TensorCat.TwistPivotalTrace
import Canon.Lemmas.TensorCat.VecTrace

/-!
# Tests for the canonical pivotal structure of a ribbon category

General properties, in a braided monoidal category with duals: the morphisms
`a_X = u_X ∘ θ_X⁻¹` are natural isomorphisms, compatible with the tensor product, hence the pivotal
isomorphisms of a pivotal structure; and they are also `ũ_X ∘ θ_X`, with
`ũ` the Drinfeld morphism, whose loop has the other crossing, so that the structure is the
pivotal structure `TensorCat.twistPivotal` of `θ`, which is spherical.

Examples: finite-dimensional vector spaces with the trivial twist, where `a_V` is the evaluation
map to the double dual; the pointed braided category of the bicharacter `b(x, y) = 2^(xy)` on
`ℤ/3` with values in `(ℤ/7)ˣ`, where `a` is trivial for the ribbon structure `θ_x = b(x, x)`,
and where the twist `θ_x = b(x, x) 2^x` is not a ribbon structure. The
last section compares with the canonical pivotal structure of the class
`CategoryTheory.RibbonCategory`.
-/

namespace TensorCat

namespace CanonicalPivotalSanity

open CategoryTheory MonoidalCategory BraidedCategory Pointed

universe v u

/-! ### General properties -/

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

variable (r : RibbonStructure C)

/-- The loop of the canonical pivotal structure is the Drinfeld morphism of the reverse
braiding `c_{Y,X}⁻¹`. -/
theorem canonicalPivotal_eq_inv_comp_drinfeldMorphism_reverseBraiding (X : C) :
    canonicalPivotal r X = r.twist.inv.app X ≫ @drinfeldMorphism C _ _ (reverseBraiding C) _ X :=
  rfl

/-- Each `a_X` is an isomorphism. -/
theorem isIso_canonicalPivotal (X : C) : IsIso (canonicalPivotal r X) :=
  (((r.twist.app X).symm ≪≫ @drinfeldIso C _ _ (reverseBraiding C) _ X).isIso_hom :)

/-- The morphisms `a_X` are natural in `X`, the double dual acting on morphisms by the dual of
the dual morphism. -/
theorem canonicalPivotal_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ canonicalPivotal r Y = canonicalPivotal r X ≫ (fᘁ)ᘁ :=
  @twist_comp_drinfeldMorphism_naturality C _ _ (reverseBraiding C) _ r.twist.symm _ _ f

/-- The morphisms `a_X` are compatible with the tensor product, through the canonical
comparison of double duals. -/
theorem canonicalPivotal_tensor (X Y : C) :
    canonicalPivotal r (X ⊗ Y) ≫ doubleDualTensorHom X Y =
      canonicalPivotal r X ⊗ₘ canonicalPivotal r Y :=
  @twist_comp_drinfeldMorphism_tensor C _ _ (reverseBraiding C) _ r.twist.symm
    r.isRibbon.1.symm_reverseBraiding X Y

/-- The family `a` is a pivotal structure: its members are the pivotal isomorphisms of a
pivotal category structure. -/
theorem exists_pivotalCategory_pivotalIso_hom_eq_canonicalPivotal :
    ∃ P : PivotalCategoryB C, ∀ X : C,
      (@PivotalCategoryB.pivotalIso C _ _ _ P X).hom = canonicalPivotal r X :=
  ⟨@twistPivotal C _ _ (reverseBraiding C) _ r.twist.symm r.isRibbon.1.symm_reverseBraiding,
    fun _ => rfl⟩

omit r in
omit [BraidedCategory C] in
/-- Sliding an endomorphism of `X` into the loop. -/
theorem comp_loop (X : C) (t : X ⟶ X) {W : C}
    (k : (X ⊗ (Xᘁ : C)) ⊗ ((Xᘁ : C)ᘁ : C) ⟶ W) :
    t ≫ (ρ_ X).inv ≫ X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
        (α_ X (Xᘁ : C) ((Xᘁ : C)ᘁ : C)).inv ≫ k =
      (ρ_ X).inv ≫ X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
        (α_ X (Xᘁ : C) ((Xᘁ : C)ᘁ : C)).inv ≫ (t ▷ (Xᘁ : C)) ▷ ((Xᘁ : C)ᘁ : C) ≫ k := by
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]

/-- For a ribbon structure `θ` the canonical pivotal structure is also `ũ_X ∘ θ_X`, with `ũ`
the Drinfeld morphism, whose loop has the other crossing `c_{X,X^*}`. -/
theorem canonicalPivotal_eq_comp_drinfeldMorphism (X : C) :
    canonicalPivotal r X = r.twist.hom.app X ≫ drinfeldMorphism X := by
  obtain ⟨θ, h⟩ := r
  have key := h.twistedPairing_evaluation_eq X
  simp only [Iso.app_hom, Iso.app_inv] at key
  have key' : (θ.inv.app X ▷ (Xᘁ : C)) ▷ ((Xᘁ : C)ᘁ : C) ≫
        (β_ (Xᘁ : C) X).inv ▷ ((Xᘁ : C)ᘁ : C) ≫ ε_ X (Xᘁ : C) ▷ ((Xᘁ : C)ᘁ : C) =
      (θ.hom.app X ▷ (Xᘁ : C)) ▷ ((Xᘁ : C)ᘁ : C) ≫
        (β_ X (Xᘁ : C)).hom ▷ ((Xᘁ : C)ᘁ : C) ≫ ε_ X (Xᘁ : C) ▷ ((Xᘁ : C)ᘁ : C) := by
    simpa only [comp_whiskerRight, Category.assoc] using
      congrArg (· ▷ ((Xᘁ : C)ᘁ : C)) key.symm
  unfold canonicalPivotal drinfeldMorphism
  refine (comp_loop X (θ.inv.app X) _).trans (Eq.trans ?_ (comp_loop X (θ.hom.app X) _).symm)
  rw [reassoc_of% key']

/-- For a ribbon structure `θ` the family `a` is the pivotal structure of the twist `θ`. -/
theorem pivotalIso_hom_twistPivotal_eq_canonicalPivotal (X : C) :
    (@PivotalCategoryB.pivotalIso C _ _ _ (twistPivotal r.twist r.isRibbon.1) X).hom =
      canonicalPivotal r X :=
  (canonicalPivotal_eq_comp_drinfeldMorphism r X).symm

/-- For a ribbon structure `θ` the family `a` is a spherical pivotal structure. -/
theorem exists_isSpherical_pivotalIso_hom_eq_canonicalPivotal :
    ∃ P : PivotalCategoryB C, @IsSpherical C _ _ _ P ∧ ∀ X : C,
      (@PivotalCategoryB.pivotalIso C _ _ _ P X).hom = canonicalPivotal r X :=
  ⟨twistPivotal r.twist r.isRibbon.1, isSpherical_twistPivotal r.isRibbon,
    pivotalIso_hom_twistPivotal_eq_canonicalPivotal r⟩

end General

/-! ### Finite-dimensional vector spaces with the trivial twist -/

section Vec

variable (K : Type u) [Field K]

/-- The trivial automorphism is a ribbon structure of the category of finite-dimensional
vector spaces, whose braiding is symmetric. -/
theorem isRibbon_refl_fgModuleCat : IsRibbon (Iso.refl (𝟭 (FGModuleCat.{u} K))) := by
  refine ⟨fun X Y => ?_, fun _ => rightAdjointMate_id⟩
  simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj]
  rw [MonoidalCategory.id_tensorHom_id, Category.comp_id, SymmetricCategory.symmetry]

/-- On finite-dimensional vector spaces with the trivial twist, `a_V` is the evaluation map
from `V` to its double dual. -/
theorem canonicalPivotal_refl_fgModuleCat (V : FGModuleCat.{u} K) :
    (canonicalPivotal ⟨Iso.refl _, isRibbon_refl_fgModuleCat K⟩ V).hom.hom = Module.Dual.eval K V := by
  rw [← pivotalIso_hom_twistPivotal_eq_canonicalPivotal ⟨Iso.refl _, isRibbon_refl_fgModuleCat K⟩ V]
  exact congrArg (fun e : V ≅ ((Vᘁ : FGModuleCat.{u} K)ᘁ : FGModuleCat.{u} K) => e.hom.hom.hom)
    (fgModuleCat_doubleDualIso_unique K
      (@PivotalCategoryB.pivotalIso _ _ _ _
        (twistPivotal (Iso.refl (𝟭 (FGModuleCat.{u} K))) (isRibbon_refl_fgModuleCat K).1))
      (@PivotalCategoryB.pivotalIso_naturality _ _ _ _
        (twistPivotal (Iso.refl (𝟭 (FGModuleCat.{u} K))) (isRibbon_refl_fgModuleCat K).1))
      (@PivotalCategoryB.pivotalIso_tensor _ _ _ _
        (twistPivotal (Iso.refl (𝟭 (FGModuleCat.{u} K))) (isRibbon_refl_fgModuleCat K).1)) V)

end Vec

/-! ### The pointed braided category of a bicharacter -/

section PointedModel

variable {G : Type} {R : Type} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- In the pointed category of a bicharacter `b`, for the ribbon structure with scalars `t`, the
morphism `a_x` at the object of degree `x` is the scalar `t(x)⁻¹ b(-x, x)⁻¹`. -/
theorem scalar_canonicalPivotal_autOfUnits (t : G → Rˣ) (h : IsRibbon (autOfUnits (b := b) t))
    (x : Pointed b) :
    scalar (canonicalPivotal ⟨autOfUnits t, h⟩ x) =
      ((t x.deg)⁻¹ * (b.toFun (-x.deg) x.deg)⁻¹ : Rˣ) := by
  simp [canonicalPivotal]

/-- The quadratic form `θ_x = b(x, x)` of `b(x, y) = 2^(xy)` on `ℤ/3` is a ribbon structure. -/
theorem isRibbon_twistThree : IsRibbon twistThree := by
  refine ⟨fun X Y => hom_ext ?_, fun X => hom_ext ?_⟩
  · obtain ⟨x⟩ := X
    obtain ⟨y⟩ := Y
    revert x y
    decide
  · obtain ⟨x⟩ := X
    revert x
    decide

/-- The quadratic form `θ_x = b(x, x)` as a ribbon structure. -/
def ribbonThree : RibbonStructure (Pointed bicharThree) :=
  ⟨twistThree, isRibbon_twistThree⟩

/-- For the ribbon structure `θ_x = b(x, x)` the canonical pivotal structure is trivial: every
`a_x` is the scalar `1`, the inverse twist `b(x, x)⁻¹` cancelling the loop `b(-x, x)⁻¹`. -/
theorem scalar_canonicalPivotal_twistThree (x : ZMod 3) :
    scalar (canonicalPivotal ribbonThree (⟨x⟩ : Pointed bicharThree)) = 1 := by
  revert x
  decide

/-- The twist and the loop do not cancel separately: at the object of degree `1` the twist is
the scalar `2`, and undoing the inverse twist in `a_x` leaves the loop, again the scalar `2`. -/
theorem scalar_twist_comp_canonicalPivotal :
    scalar (twistThree.hom.app (⟨1⟩ : Pointed bicharThree)) = 2 ∧
      scalar (twistThree.hom.app (⟨1⟩ : Pointed bicharThree) ≫
        canonicalPivotal ribbonThree (⟨1⟩ : Pointed bicharThree)) = 2 := by
  decide

/-- The twist `θ_x = b(x, x) 2^x` is not a ribbon structure. -/
theorem not_isRibbon_charTwistThree : ¬ IsRibbon charTwistThree := by
  intro h
  have := congrArg scalar (h.2 (⟨1⟩ : Pointed bicharThree))
  revert this
  decide

end PointedModel

/-! ### Ribbon categories as a class -/

section RibbonClass

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C]

/-- The twist of a ribbon category, in the class `CategoryTheory.RibbonCategory`, as an
automorphism of the identity functor. -/
def twistIso : 𝟭 C ≅ 𝟭 C :=
  NatIso.ofComponents BalancedCategory.twist fun f => BalancedCategory.twist_naturality f

/-- The twist of a ribbon category of the class is a ribbon structure. -/
theorem isRibbon_twistIso : IsRibbon (twistIso C) :=
  ⟨fun X Y => BalancedCategory.twist_tensor X Y,
    fun X => (RibbonCategory.twist_rightDual X).symm⟩

/-- For a ribbon category of the class, `a_X` is the morphism
`CategoryTheory.RibbonCategory.canonicalPivotal X`, which is written `ũ_X ∘ θ_X`. -/
theorem canonicalPivotal_twistIso (X : C) :
    canonicalPivotal ⟨twistIso C, isRibbon_twistIso C⟩ X = RibbonCategory.canonicalPivotal X :=
  canonicalPivotal_eq_comp_drinfeldMorphism ⟨twistIso C, isRibbon_twistIso C⟩ X

end RibbonClass

end CanonicalPivotalSanity

end TensorCat
