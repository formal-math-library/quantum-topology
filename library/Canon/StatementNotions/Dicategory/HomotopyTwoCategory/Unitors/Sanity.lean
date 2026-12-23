/-
Tests for the unitors of the homotopy 2-category of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.CompanionTensor
import Canon.Lemmas.StatementNotions.Dicategory.GradedWeights
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.DicategoryObject
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalTensor
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.Associator.Sanity
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.Unitors

/-!
# Tests for the unitors of the homotopy 2-category

The unitors are isomorphic to every 1-morphism that the unitors of 0-cells give, so they depend on
no choice up to isomorphism, and their naturality is the one 2-morphism that the unitors of 1-cells
give. Their inverses are the right adjoints, up to one isomorphism that respects the units. A unit
in the first, in the second or in the third place of a tensor product can be removed before or after
the brackets are changed, and the triangle for the second place determines each unitor by the other.
On the homotopy category they are those of the monoidal structure, and they agree on the unit.

In the 3-category of conformal nets they are the defects that the isomorphisms `1 ⊗ x ↦ x` and
`x ⊗ 1 ↦ x` of nets give. For elements with a degree and weights the left unitor removes a unit at
the beginning of a product and the right unitor one at the end; of all 1-morphisms that do so, they
are those of weight `1`. For labelled 2-cells their naturality has the label `1`.
-/

noncomputable section

namespace StatementNotions.HomotopyTwoCategoryUnitorsSanity

open CategoryTheory MonoidalCategory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory HomBicategory
  HomotopyTwoCategory HomotopyTwoCategorySanity TensorAssociatorSanity
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

/-! ### Unitors of 0-cells -/

section General

universe u v

variable {C : Dicategory smc.{u, v}}

/-- The left unitor of a 0-cell. -/
abbrev left (X : HomotopyTwoCategory C) : (tensor C).obj (tensorUnit C, X) ⟶ X :=
  (HomotopyTwoCategory.leftUnitor C).hom.app X

/-- The right unitor of a 0-cell. -/
abbrev right (X : HomotopyTwoCategory C) : (tensor C).obj (X, tensorUnit C) ⟶ X :=
  (HomotopyTwoCategory.rightUnitor C).hom.app X

/-- An isomorphism of 0-cells gives one 1-morphism up to isomorphism. -/
theorem nonempty_companion_iso {a b : C.C₀.carrier} (φ : a ≅ b) (F : HomBicategory C a b)
    (h : HasSquare C (𝟙 a) φ.hom (C.idCell₁ a) F.1) :
    Nonempty ((companionHom φ.hom : (⟨a⟩ : HomotopyTwoCategory C) ⟶ ⟨b⟩) ≅ one F) :=
  nonempty_iso_iff.2 (HoCatSanity.oneClass_eq_iff_equivalent.1
    (HoCatMonoidalSanity.map_companionFunctor φ F h))

/-- **The left unitor is isomorphic to every 1-morphism that the left unitor of 0-cells gives**,
that is, to every 1-cell isomorphic to an identity over an identity and the left unitor of 0-cells.
-/
theorem nonempty_left_iso {a : C.C₀.carrier} (F : HomBicategory C (𝟙_ C.C₀.carrier ⊗ a) a)
    (h : HasSquare C (𝟙 (𝟙_ C.C₀.carrier ⊗ a)) (λ_ a).hom (C.idCell₁ (𝟙_ C.C₀.carrier ⊗ a)) F.1) :
    Nonempty (left ⟨a⟩ ≅ one F) :=
  nonempty_companion_iso (λ_ a) F h

/-- **The right unitor is isomorphic to every 1-morphism that the right unitor of 0-cells gives.**
-/
theorem nonempty_right_iso {a : C.C₀.carrier} (F : HomBicategory C (a ⊗ 𝟙_ C.C₀.carrier) a)
    (h : HasSquare C (𝟙 (a ⊗ 𝟙_ C.C₀.carrier)) (ρ_ a).hom (C.idCell₁ (a ⊗ 𝟙_ C.C₀.carrier)) F.1) :
    Nonempty (right ⟨a⟩ ≅ one F) :=
  nonempty_companion_iso (ρ_ a) F h

variable {X Y : HomotopyTwoCategory C} (f : X ⟶ Y)

/-- **The naturality of the left unitor is the exchange of identities, moved along the left unitor
of 1-cells.** -/
theorem left_naturality_eq_iff (x) :
    x = ((HomotopyTwoCategory.leftUnitor C).hom.naturality f).hom ↔
      IsExchange (isOver_leftUnitorOne f) x :=
  have h := isSquare_companionSquare (isOver_leftUnitorOne f)
  ⟨fun e => e ▸ h, fun k => k.unique h⟩

/-- **The naturality of the right unitor is the exchange of identities, moved along the right unitor
of 1-cells.** -/
theorem right_naturality_eq_iff (x) :
    x = ((HomotopyTwoCategory.rightUnitor C).hom.naturality f).hom ↔
      IsExchange (isOver_rightUnitorOne f) x :=
  have h := isSquare_companionSquare (isOver_rightUnitorOne f)
  ⟨fun e => e ▸ h, fun k => k.unique h⟩

/-- **The inverse of the left unitor is determined by the left unitor**: it is the right adjoint, up
to one isomorphism that respects the units. -/
theorem existsUnique_leftUnitor_inv_iso {θ}
    (adj : (HomotopyTwoCategory.leftUnitor C).hom ⊣ θ) :
    ∃! i : (HomotopyTwoCategory.leftUnitor C).inv ≅ θ,
      (HomotopyTwoCategory.leftUnitor C).unit.hom ≫
        (HomotopyTwoCategory.leftUnitor C).hom ◁ i.hom = adj.unit :=
  existsUnique_inv_iso _ adj

/-- **The inverse of the right unitor is determined by the right unitor**, with its unit. -/
theorem existsUnique_rightUnitor_inv_iso {θ}
    (adj : (HomotopyTwoCategory.rightUnitor C).hom ⊣ θ) :
    ∃! i : (HomotopyTwoCategory.rightUnitor C).inv ≅ θ,
      (HomotopyTwoCategory.rightUnitor C).unit.hom ≫
        (HomotopyTwoCategory.rightUnitor C).hom ◁ i.hom = adj.unit :=
  existsUnique_inv_iso _ adj

/-- **On the homotopy category the unitors are those of the monoidal structure.** -/
theorem map_unitors (X : HoCat C) :
    (HoCatSanity.toHomotopyOneCategory C).map (λ_ X).hom =
        HomotopyOneCategory.homMk (left ⟨X.cell⟩) ∧
      (HoCatSanity.toHomotopyOneCategory C).map (ρ_ X).hom =
        HomotopyOneCategory.homMk (right ⟨X.cell⟩) :=
  ⟨rfl, rfl⟩

/-- **The two unitors agree on the unit.** -/
theorem left_tensorUnit : left (tensorUnit C) = right (tensorUnit C) :=
  congrArg (fun φ => (companionHom φ : (tensor C).obj (tensorUnit C, tensorUnit C) ⟶ tensorUnit C))
    (MonoidalCategory.unitors_equal (C := C.C₀.carrier))

/-- A 1-morphism that an isomorphism of 0-cells gives can be cancelled. -/
theorem nonempty_iso_of_companionHom_comp {a b c : HomotopyTwoCategory C} (φ : a.cell ≅ b.cell)
    {f g : b ⟶ c} (e : (companionHom φ.hom : a ⟶ b) ≫ f ≅ companionHom φ.hom ≫ g) :
    Nonempty (f ≅ g) := by
  obtain ⟨i⟩ := nonempty_iso_companionHom φ.symm
  exact ⟨(Bicategory.leftUnitor f).symm ≪≫ whiskerRightIso i f ≪≫ Bicategory.associator _ _ _ ≪≫
    whiskerLeftIso _ e ≪≫ (Bicategory.associator _ _ _).symm ≪≫ whiskerRightIso i.symm g ≪≫
      Bicategory.leftUnitor g⟩

/-- The laws of a monoidal category for a unit in a threefold tensor product. -/
theorem unitors_tensor {A : Type*} [Category A] [MonoidalCategory A] (x y : A) :
    (λ_ x).hom ⊗ₘ 𝟙 y = (α_ (𝟙_ A) x y).hom ≫ (λ_ (x ⊗ y)).hom ∧
      (ρ_ x).hom ⊗ₘ 𝟙 y = (α_ x (𝟙_ A) y).hom ≫ (𝟙 x ⊗ₘ (λ_ y).hom) ∧
        (ρ_ (x ⊗ y)).hom = (α_ x y (𝟙_ A)).hom ≫ (𝟙 x ⊗ₘ (ρ_ y).hom) := by
  simp

/-- **The left unitor of a tensor product**: a unit in the first place can be removed before or
after the brackets are changed. -/
theorem nonempty_left_tensor_iso (X Y : HomotopyTwoCategory C) :
    Nonempty ((tensorAssociator C).tensorHom (left X) (𝟙 Y) ≅
      (tensorAssociator C).assocApp (tensorUnit C) X Y ≫
        left ((tensorAssociator C).tensorObj X Y)) :=
  ⟨(liftTensor (Iso.refl _) (companionId Y)).symm ≪≫
    eqToIso (congrArg companionHom (unitors_tensor X.cell Y.cell).1) ≪≫
      liftComp (Iso.refl _) (Iso.refl _)⟩

/-- **The triangle**: a unit in the second place is removed by the right unitor or, after the
brackets are changed, by the left one. -/
theorem nonempty_triangle_iso (X Y : HomotopyTwoCategory C) :
    Nonempty ((tensorAssociator C).tensorHom (right X) (𝟙 Y) ≅
      (tensorAssociator C).assocApp X (tensorUnit C) Y ≫
        (tensorAssociator C).tensorHom (𝟙 X) (left Y)) :=
  ⟨(liftTensor (Iso.refl _) (companionId Y)).symm ≪≫
    eqToIso (congrArg companionHom (unitors_tensor X.cell Y.cell).2.1) ≪≫
      liftComp (Iso.refl _) (liftTensor (companionId X) (Iso.refl _))⟩

/-- **The right unitor of a tensor product**: a unit in the third place can be removed before or
after the brackets are changed. -/
theorem nonempty_right_tensor_iso (X Y : HomotopyTwoCategory C) :
    Nonempty (right ((tensorAssociator C).tensorObj X Y) ≅
      (tensorAssociator C).assocApp X Y (tensorUnit C) ≫
        (tensorAssociator C).tensorHom (𝟙 X) (right Y)) :=
  ⟨eqToIso (congrArg companionHom (unitors_tensor X.cell Y.cell).2.2) ≪≫
    liftComp (Iso.refl _) (liftTensor (companionId X) (Iso.refl _))⟩

/-- **The triangle determines the left unitor by the right one**: a 1-morphism `1 ⊗ X ⟶ X` is the
left unitor up to isomorphism if and only if removing the middle unit of `(1 ⊗ 1) ⊗ X` by the right
unitor is the same as moving the brackets and then using this 1-morphism. -/
theorem nonempty_iso_left_iff {X : HomotopyTwoCategory C}
    (x : (tensor C).obj (tensorUnit C, X) ⟶ X) : Nonempty (x ≅ left X) ↔
      Nonempty ((tensorAssociator C).tensorHom (right (tensorUnit C)) (𝟙 X) ≅
        (tensorAssociator C).assocApp (tensorUnit C) (tensorUnit C) X ≫
          (tensorAssociator C).tensorHom (𝟙 (tensorUnit C)) x) := by
  obtain ⟨t⟩ := nonempty_triangle_iso (tensorUnit C) X
  constructor
  · rintro ⟨e⟩
    exact ⟨t ≪≫ whiskerLeftIso _ ((tensorAssociator C).tensorHomIso (Iso.refl _) e.symm)⟩
  · rintro ⟨e⟩
    obtain ⟨k⟩ := nonempty_iso_of_companionHom_comp
      (α_ (tensorUnit C).cell (tensorUnit C).cell X.cell) (e.symm ≪≫ t)
    have n (f : (tensor C).obj (tensorUnit C, X) ⟶ X) :
        (tensorAssociator C).tensorHom (𝟙 (tensorUnit C)) f ≫ left X ≅ left _ ≫ f :=
      (HomotopyTwoCategory.leftUnitor C).hom.naturality f
    exact nonempty_iso_of_companionHom_comp (λ_ ((tensor C).obj (tensorUnit C, X)).cell)
      ((n x).symm ≪≫ whiskerRightIso k _ ≪≫ n (left X))

/-- **The triangle determines the right unitor by the left one.** -/
theorem nonempty_iso_right_iff {X : HomotopyTwoCategory C}
    (x : (tensor C).obj (X, tensorUnit C) ⟶ X) : Nonempty (x ≅ right X) ↔
      Nonempty ((tensorAssociator C).tensorHom x (𝟙 (tensorUnit C)) ≅
        (tensorAssociator C).assocApp X (tensorUnit C) (tensorUnit C) ≫
          (tensorAssociator C).tensorHom (𝟙 X) (left (tensorUnit C))) := by
  obtain ⟨t⟩ := nonempty_triangle_iso X (tensorUnit C)
  constructor
  · rintro ⟨e⟩
    exact ⟨(tensorAssociator C).tensorHomIso e (Iso.refl _) ≪≫ t⟩
  · rintro ⟨e⟩
    have k := e ≪≫ t.symm
    have n (f : (tensor C).obj (X, tensorUnit C) ⟶ X) :
        (tensorAssociator C).tensorHom f (𝟙 (tensorUnit C)) ≫ right X ≅ right _ ≫ f :=
      (HomotopyTwoCategory.rightUnitor C).hom.naturality f
    exact nonempty_iso_of_companionHom_comp (ρ_ ((tensor C).obj (X, tensorUnit C)).cell)
      ((n x).symm ≪≫ whiskerRightIso k _ ≪≫ n (right X))

end General

/-! ### Conformal nets -/

section Nets

open ConformalNets VonNeumannAlgebra

attribute [local instance] FiniteNet.monoidalCategory FiniteNet.symmetricCategory

/-- **The left unitor of a conformal net `A`** is the defect that the isomorphism `1 ⊗ x ↦ x` from
the tensor product of the trivial net and `A` to `A` gives. -/
theorem exists_left_finiteNet (C : LawfulChoices) (A : FiniteNet) :
    ∃ φ : 𝟙_ FiniteNet ⊗ A ⟶ A,
      (HomotopyTwoCategory.leftUnitor C.dicategory).hom.app ⟨A⟩ = companionHom φ ∧
        ∀ I z x, (FiniteNet.tensorProduct (𝟙_ FiniteNet) A).iso I z = rightFactor _ x →
          NetIso.hom φ I z = x := by
  refine ⟨(λ_ A).hom, rfl, fun I z x h => ?_⟩
  rw [← braiding_rightUnitor]
  exact (FiniteNet.isRightUnitMap_removal A I).left _ x
    ((FiniteNet.isExchangeMap_exchange _ A I).right z x h)

/-- **The right unitor of a conformal net `A`** is the defect that the isomorphism `x ⊗ 1 ↦ x` from
the tensor product of `A` and the trivial net to `A` gives. -/
theorem exists_right_finiteNet (C : LawfulChoices) (A : FiniteNet) :
    ∃ φ : A ⊗ 𝟙_ FiniteNet ⟶ A,
      (HomotopyTwoCategory.rightUnitor C.dicategory).hom.app ⟨A⟩ = companionHom φ ∧
        ∀ I z x, (FiniteNet.tensorProduct A (𝟙_ FiniteNet)).iso I z = leftFactor _ x →
          NetIso.hom φ I z = x :=
  ⟨(ρ_ A).hom, rfl, fun I => (FiniteNet.isRightUnitMap_removal A I).left⟩

end Nets

/-! ### Elements with a degree and weights -/

section Graded

open Graded

variable {N Q M : Type} [MulOne N] [CommMonoid Q] [CommMonoid M] (d : N →* Q) (r : Con M)
  (X : HomotopyTwoCategory (Graded.dicategory d r))

/-- **The left unitor removes a unit at the beginning.** -/
theorem ends_left : ends ((HomotopyTwoCategory.leftUnitor (Graded.dicategory d r)).hom.app X) =
    (1 * X.cell.val, X.cell.val) :=
  rfl

/-- **The right unitor removes a unit at the end.** -/
theorem ends_right : ends ((HomotopyTwoCategory.rightUnitor (Graded.dicategory d r)).hom.app X) =
    (X.cell.val * 1, X.cell.val) :=
  rfl

end Graded

section Weights

open Graded HoCatSanity

variable {N Q M : Type} [Monoid N] [CommMonoid Q] [CommMonoid M] (d : N →* Q) (r : Con M) (a : N)
  (m : M)

/-- **Of the 1-morphisms from `1 * a` to `a` the left unitor is the one of weight `1`.** -/
theorem nonempty_arrow_iso_left_iff :
    Nonempty (one (arrow r (congrArg d (one_mul a)) m) ≅ left ⟨(el d r a).cell⟩) ↔ r m 1 := by
  obtain ⟨i⟩ := nonempty_left_iso (arrow r (congrArg d (one_mul a)) 1)
    ⟨DegreeCategory.iso rfl, DegreeCategory.isEqUpTo d rfl rfl, DegreeCategory.isEqUpTo d rfl rfl⟩
  exact Iff.trans ⟨fun ⟨e⟩ => ⟨e ≪≫ i⟩, fun ⟨e⟩ => ⟨e ≪≫ i.symm⟩⟩
    (HomotopyTwoCategorySanity.nonempty_iso_iff.trans
      (oneClass_eq_iff_equivalent.symm.trans (oneClass_arrow_eq_iff _ m 1)))

/-- **Of the 1-morphisms from `a * 1` to `a` the right unitor is the one of weight `1`.** -/
theorem nonempty_arrow_iso_right_iff :
    Nonempty (one (arrow r (congrArg d (mul_one a)) m) ≅ right ⟨(el d r a).cell⟩) ↔ r m 1 := by
  obtain ⟨i⟩ := nonempty_right_iso (arrow r (congrArg d (mul_one a)) 1)
    ⟨DegreeCategory.iso rfl, DegreeCategory.isEqUpTo d rfl rfl, DegreeCategory.isEqUpTo d rfl rfl⟩
  exact Iff.trans ⟨fun ⟨e⟩ => ⟨e ≪≫ i⟩, fun ⟨e⟩ => ⟨e ≪≫ i.symm⟩⟩
    (HomotopyTwoCategorySanity.nonempty_iso_iff.trans
      (oneClass_eq_iff_equivalent.symm.trans (oneClass_arrow_eq_iff _ m 1)))

end Weights

/-! ### Labelled 2-cells -/

section Labelled

variable {N A : Type} [CommMonoid N] [CommMonoid A]
  {X Y : HomotopyTwoCategory (LabelledCells.dicategory N A)}

/-- **The naturality of the unitors has the label `1`.** -/
theorem label_naturality (f : X ⟶ Y) :
    label ((HomotopyTwoCategory.leftUnitor _).hom.naturality f).hom = 1 ∧
      label ((HomotopyTwoCategory.rightUnitor _).hom.naturality f).hom = 1 :=
  ⟨label_companionSquare (isOver_leftUnitorOne f), label_companionSquare (isOver_rightUnitorOne f)⟩

end Labelled

end StatementNotions.HomotopyTwoCategoryUnitorsSanity

end
