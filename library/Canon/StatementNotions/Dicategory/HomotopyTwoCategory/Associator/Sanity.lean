/-
Tests for the associator of the homotopy 2-category of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.CellLabels
import Canon.Lemmas.StatementNotions.Dicategory.GradedWeights
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.Associator
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.Tensor.Sanity

/-!
# Tests for the associator of the homotopy 2-category

The associator is isomorphic to every 1-morphism that the associator of 0-cells gives, so it depends
on no choice up to isomorphism, and its naturality is the one 2-morphism that the associator of
1-cells gives. Its inverse is the right adjoint, up to one isomorphism that respects the units. On
the homotopy category it is the associator of the monoidal structure, and for conformal nets it
comes from the associator of their spatial tensor product. It moves the brackets of words from the
left to the right. For labelled 2-cells it is the 1-cell `1` and its naturality has the label `1`.
Inverses of 0-cells are seen on the homotopy 2-category.
-/

noncomputable section

namespace StatementNotions.TensorAssociatorSanity

open CategoryTheory MonoidalCategory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory HomBicategory
  HomotopyTwoCategory HomotopyTwoCategorySanity HomotopyTwoCategoryTensorSanity
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

/-! ### The associator of 0-cells -/

section General

universe u v

variable {C : Dicategory smc.{u, v}}

/-- The associator of three 0-cells. -/
abbrev assoc (X Y Z : HomotopyTwoCategory C) :
    (tensorLeftAssoc (tensor C)).obj ((X, Y), Z) ⟶ (tensorRightAssoc (tensor C)).obj ((X, Y), Z) :=
  (tensorAssociator C).associator.hom.app ((X, Y), Z)

/-- **The associator is isomorphic to every 1-morphism that the associator of 0-cells gives**, that
is, to every 1-cell isomorphic to an identity over an identity and the associator of 0-cells. -/
theorem nonempty_assoc_iso {a b c : C.C₀.carrier} (F : HomBicategory C ((a ⊗ b) ⊗ c) (a ⊗ b ⊗ c))
    (h : HasSquare C (𝟙 ((a ⊗ b) ⊗ c)) (α_ a b c).hom (C.idCell₁ ((a ⊗ b) ⊗ c)) F.1) :
    Nonempty (assoc ⟨a⟩ ⟨b⟩ ⟨c⟩ ≅ one F) :=
  nonempty_iso_iff.2 (HoCatSanity.oneClass_eq_iff_equivalent.1
    (HoCatMonoidalSanity.map_companionFunctor (α_ a b c) F h))

/-- A right adjoint of the 1-morphism of an adjoint equivalence is isomorphic to its inverse, by one
isomorphism that respects the units. -/
theorem existsUnique_inv_iso {B : Type*} [Bicategory B] {a b : B} (e : a ≌ b) {r : b ⟶ a}
    (adj : e.hom ⊣ r) : ∃! i : e.inv ≅ r, e.unit.hom ≫ e.hom ◁ i.hom = adj.unit := by
  let adj' : e.hom ⊣ e.inv :=
    ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩
  have key (i : e.inv ⟶ r) : e.unit.hom ≫ e.hom ◁ i = adj.unit ↔
      i = conjugateEquiv adj' adj (𝟙 e.hom) := by
    rw [conjugateEquiv_apply', ← Iso.cancel_iso_hom_left (Bicategory.rightUnitor e.inv),
      ← adj'.homEquiv₁.symm.injective.eq_iff, Bicategory.id_whiskerRight,
      Bicategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
      ← Adjunction.homEquiv₁_apply, Equiv.symm_apply_apply, Adjunction.homEquiv₁_symm_apply]
    exact Eq.congr_left (by bicategory)
  exact ⟨conjugateIsoEquiv adj' adj (Iso.refl e.hom), (key _).2 rfl,
    fun i hi => Iso.ext ((key _).1 hi)⟩

/-- **The inverse of the associator is determined by the associator**: it is the right adjoint, up
to one isomorphism that respects the units. -/
theorem existsUnique_associator_inv_iso
    {θ : tensorRightAssoc (tensor C) ⟶ tensorLeftAssoc (tensor C)}
    (adj : (tensorAssociator C).associator.hom ⊣ θ) :
    ∃! i : (tensorAssociator C).associator.inv ≅ θ,
      (tensorAssociator C).associator.unit.hom ≫ (tensorAssociator C).associator.hom ◁ i.hom =
        adj.unit :=
  existsUnique_inv_iso _ adj

/-- **On the homotopy category it is the associator of the monoidal structure.** -/
theorem map_associator (X Y Z : HoCat C) :
    (HoCatSanity.toHomotopyOneCategory C).map (α_ X Y Z).hom =
      HomotopyOneCategory.homMk (assoc ⟨X.cell⟩ ⟨Y.cell⟩ ⟨Z.cell⟩) := rfl

/-- The 2-morphism `x` is the exchange of identities, moved along the isomorphism `i` of 1-cells
over `φ` and `ψ` and along the isomorphisms of identities with the 1-morphisms of `φ` and `ψ`. -/
def IsExchange {a b a' b' : HomotopyTwoCategory C} {D : a ⟶ b} {E : a' ⟶ b'} {φ : a.cell ⟶ a'.cell}
    {ψ : b.cell ⟶ b'.cell} {i : D.as.1 ⟶ E.as.1} (h : IsOver φ ψ i)
    (x : D ≫ companionHom ψ ⟶ companionHom φ ≫ E) : Prop :=
  Corresponds (D := D ≫ 𝟙 b) (D' := D ≫ companionHom ψ) (E := 𝟙 a ≫ D) (E' := companionHom φ ≫ E)
    (CellClasses.mapH (𝟙 D.as.1) (companionArrow ψ)
      ((isOver_id D).composable (isOver_companionArrow ψ)))
    (CellClasses.mapH (companionArrow φ) i ((isOver_companionArrow φ).composable h))
    ((Bicategory.rightUnitor D).hom ≫ (Bicategory.leftUnitor D).inv) x

/-- **Its naturality is the exchange of identities, moved along the associator of 1-cells.** -/
theorem naturality_eq_iff {X Y : (HomotopyTwoCategory C × HomotopyTwoCategory C) ×
    HomotopyTwoCategory C} (f : X ⟶ Y) (x) :
    x = ((tensorAssociator C).associator.hom.naturality f).hom ↔
      IsExchange (isOver_assocOneIso f) x :=
  have h := isSquare_companionSquare (isOver_assocOneIso f)
  ⟨fun e => e ▸ h, fun k => k.unique h⟩

/-- **Inverses are seen on the homotopy 2-category**: two 0-cells are inverse to each other there
when 1-cells lead from their tensor product to the unit and back whose composites are equivalent to
identities. -/
theorem nonempty_equivalence_iff {a b : C.C₀.carrier} :
    Nonempty ((tensorAssociator C).tensorObj ⟨a⟩ ⟨b⟩ ≌ ⟨𝟙_ C.C₀.carrier⟩) ↔
      ∃ (D : HomBicategory C (a ⊗ b) (𝟙_ C.C₀.carrier))
        (E : HomBicategory C (𝟙_ C.C₀.carrier) (a ⊗ b)),
          Equivalent _ (hcomp D E) (idOne C (a ⊗ b)) ∧
            Equivalent _ (hcomp E D) (idOne C (𝟙_ C.C₀.carrier)) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.hom.as, e.inv.as, nonempty_iso_iff.1 ⟨e.unit.symm⟩, nonempty_iso_iff.1 ⟨e.counit⟩⟩
  · rintro ⟨D, E, h, h'⟩
    exact ⟨.mkOfAdjointifyCounit (f := one D) (g := one E) (nonempty_iso_iff.2 h).some.symm
      (nonempty_iso_iff.2 h').some⟩

end General

/-! ### Conformal nets -/

section Nets

open ConformalNets

/-- The associator of objects of equal symmetric monoidal categories. -/
theorem heq_associator {X Y : smc.{1, 0}.Obj} (h : X = Y) {a b c : X.carrier} {A B E : Y.carrier}
    (ha : HEq a A) (hb : HEq b B) (hc : HEq c E) : HEq (α_ a b c).hom (α_ A B E).hom := by
  cases h; cases ha; cases hb; cases hc
  rfl

/-- **The associator of nets is the 1-morphism that the associator of their spatial tensor product
gives.** -/
theorem exists_assoc_net {T : SpatialTensor} {C : Dicategory smc.{1, 0}}
    (h : HasNetTensorCells T C.toCells) {A B E : FiniteNet} {a b c : C.C₀.carrier} (ha : HEq a A)
    (hb : HEq b B) (hc : HEq c E) :
    ∃ φ : (a ⊗ b) ⊗ c ⟶ a ⊗ b ⊗ c, HEq φ (T.monoidalNet.associator A B E).hom ∧
      assoc ⟨a⟩ ⟨b⟩ ⟨c⟩ = companionHom φ :=
  ⟨_, heq_associator (Y := T.netObj) h.eq.1.1 ha hb hc, rfl⟩

end Nets

/-! ### Elements with a degree and weights -/

section Graded

open Graded

variable {N Q M : Type} [MulOne N] [CommMonoid Q] [CommMonoid M] (d : N →* Q) (r : Con M)

/-- **The associator moves brackets from the left to the right** and keeps the order of factors. -/
theorem ends_associator (X Y Z : HomotopyTwoCategory (Graded.dicategory d r)) :
    ends ((tensorAssociator (Graded.dicategory d r)).associator.hom.app ((X, Y), Z)) =
      (X.cell.val * Y.cell.val * Z.cell.val, X.cell.val * (Y.cell.val * Z.cell.val)) :=
  rfl

end Graded

/-! ### Labelled 2-cells -/

section Labelled

variable {N A : Type} [CommMonoid N] [CommMonoid A]

/-- **Its 1-morphisms are the 1-cell `1`**, as the associators of 0-cells are identities. -/
theorem val_associator (X : (HomotopyTwoCategory (LabelledCells.dicategory N A) ×
      HomotopyTwoCategory (LabelledCells.dicategory N A)) ×
        HomotopyTwoCategory (LabelledCells.dicategory N A)) :
    DegreeCategory.val
      ((tensorAssociator (LabelledCells.dicategory N A)).associator.hom.app X).as.1 = 1 :=
  (companionArrow (a := (tensorLeftAssoc (tensor (LabelledCells.dicategory N A))).obj X)
    (a' := (tensorRightAssoc (tensor (LabelledCells.dicategory N A))).obj X)
    (α_ X.1.1.cell X.1.2.cell X.2.cell).hom).down.symm

/-- **Its naturality has the label `1`.** -/
theorem label_naturality {X Y : (HomotopyTwoCategory (LabelledCells.dicategory N A) ×
      HomotopyTwoCategory (LabelledCells.dicategory N A)) ×
        HomotopyTwoCategory (LabelledCells.dicategory N A)} (f : X ⟶ Y) :
    label ((tensorAssociator (LabelledCells.dicategory N A)).associator.hom.naturality f).hom =
      1 :=
  label_companionSquare (isOver_assocOneIso f)

end Labelled

end StatementNotions.TensorAssociatorSanity

end
