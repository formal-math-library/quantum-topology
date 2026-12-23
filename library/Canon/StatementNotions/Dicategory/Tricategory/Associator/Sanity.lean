/-
Tests for the associator of the tricategory of a dicategory object.
-/
import Canon.Lemmas.ComplementaryLemmas.TwistedCharges
import Canon.Lemmas.FurtherNotions.DicategoryAssociator
import Canon.Lemmas.StatementNotions.ConformalNets.FusionClasses
import Canon.Lemmas.StatementNotions.Dicategory.Brackets
import Canon.Lemmas.StatementNotions.Dicategory.Charges
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.Companionships
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Associator
import Canon.StatementNotions.Dicategory.Composition.Sanity
import Canon.StatementNotions.Dicategory.Tricategory.Associator
import Canon.StatementNotions.PseudonaturalEquivalence.Sanity
import Canon.Lemmas.FurtherNotions.ArrowDicategory

/-!
# Tests for the associator of the tricategory of a dicategory object

The component of the associator is the 2-morphism that the associator of 1-cells gives, and that of
its inverse is the one that the inverse of the associator of 1-cells gives. Both depend on no choice
up to isomorphism. For conformal nets the component is a vacuum sector along the associator of
fusion. Among bracketed expressions it moves the brackets to the right. Over a braided monoidal
category its component is the unit, and it is natural by the associator of the tensor product; for
charges this is zero, for charges with another associator it is not. Where the 1-morphisms are the
objects of a monoidal category and the 2-morphisms its arrows, the component is the associator of
that category.
-/

noncomputable section

namespace StatementNotions.TricategoryAssociatorSanity

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory HomBicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

/-! ### The structure of the dicategory object -/

section General

universe u v

variable {K : ConcreteTwoCategory.{u, v}} (C : Dicategory K) {a b c d : ZeroCell C}
  {D : HomBicategory C a b} {F : HomBicategory C b c} {G : HomBicategory C c d}

/-- **The associator is isomorphic to every 2-morphism that the associator of 1-cells gives**, that
is, to every 2-cell with an isomorphism from an identity over an identity and the associator. -/
theorem nonempty_app_iso (h : hcomp (hcomp D F) G ⟶ hcomp D (hcomp F G))
    (p : Companionship (assocTight D F G) h) :
    Nonempty ((HomBicategory.associator C a b c d).hom.app ((D, F), G) ≅ h) :=
  ⟨Companionship.compare (.companion _) p rfl⟩

/-- **The inverse of the associator is isomorphic to the 2-morphism that the inverse of the
associator of 1-cells gives.** -/
theorem nonempty_inv_app_iso : Nonempty ((HomBicategory.associator C a b c d).inv.app ((D, F), G) ≅
    (FurtherNotions.DicategoryAssociator.inverseTight D F G).companion) := by
  let e := HomBicategory.associator C a b c d
  have s := (assocTight D F G).2
  have s' := (FurtherNotions.DicategoryAssociator.inverseTight D F G).2
  have h : HomotopyOneCategory.homMk (e.inv.app ((D, F), G)) ≫
      HomotopyOneCategory.homMk (e.hom.app ((D, F), G)) = 𝟙 _ :=
    HomotopyOneCategory.homMk_eq_iff.2 ⟨CentralTransformation.appIso e.counit ((D, F), G)⟩
  have h' : HomotopyOneCategory.homMk (assocOne D F G) ≫ HomotopyOneCategory.homMk
      (FurtherNotions.DicategoryAssociator.inverseTight D F G).companion = 𝟙 _ :=
    homMk_companion_comp_symm _ s.1 s.2 s'.1 s'.2
  exact HomotopyOneCategory.homMk_eq_iff.1 ((Category.comp_id _).symm.trans
    ((congrArg (HomotopyOneCategory.homMk (e.inv.app ((D, F), G)) ≫ ·) h'.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.id_comp _)))))

end General

/-! ### Conformal nets -/

section Nets

open StatementNotions.ConformalNets FieldTheoryResults.ConformalNets ConformalNet CellClasses

variable {C : Dicategory ConcreteTwoCategory.smc.{1, 0}}
  {O : FieldTheoryResults.ConformalNets.Operations} (h : IsNetsDicategory O C.toTransformations)
  {A B B' N : FiniteNet} {D : Defect A B} {E : Defect B B'} {G : Defect B' N}
  {a b c d : ZeroCell C} {x : HomBicategory C a b} {y : HomBicategory C b c}
  {z : HomBicategory C c d}

/-- **The associator of three defects is a vacuum sector along the associator of fusion.** -/
theorem sameClass_defects (hx : x.1 = defectOf h D) (hy : y.1 = defectOf h E)
    (hz : z.1 = defectOf h G)
    (α : DefectIso (O.comp (O.comp D E) G).net (O.comp D (O.comp E G)).net)
    (hα : BicolouredNet.IsAssociator (O.fusion D E) (O.fusion (O.comp D E) G) (O.fusion E G)
      (O.fusion D (O.comp E G)) α)
    {V : DefectSector (O.comp D (O.comp E G)) (O.comp D (O.comp E G))} (hV : V.sector.IsVacuum) :
    SameClass C.toCells ((HomBicategory.associator C a b c d).hom.app ((x, y), z)).1
      (sectorOf h (V.congrUpper α)) := by
  obtain ⟨x, hx'⟩ := x
  obtain ⟨y, hy'⟩ := y
  obtain ⟨z, hz'⟩ := z
  subst hx hy hz
  obtain ⟨β, hβ, w⟩ := exists_isEqUpTo_hassoc h D E G (composable ⟨_, hx'⟩ ⟨_, hy'⟩)
    (composable ⟨_, hy'⟩ ⟨_, hz'⟩)
  obtain rfl : β = α := defectIso_ext fun I =>
    (leftBracket (O.fusion D E) (O.fusion (O.comp D E) G)).hom_ext
      (fun x => ((hβ I).1 x).trans ((hα I).1 x).symm)
      (fun y => ((hβ I).2.1 y).trans ((hα I).2.1 y).symm)
      fun z => ((hβ I).2.2 z).trans ((hα I).2.2 z).symm
  let p := Companionship.companion (assocTight (C := C) ⟨_, hx'⟩ ⟨_, hy'⟩ ⟨_, hz'⟩)
  have hp : IsCompanion C.toOperations (C.hassoc _ _ _ _ _).hom _ := ⟨p.1, p.2⟩
  exact hp.sameClass (isCompanion_congrUpper h.operations β hV) w

end Nets

/-! ### Bracketed expressions -/

section Brackets

open Brackets

variable (a b c d : ZeroCell Brackets.dicategory) (x y z : Expression)

/-- **The associator moves the brackets of three expressions to the right.** -/
theorem ends_app : ends ((HomBicategory.associator Brackets.dicategory a b c d).hom.app
    ((ofExpression a b x, ofExpression b c y), ofExpression c d z)) =
      (.comp (.comp x y) z, .comp x (.comp y z)) := ends_eq _

end Brackets

/-! ### Charges -/

section Charges

open Charges

/-- **The associator of charges is natural by zero**, whatever 2-morphism its component is. -/
theorem number_naturality (m n k : ℕ) :
    number ((HomBicategory.associator Charges.dicategory base base base base).hom.naturality
      ((ofCharge m ×ₘ ofCharge n) ×ₘ ofCharge k)).hom = 0 := by
  let p := (assocTight loop loop loop).arrow
  have hp : p.inv.number + p.hom.number = 0 := congrArg Charge.Hom.number p.inv_hom_id
  change 0 + p.inv.number + (0 + (p.hom.number + 0)) = 0
  rw [zero_add, zero_add, add_zero, hp]

end Charges

/-! ### Braided monoidal categories -/

section Braided

open MonoidalCategory FieldTheoryResults.Dicategory.Sanity CompositionSanity

variable (M : Type) [Category.{0} M] [MonoidalCategory M] [BraidedCategory M]

/-- The associator of a braided monoidal category. -/
abbrev braided :=
  HomBicategory.associator (braidedDicategory M) (point M) (point M) (point M) (point M)

/-- Its component. -/
abbrev component : M := ((braided M).hom.app ((loop M, loop M), loop M)).1

/-- The isomorphism of the unit with the component. -/
abbrev arrow : 𝟙_ M ≅ component M := (assocTight (loop M) (loop M) (loop M)).arrow

/-- **The component is the unit, and the associator is natural by that of the tensor product.** -/
theorem naturality_braided (x y z : M) :
    ((braided M).hom.naturality ((ofObj x ×ₘ ofObj y) ×ₘ ofObj z)).hom.1 =
      (((x ⊗ y) ⊗ z) ◁ (arrow M).inv ≫ (ρ_ ((x ⊗ y) ⊗ z)).hom) ≫ (α_ x y z).hom ≫
        (λ_ (x ⊗ y ⊗ z)).inv ≫ (arrow M).hom ▷ (x ⊗ y ⊗ z) := by
  let p : 𝟙_ M ≅ component M := arrow M
  change (𝟙 ((x ⊗ y) ⊗ z) ⊗ₘ p.inv) ≫ ((𝟙 _ ≫ (ρ_ ((x ⊗ y) ⊗ z)).hom ≫ 𝟙 _) ≫
    (𝟙 _ ≫ (λ_ ((x ⊗ y) ⊗ z)).inv) ≫ 𝟙 _) ≫ (p.hom ⊗ₘ (((𝟙 (x ⊗ y) ≫ (𝟙 x ⊗ₘ 𝟙 y)) ⊗ₘ 𝟙 z) ≫
      (𝟙 _ ≫ (α_ x y z).hom ≫ 𝟙 _) ≫ (𝟙 _ ⊗ₘ 𝟙 _))) = _
  have key {A B : M} (i : A ⟶ B) : (λ_ A).inv ≫ (p.hom ⊗ₘ i) = i ≫ (λ_ B).inv ≫ p.hom ▷ B := by
    rw [tensorHom_def', MonoidalCategory.leftUnitor_inv_naturality_assoc]
  simp only [Category.id_comp, Category.comp_id, id_tensorHom, tensorHom_id, Category.assoc, key,
    MonoidalCategory.id_whiskerRight]
  rfl

end Braided

end StatementNotions.TricategoryAssociatorSanity

/-! ### Arrows of a monoidal category -/

namespace Supplements.TricategoryAssociatorSanity

open CategoryTheory Bicategory MonoidalCategory FieldTheoryResults StatementNotions HomBicategory
open FurtherNotions.ArrowDicategory (Cell)
open scoped Pseudofunctor.StrongTrans

/-- A commutative square from an identity to an arrow, with an identity as one side, gives the
arrow. -/
theorem eq_of_square {C : Type} [Category.{0} C] {D E l r : Core C} {φ : D ⟶ E} {f : l.of ⟶ r.of}
    (hs : l = D) (ht : r = E) {p : (⟨D, D, 𝟙 D.of⟩ : Cell C) ⟶ ⟨l, r, f⟩}
    (h : IsEqUpTo p.left (𝟙 D)) (h' : IsEqUpTo p.right φ) :
    (⟨l, r, f⟩ : Cell C) = ⟨D, E, φ.iso.hom⟩ := by
  subst hs ht
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, _, h'⟩ := h'
  have w : 𝟙 l.of ≫ p.right.iso.hom = p.left.iso.hom ≫ f := p.w.symm
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h h'
  rw [h, h'] at w
  have e : φ.iso.hom = f := by simpa using w
  rw [e]

variable (M : Type) [Category.{0} M] [MonoidalCategory M]

/-- The dicategory object with the objects of a monoidal category as 1-cells, composed by the tensor
product, and its arrows as 2-cells. -/
abbrev arrows : Dicategory ConcreteTwoCategory.cat.{0, 0} := FurtherNotions.ArrowDicategory.dicategory M

/-- Its only 0-cell. -/
abbrev arrowPoint : ZeroCell (arrows M) := (⟨⟨⟩⟩ : Discrete PUnit)

variable {M}

/-- An object of the monoidal category as a 1-morphism. -/
abbrev ofObject (a : M) : HomBicategory (arrows M) (arrowPoint M) (arrowPoint M) :=
  ⟨(⟨a⟩ : Core M), rfl, rfl⟩

/-- An invertible arrow is its only companion. -/
theorem companion_arrows {D E : HomBicategory (arrows M) (arrowPoint M) (arrowPoint M)}
    (φ : Tight D E) :
    φ.companion.1 = (⟨D.1, E.1, (φ.1.hom : (D.1 : Core M) ⟶ E.1).iso.hom⟩ : Cell M) :=
  eq_of_square (φ := φ.1.hom) (p := φ.arrow.hom) φ.companion.2.1 φ.companion.2.2 φ.isOver_arrow.1
    φ.isOver_arrow.2

/-- **The component is the associator of the monoidal category**, also where both ways to put the
brackets give the same object. -/
theorem app_arrows (a b c : M) : ((HomBicategory.associator (arrows M) (arrowPoint M) (arrowPoint M)
    (arrowPoint M) (arrowPoint M)).hom.app ((ofObject a, ofObject b), ofObject c)).1 =
      (⟨⟨(a ⊗ b) ⊗ c⟩, ⟨a ⊗ b ⊗ c⟩, (α_ a b c).hom⟩ : Cell M) :=
  companion_arrows (assocTight (ofObject a) (ofObject b) (ofObject c))

end Supplements.TricategoryAssociatorSanity

/-! ### Charges with another associator -/

namespace ComplementaryLemmas.TricategoryAssociatorSanity

open CategoryTheory FieldTheoryResults StatementNotions HomBicategory TwistedCharges
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

/-- **The associator is natural by the associator of three charges and the unitor of their
composite**, here `m` and `m + n + k`, although both ways to compose the charges give the same. -/
theorem number_naturality_twisted (m n k : ℕ) :
    number ((HomBicategory.associator dicategory base base base base).hom.naturality
      ((ofCharge m ×ₘ ofCharge n) ×ₘ ofCharge k)).hom = 2 * m + n + k := by
  let p := (assocTight loop loop loop).arrow
  have hp : label p.inv + label p.hom = 0 := congrArg label p.inv_hom_id
  change (0 + label p.inv) + (((0 + (((m + n + k : ℕ) : ℤ) + 0)) + ((0 + -0) + 0)) +
    (label p.hom + (((0 + (0 + 0)) + 0) + ((0 + ((m : ℤ) + 0)) + (0 + 0))))) = _
  push_cast
  omega

end ComplementaryLemmas.TricategoryAssociatorSanity

end
