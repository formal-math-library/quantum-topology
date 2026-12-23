/-
Tests for the tricategory of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Charges
import Canon.Lemmas.StatementNotions.Dicategory.CompanionLifts
import Canon.Lemmas.StatementNotions.Dicategory.OrderedCells
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.IntegerCells
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.DicategoryObject
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.NetMorphisms
import Canon.StatementNotions.Dicategory.Composition.Sanity
import Canon.StatementNotions.Dicategory.HomBicategory.Sanity
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory
import Canon.StatementNotions.Dicategory.Tricategory
import Canon.StatementNotions.Dicategory.Tricategory.Associator.Sanity
import Canon.StatementNotions.Dicategory.Tricategory.Pentagonator.Sanity
import Canon.StatementNotions.Dicategory.Tricategory.TwoUnitors.Sanity
import Canon.StatementNotions.Triequivalence

/-!
# Tests for the tricategory of a dicategory object

For conformal nets, the objects are the finite nets and the 1-, 2- and 3-morphisms are defects,
sectors and intertwiners; defects and sectors are composed by fusion, and the unitors are the
identity sectors. For a braided monoidal category there is one object with one 1-morphism, the 2-
and 3-morphisms are the objects and the morphisms, and the interchange of the two compositions of
2-morphisms is the braiding. The objects and the arrows of a monoidal category are the 1- and
2-morphisms of another one, with its associator and its unitors. Weighted arrows show the direction
of the 1-morphisms, and inequalities that of the 3-morphisms, which need not be invertible. With
2-morphisms up to isomorphism, the tricategory becomes the homotopy 2-category. Isomorphic 0-cells
are equivalent objects.
-/

noncomputable section

namespace StatementNotions.DicategoryTricategorySanity

open CategoryTheory Bicategory AlgebraicTricategory FieldTheoryResults HomBicategory

/-! ### Conformal nets -/

section Nets

open ConformalNets ConformalNet

/-- Chosen standard forms, fusions and vacuum sectors, with which finite conformal nets form a
dicategory object. -/
def choices : LawfulChoices := nonempty_lawfulChoices.some

/-- The tricategory of conformal nets. -/
abbrev nets : AlgebraicTricategory := choices.dicategory.tricategory

variable {A B B' : FiniteNet} {D D' D'' : Defect A B} {E E' : Defect B B'}

/-- A finite net as an object. -/
def net (A : FiniteNet) : nets.Obj := A

/-- **The objects are the finite nets.** -/
theorem net_bijective : Function.Bijective net := Function.bijective_id

/-- A defect as a 1-morphism. -/
def defect (D : Defect A B) : nets.Hom (net A) (net B) :=
  ⟨(⟨A, B, D⟩ : DefectObj), rfl, rfl⟩

/-- **The 1-morphisms between two nets are the defects between them.** -/
theorem defect_bijective : Function.Bijective (defect (A := A) (B := B)) := by
  refine ⟨fun D D' h => eq_of_heq (DefectObj.mk.inj (congrArg Subtype.val h)).2.2, ?_⟩
  rintro ⟨⟨a, b, D⟩, (rfl : a = A), (rfl : b = B)⟩
  exact ⟨D, rfl⟩

/-- A sector as a 2-morphism. -/
def sector (H : DefectSector D D') : defect D ⟶ defect D' :=
  ⟨(⟨A, B, D, D', H⟩ : SectorObj), rfl, rfl⟩

/-- **The 2-morphisms between two defects are the sectors between them.** -/
theorem sector_bijective : Function.Bijective (sector (D := D) (D' := D')) := by
  refine ⟨fun H K h => eq_of_heq (SectorObj.mk.inj (congrArg Subtype.val h)).2.2.2.2, ?_⟩
  rintro ⟨⟨a, b, D, D', H⟩, hD, hD'⟩
  obtain ⟨rfl, rfl, hD⟩ := DefectObj.mk.inj hD
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq (DefectObj.mk.inj hD').2.2
  exact ⟨H, rfl⟩

/-- **The 3-morphisms between two sectors are the intertwiners between them.** -/
theorem exists_intertwiner_equiv (H K : DefectSector D D') :
    ∃ e : (sector H ⟶ sector K) ≃ Sector.Hom H.sector K.sector,
      ∀ f, SectorHom.toCLM f.1 = (e f).toCLM := by
  have h : HasNetCells choices.dicategory.toCells.forget :=
    ⟨⟨rfl, rfl, rfl⟩, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  obtain ⟨e, he, -⟩ := h.hasNetMorphisms.threeCell
  refine ⟨e H K (sector H).1 (sector K).1 HEq.rfl HEq.rfl, fun f => ?_⟩
  obtain ⟨m, hm, h⟩ := he H K _ _ HEq.rfl HEq.rfl f
  exact (congrArg SectorHom.toCLM (eq_of_heq hm)).trans h

/-- **Defects are composed by fusion over the middle net**, with the identity defects. -/
theorem compObj_defect (D : Defect A B) (E : Defect B B') :
    compObj nets.comp (defect D) (defect E) = defect (choices.op.comp D E) ∧
      idObj nets.id (net A) = defect (Defect.identity A) :=
  ⟨rfl, rfl⟩

/-- **Sectors are composed by Connes fusion**, with the vacuum sectors as identities. -/
theorem comp_sector (H : DefectSector D D') (K : DefectSector D' D'') :
    sector H ≫ sector K = sector (choices.op.vertical H K) ∧
      𝟙 (defect D) = sector (choices.op.vacuum D) :=
  ⟨rfl, rfl⟩

/-- **Side by side, sectors are fused over the middle net**, one after the other. -/
theorem compHom_sector (H : DefectSector D D') (K : DefectSector E E') :
    compHom nets.comp (sector H) (sector K) =
      sector (choices.op.vertical (choices.op.whiskerRight H E) (choices.op.whiskerLeft D' K)) :=
  rfl

/-- **The unitors are the identity sectors**, vacuum sectors with a collapsed gap. -/
theorem unitors_defect (D : Defect A B) :
    lApp nets.leftUnitor (defect D) = sector (choices.op.leftUnit D) ∧
      rApp nets.rightUnitor (defect D) = sector (choices.op.rightUnit D) :=
  ⟨rfl, rfl⟩

end Nets

/-! ### Braided monoidal categories -/

section Braided

open CompositionSanity MonoidalCategory

variable (M : Type) [Category.{0} M] [MonoidalCategory M] [BraidedCategory M]

/-- The tricategory of a braided monoidal category. -/
abbrev braided : AlgebraicTricategory := (Dicategory.Sanity.braidedDicategory M).tricategory

/-- **It has one object.** -/
theorem existsUnique_obj : ∃! _ : (braided M).Obj, True :=
  ⟨point M, trivial, fun _ _ => rfl⟩

/-- **It has one 1-morphism.** -/
theorem existsUnique_hom (a b : (braided M).Obj) : ∃! _ : (braided M).Hom a b, True :=
  ⟨loop M, trivial, fun _ _ => rfl⟩

variable {M}

/-- An object as a 2-morphism. -/
abbrev obj (x : M) : (loop M : (braided M).Hom (point M) (point M)) ⟶ loop M := ofObj x

/-- A morphism as a 3-morphism. -/
abbrev hom {x y : M} (f : x ⟶ y) : obj x ⟶ obj y := ofHom f

/-- **The 2-morphisms are the objects.** -/
theorem obj_bijective : Function.Bijective (obj (M := M)) :=
  ⟨fun _ _ e => congrArg Subtype.val e, fun f => ⟨f.1, rfl⟩⟩

/-- **The 3-morphisms are the morphisms.** -/
theorem hom_bijective (x y : M) : Function.Bijective (hom (x := x) (y := y)) :=
  ⟨fun _ _ e => congrArg Subtype.val e, fun f => ⟨f.1, rfl⟩⟩

/-- **Both compositions of 2-morphisms are the tensor product.** -/
theorem compHom_obj (x y : M) : compHom (braided M).comp (obj x) (obj y) = obj (x ⊗ y) ∧
    obj x ≫ obj y = obj (x ⊗ y) :=
  ⟨rfl, rfl⟩

/-- **Their interchange is the braiding of the two inner factors.** -/
theorem compTensorator_obj (x x' y y' : M) :
    (compTensorator (braided M).comp (obj x) (obj x') (obj y) (obj y')).inv =
      hom (tensorμ x x' y y') :=
  mapComp_ofObj x x' y y'

open EnrichedSanity (BraidLine) in
/-- **Parallel 3-morphisms may differ**, as the automorphisms of an object of the braided line
do. -/
theorem exists_hom_ne : ∃ (C : Dicategory ConcreteTwoCategory.cat.{0, 0})
    (a b : C.tricategory.Obj) (D E : C.tricategory.Hom a b) (x y : D ⟶ E) (f g : x ⟶ y), f ≠ g :=
  ⟨Dicategory.Sanity.braidedDicategory BraidLine, _, _, _, _, obj ⟨0⟩, obj ⟨0⟩,
    hom (BraidLine.auto rfl 0), hom (BraidLine.auto rfl 1),
    fun h => absurd (congrArg (fun f => BraidLine.lab f.1) h) zero_ne_one⟩

open TricategoryAssociatorSanity (arrow)

variable (M)

/-- **The pentagonator is the canonical isomorphism**, with units in place of the associators. -/
theorem pentagonator_hom :
    ((braided M).pentagonator (loop M) (loop M) (loop M) (loop M)).hom.1 =
      (((arrow M).inv ▷ 𝟙_ M ≫ (λ_ (𝟙_ M)).hom) ⊗ₘ
        (((arrow M).inv ⊗ₘ (𝟙_ M ◁ (arrow M).inv ≫ (λ_ (𝟙_ M)).hom)) ≫ (λ_ (𝟙_ M)).hom)) ≫
          ((arrow M).hom ⊗ₘ (arrow M).hom) :=
  TricategoryPentagonatorSanity.braided_hom M

/-- **The unit cells are canonical isomorphisms**, too. -/
theorem unit_inv :
    ((braided M).leftUnit (loop M) (loop M)).inv.1 = (arrow M).hom ▷ 𝟙_ M ∧
      ((braided M).middleUnit (loop M) (loop M)).inv.1 = (arrow M).hom ⊗ₘ (λ_ (𝟙_ M)).inv ∧
        ((braided M).rightUnit (loop M) (loop M)).inv.1 =
          (λ_ (𝟙_ M)).inv ≫ ((arrow M).hom ⊗ₘ (λ_ (𝟙_ M)).inv) :=
  ⟨TricategoryTwoUnitorsSanity.hom_left M, TricategoryTwoUnitorsSanity.hom_middle M,
    TricategoryTwoUnitorsSanity.hom_right M⟩

end Braided

/-! ### Integers -/

section Integers

open IntegerCells

/-- The tricategory with one 2-morphism whose 3-morphisms are the integers. -/
abbrev integers : AlgebraicTricategory := IntegerCells.dicategory.tricategory

/-- **When all 3-morphisms are integers, the pentagonator and the three unit cells are the same
integer**, though the axioms do not determine them. -/
theorem integer_units :
    let n := integer (integers.pentagonator loop loop loop loop).hom
    integer (integers.leftUnit loop loop).hom = n ∧
      integer (integers.middleUnit loop loop).hom = n ∧
        integer (integers.rightUnit loop loop).hom = n := by
  have h : -shift = integer ((pentagonator dicategory).app loop loop loop loop).hom :=
    integer_pentagonator.symm
  exact ⟨((integer_inv _).trans (congrArg Neg.neg integer_left)).trans h,
    ((integer_inv _).trans (congrArg Neg.neg integer_middle)).trans h,
    ((integer_inv _).trans (congrArg Neg.neg integer_right)).trans h⟩

end Integers

/-! ### Weighted arrows -/

section Weighted

/-- **For weighted arrows between two points there are two objects.** -/
theorem card_obj : Nat.card Weighted.dicategory.tricategory.Obj = 2 :=
  (Nat.card_congr (discreteEquiv (α := Bool))).trans (Nat.card_eq_fintype_card (α := Bool))

/-- **1-morphisms go in the direction of the 1-cells.** -/
theorem nonempty_hom_iff (a b : Bool) :
    Nonempty (Weighted.dicategory.tricategory.Hom (⟨a⟩ : Discrete Bool) (⟨b⟩ : Discrete Bool)) ↔
      a ≤ b :=
  HomBicategorySanity.nonempty_iff a b

/-- One of the two points. -/
abbrev vertex (a : Bool) : Weighted.dicategory.tricategory.Obj := (⟨a⟩ : Discrete Bool)

/-- A weight as a 1-morphism. -/
abbrev weight (n : ℕ) : Weighted.dicategory.tricategory.Hom (vertex false) (vertex true) :=
  HomBicategorySanity.weight n

/-- **2-morphisms go in the direction of the 2-cells**, here from a weight to a larger one. -/
theorem nonempty_weight_iff (m n : ℕ) : Nonempty (weight m ⟶ weight n) ↔ m ≤ n :=
  HomBicategorySanity.nonempty_hom_iff m n

end Weighted

/-! ### Inequalities -/

/-- The only object. -/
abbrev onlyObj : (OrderedCells.dicategory ℕ).tricategory.Obj := (⟨⟨⟩⟩ : Discrete PUnit)

/-- The only 1-morphism. -/
def onlyHom : (OrderedCells.dicategory ℕ).tricategory.Hom onlyObj onlyObj :=
  ⟨(⟨⟨⟩⟩ : Discrete PUnit), rfl, rfl⟩

/-- A natural number as a 2-morphism. -/
def number (n : ℕ) : onlyHom ⟶ onlyHom := ⟨(⟨n⟩ : OrderedCells.Element ℕ), rfl, rfl⟩

/-- **3-morphisms go in the direction of the morphisms of 2-cells**, here from a number to a larger
one. -/
theorem nonempty_number_iff (m n : ℕ) : Nonempty (number m ⟶ number n) ↔ m ≤ n :=
  ⟨fun ⟨f⟩ => f.1.down, fun h => ⟨⟨⟨h⟩, BraidedDicategory.isEqToHom_point _,
    BraidedDicategory.isEqToHom_point _⟩⟩⟩

/-- **3-morphisms need not be invertible.** There is one from `0` to `1` and none back. -/
theorem exists_isEmpty_hom : ∃ (a b : (OrderedCells.dicategory ℕ).tricategory.Obj)
    (D E : (OrderedCells.dicategory ℕ).tricategory.Hom a b) (x y : D ⟶ E),
      Nonempty (x ⟶ y) ∧ IsEmpty (y ⟶ x) :=
  ⟨_, _, _, _, number 0, number 1, (nonempty_number_iff 0 1).2 zero_le_one,
    not_nonempty_iff.1 fun h => absurd ((nonempty_number_iff 1 0).1 h) (by decide)⟩

/-! ### 2-morphisms up to isomorphism -/

section Homotopy

open HomotopyOneCategory HomotopyTwoCategory

universe u v

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K}

/-- **Isomorphic 0-cells are equivalent objects.** -/
theorem areEquivalent_of_iso {a b : ZeroCell C} (φ : a ≅ b) :
    AreEquivalent (𝒯 := C.tricategory) a b := by
  have h {x y : HomotopyTwoCategory C} (ψ : x.cell ≅ y.cell) :
      Nonempty (companionHom ψ.hom ≫ companionHom ψ.inv ≅ 𝟙 x) :=
    ⟨(companionComp ψ.hom ψ.inv).symm ≪≫ eqToIso (congrArg companionHom ψ.hom_inv_id) ≪≫
      companionId x⟩
  exact ⟨(companionHom (a := ⟨a⟩) (a' := ⟨b⟩) φ.hom).as,
    (companionHom (a := ⟨b⟩) (a' := ⟨a⟩) φ.inv).as,
    (nonempty_iso_iff_equivalent (B := HomBicategory C a a)).1 (h (x := ⟨a⟩) (y := ⟨b⟩) φ),
    (nonempty_iso_iff_equivalent (B := HomBicategory C b b)).1 (h (x := ⟨b⟩) (y := ⟨a⟩) φ.symm)⟩

variable {a b c d : C.tricategory.Obj} {D E : C.tricategory.Hom a b} {F G : C.tricategory.Hom b c}

/-- A 1-morphism, in the homotopy 2-category. -/
abbrev one (D : C.tricategory.Hom a b) : (⟨a⟩ : HomotopyTwoCategory C) ⟶ ⟨b⟩ := ⟨D⟩

/-- A 2-morphism, in the homotopy 2-category. -/
abbrev two (h : D ⟶ E) : one D ⟶ one E := homMk h

/-- **Two 2-morphisms agree in the homotopy 2-category when they are isomorphic.** -/
theorem two_eq_iff {h k : D ⟶ E} : two h = two k ↔ Nonempty (h ≅ k) :=
  homMk_eq_iff

/-- **The homotopy 2-category has the composites of the tricategory.** -/
theorem one_comp (h : D ⟶ E) (k : F ⟶ G) :
    one D ≫ one F = one (compObj C.tricategory.comp D F) ∧
      two h ▷ one F ≫ one E ◁ two k = two (compHom C.tricategory.comp h k) :=
  ⟨rfl, rfl⟩

/-- **The homotopy 2-category has the associator and the unitors of the tricategory.** -/
theorem associator_eq (H : C.tricategory.Hom c d) :
    (α_ (one D) (one F) (one H)).hom = two (assocApp C.tricategory.associator D F H) ∧
      (λ_ (one D)).hom = two (lApp C.tricategory.leftUnitor D) ∧
        (ρ_ (one D)).hom = two (rApp C.tricategory.rightUnitor D) :=
  ⟨rfl, rfl, rfl⟩

end Homotopy

end StatementNotions.DicategoryTricategorySanity

/-! ### Charges and integers, in full -/

namespace Supplements.DicategoryTricategorySanity

open CategoryTheory Bicategory AlgebraicTricategory StatementNotions HomBicategory

section Charges

open Charges

/-- The tricategory of charges. -/
abbrev charges : AlgebraicTricategory := Charges.dicategory.tricategory

/-- The only object. -/
abbrev chargePoint : charges.Obj := base

/-- The only 1-morphism. -/
abbrev chargeLoop : charges.Hom chargePoint chargePoint := loop

/-- A charge as a 2-morphism. -/
abbrev charge (n : ℕ) : chargeLoop ⟶ chargeLoop := ofCharge n

/-- **The 2-morphisms are the natural numbers**, and both compositions add them. -/
theorem charge_bijective : Function.Bijective charge ∧ ∀ m n : ℕ,
    charge m ≫ charge n = charge (m + n) ∧
      compHom charges.comp (charge m) (charge n) = charge (m + n) :=
  ⟨⟨fun _ _ h => congrArg (fun f : loop ⟶ loop => f.1.val) h, fun f => ⟨f.1.val, rfl⟩⟩,
    fun _ _ => ⟨rfl, rfl⟩⟩

/-- **The 3-morphisms from a number to itself are the integers**, composed by addition. -/
theorem number_bijective (n : ℕ) : Function.Bijective (number : (charge n ⟶ charge n) → ℤ) ∧
    ∀ α β : charge n ⟶ charge n, number (α ≫ β) = number α + number β :=
  ⟨⟨fun _ _ => number_ext, fun k => ⟨⟨⟨k, rfl⟩, FieldTheoryResults.BraidedDicategory.isEqToHom_point _,
    FieldTheoryResults.BraidedDicategory.isEqToHom_point _⟩, rfl⟩⟩, fun _ _ => rfl⟩

/-- **The associator and the unitors are natural by zero**, whatever 2-morphisms their components
are. -/
theorem number_naturality (m n k : ℕ) :
    number (assocNat charges.associator (charge m) (charge n) (charge k)).hom = 0 ∧
      number (lNat charges.leftUnitor (charge m)).hom = 0 ∧
        number (rNat charges.rightUnitor (charge m)).hom = 0 := by
  refine ⟨?_, rfl, rfl⟩
  let p := (assocTight loop loop loop).arrow
  have hp : p.inv.number + p.hom.number = 0 := congrArg Charge.Hom.number p.inv_hom_id
  change 0 + p.inv.number + (0 + (p.hom.number + 0)) = 0
  rw [zero_add, zero_add, add_zero, hp]

end Charges

section Integers

open IntegerCells StatementNotions.DicategoryTricategorySanity

/-- The only object of the tricategory of integers. -/
abbrev integerPoint : integers.Obj := base

/-- Its only 1-morphism. -/
abbrev integerLoop : integers.Hom integerPoint integerPoint := loop

/-- **For integers there is one 2-morphism, and its 3-morphisms are the integers**, composed by
addition. -/
theorem integer_bijective : Subsingleton (integerLoop ⟶ integerLoop) ∧
    ∀ f : integerLoop ⟶ integerLoop, Function.Bijective (integer : (f ⟶ f) → ℤ) ∧
      ∀ α β : f ⟶ f, integer (α ≫ β) = integer α + integer β :=
  ⟨⟨fun _ _ => Subtype.ext rfl⟩, fun f => ⟨⟨fun _ _ => integer_ext,
    fun k => ⟨(automorphism k f).hom, rfl⟩⟩, fun _ _ => rfl⟩⟩

end Integers

end Supplements.DicategoryTricategorySanity

/-! ### Arrows of a monoidal category -/

namespace ComplementaryLemmas.DicategoryTricategorySanity

open CategoryTheory Bicategory MonoidalCategory AlgebraicTricategory FieldTheoryResults StatementNotions
  HomBicategory
open FurtherNotions.ArrowDicategory (Cell)

variable (M : Type) [Category.{0} M] [MonoidalCategory M]

/-- The tricategory of the arrows of a monoidal category. -/
abbrev arrows : AlgebraicTricategory := (FurtherNotions.ArrowDicategory.dicategory M).tricategory

/-- Its only object. -/
abbrev arrowPoint : (arrows M).Obj := (⟨⟨⟩⟩ : Discrete PUnit)

variable {M}

/-- An object of the monoidal category as a 1-morphism. -/
def object (a : M) : (arrows M).Hom (arrowPoint M) (arrowPoint M) := ⟨(⟨a⟩ : Core M), rfl, rfl⟩

/-- An arrow of the monoidal category as a 2-morphism. -/
def arrow {a b : M} (f : a ⟶ b) : object a ⟶ object b := ⟨(⟨⟨a⟩, ⟨b⟩, f⟩ : Cell M), rfl, rfl⟩

/-- **The 1-morphisms are the objects of the monoidal category**, composed by the tensor product. -/
theorem object_bijective : Function.Bijective (object (M := M)) ∧ ∀ a b : M,
    compObj (arrows M).comp (object a) (object b) = object (a ⊗ b) :=
  ⟨⟨fun _ _ h => congrArg (fun D => (D.1 : Core M).of) h, fun D => ⟨(D.1 : Core M).of, rfl⟩⟩,
    fun _ _ => rfl⟩

/-- **The 2-morphisms are its arrows**, from their sources to their targets. -/
theorem arrow_bijective (a b : M) : Function.Bijective (arrow (a := a) (b := b)) := by
  refine ⟨fun f g h => eq_of_heq (Comma.mk.inj (congrArg Subtype.val h)).2.2, ?_⟩
  rintro ⟨⟨l, r, f⟩, hl, hr⟩
  obtain rfl : l = ⟨a⟩ := hl
  obtain rfl : r = ⟨b⟩ := hr
  exact ⟨f, rfl⟩

/-- **They are composed as in the category, and side by side by the tensor product.** -/
theorem arrow_comp {a b c a' b' : M} (f : a ⟶ b) (g : b ⟶ c) (h : a' ⟶ b') :
    arrow f ≫ arrow g = arrow (f ≫ g) ∧ compHom (arrows M).comp (arrow f) (arrow h) =
      arrow (f ⊗ₘ h) := by
  have key {a b c : M} (f : a ⟶ b) (g : b ⟶ c) : arrow f ≫ arrow g = arrow (f ≫ g) :=
    Subtype.ext (congrArg (fun g => (⟨⟨a⟩, ⟨c⟩, f ≫ g⟩ : Cell M)) (Category.id_comp g))
  exact ⟨key f g, (key (f ▷ a') (b ◁ h)).trans (congrArg arrow (tensorHom_def f h).symm)⟩

/-- **There are no 3-morphisms but identities.** -/
theorem nonempty_hom_iff {a b : M} (f g : a ⟶ b) : Nonempty (arrow f ⟶ arrow g) ↔ f = g := by
  refine ⟨fun ⟨x, ⟨_, hl⟩, ⟨_, hr⟩⟩ => ?_, fun h => h ▸ ⟨𝟙 _⟩⟩
  have hl : x.left = 𝟙 (⟨a⟩ : Core M) := hl
  have hr : x.right = 𝟙 (⟨b⟩ : Core M) := hr
  have w : x.left.iso.hom ≫ g = f ≫ x.right.iso.hom := x.w
  rw [hl, hr] at w
  exact (Category.comp_id f).symm.trans (w.symm.trans (Category.id_comp g))

/-- **The associator and the unitors are those of the monoidal category.** -/
theorem associator_arrows (a b c : M) :
    assocApp (arrows M).associator (object a) (object b) (object c) = arrow (α_ a b c).hom ∧
      lApp (arrows M).leftUnitor (object a) = arrow (λ_ a).hom ∧
        rApp (arrows M).rightUnitor (object a) = arrow (ρ_ a).hom :=
  ⟨Subtype.ext (Supplements.TricategoryAssociatorSanity.app_arrows a b c), rfl, rfl⟩

end ComplementaryLemmas.DicategoryTricategorySanity

end
