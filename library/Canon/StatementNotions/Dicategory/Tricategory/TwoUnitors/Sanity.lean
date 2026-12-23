/-
Tests for the 2-unitors of tricategories and for those of a dicategory object.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict
import Canon.CategoryTheory.Tricategory.Gray
import Canon.Lemmas.Bicategory.ChaoticHomData
import Canon.Lemmas.Bicategory.OrdDeloop
import Canon.Lemmas.StatementNotions.Dicategory.Brackets
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.IntegerScalars
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.UnitSystem
import Canon.Lemmas.StatementNotions.Tricategory.ConstantUnit
import Canon.Lemmas.StatementNotions.Tricategory.NumberCells
import Canon.StatementNotions.Dicategory.Tricategory.Associator.Sanity
import Canon.StatementNotions.Dicategory.Tricategory.TwoUnitors

/-!
# Tests for 2-unitors

A tricategory has 2-unitors for its associators and its unitors. With one object, the notion is that
of monoidal bicategories, and those of Gray monoids are identities. Words show the composites
between which the 2-unitors go. Numbers as associators and unitors have them if and only if three
equations hold. Over a preordered monoid, the families of 3-morphisms that satisfy the laws of
modifications are those that are invariant under the order.

The 2-unitors of a dicategory object satisfy the unit axioms of a tricategory and depend on no
choice of companions. Among bracketed expressions they remove an identity before, between and after
two expressions. Where 3-morphisms are integers, all three are the integer of the associator. Over a
braided monoidal category they are the canonical isomorphisms.
-/

noncomputable section

namespace StatementNotions.TricategoryTwoUnitorsSanity

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory HomBicategory
open scoped CategoryTheory.Prod

universe w v u u₀

/-! ### Tricategories -/

/-- **The inverses of the unit modifications of a tricategory are 2-unitors.** -/
theorem exists_eq_symm (T : AlgebraicTricategory.{w, v, u, u₀}) :
    ∃ ν : TricategoryTwoUnitors T.associator T.leftUnitor T.rightUnitor,
      ∀ {a b c : T.Obj} (f : T.Hom a b) (g : T.Hom b c), ν.left f g = (T.leftUnit f g).symm ∧
        ν.middle f g = (T.middleUnit f g).symm ∧ ν.right f g = (T.rightUnit f g).symm :=
  ⟨⟨fun f g => (T.leftUnit f g).symm, fun f g => Commutes.symm (T.leftUnit_naturality f g),
    fun f g => (T.middleUnit f g).symm, fun f g => Commutes.symm (T.middleUnit_naturality f g),
    fun f g => (T.rightUnit f g).symm, fun f g => Commutes.symm (T.rightUnit_naturality f g)⟩,
    fun _ _ => ⟨rfl, rfl, rfl⟩⟩

/-- **Tricategory data with identities given as objects have the same 2-unitors.** -/
def equivData (S : TricategoryData.{w, v, u, u₀}) :
    TricategoryTwoUnitors S.associator S.leftUnitorPt S.rightUnitorPt ≃ S.TwoUnitors where
  toFun ν := ⟨fun f g => (ν.left f g).symm, fun f g => Commutes.symm (ν.left_naturality f g),
    fun f g => (ν.middle f g).symm, fun f g => Commutes.symm (ν.middle_naturality f g),
    fun f g => (ν.right f g).symm, fun f g => Commutes.symm (ν.right_naturality f g)⟩
  invFun ν := ⟨fun f g => (ν.leftApp f g).symm, fun f g => Commutes.symm (ν.left_naturality f g),
    fun f g => (ν.middleApp f g).symm, fun f g => Commutes.symm (ν.middle_naturality f g),
    fun f g => (ν.rightApp f g).symm, fun f g => Commutes.symm (ν.right_naturality f g)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Monoidal bicategories -/

section Monoidal

open Bicategory

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} (U : TensorUnit S)

/-- The 2-unitors of a tensor product with a unit, as the composition and the identity of
1-morphisms of one object. -/
abbrev Monoidal : Type max u w :=
  TricategoryTwoUnitors (Obj := PUnit.{1}) (Hom := fun _ _ => M) (comp := fun _ _ _ => S.tensor)
    (id := fun _ => .constPt U.unit) (fun _ _ _ _ => S.associator)
      (fun _ _ => constantLeft U.leftUnitor) fun _ _ => constantRight U.rightUnitor

/-- **With one object, the 2-unitors are those of a monoidal bicategory.** -/
def equivMonoidal : Monoidal U ≃ TwoUnitors U where
  toFun ν := ⟨ν.left (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩), ν.left_naturality,
    ν.middle (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩), ν.middle_naturality,
    ν.right (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩), ν.right_naturality⟩
  invFun ν := ⟨ν.lambda, ν.lambda_naturality, ν.mu, ν.mu_naturality, ν.rho, ν.rho_naturality⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **They have the same components.** -/
theorem equivMonoidal_apply (ν : Monoidal U) (A B : M) :
    (equivMonoidal U ν).lambda A B = ν.left (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) A B ∧
      (equivMonoidal U ν).mu A B = ν.middle (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) A B ∧
        (equivMonoidal U ν).rho A B = ν.right (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) A B :=
  ⟨rfl, rfl, rfl⟩

variable {U} in
/-- **The 2-unitors of a Gray monoid are identities.** -/
theorem eq_eqToIso [Strict M] {π : Pentagonator S} {ν : Monoidal U}
    (h : IsGrayMonoid S π (equivMonoidal U ν)) (A B : M) :
    (∃ e, ν.left (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) A B = eqToIso e) ∧
      (∃ e, ν.middle (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) A B = eqToIso e) ∧
        ∃ e, ν.right (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) A B = eqToIso e :=
  have inv {x y : M} {f g : x ⟶ y} (i : f ≅ g) : (∃ e, i.symm = eqToIso e) → ∃ e, i = eqToIso e :=
    fun ⟨e, he⟩ => ⟨e.symm, congrArg Iso.symm he⟩
  ⟨inv _ (h.leftApp A B), inv _ (h.middleApp A B), inv _ (h.rightApp A B)⟩

end Monoidal

/-! ### Words -/

section Words

open Bicategory ChaoticSymmetric

/-- Words in letters with a mark `T` for the tensor product and letters `a`, `l`, `r` for the
associator and the unitors. -/
abbrev words : TensorUnit (assoc (fun u v : FreeMonoid Letter => u * .of .T * v) (.of .a)) :=
  ⟨MonoidalSingleObj.star _, equiv _ _ (fun _ => cell (.of .l)) (fun _ => cell 1),
    equiv _ _ (fun _ => cell (.of .r)) (fun _ => cell 1)⟩

/-- The words of the two composites between which an isomorphism goes. -/
def ends {A B : MonoidalSingleObj (ChaoticMonoid (FreeMonoid Letter))} {f g : A ⟶ B} (_ : f ≅ g) :
    List Letter × List Letter :=
  ((elt f).toList, (elt g).toList)

variable (ν : Monoidal words) (A B : MonoidalSingleObj (ChaoticMonoid (FreeMonoid Letter)))

/-- **The left 2-unitor goes from a left unitor beside an identity to the associator and a left
unitor.** -/
theorem ends_left : ends (ν.left (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) A B) = ([.l, .T], [.a, .l]) := rfl

/-- **The middle 2-unitor goes from a right unitor to the associator and a left unitor**, both
beside an identity. -/
theorem ends_middle : ends (ν.middle (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) A B) =
    ([.r, .T], [.a, .T, .l]) := rfl

/-- **The right 2-unitor goes from a right unitor to the associator and a right unitor beside an
identity.** -/
theorem ends_right : ends (ν.right (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) A B) = ([.r], [.a, .T, .r]) := rfl

end Words

/-! ### Numbers -/

section Numbers

open ComplementaryLemmas

variable {H : Type w} [CommGroup H] [PartialOrder H] [IsOrderedMonoid H] {O : Type u}

/-- **Not all associators and unitors have 2-unitors.** In an ordered group, all numbers are
associators or unitors, and isomorphic 1-morphisms are equal numbers. The left, the middle and the
right 2-unitor each give an equation. -/
theorem nonempty_iff_mul_eq {α : O → O → O → O → H} {l r : O → O → H} :
    Nonempty (TricategoryTwoUnitors (NumberCells.associator α) (NumberCells.leftUnitor l)
      (NumberCells.rightUnitor r)) ↔ ∀ a b c, l a b = α a a b c * l a c ∧
        r a b = α a b b c * l b c ∧ r a c = α a b c c * r b c := by
  constructor
  · rintro ⟨p⟩ a b c
    have h₁ : l a b * 1 = α a a b c * l a c :=
      NumberCells.eq_of_iso (p.left (a := a) (b := b) (c := c) ⟨⟩ ⟨⟩)
    have h₂ : r a b * 1 = α a b b c * (1 * l b c) :=
      NumberCells.eq_of_iso (p.middle (a := a) (b := b) (c := c) ⟨⟩ ⟨⟩)
    have h₃ : r a c = α a b c c * (1 * r b c) :=
      NumberCells.eq_of_iso (p.right (a := a) (b := b) (c := c) ⟨⟩ ⟨⟩)
    exact ⟨by simpa using h₁, by simpa using h₂, by simpa using h₃⟩
  · intro h
    refine ⟨⟨fun {a b c} _ _ => NumberCells.isoOfEq (?_ : l a b * 1 = α a a b c * l a c),
      fun _ _ => Subsingleton.elim _ _,
      fun {a b c} _ _ => NumberCells.isoOfEq (?_ : r a b * 1 = α a b b c * (1 * l b c)),
      fun _ _ => Subsingleton.elim _ _,
      fun {a b c} _ _ => NumberCells.isoOfEq (?_ : r a c = α a b c c * (1 * r b c)),
      fun _ _ => Subsingleton.elim _ _⟩⟩
    · simpa using (h a b c).1
    · simpa using (h a b c).2.1
    · simpa using (h a b c).2.2

end Numbers

/-! ### The laws of modifications -/

section Ordered

open Bicategory OrdDeloop

variable {G : Type u} {A : Type w} [AddMonoid G] [Preorder G] [AddLeftMono G] [AddRightMono G]
  [AddCommGroup A]

/-- **Where 2-morphisms are inequalities, the inverses of 2-unitors are invariant families.** -/
theorem exists_val_iff (l m r : G → G → A) :
    (∃ ν : Monoidal (tensorUnit G A), ∀ a b,
        val A (ν.left (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) a b).inv = l a.pt b.pt ∧
          val A (ν.middle (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) a b).inv = m a.pt b.pt ∧
            val A (ν.right (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) a b).inv = r a.pt b.pt) ↔
      ∀ {a a' b b' : G}, a ≤ a' → b ≤ b' →
        l a' b' = l a b ∧ m a' b' = m a b ∧ r a' b' = r a b := by
  refine ⟨?_, fun h => ⟨(equivMonoidal _).symm (twoUnitors A l m r (fun i j => (h i j).1)
    (fun i j => (h i j).2.1) fun i j => (h i j).2.2), fun _ _ => ⟨rfl, rfl, rfl⟩⟩⟩
  rintro ⟨ν, h⟩ a a' b b' ha hb
  rw [← (h ⟨a⟩ ⟨b⟩).1, ← (h ⟨a⟩ ⟨b⟩).2.1, ← (h ⟨a⟩ ⟨b⟩).2.2, ← (h ⟨a'⟩ ⟨b'⟩).1,
    ← (h ⟨a'⟩ ⟨b'⟩).2.1, ← (h ⟨a'⟩ ⟨b'⟩).2.2]
  exact ⟨val_leftApp_hom_of_le (equivMonoidal _ ν) ha hb,
    val_middleApp_hom_of_le (equivMonoidal _ ν) ha hb,
    val_rightApp_hom_of_le (equivMonoidal _ ν) ha hb⟩

end Ordered

/-! ### Dicategory objects -/

/-- **The inverses of the 2-unitors satisfy the unit axioms of a tricategory.** -/
theorem unitPrisms {K : ConcreteTwoCategory.{u, v}} (C : Dicategory K) :
    AlgebraicTricategory.UnitPrisms (comp := composition C) (id := identity C)
      (associator := HomBicategory.associator C) (leftUnitor := HomBicategory.leftUnitor C)
        (rightUnitor := HomBicategory.rightUnitor C) (pentagonator C).app
          (fun D F => ((twoUnitors C).middle D F).symm) (fun D F => ((twoUnitors C).left D F).symm)
            fun D F => ((twoUnitors C).right D F).symm :=
  HomBicategory.unitPrisms

/-! ### Other companions -/

section Companions

open Bicategory

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c : ZeroCell C}

section

variable {D E F : HomBicategory C a b} {k : D ⟶ F} {l : E ⟶ F} {φ : Tight D E} {f : D ⟶ E}
  (q : Companionship φ f) (p : k.1 ≅ l.1) (h : IsOver φ.1.hom (𝟙 F.1) p.hom)

/-- The 3-morphism of an isomorphism of 2-cells, with any companion. -/
def side : k ≅ f ≫ l :=
  (λ_ k).symm ≪≫ ofCellIso (f := 𝟙 D ≫ k) (g := f ≫ l) (C.mapV q.1 p (q.2.composable h))
    (q.2.stack h)

/-- The isomorphism between the chosen companion and another one. -/
abbrev change : φ.companion ≅ f := (Companionship.companion φ).compare q rfl

/-- The chosen companion may be replaced by another one. -/
theorem sideCell_change : sideCell φ p h ≪≫ whiskerRightIso (change q) l = side q p h := by
  refine Iso.ext (Subtype.ext ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  exact stack_comp (φ.isOver_arrow.composable h)
    ((isOver_val (change q).hom).composable (isOver_id l)) (q.2.composable h)
      (Iso.hom_inv_id_assoc φ.arrow q.1.hom) (Category.comp_id _)

/-- It may be replaced above an isomorphism. -/
theorem sideCell_trans_change {l' : E ⟶ F} (i : l ≅ l') :
    (sideCell φ p h ≪≫ whiskerLeftIso _ i) ≪≫ whiskerRightIso (change q) l' =
      side q p h ≪≫ whiskerLeftIso _ i := by
  rw [← sideCell_change]
  ext
  simp [whisker_exchange]

end

variable (D : HomBicategory C a b) (F : HomBicategory C b c)

/-- **Another companion in place of the associator gives the same left 2-unitor.** -/
theorem left_change {f : hcomp (hcomp (idOne C a) D) F ⟶ hcomp (idOne C a) (hcomp D F)}
    (q : Companionship (assocTight (idOne C a) D F) f) :
    (twoUnitors C).left D F ≪≫ whiskerRightIso (change q) _ =
      besideId (leftOne D) F ≪≫ side q (idExpandL D F) (isOver_idExpandL D F) :=
  (Iso.trans_assoc _ _ _).trans (congrArg (_ ≪≫ ·) (sideCell_change q _ _))

/-- **It gives the same middle 2-unitor.** -/
theorem middle_change {f : hcomp (hcomp D (idOne C b)) F ⟶ hcomp D (hcomp (idOne C b) F)}
    (q : Companionship (assocTight D (idOne C b) F) f) :
    (twoUnitors C).middle D F ≪≫ whiskerRightIso (change q) _ =
      besideId (rightOne D) F ≪≫ side q (flip D F) (isOver_flip D F) ≪≫
        whiskerLeftIso _ (idBeside D (leftOne F)).symm :=
  (Iso.trans_assoc _ _ _).trans (congrArg (_ ≪≫ ·) (sideCell_trans_change q _ _ _))

/-- **It gives the same right 2-unitor.** -/
theorem right_change {f : hcomp (hcomp D F) (idOne C c) ⟶ hcomp D (hcomp F (idOne C c))}
    (q : Companionship (assocTight D F (idOne C c)) f) :
    (twoUnitors C).right D F ≪≫ whiskerRightIso (change q) _ =
      side q (idExpandR D F) (isOver_idExpandR D F) ≪≫
        whiskerLeftIso _ (idBeside D (rightOne F)).symm :=
  sideCell_trans_change q _ _ _

end Companions

/-! ### Bracketed expressions -/

section Brackets

open Brackets

variable (a : ZeroCell Brackets.dicategory) (x y : Expression)

/-- **The left 2-unitor removes an identity before two expressions.** -/
theorem corners_left : corners ((twoUnitors Brackets.dicategory).left (ofExpression a a x)
    (ofExpression a a y)) = (.comp (.comp .identity x) y, .comp x y) := corners_eq _

/-- **The middle 2-unitor removes an identity between two expressions.** -/
theorem corners_middle : corners ((twoUnitors Brackets.dicategory).middle (ofExpression a a x)
    (ofExpression a a y)) = (.comp (.comp x .identity) y, .comp x y) := corners_eq _

/-- **The right 2-unitor removes an identity after two expressions.** -/
theorem corners_right : corners ((twoUnitors Brackets.dicategory).right (ofExpression a a x)
    (ofExpression a a y)) = (.comp (.comp x y) .identity, .comp x y) := corners_eq _

end Brackets

/-! ### Integers -/

section Integers

open IntegerCells

/-- **The left 2-unitor is the associator and nothing else.** Where 3-morphisms are integers, it is
the integer of the associator. -/
theorem integer_left :
    integer ((twoUnitors IntegerCells.dicategory).left loop loop).hom = shift := by
  change 0 + (0 + (shift + 0)) = _
  ring

/-- **So is the middle 2-unitor.** -/
theorem integer_middle :
    integer ((twoUnitors IntegerCells.dicategory).middle loop loop).hom = shift := by
  change 0 + (0 + (shift + 0) + (0 + 0)) = _
  ring

/-- **So is the right 2-unitor.** -/
theorem integer_right :
    integer ((twoUnitors IntegerCells.dicategory).right loop loop).hom = shift := by
  change 0 + (shift + 0) + (0 + 0) = _
  ring

end Integers

/-! ### Braided monoidal categories -/

section Braided

open MonoidalCategory hiding tensor
open FieldTheoryResults.Dicategory.Sanity CompositionSanity
open TricategoryAssociatorSanity (component arrow)

variable (M : Type) [Category.{0} M] [MonoidalCategory M] [BraidedCategory M]

/-- **The left 2-unitor is the isomorphism of the unit with the associator.** -/
theorem hom_left : ((twoUnitors (braidedDicategory M)).left (loop M) (loop M)).hom.1 =
    (arrow M).hom ▷ 𝟙_ M := by
  change ((𝟙 _ ⊗ₘ (𝟙 (𝟙_ M) ≫ 𝟙 _ ≫ 𝟙 _)) ≫ 𝟙 _ ≫ (ρ_ (𝟙_ M)).hom ≫ 𝟙 _) ≫
    ((𝟙 _ ≫ (λ_ (𝟙_ M)).inv) ≫ 𝟙 _) ≫ ((arrow M).hom ⊗ₘ 𝟙 (𝟙_ M)) = _
  simp only [MonoidalCategory.tensorHom_def, id_whiskerRight, whiskerLeft_id, Category.id_comp,
    Category.comp_id, unitors_inv_equal, Iso.hom_inv_id_assoc]

/-- **So is the middle 2-unitor**, beside a canonical isomorphism. -/
theorem hom_middle : ((twoUnitors (braidedDicategory M)).middle (loop M) (loop M)).hom.1 =
    (arrow M).hom ⊗ₘ (λ_ (𝟙_ M)).inv := by
  change ((𝟙 _ ⊗ₘ (𝟙 (𝟙_ M) ≫ 𝟙 _ ≫ 𝟙 _)) ≫ 𝟙 _ ≫ (ρ_ (𝟙_ M)).hom ≫ 𝟙 _) ≫
    (((𝟙 _ ≫ (λ_ (𝟙_ M)).inv) ≫ 𝟙 _) ≫ ((arrow M).hom ⊗ₘ 𝟙 (𝟙_ M))) ≫ (𝟙 (component M) ⊗ₘ
      (((𝟙 _ ≫ (λ_ (𝟙_ M)).inv) ≫ 𝟙 _) ≫ ((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ⊗ₘ 𝟙 (𝟙_ M)))) = _
  simp only [MonoidalCategory.tensorHom_def, id_whiskerRight, whiskerLeft_id, Category.id_comp,
    Category.comp_id, Category.assoc, unitors_inv_equal, Iso.hom_inv_id_assoc]

/-- **So is the right 2-unitor**, after and beside canonical isomorphisms. -/
theorem hom_right : ((twoUnitors (braidedDicategory M)).right (loop M) (loop M)).hom.1 =
    (λ_ (𝟙_ M)).inv ≫ ((arrow M).hom ⊗ₘ (λ_ (𝟙_ M)).inv) := by
  change (((𝟙 _ ≫ (λ_ (𝟙_ M)).inv) ≫ 𝟙 _) ≫ ((arrow M).hom ⊗ₘ 𝟙 (𝟙_ M))) ≫ (𝟙 (component M) ⊗ₘ
    (((𝟙 _ ≫ (λ_ (𝟙_ M)).inv) ≫ 𝟙 _) ≫ ((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ⊗ₘ 𝟙 (𝟙_ M)))) = _
  simp only [MonoidalCategory.tensorHom_def, id_whiskerRight, whiskerLeft_id, Category.id_comp,
    Category.comp_id, Category.assoc, unitors_inv_equal]

end Braided

end StatementNotions.TricategoryTwoUnitorsSanity

end
