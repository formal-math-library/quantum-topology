/-
Tests for the pentagonators of tricategories and for the one of a dicategory object.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict
import Canon.CategoryTheory.Tricategory.Gray
import Canon.Lemmas.Bicategory.ChaoticHomData
import Canon.Lemmas.Bicategory.OrdDeloop
import Canon.Lemmas.StatementNotions.Dicategory.Brackets
import Canon.Lemmas.StatementNotions.Dicategory.Lengths
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.IntegerScalars
import Canon.Lemmas.StatementNotions.Tricategory.NumberCells
import Canon.StatementNotions.Dicategory.Tricategory.Associator.Sanity
import Canon.StatementNotions.Dicategory.Tricategory.Pentagonator

/-!
# Tests for pentagonators

The pentagonator of a tricategory is one for its associators. With one object, the notion is that of
monoidal bicategories, and the one of a Gray monoid is the identity. Every pentagonator goes from a
composite of three associators to a composite of two, as words show. Numbers as associators have one
if and only if they form a 3-cocycle. Over a preordered monoid, the families of 3-morphisms that
satisfy the law of a modification are those that are invariant under the order.

The pentagonator of a dicategory object satisfies the axiom of a tricategory on composites of five
and depends on no choice of companions. Among bracketed expressions it moves all brackets from the
left to the right, and it goes from a longer composite to a shorter one, as the lengths of 2-cells
show. Where 3-morphisms are integers, it is two associators minus three. Over a braided monoidal
category it is the canonical isomorphism.
-/

noncomputable section

namespace StatementNotions.TricategoryPentagonatorSanity

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory HomBicategory
open CategoryTheory.Bicategory hiding pasteNat idNat
open scoped CategoryTheory.Prod

universe w v u u₀

/-! ### Tricategories -/

/-- **The pentagonator of a tricategory is a pentagonator for its associator.** -/
theorem exists_app_eq (T : AlgebraicTricategory.{w, v, u, u₀}) :
    ∃ p : TricategoryPentagonator T.associator, @p.app = @T.pentagonator :=
  ⟨⟨T.pentagonator, T.pentagonator_naturality⟩, rfl⟩

/-- **Tricategory data with identities given as objects have the same pentagonators.** -/
def equivData (S : TricategoryData.{w, v, u, u₀}) :
    TricategoryPentagonator S.associator ≃ S.Pentagonator where
  toFun p := ⟨p.app, p.naturality⟩
  invFun p := ⟨p.app, p.naturality⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Monoidal bicategories -/

section Monoidal

variable {M : Type u} [Bicategory.{w, v} M] (S : TensorAssociator M)

/-- The pentagonators of a tensor product with an associator, as the composition of 1-morphisms of
one object. -/
abbrev Monoidal : Type max u w :=
  TricategoryPentagonator (Obj := PUnit.{1}) (Hom := fun _ _ => M) (comp := fun _ _ _ => S.tensor)
    fun _ _ _ _ => S.associator

variable {S} in
/-- The component of such a pentagonator. -/
abbrev component (p : Monoidal S) (A B C D : M) :=
  p.app (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) (d := ⟨⟩) (e := ⟨⟩) A B C D

/-- **With one object, the pentagonators are those of a monoidal bicategory.** -/
def equivMonoidal : Monoidal S ≃ Bicategory.Pentagonator S where
  toFun p := ⟨component p, p.naturality⟩
  invFun p := ⟨p.app, p.naturality⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {S} in
/-- **The pentagonator of a Gray monoid is the identity.** -/
theorem eq_eqToIso [Strict M] {p : Monoidal S} {U : TensorUnit S} {ν : TwoUnitors U}
    (h : IsGrayMonoid S (equivMonoidal S p) ν) (A B C D : M) :
    ∃ e, component p A B C D = eqToIso e :=
  h.pentagonator A B C D

end Monoidal

/-! ### Words -/

section Words

open ChaoticSymmetric

/-- Words in letters with a mark `T` for the tensor product and a letter `a` for the associator. -/
abbrev words : TensorAssociator (MonoidalSingleObj (ChaoticMonoid (FreeMonoid Letter))) :=
  assoc (fun u v => u * .of .T * v) (.of .a)

/-- The words of the two composites between which an isomorphism goes. -/
def ends {A B : MonoidalSingleObj (ChaoticMonoid (FreeMonoid Letter))} {f g : A ⟶ B} (_ : f ≅ g) :
    List Letter × List Letter :=
  ((elt f).toList, (elt g).toList)

/-- **A pentagonator goes from three associators to two.** The first and the last of the three stand
beside an identity. -/
theorem ends_app (p : Monoidal words)
    (A B C D : MonoidalSingleObj (ChaoticMonoid (FreeMonoid Letter))) :
    ends (component p A B C D) = ([.a, .T, .a, .T, .a], [.a, .a]) := rfl

end Words

/-! ### Numbers -/

section Numbers

open ComplementaryLemmas

variable {H : Type w} [CommGroup H] [PartialOrder H] [IsOrderedMonoid H] {O : Type u}

/-- **Not all associators have a pentagonator.** In an ordered group, all numbers are associators
and isomorphic 1-morphisms are equal numbers. For numbers `α a b c d`, given for all objects `a`,
`b`, `c`, `d` of a set, there is a pentagonator if and only if they form a 3-cocycle. -/
theorem nonempty_iff_cocycle {α : O → O → O → O → H} :
    Nonempty (TricategoryPentagonator (NumberCells.associator α)) ↔
      ∀ a b c d e, α a b c d * (α a b d e * α b c d e) = α a c d e * α a b c e := by
  constructor
  · rintro ⟨p⟩ a b c d e
    have h : α a b c d * 1 * (α a b d e * (1 * α b c d e)) = α a c d e * α a b c e :=
      NumberCells.eq_of_iso (p.app (a := a) (b := b) (c := c) (d := d) (e := e) ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩)
    simpa using h
  · intro h
    refine ⟨⟨fun {a b c d e} _ _ _ _ => NumberCells.isoOfEq ?_, fun _ _ _ _ =>
      Subsingleton.elim _ _⟩⟩
    show α a b c d * 1 * (α a b d e * (1 * α b c d e)) = α a c d e * α a b c e
    simpa using h a b c d e

end Numbers

/-! ### The law of a modification -/

section Ordered

open OrdDeloop

variable {G : Type u} {A : Type w} [AddMonoid G] [Preorder G] [AddLeftMono G] [AddRightMono G]
  [AddCommGroup A]

/-- **Where 2-morphisms are inequalities, a pentagonator is an invariant family.** -/
theorem exists_val_iff (f : G → G → G → G → A) :
    (∃ p : Monoidal (tensorAssociator G A),
        ∀ a b c d, val A (component p a b c d).hom = f a.pt b.pt c.pt d.pt) ↔
      ∀ {a a' b b' c c' d d' : G}, a ≤ a' → b ≤ b' → c ≤ c' → d ≤ d' →
        f a' b' c' d' = f a b c d := by
  refine ⟨?_, fun h => ⟨(equivMonoidal _).symm (pentagonator A f h), fun _ _ _ _ => rfl⟩⟩
  rintro ⟨p, hp⟩ a a' b b' c c' d d' ha hb hc hd
  rw [← hp ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩, ← hp ⟨a'⟩ ⟨b'⟩ ⟨c'⟩ ⟨d'⟩]
  exact val_pentagonator_app_hom_of_le (equivMonoidal _ p) ha hb hc hd

end Ordered

/-! ### Dicategory objects -/

/-- **The pentagonator satisfies the axiom of a tricategory on composites of five.** -/
theorem associahedron {K : ConcreteTwoCategory.{u, v}} (C : Dicategory K) :
    AlgebraicTricategory.Associahedron (comp := composition C)
      (associator := HomBicategory.associator C) (pentagonator C).app :=
  HomBicategory.associahedron C

/-! ### Other companions -/

section Companions

open Companionship

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c d e : ZeroCell C}

section

variable {D E : HomBicategory C a b} {φ : Tight D E} {f f' : D ⟶ E} {F G : HomBicategory C b c}
  {h h' : F ⟶ G}

/-- Every companion is marked. -/
@[reducible]
def marked (q : Companionship φ f) : (companions C a b).Marked f :=
  ⟨φ, q.compare (companion φ) rfl⟩

/-- Every companion, as a marked 2-morphism. -/
theorem eq_markedArrow (q : Companionship φ f) : q.1.hom = (markedArrow f (mf := marked q)).1 :=
  (Iso.hom_inv_id_assoc φ.arrow q.1.hom).symm

/-- Isomorphisms side by side. -/
abbrev besides (i : f ≅ f') (j : h ≅ h') : beside f h ≅ beside f' h' :=
  AlgebraicTricategory.compHomIso (composition C) i j

end

variable {A : HomBicategory C a b} {B : HomBicategory C b c} {D : HomBicategory C c d}
  {E : HomBicategory C d e} {f : hcomp (hcomp A B) D ⟶ hcomp A (hcomp B D)}
  {f₁ : hcomp (hcomp A (hcomp B D)) E ⟶ hcomp A (hcomp (hcomp B D) E)}
  {f₂ : hcomp (hcomp B D) E ⟶ hcomp B (hcomp D E)}
  {g : hcomp (hcomp (hcomp A B) D) E ⟶ hcomp (hcomp A B) (hcomp D E)}
  {g₁ : hcomp (hcomp A B) (hcomp D E) ⟶ hcomp A (hcomp B (hcomp D E))}

/-- The isomorphism between the associator and another companion. -/
abbrev change (q : Companionship (assocTight A B D) f) : assocOne A B D ≅ f :=
  (Companionship.companion _).compare q rfl

/-- This isomorphism is canonical. -/
theorem isCanonical_change (q : Companionship (assocTight A B D) f) :
    (companions C a d).IsCanonical (mg := marked q) (change q).hom :=
  let := marked q
  isCanonical_compare (f := assocOne A B D) (p := .companion _) (q := q) rfl
    (companion_eq_markedArrow _) (eq_markedArrow q)

variable (p : Companionship (assocTight A B D) f)
  (p₁ : Companionship (assocTight A (hcomp B D) E) f₁) (p₂ : Companionship (assocTight B D E) f₂)
  (q : Companionship (assocTight (hcomp A B) D E) g)
  (q₁ : Companionship (assocTight A B (hcomp D E)) g₁)

/-- The isomorphism between the composite of three associators and that of other companions. -/
abbrev changeThree : beside (assocOne A B D) (𝟙 E) ≫ assocOne A (hcomp B D) E ≫
    beside (𝟙 A) (assocOne B D E) ≅ beside f (𝟙 E) ≫ f₁ ≫ beside (𝟙 A) f₂ :=
  whiskerRightIso (besides (change p) (Iso.refl (𝟙 E))) _ ≪≫ whiskerLeftIso _
    (whiskerRightIso (change p₁) _ ≪≫ whiskerLeftIso _ (besides (Iso.refl (𝟙 A)) (change p₂)))

/-- The isomorphism between the composite of two associators and that of other companions. -/
abbrev changeTwo : assocOne (hcomp A B) D E ≫ assocOne A B (hcomp D E) ≅ g ≫ g₁ :=
  whiskerRightIso (change q) _ ≪≫ whiskerLeftIso _ (change q₁)

/-- The pentagonator that other companions give. -/
abbrev changed : beside f (𝟙 E) ≫ f₁ ≫ beside (𝟙 A) f₂ ≅ g ≫ g₁ :=
  ((p.beside (.id E)).comp (p₁.comp ((Companionship.id A).beside p₂))).compare (q.comp q₁)
    (assocTight_pentagon A B D E)

/-- **Other companions in place of the associators give the same pentagonator.** -/
theorem app_changeTwo : (pentagonator C).app A B D E ≪≫ changeTwo q q₁ =
    changeThree p p₁ p₂ ≪≫ changed p p₁ p₂ q q₁ := by
  let := marked p
  let := marked p₁
  let := marked p₂
  let := marked q
  let := marked q₁
  have := isCanonical_change p
  have := isCanonical_change p₁
  have := isCanonical_change p₂
  have := isCanonical_change q
  have := isCanonical_change q₁
  have : (companions C a e).IsCanonical (besides (change p) (Iso.refl (𝟙 E))).hom :=
    BifunctorCompanions.isCanonical_map₂Iso _ _
  have : (companions C a e).IsCanonical (besides (Iso.refl (𝟙 A)) (change p₂)).hom :=
    BifunctorCompanions.isCanonical_map₂Iso _ _
  have : (companions C a e).IsCanonical (changed p p₁ p₂ q q₁).hom :=
    isCanonical_compare (assocTight_pentagon A B D E)
      (comp_eq_markedArrow (beside_eq_markedArrow (eq_markedArrow p) (id_eq_markedArrow E))
        (comp_eq_markedArrow (eq_markedArrow p₁)
          (beside_eq_markedArrow (id_eq_markedArrow A) (eq_markedArrow p₂))))
      (comp_eq_markedArrow (eq_markedArrow q) (eq_markedArrow q₁))
  change (threeAssociators A B D E).compare (twoAssociators A B D E)
    (assocTight_pentagon A B D E) ≪≫ changeTwo q q₁ = _
  exact Iso.ext (Companions.IsCanonical.eq (K := companions C a e) _ _)

end Companions

/-! ### Bracketed expressions -/

section Brackets

open Brackets

variable (a : ZeroCell Brackets.dicategory) (x y z w : Expression)

/-- **The pentagonator moves the brackets of four expressions to the right.** -/
theorem corners_pentagonator : corners ((pentagonator Brackets.dicategory).app (ofExpression a a x)
    (ofExpression a a y) (ofExpression a a z) (ofExpression a a w)) =
      (.comp (.comp (.comp x y) z) w, .comp x (.comp y (.comp z w))) := corners_eq _

end Brackets

/-! ### Lengths -/

section Lengths

open Lengths

/-- **The pentagonator goes from a composite of three associators to one of two.** Two of the three
have an identity beside them. -/
theorem lengths_pentagonator {a : ZeroCell Lengths.dicategory}
    (A : HomBicategory Lengths.dicategory a a) :
    lengths ((pentagonator Lengths.dicategory).app A A A A) =
      (3 * length (assocOne A A A) + 2, 2 * length (assocOne A A A)) := by
  refine Prod.ext ?_ ?_
  · change length (assocOne A A A) + 1 + (length (assocOne A (hcomp A A) A) +
      (1 + length (assocOne A A A))) = 3 * length (assocOne A A A) + 2
    rw [length_assocOne A (hcomp A A) A A]
    omega
  · change length (assocOne (hcomp A A) A A) + length (assocOne A A (hcomp A A)) =
      2 * length (assocOne A A A)
    rw [length_assocOne (hcomp A A) A A A, length_assocOne A A (hcomp A A) A]
    omega

end Lengths

/-! ### Integers -/

section Integers

open IntegerCells

/-- **The pentagonator is two associators minus three.** Over the integers, every associator is the
integer `shift`, and 3-morphisms are composed by addition. -/
theorem integer_pentagonator :
    integer ((pentagonator IntegerCells.dicategory).app IntegerCells.loop IntegerCells.loop
      IntegerCells.loop IntegerCells.loop).hom = 2 * shift - 3 * shift := by
  have h₂ : turn (.twoAssociators loop loop loop loop) = shift + shift := turn_comp _ _
  have h₃ : turn (.threeAssociators loop loop loop loop) = shift + 0 + (shift + (0 + shift)) :=
    (turn_comp _ _).trans (congrArg₂ _ (turn_beside _ _)
      ((turn_comp _ _).trans (congrArg _ (turn_beside _ _))))
  refine (integer_compare (.threeAssociators loop loop loop loop)
    (.twoAssociators loop loop loop loop) (assocTight_pentagon loop loop loop loop)).trans ?_
  rw [h₂, h₃]
  ring

end Integers

/-! ### Braided monoidal categories -/

section Braided

open MonoidalCategory hiding tensor
open FieldTheoryResults.Dicategory.Sanity CompositionSanity
open TricategoryAssociatorSanity (component arrow)

variable {M : Type} [Category.{0} M] [MonoidalCategory M] [BraidedCategory M]
  {f g : loop M ⟶ loop M} {φ ψ : Tight (loop M) (loop M)}

variable (M) in
/-- The pentagonator of a braided monoidal category. -/
abbrev braided :=
  (pentagonator (braidedDicategory M)).app (loop M) (loop M) (loop M) (loop M)

/-- A companion is isomorphic to the unit. -/
def unitIso (p : Companionship φ f) : 𝟙_ M ≅ (show M from f.1) := p.1

/-- A composite of companions. -/
theorem unitIso_comp (p : Companionship φ f) (q : Companionship ψ g) :
    (unitIso (p.comp q)).hom = (λ_ (𝟙_ M)).inv ≫ ((unitIso p).hom ⊗ₘ (unitIso q).hom) := by
  change ((𝟙 _ ≫ (λ_ (𝟙_ M)).inv) ≫ 𝟙 _) ≫ ((unitIso p).hom ⊗ₘ (𝟙 (𝟙_ M) ≫ (unitIso q).hom)) = _
  rw [Category.id_comp, Category.comp_id, Category.id_comp]

/-- Companions side by side. -/
theorem unitIso_beside (p : Companionship φ f) (q : Companionship ψ g) :
    (unitIso (p.beside q)).hom = (λ_ (𝟙_ M)).inv ≫ ((unitIso p).hom ⊗ₘ (unitIso q).hom) := by
  have h : (λ_ (𝟙_ M)).hom ≫ ((tensor M).mapId (loop M, loop M)).inv.1 = 𝟙 (𝟙_ M ⊗ 𝟙_ M) :=
    (congrArg (Subtype.val · ≫ _) mapId_loop.symm).trans
      (congrArg Subtype.val ((tensor M).mapId (loop M, loop M)).hom_inv_id)
  refine (Iso.eq_inv_comp (λ_ (𝟙_ M))).2 ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ _) h).trans (Category.id_comp _)

variable (M) in
/-- **The pentagonator is the canonical isomorphism**, with units in place of the associators. -/
theorem braided_hom : (braided M).hom.1 =
    (((arrow M).inv ▷ 𝟙_ M ≫ (λ_ (𝟙_ M)).hom) ⊗ₘ
      (((arrow M).inv ⊗ₘ (𝟙_ M ◁ (arrow M).inv ≫ (λ_ (𝟙_ M)).hom)) ≫ (λ_ (𝟙_ M)).hom)) ≫
        ((arrow M).hom ⊗ₘ (arrow M).hom) := by
  have h₂ : (unitIso (.twoAssociators (loop M) (loop M) (loop M) (loop M))).hom =
      (λ_ (𝟙_ M)).inv ≫ ((arrow M).hom ⊗ₘ (arrow M).hom) := unitIso_comp _ _
  have h₃ : (unitIso (.threeAssociators (loop M) (loop M) (loop M) (loop M))).hom =
      (λ_ (𝟙_ M)).inv ≫ (((λ_ (𝟙_ M)).inv ≫ (arrow M).hom ▷ 𝟙_ M) ⊗ₘ
        ((λ_ (𝟙_ M)).inv ≫ ((arrow M).hom ⊗ₘ ((λ_ (𝟙_ M)).inv ≫ 𝟙_ M ◁ (arrow M).hom)))) :=
    (unitIso_comp _ _).trans <| congrArg (_ ≫ ·) <| congrArg₂ _
      ((unitIso_beside _ _).trans (congrArg (_ ≫ ·) (tensorHom_id _ _)))
      ((unitIso_comp _ _).trans (congrArg (_ ≫ ·) (congrArg (_ ⊗ₘ ·)
        ((unitIso_beside _ _).trans (congrArg (_ ≫ ·) (id_tensorHom _ _))))))
  have h (s : M) (p : 𝟙_ M ≅ s) : (λ_ (𝟙_ M)).inv ≫ (p.hom ⊗ₘ p.hom) = ((λ_ (𝟙_ M)).inv ≫
      (((λ_ (𝟙_ M)).inv ≫ p.hom ▷ 𝟙_ M) ⊗ₘ
        ((λ_ (𝟙_ M)).inv ≫ (p.hom ⊗ₘ ((λ_ (𝟙_ M)).inv ≫ 𝟙_ M ◁ p.hom))))) ≫
      ((p.inv ▷ 𝟙_ M ≫ (λ_ (𝟙_ M)).hom) ⊗ₘ ((p.inv ⊗ₘ (𝟙_ M ◁ p.inv ≫ (λ_ (𝟙_ M)).hom)) ≫
        (λ_ (𝟙_ M)).hom)) ≫ (p.hom ⊗ₘ p.hom) := by simp
  exact (Iso.inv_comp_eq (unitIso _)).2
    (h₂.trans ((h _ (arrow M)).trans (congrArg (· ≫ _) h₃.symm)))

end Braided

end StatementNotions.TricategoryPentagonatorSanity

end
