import Canon.PrTensor.Presentation.Proofs.Model.CopowerProduct
import Canon.PrTensor.Presentation.Proofs.Model.UnitConstraint

/-!
# The colours of two points and their constraints

A subset of two points is empty, one point, or both; the corresponding collages are the trivial
one, the two factors and the target of a product. Each splitting gets a product, either a copower
or the given one, and the exchanges of copowers supply associativity, symmetry and unit.

## Main definitions

* `BraidedDualizability.TensModel.UnitVect.TwoSplit`: the splittings of the colours of two points;
* `BraidedDualizability.TensModel.UnitVect.twoProd`: the product of a splitting;
* `BraidedDualizability.TensModel.UnitVect.twoα`, `twoσ`, `twoυ`: their constraints.

Original citation: Segal, Categories and cohomology theories.
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Section 2.2; Mandell, An
inverse K-theory functor, arXiv:1002.3622, Construction 3.1 with Variant 3.4 (after Segal, 1974).
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace BraidedDualizability.TensModel.UnitVect

open Canon

open Copower

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P]

/-- The colours of two points that are not empty. -/
inductive TwoPart : Type
  /-- The first point. -/
  | fst
  /-- The second point. -/
  | snd
  /-- Both points. -/
  | both

/-- The colour with given values at the two points. -/
def twoValue : Bool → Bool → Option TwoPart
  | false, false => none
  | true, false => some .fst
  | false, true => some .snd
  | true, true => some .both

/-- The colour of a subset of two points. -/
abbrev twoColour (S : Fin 2 → Bool) : Option TwoPart := twoValue (S 0) (S 1)

/-- The splittings of the colours of two points. -/
inductive TwoSplit : Option TwoPart → Option TwoPart → Option TwoPart → Type
  /-- The first part is empty. -/
  | left (c : Option TwoPart) : TwoSplit none c c
  /-- The second part is empty and the first is not. -/
  | right (p : TwoPart) : TwoSplit (some p) none (some p)
  /-- The two points, in their order. -/
  | pair : TwoSplit (some .fst) (some .snd) (some .both)
  /-- The two points, exchanged. -/
  | swap : TwoSplit (some .snd) (some .fst) (some .both)

/-- A colour of two points splits in one way with given parts. -/
instance (t u w : Option TwoPart) : Subsingleton (TwoSplit t u w) :=
  ⟨fun p q ↦ by cases p <;> cases q <;> rfl⟩

/-- Splittings at the two points make a splitting. -/
def TwoSplit.ofSplit : ∀ {t u w t' u' w' : Bool}, ColourSplit t u w → ColourSplit t' u' w' →
    TwoSplit (twoValue t t') (twoValue u u') (twoValue w w')
  | _, _, _, _, _, _, .left b, .left b' => .left (twoValue b b')
  | _, _, _, _, _, _, .left false, .right => .right .snd
  | _, _, _, _, _, _, .left true, .right => .swap
  | _, _, _, _, _, _, .right, .left false => .right .fst
  | _, _, _, _, _, _, .right, .left true => .pair
  | _, _, _, _, _, _, .right, .right => .right .both

/-- The splitting given by a disjoint union. -/
def TwoSplit.ofSum {T U W : Fin 2 → Bool} (s : IsColourSum T U W) :
    TwoSplit (twoColour T) (twoColour U) (twoColour W) :=
  .ofSplit (.ofSum (s 0)) (.ofSum (s 1))

theorem twoColour_eq_none {S : Fin 2 → Bool} (hS : IsColourEmpty S) : twoColour S = none := by
  simp [twoColour, twoValue, hS 0, hS 1]

variable (A B C : Collage k P)

/-- The collages of the colours that are not empty. -/
abbrev partCollage : TwoPart → Collage k P
  | .fst => A
  | .snd => B
  | .both => C

/-- The collage whose colour on one point a colour on two points is. -/
abbrev baseCollage : Option TwoPart → Collage k P
  | none => trivialCollage k P
  | some p => partCollage A B C p

/-- The collage of a colour of two points. -/
abbrev twoCollage (c : Option TwoPart) : Collage k P :=
  colourCollage (baseCollage A B C c) c.isSome

/-- The first choice of copowers on a part. -/
abbrev leftCp (p : TwoPart) (i j : P) (h : i ≤ j) : Copower k ((partCollage A B C p).Cell i j h) :=
  copower ((partCollage A B C p).hom i j h)

/-- The second choice of copowers on a part. -/
abbrev rightCp (p : TwoPart) (i j : P) (h : i ≤ j) :
    Copower k ((partCollage A B C p).Cell i j h) :=
  rightCopower ((partCollage A B C p).hom i j h)

variable {A B C} (Φ : CollageProduct A B C)

/-- The product of a splitting. -/
def twoProd : ∀ {t u w : Option TwoPart}, TwoSplit t u w →
    CollageProduct (twoCollage A B C t) (twoCollage A B C u) (twoCollage A B C w)
  | _, _, _, .left c => colourProd (baseCollage A B C c) (.left c.isSome)
  | _, _, _, .right p => colourProd (partCollage A B C p) .right
  | _, _, _, .pair => Φ
  | _, _, _, .swap => Φ.flip

variable (A B C) in
/-- The unit of the empty colour. -/
def twoOne : ∀ {c : Option TwoPart}, c = none → CollagePoint (twoCollage A B C c)
  | none, _ => trivialPoint k P

/-- Associativity of the products of splittings. -/
def twoα : ∀ {t u v tu uv w : Option TwoPart} (p₁ : TwoSplit t u tu) (p₂ : TwoSplit tu v w)
    (p₃ : TwoSplit u v uv) (p₄ : TwoSplit t uv w) {i j : P} (h : i ≤ j)
    (X : (twoCollage A B C t).Cell i j h) (Y : (twoCollage A B C u).Cell i j h)
    (Z : (twoCollage A B C v).Cell i j h),
    (twoProd Φ p₂).obj h ((twoProd Φ p₁).obj h X Y) Z ≅
      (twoProd Φ p₄).obj h X ((twoProd Φ p₃).obj h Y Z)
  | _, _, _, _, _, _, .left _, .left v, .left _, .left _, _, _, h, X, Y, Z =>
      colourα (baseCollage A B C v) (.left _) (.left _) (.left _) (.left _) h X Y Z
  | _, _, _, _, _, _, .left _, .right p, .right _, .left _, _, _, h, X, Y, Z =>
      colourα (partCollage A B C p) (.left _) .right .right (.left _) h X Y Z
  | _, _, _, _, _, _, .left _, .pair, .pair, .left _, _, _, h, X, Y, Z =>
      Φ.pushLeft (leftCp A B C .fst) (leftCp A B C .both) h X Y Z
  | _, _, _, _, _, _, .left _, .swap, .swap, .left _, _, _, h, X, Y, Z =>
      Φ.flip.pushLeft (leftCp A B C .snd) (leftCp A B C .both) h X Y Z
  | _, _, _, _, _, _, .right p, .right _, .left _, .right _, _, _, h, X, Y, Z =>
      colourα (partCollage A B C p) .right .right (.left _) .right h X Y Z
  | _, _, _, _, _, _, .right _, .pair, .left _, .pair, _, _, h, X, Y, Z =>
      Φ.pushMiddle (rightCp A B C .fst) (leftCp A B C .snd) (leftCp A B C .both) h Y X Z
  | _, _, _, _, _, _, .right _, .swap, .left _, .swap, _, _, h, X, Y, Z =>
      Φ.flip.pushMiddle (rightCp A B C .snd) (leftCp A B C .fst) (leftCp A B C .both) h Y X Z
  | _, _, _, _, _, _, .pair, .right _, .right _, .pair, _, _, h, X, Y, Z =>
      Φ.pushRight (rightCp A B C .snd) (rightCp A B C .both) h Z X Y
  | _, _, _, _, _, _, .swap, .right _, .right _, .swap, _, _, h, X, Y, Z =>
      Φ.flip.pushRight (rightCp A B C .fst) (rightCp A B C .both) h Z X Y

/-- Symmetry of the products of splittings. -/
def twoσ : ∀ {t u w : Option TwoPart} (p₁ : TwoSplit t u w) (p₂ : TwoSplit u t w) {i j : P}
    (h : i ≤ j) (X : (twoCollage A B C t).Cell i j h) (Y : (twoCollage A B C u).Cell i j h),
    (twoProd Φ p₁).obj h X Y ≅ (twoProd Φ p₂).obj h Y X
  | _, _, _, .left _, .left _, _, _, h, X, Y =>
      colourσ (baseCollage A B C none) (.left _) (.left _) h X Y
  | _, _, _, .left _, .right p, _, _, h, X, Y =>
      colourσ (partCollage A B C p) (.left _) .right h X Y
  | _, _, _, .right p, .left _, _, _, h, X, Y =>
      colourσ (partCollage A B C p) .right (.left _) h X Y
  | _, _, _, .pair, .swap, _, _, _, _, _ => Iso.refl _
  | _, _, _, .swap, .pair, _, _, _, _, _ => Iso.refl _

/-- The unit isomorphism of the products of splittings. -/
def twoυ : ∀ {e s : Option TwoPart} (he : e = none) (p : TwoSplit e s s) {i j : P} (h : i ≤ j)
    (X : (twoCollage A B C s).Cell i j h),
    (twoProd Φ p).obj h ((twoOne A B C he).cell i j h) X ≅ X
  | _, _, _, .left s, _, _, h, X =>
      colourυ (baseCollage A B C s) rfl (.left _) h X

end BraidedDualizability.TensModel.UnitVect

end
