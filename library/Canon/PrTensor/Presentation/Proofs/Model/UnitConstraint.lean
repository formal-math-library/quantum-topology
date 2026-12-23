import Canon.PrTensor.Presentation.Proofs.Model.UnitProduct

/-!
# The colours of one point and their constraints

On one point there are two colours, the empty one with the trivial collage and the point with a
given collage. Copowers give a product for each splitting of a colour; these are associative,
symmetric and unital by comparisons of copowers.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace BraidedDualizability.TensModel.UnitVect

open Canon

open BraidedDualizability.TensModel.UnitVect.Copower

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P]

/-- The splittings of the colours of one point. -/
inductive ColourSplit : Bool → Bool → Bool → Type
  /-- The first part is empty. -/
  | left (b : Bool) : ColourSplit false b b
  /-- The second part is empty and the first is not. -/
  | right : ColourSplit true false true

/-- The splitting given by a disjoint union. -/
def ColourSplit.ofSum : ∀ {t u w : Bool}, (t && u) = false ∧ w = (t || u) → ColourSplit t u w
  | false, b, w, h => (show b = w from h.2.symm) ▸ ColourSplit.left b
  | true, false, true, _ => .right
  | true, true, _, h => absurd h.1 (by simp)
  | true, false, false, h => absurd h.2 (by simp)

/-- A colour splits in one way with given parts. -/
instance (t u w : Bool) : Subsingleton (ColourSplit t u w) :=
  ⟨fun p q ↦ by cases p <;> cases q <;> rfl⟩

variable (B : Collage k P)

/-- The collage of a colour. -/
abbrev colourCollage : Bool → Collage k P
  | false => trivialCollage k P
  | true => B

/-- The chosen copowers of the collage of a colour. -/
abbrev colourCopower : ∀ (b : Bool) (i j : P) (h : i ≤ j),
    Copower k ((colourCollage B b).Cell i j h)
  | false, _, _, _ => tensorCopower
  | true, i, j, h => copower (B.hom i j h)

/-- The product of a splitting. -/
def colourProd : ∀ {t u w : Bool}, ColourSplit t u w →
    CollageProduct (colourCollage B t) (colourCollage B u) (colourCollage B w)
  | _, _, _, .left b => leftProduct (colourCollage B b) (colourCopower B b)
  | _, _, _, .right => rightProduct B fun i j h ↦ rightCopower (B.hom i j h)

variable (k P) in
/-- The units of vector spaces are a point of the trivial collage. -/
def trivialPoint : CollagePoint (trivialCollage k P) where
  cell _ _ _ := 𝟙_ (code k).Obj
  compIso _ _ := λ_ (𝟙_ (code k).Obj)
  unitIso _ := Iso.refl _
  compIso_assoc _ _ _ := by
    change (λ_ _).hom ▷ 𝟙_ _ ≫ (λ_ _).hom = (α_ _ _ _).hom ≫ 𝟙_ _ ◁ (λ_ _).hom ≫ (λ_ _).hom
    monoidal
  compIso_lu _ := by
    change 𝟙 (𝟙_ (code k).Obj) ▷ 𝟙_ _ ≫ (λ_ _).hom = (λ_ _).hom
    simp
  compIso_ru _ := by
    change 𝟙_ (code k).Obj ◁ 𝟙 (𝟙_ (code k).Obj) ≫ (λ_ _).hom = (ρ_ _).hom
    simp [unitors_equal]

/-- The unit of the empty colour. -/
def colourOne : ∀ {e : Bool}, e = false → CollagePoint (colourCollage B e)
  | false, _ => trivialPoint k P

/-- Associativity of the products of splittings. -/
def colourα : ∀ {t u v tu uv w : Bool} (p₁ : ColourSplit t u tu) (p₂ : ColourSplit tu v w)
    (p₃ : ColourSplit u v uv) (p₄ : ColourSplit t uv w) {i j : P} (h : i ≤ j)
    (X : (colourCollage B t).Cell i j h) (Y : (colourCollage B u).Cell i j h)
    (Z : (colourCollage B v).Cell i j h),
    (colourProd B p₂).obj h ((colourProd B p₁).obj h X Y) Z ≅
      (colourProd B p₄).obj h X ((colourProd B p₃).obj h Y Z)
  | _, _, _, _, _, _, .left _, .left v, .left _, .left _, i, j, h, X, Y, Z =>
      assocIso (colourCopower B v i j h) (colourCopower B v i j h) (colourCopower B v i j h) X Y Z
  | _, _, _, _, _, _, .left _, .right, .right, .left _, i, j, h, X, Y, Z =>
      commIso (copower (B.hom i j h)) (rightCopower (B.hom i j h)) (copower (B.hom i j h))
        (rightCopower (B.hom i j h)) X Z Y
  | _, _, _, _, _, _, .right, .right, .left _, .right, i, j, h, X, Y, Z =>
      revAssocIso (rightCopower (B.hom i j h)) (rightCopower (B.hom i j h))
        (rightCopower (B.hom i j h)) Y Z X

/-- Symmetry of the products of splittings. -/
def colourσ : ∀ {t u w : Bool} (p₁ : ColourSplit t u w) (p₂ : ColourSplit u t w) {i j : P}
    (h : i ≤ j) (X : (colourCollage B t).Cell i j h) (Y : (colourCollage B u).Cell i j h),
    (colourProd B p₁).obj h X Y ≅ (colourProd B p₂).obj h Y X
  | _, _, _, .left _, .left _, _, _, _, X, Y => β_ X Y
  | _, _, _, .left _, .right, i, j, h, X, Y =>
      compareIso (copower (B.hom i j h)) (rightCopower (B.hom i j h)) X Y
  | _, _, _, .right, .left _, i, j, h, X, Y =>
      compareIso (rightCopower (B.hom i j h)) (copower (B.hom i j h)) Y X

/-- The unit isomorphism of the products of splittings. -/
def colourυ : ∀ {e s : Bool} (he : e = false) (p : ColourSplit e s s) {i j : P} (h : i ≤ j)
    (X : (colourCollage B s).Cell i j h),
    (colourProd B p).obj h ((colourOne B he).cell i j h) X ≅ X
  | _, _, _, .left s, i, j, h, X => (colourCopower B s i j h).unitIso X

end BraidedDualizability.TensModel.UnitVect

end
