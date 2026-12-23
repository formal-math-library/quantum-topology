import Canon.PrTensor.Presentation.Proofs.Model.LevelTwo
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.OfPlane
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridData
import Canon.PrTensor.Presentation.Proofs.Model4.Product.PlaneFlip
import Canon.PrTensor.Presentation.Proofs.Model4.Product.TwoPlane

/-!
# A product of planes as a grid on two points

A product of planes gives a grid on two points with canonical unit data: each splitting gets the
product itself, its exchange or a product by copowers, and on every box the constraints are those
of the diagram on two points of the product of rows, which are also those of the product of
columns. So the laws along either preorder are those of diagrams on two points.

## Main definitions

* `BraidedDualizability.BrTensModel.twoPlaneProd`: the products of the splittings of two points;
* `BraidedDualizability.BrTensModel.GridData.ofProduct`: the grid.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.BrTensModel

open Canon TensModel TensModel.UnitVect TensModel.UnitVect.Copower

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A B C : Plane k P Q}

variable (Φ : PlaneProduct A B C)

/-- The product of a splitting. -/
def twoPlaneProd : ∀ {t u w : Option TwoPart}, TwoSplit t u w →
    PlaneProduct (twoPlane A B C t) (twoPlane A B C u) (twoPlane A B C w)
  | _, _, _, .left none =>
      colourPlaneProd (trivialPlane k P Q) (.left false)
  | _, _, _, .left (some .fst) =>
      colourPlaneProd A (.left true)
  | _, _, _, .left (some .snd) =>
      colourPlaneProd B (.left true)
  | _, _, _, .left (some .both) =>
      colourPlaneProd C (.left true)
  | _, _, _, .right .fst =>
      colourPlaneProd A .right
  | _, _, _, .right .snd =>
      colourPlaneProd B .right
  | _, _, _, .right .both =>
      colourPlaneProd C .right
  | _, _, _, .pair => Φ
  | _, _, _, .swap => Φ.flip

variable (A B C) in
/-- The point of the empty colour. -/
def twoPlaneOne : ∀ {c : Option TwoPart}, c = none → PlanePoint (twoPlane A B C c)
  | none, _ => trivialPlanePoint k P Q


/-- Associativity of the products of planes, on a box that of the products of rows. -/
def twoPlaneα : ∀ {t u v tu uv w : Option TwoPart} (p₁ : TwoSplit t u tu) (p₂ : TwoSplit tu v w)
    (p₃ : TwoSplit u v uv) (p₄ : TwoSplit t uv w) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)
    (X : (twoPlane A B C t).Cell i j h p q g) (Y : (twoPlane A B C u).Cell i j h p q g)
    (Z : (twoPlane A B C v).Cell i j h p q g),
    (twoPlaneProd Φ p₂).obj g h ((twoPlaneProd Φ p₁).obj g h X Y) Z ≅
      (twoPlaneProd Φ p₄).obj g h X ((twoPlaneProd Φ p₃).obj g h Y Z)
  | _, _, _, _, _, _, .left _, .left none, .left _, .left _, p, q, g, _, _, h, X, Y, Z =>
      twoα (Φ.row p q g) (.left _) (.left none) (.left _) (.left _) h X Y Z
  | _, _, _, _, _, _, .left _, .left (some .fst), .left _, .left _, p, q, g, _, _, h, X, Y, Z =>
      twoα (Φ.row p q g) (.left _) (.left (some .fst)) (.left _) (.left _) h X Y Z
  | _, _, _, _, _, _, .left _, .left (some .snd), .left _, .left _, p, q, g, _, _, h, X, Y, Z =>
      twoα (Φ.row p q g) (.left _) (.left (some .snd)) (.left _) (.left _) h X Y Z
  | _, _, _, _, _, _, .left _, .left (some .both), .left _, .left _, p, q, g, _, _, h, X, Y, Z =>
      twoα (Φ.row p q g) (.left _) (.left (some .both)) (.left _) (.left _) h X Y Z
  | _, _, _, _, _, _, .left _, .right .fst, .right _, .left _, p, q, g, _, _, h, X, Y, Z =>
      twoα (Φ.row p q g) (.left _) (.right .fst) (.right _) (.left _) h X Y Z
  | _, _, _, _, _, _, .left _, .right .snd, .right _, .left _, p, q, g, _, _, h, X, Y, Z =>
      twoα (Φ.row p q g) (.left _) (.right .snd) (.right _) (.left _) h X Y Z
  | _, _, _, _, _, _, .left _, .right .both, .right _, .left _, p, q, g, _, _, h, X, Y, Z =>
      twoα (Φ.row p q g) (.left _) (.right .both) (.right _) (.left _) h X Y Z
  | _, _, _, _, _, _, .left _, .pair, .pair, .left _, p, q, g, _, _, h, X, Y, Z =>
      twoα (Φ.row p q g) (.left _) .pair .pair (.left _) h X Y Z
  | _, _, _, _, _, _, .left _, .swap, .swap, .left _, p, q, g, _, _, h, X, Y, Z =>
      twoα (Φ.row p q g) (.left _) .swap .swap (.left _) h X Y Z
  | _, _, _, _, _, _, .right .fst, .right _, .left _, .right _, p, q, g, _, _, h, X, Y, Z =>
      twoα (Φ.row p q g) (.right .fst) (.right _) (.left _) (.right _) h X Y Z
  | _, _, _, _, _, _, .right .snd, .right _, .left _, .right _, p, q, g, _, _, h, X, Y, Z =>
      twoα (Φ.row p q g) (.right .snd) (.right _) (.left _) (.right _) h X Y Z
  | _, _, _, _, _, _, .right .both, .right _, .left _, .right _, p, q, g, _, _, h, X, Y, Z =>
      twoα (Φ.row p q g) (.right .both) (.right _) (.left _) (.right _) h X Y Z
  | _, _, _, _, _, _, .right _, .pair, .left _, .pair, p, q, g, _, _, h, X, Y, Z =>
      twoα (Φ.row p q g) (.right _) .pair (.left _) .pair h X Y Z
  | _, _, _, _, _, _, .right _, .swap, .left _, .swap, p, q, g, _, _, h, X, Y, Z =>
      twoα (Φ.row p q g) (.right _) .swap (.left _) .swap h X Y Z
  | _, _, _, _, _, _, .pair, .right _, .right _, .pair, p, q, g, _, _, h, X, Y, Z =>
      twoα (Φ.row p q g) .pair (.right _) (.right _) .pair h X Y Z
  | _, _, _, _, _, _, .swap, .right _, .right _, .swap, p, q, g, _, _, h, X, Y, Z =>
      twoα (Φ.row p q g) .swap (.right _) (.right _) .swap h X Y Z

/-- Symmetry of the products of planes, on a box that of the products of rows. -/
def twoPlaneσ : ∀ {t u w : Option TwoPart} (p₁ : TwoSplit t u w) (p₂ : TwoSplit u t w)
    {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : (twoPlane A B C t).Cell i j h p q g)
    (Y : (twoPlane A B C u).Cell i j h p q g),
    (twoPlaneProd Φ p₁).obj g h X Y ≅ (twoPlaneProd Φ p₂).obj g h Y X
  | _, _, _, .left _, .left _, p, q, g, _, _, h, X, Y =>
      twoσ (Φ.row p q g) (.left _) (.left _) h X Y
  | _, _, _, .left _, .right .fst, p, q, g, _, _, h, X, Y =>
      twoσ (Φ.row p q g) (.left _) (.right .fst) h X Y
  | _, _, _, .left _, .right .snd, p, q, g, _, _, h, X, Y =>
      twoσ (Φ.row p q g) (.left _) (.right .snd) h X Y
  | _, _, _, .left _, .right .both, p, q, g, _, _, h, X, Y =>
      twoσ (Φ.row p q g) (.left _) (.right .both) h X Y
  | _, _, _, .right .fst, .left _, p, q, g, _, _, h, X, Y =>
      twoσ (Φ.row p q g) (.right .fst) (.left _) h X Y
  | _, _, _, .right .snd, .left _, p, q, g, _, _, h, X, Y =>
      twoσ (Φ.row p q g) (.right .snd) (.left _) h X Y
  | _, _, _, .right .both, .left _, p, q, g, _, _, h, X, Y =>
      twoσ (Φ.row p q g) (.right .both) (.left _) h X Y
  | _, _, _, .pair, .swap, p, q, g, _, _, h, X, Y => twoσ (Φ.row p q g) .pair .swap h X Y
  | _, _, _, .swap, .pair, p, q, g, _, _, h, X, Y => twoσ (Φ.row p q g) .swap .pair h X Y

/-- The unit isomorphism of the products of planes, on a box that of the products of rows. -/
def twoPlaneυ : ∀ {e s : Option TwoPart} (he : e = none) (p₁ : TwoSplit e s s) {p q : Q}
    (g : p ≤ q) {i j : P} (h : i ≤ j) (X : (twoPlane A B C s).Cell i j h p q g),
    (twoPlaneProd Φ p₁).obj g h ((twoPlaneOne A B C he).cell i j h p q g) X ≅ X
  | _, _, _, .left none, p, q, g, _, _, h, X => twoυ (Φ.row p q g) rfl (.left none) h X
  | _, _, _, .left (some .fst), p, q, g, _, _, h, X =>
      twoυ (Φ.row p q g) rfl (.left (some .fst)) h X
  | _, _, _, .left (some .snd), p, q, g, _, _, h, X =>
      twoυ (Φ.row p q g) rfl (.left (some .snd)) h X
  | _, _, _, .left (some .both), p, q, g, _, _, h, X =>
      twoυ (Φ.row p q g) rfl (.left (some .both)) h X

section Laws

variable {Φ} {t u v r tu uv tv vr tuv uvr w : Option TwoPart} {p q : Q} (g : p ≤ q) {i j : P}
  (h : i ≤ j)

/-- Associativity is natural. -/
theorem twoPlaneα_naturality (p₁ : TwoSplit t u tu) (p₂ : TwoSplit tu v w)
    (p₃ : TwoSplit u v uv) (p₄ : TwoSplit t uv w)
    {X X' : (twoPlane A B C t).Cell i j h p q g} (f : X ⟶ X')
    {Y Y' : (twoPlane A B C u).Cell i j h p q g} (f' : Y ⟶ Y')
    {Z Z' : (twoPlane A B C v).Cell i j h p q g} (f'' : Z ⟶ Z') :
    (twoPlaneProd Φ p₂).map g h ((twoPlaneProd Φ p₁).map g h f f') f'' ≫
        (twoPlaneα Φ p₁ p₂ p₃ p₄ g h X' Y' Z').hom =
      (twoPlaneα Φ p₁ p₂ p₃ p₄ g h X Y Z).hom ≫
        (twoPlaneProd Φ p₄).map g h f ((twoPlaneProd Φ p₃).map g h f' f'') := by
  let s := (p₁, p₂, p₃, p₄)
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄ <;>
    (try casesm* Option TwoPart, TwoPart)
  all_goals exact twoα_naturality (Φ := Φ.row p q g) s.1 s.2.1 s.2.2.1 s.2.2.2 h f f' f''

/-- Symmetry is natural. -/
theorem twoPlaneσ_naturality (p₁ : TwoSplit t u w) (p₂ : TwoSplit u t w)
    {X X' : (twoPlane A B C t).Cell i j h p q g} (f : X ⟶ X')
    {Y Y' : (twoPlane A B C u).Cell i j h p q g} (f' : Y ⟶ Y') :
    (twoPlaneProd Φ p₁).map g h f f' ≫ (twoPlaneσ Φ p₁ p₂ g h X' Y').hom =
      (twoPlaneσ Φ p₁ p₂ g h X Y).hom ≫ (twoPlaneProd Φ p₂).map g h f' f := by
  have e := twoσ_naturality (Φ := Φ.row p q g) p₁ p₂ (i := i) (j := j)
  cases p₁ <;> cases p₂ <;> (try casesm* Option TwoPart, TwoPart)
  all_goals exact e h f f'

/-- The unit isomorphism is natural. -/
theorem twoPlaneυ_naturality (he : t = none) (p₁ : TwoSplit t u u)
    {X X' : (twoPlane A B C u).Cell i j h p q g} (f : X ⟶ X') :
    (twoPlaneProd Φ p₁).map g h (𝟙 ((twoPlaneOne A B C he).cell i j h p q g)) f ≫
        (twoPlaneυ Φ he p₁ g h X').hom =
      (twoPlaneυ Φ he p₁ g h X).hom ≫ f := by
  have e := twoυ_naturality (Φ := Φ.row p q g) he p₁ (i := i) (j := j)
  subst he
  cases p₁
  casesm* Option TwoPart, TwoPart
  all_goals exact e h f

/-- Associativity commutes with composition along `P`. -/
theorem twoPlaneα_comp (p₁ : TwoSplit t u tu) (p₂ : TwoSplit tu v w)
    (p₃ : TwoSplit u v uv) (p₄ : TwoSplit t uv w) {l : P} (h' : j ≤ l)
    (X : (twoPlane A B C t).Cell i j h p q g) (Y : (twoPlane A B C u).Cell i j h p q g)
    (Z : (twoPlane A B C v).Cell i j h p q g) (X' : (twoPlane A B C t).Cell j l h' p q g)
    (Y' : (twoPlane A B C u).Cell j l h' p q g) (Z' : (twoPlane A B C v).Cell j l h' p q g) :
    (((twoPlaneProd Φ p₂).row p q g).interchange h h' _ _ _ _).hom ≫
        (twoPlaneProd Φ p₂).map g (h.trans h')
          (((twoPlaneProd Φ p₁).row p q g).interchange h h' X Y X' Y').hom (𝟙 _) ≫
          (twoPlaneα Φ p₁ p₂ p₃ p₄ g (h.trans h') _ _ _).hom =
      ((twoPlane A B C w).row p q g).mulHom h h' (twoPlaneα Φ p₁ p₂ p₃ p₄ g h X Y Z).hom
          (twoPlaneα Φ p₁ p₂ p₃ p₄ g h' X' Y' Z').hom ≫
        (((twoPlaneProd Φ p₄).row p q g).interchange h h' _ _ _ _).hom ≫
          (twoPlaneProd Φ p₄).map g (h.trans h') (𝟙 _)
            (((twoPlaneProd Φ p₃).row p q g).interchange h h' Y Z Y' Z').hom := by
  let s := (p₁, p₂, p₃, p₄)
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄ <;>
    (try casesm* Option TwoPart, TwoPart)
  all_goals exact twoα_comp (Φ := Φ.row p q g) s.1 s.2.1 s.2.2.1 s.2.2.2 h h' X Y Z X' Y' Z'

/-- Associativity respects units along `P`. -/
theorem twoPlaneα_unit (p₁ : TwoSplit t u tu) (p₂ : TwoSplit tu v w)
    (p₃ : TwoSplit u v uv) (p₄ : TwoSplit t uv w) (i : P) :
    (((twoPlaneProd Φ p₂).row p q g).unitIso i).hom ≫
        (twoPlaneProd Φ p₂).map g le_rfl (((twoPlaneProd Φ p₁).row p q g).unitIso i).hom (𝟙 _) ≫
          (twoPlaneα Φ p₁ p₂ p₃ p₄ g le_rfl _ _ _).hom =
      (((twoPlaneProd Φ p₄).row p q g).unitIso i).hom ≫
        (twoPlaneProd Φ p₄).map g le_rfl (𝟙 _)
          (((twoPlaneProd Φ p₃).row p q g).unitIso i).hom := by
  let s := (p₁, p₂, p₃, p₄)
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄ <;>
    (try casesm* Option TwoPart, TwoPart)
  all_goals exact twoα_unit (Φ := Φ.row p q g) s.1 s.2.1 s.2.2.1 s.2.2.2 i

/-- Associativity commutes with composition along `Q`. -/
theorem twoPlaneα_vcomp (p₁ : TwoSplit t u tu) (p₂ : TwoSplit tu v w)
    (p₃ : TwoSplit u v uv) (p₄ : TwoSplit t uv w) {r : Q} (g' : q ≤ r)
    (X : (twoPlane A B C t).Cell i j h p q g) (Y : (twoPlane A B C u).Cell i j h p q g)
    (Z : (twoPlane A B C v).Cell i j h p q g) (X' : (twoPlane A B C t).Cell i j h q r g')
    (Y' : (twoPlane A B C u).Cell i j h q r g') (Z' : (twoPlane A B C v).Cell i j h q r g') :
    ((twoPlaneProd Φ p₂).vinterchange g g' h _ _ _ _).hom ≫
        (twoPlaneProd Φ p₂).map (g.trans g') h
          ((twoPlaneProd Φ p₁).vinterchange g g' h X Y X' Y').hom (𝟙 _) ≫
          (twoPlaneα Φ p₁ p₂ p₃ p₄ (g.trans g') h _ _ _).hom =
      ((twoPlane A B C w).vprod g g').map h (twoPlaneα Φ p₁ p₂ p₃ p₄ g h X Y Z).hom
          (twoPlaneα Φ p₁ p₂ p₃ p₄ g' h X' Y' Z').hom ≫
        ((twoPlaneProd Φ p₄).vinterchange g g' h _ _ _ _).hom ≫
          (twoPlaneProd Φ p₄).map (g.trans g') h (𝟙 _)
            ((twoPlaneProd Φ p₃).vinterchange g g' h Y Z Y' Z').hom := by
  let s := (p₁, p₂, p₃, p₄)
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄ <;>
    (try casesm* Option TwoPart, TwoPart)
  all_goals exact twoα_comp (Φ := Φ.col i j h) s.1 s.2.1 s.2.2.1 s.2.2.2 g g' X Y Z X' Y' Z'

/-- Associativity respects units along `Q`. -/
theorem twoPlaneα_vunit (p₁ : TwoSplit t u tu) (p₂ : TwoSplit tu v w)
    (p₃ : TwoSplit u v uv) (p₄ : TwoSplit t uv w) (p : Q) :
    ((twoPlaneProd Φ p₂).vunitIso p h).hom ≫
        (twoPlaneProd Φ p₂).map le_rfl h ((twoPlaneProd Φ p₁).vunitIso p h).hom (𝟙 _) ≫
          (twoPlaneα Φ p₁ p₂ p₃ p₄ le_rfl h _ _ _).hom =
      ((twoPlaneProd Φ p₄).vunitIso p h).hom ≫
        (twoPlaneProd Φ p₄).map le_rfl h (𝟙 _) ((twoPlaneProd Φ p₃).vunitIso p h).hom := by
  let s := (p₁, p₂, p₃, p₄)
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄ <;>
    (try casesm* Option TwoPart, TwoPart)
  all_goals exact twoα_unit (Φ := Φ.col i j h) s.1 s.2.1 s.2.2.1 s.2.2.2 p

/-- Symmetry commutes with composition along `P`. -/
theorem twoPlaneσ_comp (p₁ : TwoSplit t u w) (p₂ : TwoSplit u t w) {l : P} (h' : j ≤ l)
    (X : (twoPlane A B C t).Cell i j h p q g) (Y : (twoPlane A B C u).Cell i j h p q g)
    (X' : (twoPlane A B C t).Cell j l h' p q g) (Y' : (twoPlane A B C u).Cell j l h' p q g) :
    (((twoPlaneProd Φ p₁).row p q g).interchange h h' X Y X' Y').hom ≫
        (twoPlaneσ Φ p₁ p₂ g (h.trans h') _ _).hom =
      ((twoPlane A B C w).row p q g).mulHom h h' (twoPlaneσ Φ p₁ p₂ g h X Y).hom
          (twoPlaneσ Φ p₁ p₂ g h' X' Y').hom ≫
        (((twoPlaneProd Φ p₂).row p q g).interchange h h' Y X Y' X').hom := by
  let s := (p₁, p₂)
  cases p₁ <;> cases p₂ <;> (try casesm* Option TwoPart, TwoPart)
  all_goals exact twoσ_comp (Φ := Φ.row p q g) s.1 s.2 h h' X Y X' Y'

/-- Symmetry respects units along `P`. -/
theorem twoPlaneσ_unit (p₁ : TwoSplit t u w) (p₂ : TwoSplit u t w) (i : P) :
    (((twoPlaneProd Φ p₁).row p q g).unitIso i).hom ≫ (twoPlaneσ Φ p₁ p₂ g le_rfl _ _).hom =
      (((twoPlaneProd Φ p₂).row p q g).unitIso i).hom := by
  have e := twoσ_unit (Φ := Φ.row p q g) p₁ p₂ i
  cases p₁ <;> cases p₂ <;> (try casesm* Option TwoPart, TwoPart)
  all_goals exact e

/-- Symmetry commutes with composition along `Q`. -/
theorem twoPlaneσ_vcomp (p₁ : TwoSplit t u w) (p₂ : TwoSplit u t w) {r : Q} (g' : q ≤ r)
    (X : (twoPlane A B C t).Cell i j h p q g) (Y : (twoPlane A B C u).Cell i j h p q g)
    (X' : (twoPlane A B C t).Cell i j h q r g') (Y' : (twoPlane A B C u).Cell i j h q r g') :
    ((twoPlaneProd Φ p₁).vinterchange g g' h X Y X' Y').hom ≫
        (twoPlaneσ Φ p₁ p₂ (g.trans g') h _ _).hom =
      ((twoPlane A B C w).vprod g g').map h (twoPlaneσ Φ p₁ p₂ g h X Y).hom
          (twoPlaneσ Φ p₁ p₂ g' h X' Y').hom ≫
        ((twoPlaneProd Φ p₂).vinterchange g g' h Y X Y' X').hom := by
  let s := (p₁, p₂)
  cases p₁ <;> cases p₂ <;> (try casesm* Option TwoPart, TwoPart)
  all_goals exact twoσ_comp (Φ := Φ.col i j h) s.1 s.2 g g' X Y X' Y'

/-- Symmetry respects units along `Q`. -/
theorem twoPlaneσ_vunit (p₁ : TwoSplit t u w) (p₂ : TwoSplit u t w) (p : Q) :
    ((twoPlaneProd Φ p₁).vunitIso p h).hom ≫ (twoPlaneσ Φ p₁ p₂ le_rfl h _ _).hom =
      ((twoPlaneProd Φ p₂).vunitIso p h).hom := by
  have e := twoσ_unit (Φ := Φ.col i j h) p₁ p₂ p
  cases p₁ <;> cases p₂ <;> (try casesm* Option TwoPart, TwoPart)
  all_goals exact e

/-- The unit isomorphism commutes with composition along `P`. -/
theorem twoPlaneυ_comp (he : t = none) (p₁ : TwoSplit t u u) {l : P} (h' : j ≤ l)
    (X : (twoPlane A B C u).Cell i j h p q g) (X' : (twoPlane A B C u).Cell j l h' p q g) :
    (((twoPlaneProd Φ p₁).row p q g).interchange h h' _ X _ X').hom ≫
        (twoPlaneProd Φ p₁).map g (h.trans h')
          (((twoPlaneOne A B C he).row p q g).compIso h h').hom (𝟙 _) ≫
          (twoPlaneυ Φ he p₁ g (h.trans h') _).hom =
      ((twoPlane A B C u).row p q g).mulHom h h' (twoPlaneυ Φ he p₁ g h X).hom
          (twoPlaneυ Φ he p₁ g h' X').hom := by
  have e := twoυ_comp (Φ := Φ.row p q g) he p₁ h h'
  subst he
  cases p₁
  casesm* Option TwoPart, TwoPart
  all_goals exact e X X'

/-- The unit isomorphism respects units along `P`. -/
theorem twoPlaneυ_unit (he : t = none) (p₁ : TwoSplit t u u) (i : P) :
    (((twoPlaneProd Φ p₁).row p q g).unitIso i).hom ≫
        (twoPlaneProd Φ p₁).map g le_rfl (((twoPlaneOne A B C he).row p q g).unitIso i).hom
            (𝟙 _) ≫
          (twoPlaneυ Φ he p₁ g le_rfl _).hom = 𝟙 _ := by
  have e := twoυ_unit (Φ := Φ.row p q g) he p₁ i
  subst he
  cases p₁
  casesm* Option TwoPart, TwoPart
  all_goals exact e

/-- The unit isomorphism commutes with composition along `Q`. -/
theorem twoPlaneυ_vcomp (he : t = none) (p₁ : TwoSplit t u u) {r : Q} (g' : q ≤ r)
    (X : (twoPlane A B C u).Cell i j h p q g) (X' : (twoPlane A B C u).Cell i j h q r g') :
    ((twoPlaneProd Φ p₁).vinterchange g g' h _ X _ X').hom ≫
        (twoPlaneProd Φ p₁).map (g.trans g') h ((twoPlaneOne A B C he).vcompIso g g' h).hom
            (𝟙 _) ≫
          (twoPlaneυ Φ he p₁ (g.trans g') h _).hom =
      ((twoPlane A B C u).vprod g g').map h (twoPlaneυ Φ he p₁ g h X).hom
          (twoPlaneυ Φ he p₁ g' h X').hom := by
  have e := twoυ_comp (Φ := Φ.col i j h) he p₁ g g'
  subst he
  cases p₁
  casesm* Option TwoPart, TwoPart
  all_goals exact e X X'

/-- The unit isomorphism respects units along `Q`. -/
theorem twoPlaneυ_vunit (he : t = none) (p₁ : TwoSplit t u u) (p : Q) :
    ((twoPlaneProd Φ p₁).vunitIso p h).hom ≫
        (twoPlaneProd Φ p₁).map le_rfl h ((twoPlaneOne A B C he).vunitIso p h).hom (𝟙 _) ≫
          (twoPlaneυ Φ he p₁ le_rfl h _).hom = 𝟙 _ := by
  have e := twoυ_unit (Φ := Φ.col i j h) he p₁ p
  subst he
  cases p₁
  casesm* Option TwoPart, TwoPart
  all_goals exact e

/-- The pentagon. -/
theorem twoPlaneα_pentagon (a : TwoSplit t u tu) (b : TwoSplit tu v tuv) (c : TwoSplit tuv r w)
    (d : TwoSplit u v uv) (a₁ : TwoSplit t uv tuv) (f : TwoSplit uv r uvr) (f' : TwoSplit t uvr w)
    (a' : TwoSplit v r vr) (b' : TwoSplit u vr uvr) (c' : TwoSplit tu vr w)
    (X : (twoPlane A B C t).Cell i j h p q g) (Y : (twoPlane A B C u).Cell i j h p q g)
    (Z : (twoPlane A B C v).Cell i j h p q g) (O : (twoPlane A B C r).Cell i j h p q g) :
    (twoPlaneProd Φ c).map g h (twoPlaneα Φ a b d a₁ g h X Y Z).hom (𝟙 O) ≫
        (twoPlaneα Φ a₁ c f f' g h X _ O).hom ≫
          (twoPlaneProd Φ f').map g h (𝟙 X) (twoPlaneα Φ d f a' b' g h Y Z O).hom =
      (twoPlaneα Φ b c a' c' g h _ Z O).hom ≫ (twoPlaneα Φ a c' b' f' g h X Y _).hom := by
  let s := (a, b, c, d, a₁)
  let s' := (f, f', a', b', c')
  cases a <;> cases b <;> cases c <;> cases d <;> cases a₁ <;>
    cases f <;> cases f' <;> cases a' <;> cases b' <;> cases c' <;>
    (try casesm* Option TwoPart, TwoPart)
  all_goals
    exact twoα_pentagon (Φ := Φ.row p q g) s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
      s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2 h X Y Z O

/-- The hexagon. -/
theorem twoPlaneσ_hexagon (a : TwoSplit t u tu) (b : TwoSplit tu v w) (c : TwoSplit u v uv)
    (d : TwoSplit t uv w) (a₁ : TwoSplit uv t w) (f : TwoSplit u t tu) (a' : TwoSplit t v tv)
    (b' : TwoSplit u tv w) (c' : TwoSplit v t tv)
    (X : (twoPlane A B C t).Cell i j h p q g) (Y : (twoPlane A B C u).Cell i j h p q g)
    (Z : (twoPlane A B C v).Cell i j h p q g) :
    (twoPlaneα Φ a b c d g h X Y Z).hom ≫ (twoPlaneσ Φ d a₁ g h X _).hom ≫
        (twoPlaneα Φ c a₁ c' b' g h Y Z X).hom =
      (twoPlaneProd Φ b).map g h (twoPlaneσ Φ a f g h X Y).hom (𝟙 Z) ≫
        (twoPlaneα Φ f b a' b' g h Y X Z).hom ≫
          (twoPlaneProd Φ b').map g h (𝟙 Y) (twoPlaneσ Φ a' c' g h X Z).hom := by
  let s := (a, b, c, d, a₁)
  let s' := (f, a', b', c')
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases a₁ <;> cases f <;> cases a' <;> cases b' <;> cases c' <;>
    (try casesm* Option TwoPart, TwoPart)
  all_goals
    exact twoσ_hexagon (Φ := Φ.row p q g) s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
      s'.1 s'.2.1 s'.2.2.1 s'.2.2.2 h X Y Z

/-- Symmetry is an involution. -/
theorem twoPlaneσ_σ (p₁ : TwoSplit t u w) (p₂ : TwoSplit u t w)
    (X : (twoPlane A B C t).Cell i j h p q g) (Y : (twoPlane A B C u).Cell i j h p q g) :
    (twoPlaneσ Φ p₁ p₂ g h X Y).hom ≫ (twoPlaneσ Φ p₂ p₁ g h Y X).hom = 𝟙 _ := by
  have e := twoσ_σ (Φ := Φ.row p q g) p₁ p₂ h
  cases p₁ <;> cases p₂ <;> (try casesm* Option TwoPart, TwoPart)
  all_goals exact e X Y

/-- The triangle. -/
theorem twoPlaneα_υ (he : r = none) (a : TwoSplit r t t) (b : TwoSplit t u w)
    (c : TwoSplit r w w) (X : (twoPlane A B C t).Cell i j h p q g)
    (Y : (twoPlane A B C u).Cell i j h p q g) :
    (twoPlaneα Φ a b b c g h _ X Y).hom ≫ (twoPlaneυ Φ he c g h _).hom =
      (twoPlaneProd Φ b).map g h (twoPlaneυ Φ he a g h X).hom (𝟙 Y) := by
  have e := twoα_υ (Φ := Φ.row p q g) he a b c h
  cases a; cases b <;> cases c <;>
    (try casesm* Option TwoPart, TwoPart)
  all_goals exact e X Y

end Laws

namespace GridData

/-- The grid on two points of a product of planes, with canonical unit data. -/
def ofProduct : GridData k 2 P Q where
  plane S := twoPlane A B C (twoColour S)
  prod s := twoPlaneProd Φ (.ofSum s)
  one hS := twoPlaneOne A B C (twoColour_eq_none hS)
  α h₁ h₂ h₃ h₄ _ _ g _ _ h :=
    twoPlaneα Φ (.ofSum h₁) (.ofSum h₂) (.ofSum h₃) (.ofSum h₄) g h
  σ h₁ h₂ _ _ g _ _ h := twoPlaneσ Φ (.ofSum h₁) (.ofSum h₂) g h
  υ hE h₁ _ _ g _ _ h := twoPlaneυ Φ (twoColour_eq_none hE) (.ofSum h₁) g h
  α_naturality _ _ _ _ _ _ g _ _ h _ _ f _ _ f' _ _ f'' :=
    twoPlaneα_naturality g h _ _ _ _ f f' f''
  σ_naturality _ _ _ _ g _ _ h _ _ f _ _ f' := twoPlaneσ_naturality g h _ _ f f'
  υ_naturality _ _ _ _ g _ _ h _ _ f := twoPlaneυ_naturality g h _ _ f
  α_comp _ _ _ _ _ _ g _ _ _ h h' := twoPlaneα_comp g h _ _ _ _ h'
  α_unit _ _ _ _ _ _ g i := twoPlaneα_unit g _ _ _ _ i
  α_vcomp _ _ _ _ _ _ _ g g' _ _ h := twoPlaneα_vcomp g h _ _ _ _ g'
  α_vunit _ _ _ _ p _ _ h := twoPlaneα_vunit h _ _ _ _ p
  σ_comp _ _ _ _ g _ _ _ h h' := twoPlaneσ_comp g h _ _ h'
  σ_unit _ _ _ _ g i := twoPlaneσ_unit g _ _ i
  σ_vcomp _ _ _ _ _ g g' _ _ h := twoPlaneσ_vcomp g h _ _ g'
  σ_vunit _ _ p _ _ h := twoPlaneσ_vunit h _ _ p
  υ_comp _ _ _ _ g _ _ _ h h' := twoPlaneυ_comp g h _ _ h'
  υ_unit _ _ _ _ g i := twoPlaneυ_unit g _ _ i
  υ_vcomp _ _ _ _ _ g g' _ _ h := twoPlaneυ_vcomp g h _ _ g'
  υ_vunit _ _ p _ _ h := twoPlaneυ_vunit h _ _ p
  α_pentagon _ _ _ _ _ _ _ _ _ _ _ _ g _ _ h := twoPlaneα_pentagon g h _ _ _ _ _ _ _ _ _ _
  σ_hexagon _ _ _ _ _ _ _ _ _ _ _ g _ _ h := twoPlaneσ_hexagon g h _ _ _ _ _ _ _ _ _
  σ_σ _ _ _ _ g _ _ h := twoPlaneσ_σ g h _ _
  α_υ _ _ _ _ _ _ g _ _ h := twoPlaneα_υ g h _ _ _ _

end GridData

end BraidedDualizability.BrTensModel

end
