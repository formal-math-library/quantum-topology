import Canon.PrTensor.Presentation.Proofs.Model.LevelHomProduct
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PlaneHomProduct
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.UnitHom
import Canon.PrTensor.Presentation.Proofs.Model4.Product.GridTwoFaces

/-!
# A product of morphisms of planes as a morphism of grids on two points

Along two products of planes, a product of morphisms gives a morphism between the grids on two
points: the morphism of a colour at every subset and, on every box, the comparisons of the product
of rows, which are also those of the product of columns. Compatible icons give icons.

## Main definitions

* `BraidedDualizability.BrTensModel.GridHom.ofProductHom`: the morphism of grids;
* `BraidedDualizability.BrTensModel.GridHom.ofProductIcon`: the icon of compatible icons.

## Main results

* `BraidedDualizability.BrTensModel.GridHom.pullback_ofProductHom`: on one colour a product of
  morphisms is the morphism of that colour;
* `BraidedDualizability.BrTensModel.GridHom.pullback_id_ofProductHom`: restrictions of the morphism
  are those of the restricted product of morphisms.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.BrTensModel

open Canon TensModel TensModel.UnitVect TensModel.UnitVect.Copower

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q]
  {A B C A' B' C' : Plane k P Q}

/-- The morphism of the planes of a colour of two points. -/
def twoPlaneHom (F : PlaneHom A A') (G : PlaneHom B B') (H : PlaneHom C C') :
    ∀ c : Option TwoPart, PlaneHom (twoPlane A B C c) (twoPlane A' B' C' c)
  | none => PlaneHom.id (trivialPlane k P Q)
  | some .fst => F
  | some .snd => G
  | some .both => H

variable {Φ : PlaneProduct A B C} {Ψ : PlaneProduct A' B' C'} {F : PlaneHom A A'}
  {G : PlaneHom B B'} {H : PlaneHom C C'} (e : PlaneProductHom Φ Ψ F G H)

/-- The comparison of the products of splittings, on a box that of the products of rows. -/
def twoPlaneν : ∀ {t u w : Option TwoPart} (c : TwoSplit t u w) {p q : Q} (g : p ≤ q) {i j : P}
    (h : i ≤ j) (X : (twoPlane A B C t).Cell i j h p q g)
    (Y : (twoPlane A B C u).Cell i j h p q g),
    (twoPlaneProd Ψ c).obj g h (((twoPlaneHom F G H t).box g h).obj X)
        (((twoPlaneHom F G H u).box g h).obj Y) ≅
      ((twoPlaneHom F G H w).box g h).obj ((twoPlaneProd Φ c).obj g h X Y)
  | _, _, _, .left none, p, q, g, _, _, h, X, Y => twoν (e.row p q g) (.left none) h X Y
  | _, _, _, .left (some .fst), p, q, g, _, _, h, X, Y =>
      twoν (e.row p q g) (.left (some .fst)) h X Y
  | _, _, _, .left (some .snd), p, q, g, _, _, h, X, Y =>
      twoν (e.row p q g) (.left (some .snd)) h X Y
  | _, _, _, .left (some .both), p, q, g, _, _, h, X, Y =>
      twoν (e.row p q g) (.left (some .both)) h X Y
  | _, _, _, .right .fst, p, q, g, _, _, h, X, Y => twoν (e.row p q g) (.right .fst) h X Y
  | _, _, _, .right .snd, p, q, g, _, _, h, X, Y => twoν (e.row p q g) (.right .snd) h X Y
  | _, _, _, .right .both, p, q, g, _, _, h, X, Y => twoν (e.row p q g) (.right .both) h X Y
  | _, _, _, .pair, p, q, g, _, _, h, X, Y => twoν (e.row p q g) .pair h X Y
  | _, _, _, .swap, p, q, g, _, _, h, X, Y => twoν (e.row p q g) .swap h X Y

variable (F G H) in
/-- The comparison of the points of the empty colour. -/
def twoPlaneOneIso : ∀ {c : Option TwoPart} (hc : c = none) {p q : Q} (g : p ≤ q) {i j : P}
    (h : i ≤ j),
    (twoPlaneOne A' B' C' hc).cell i j h p q g ≅
      ((twoPlaneHom F G H c).box g h).obj ((twoPlaneOne A B C hc).cell i j h p q g)
  | none, _, _, _, _, _, _, _ => Iso.refl _

section Laws

variable {e} {t u v tu uv w : Option TwoPart} {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)

/-- The comparison of products is natural. -/
theorem twoPlaneν_naturality (c : TwoSplit t u w)
    {X X' : (twoPlane A B C t).Cell i j h p q g} (f : X ⟶ X')
    {Y Y' : (twoPlane A B C u).Cell i j h p q g} (f' : Y ⟶ Y') :
    (twoPlaneProd Ψ c).map g h (((twoPlaneHom F G H t).box g h).map f)
        (((twoPlaneHom F G H u).box g h).map f') ≫ (twoPlaneν e c g h X' Y').hom =
      (twoPlaneν e c g h X Y).hom ≫
        ((twoPlaneHom F G H w).box g h).map ((twoPlaneProd Φ c).map g h f f') := by
  have d := fun X X' ↦ twoν_naturality (e.row p q g) c h (X := X) (X' := X')
  cases c <;> (try casesm* Option TwoPart, TwoPart)
  all_goals exact d _ _ f f'

/-- The comparison of products commutes with composition along `P`. -/
theorem twoPlaneν_comp (c : TwoSplit t u w) {l : P} (h' : j ≤ l)
    (X : (twoPlane A B C t).Cell i j h p q g) (Y : (twoPlane A B C u).Cell i j h p q g)
    (X' : (twoPlane A B C t).Cell j l h' p q g) (Y' : (twoPlane A B C u).Cell j l h' p q g) :
    (((twoPlaneProd Ψ c).row p q g).interchange h h' _ _ _ _).hom ≫
        (twoPlaneProd Ψ c).map g (h.trans h') (((twoPlaneHom F G H t).row p q g).μ h h' X X').hom
          (((twoPlaneHom F G H u).row p q g).μ h h' Y Y').hom ≫
          (twoPlaneν e c g (h.trans h') _ _).hom =
      ((twoPlane A' B' C' w).row p q g).mulHom h h' (twoPlaneν e c g h X Y).hom
          (twoPlaneν e c g h' X' Y').hom ≫
        (((twoPlaneHom F G H w).row p q g).μ h h' _ _).hom ≫
          ((twoPlaneHom F G H w).box g (h.trans h')).map
            (((twoPlaneProd Φ c).row p q g).interchange h h' X Y X' Y').hom := by
  have d := twoν_comp (e.row p q g) c h h'
  cases c <;> (try casesm* Option TwoPart, TwoPart)
  all_goals exact d X Y X' Y'

/-- The comparison of products respects units along `P`. -/
theorem twoPlaneν_unit (c : TwoSplit t u w) (i : P) :
    (((twoPlaneProd Ψ c).row p q g).unitIso i).hom ≫
        (twoPlaneProd Ψ c).map g le_rfl (((twoPlaneHom F G H t).row p q g).ε i).hom
          (((twoPlaneHom F G H u).row p q g).ε i).hom ≫ (twoPlaneν e c g le_rfl _ _).hom =
      (((twoPlaneHom F G H w).row p q g).ε i).hom ≫
        ((twoPlaneHom F G H w).box g le_rfl).map
          (((twoPlaneProd Φ c).row p q g).unitIso i).hom := by
  have d := twoν_unit (e.row p q g) c i
  cases c <;> (try casesm* Option TwoPart, TwoPart)
  all_goals exact d

/-- The comparison of products commutes with composition along `Q`. -/
theorem twoPlaneν_vcomp (c : TwoSplit t u w) {r : Q} (g' : q ≤ r)
    (X : (twoPlane A B C t).Cell i j h p q g) (Y : (twoPlane A B C u).Cell i j h p q g)
    (X' : (twoPlane A B C t).Cell i j h q r g') (Y' : (twoPlane A B C u).Cell i j h q r g') :
    ((twoPlaneProd Ψ c).vinterchange g g' h _ _ _ _).hom ≫
        (twoPlaneProd Ψ c).map (g.trans g') h ((twoPlaneHom F G H t).vμ g g' h X X').hom
          ((twoPlaneHom F G H u).vμ g g' h Y Y').hom ≫
          (twoPlaneν e c (g.trans g') h _ _).hom =
      ((twoPlane A' B' C' w).vprod g g').map h (twoPlaneν e c g h X Y).hom
          (twoPlaneν e c g' h X' Y').hom ≫
        ((twoPlaneHom F G H w).vμ g g' h _ _).hom ≫
          ((twoPlaneHom F G H w).box (g.trans g') h).map
            ((twoPlaneProd Φ c).vinterchange g g' h X Y X' Y').hom := by
  have d := twoν_comp (e.col i j h) c g g'
  cases c <;> (try casesm* Option TwoPart, TwoPart)
  all_goals exact d X Y X' Y'

/-- The comparison of products respects units along `Q`. -/
theorem twoPlaneν_vunit (c : TwoSplit t u w) (p : Q) :
    ((twoPlaneProd Ψ c).vunitIso p h).hom ≫
        (twoPlaneProd Ψ c).map le_rfl h ((twoPlaneHom F G H t).vε p h).hom
          ((twoPlaneHom F G H u).vε p h).hom ≫ (twoPlaneν e c le_rfl h _ _).hom =
      ((twoPlaneHom F G H w).vε p h).hom ≫
        ((twoPlaneHom F G H w).box le_rfl h).map ((twoPlaneProd Φ c).vunitIso p h).hom := by
  have d := twoν_unit (e.col i j h) c p
  cases c <;> (try casesm* Option TwoPart, TwoPart)
  all_goals exact d

/-- The comparison of the points commutes with composition along `P`. -/
theorem twoPlaneOneIso_comp {c : Option TwoPart} (hc : c = none) {l : P} (h' : j ≤ l) :
    (((twoPlaneOne A' B' C' hc).row p q g).compIso h h').hom ≫
        (twoPlaneOneIso F G H hc g (h.trans h')).hom =
      ((twoPlane A' B' C' c).row p q g).mulHom h h' (twoPlaneOneIso F G H hc g h).hom
          (twoPlaneOneIso F G H hc g h').hom ≫
        (((twoPlaneHom F G H c).row p q g).μ h h' _ _).hom ≫
          ((twoPlaneHom F G H c).box g (h.trans h')).map
            (((twoPlaneOne A B C hc).row p q g).compIso h h').hom := by
  subst hc
  exact colourOneIso_comp (CollageHom.id (trivialCollage k P)) rfl h h'

/-- The comparison of the points respects units along `P`. -/
theorem twoPlaneOneIso_unit {c : Option TwoPart} (hc : c = none) (i : P) :
    (((twoPlaneOne A' B' C' hc).row p q g).unitIso i).hom ≫
        (twoPlaneOneIso F G H hc g le_rfl).hom =
      (((twoPlaneHom F G H c).row p q g).ε i).hom ≫
        ((twoPlaneHom F G H c).box g le_rfl).map
          (((twoPlaneOne A B C hc).row p q g).unitIso i).hom := by
  subst hc
  exact colourOneIso_unit (CollageHom.id (trivialCollage k P)) rfl i

/-- The comparison of the points commutes with composition along `Q`. -/
theorem twoPlaneOneIso_vcomp {c : Option TwoPart} (hc : c = none) {r : Q} (g' : q ≤ r) :
    ((twoPlaneOne A' B' C' hc).vcompIso g g' h).hom ≫
        (twoPlaneOneIso F G H hc (g.trans g') h).hom =
      ((twoPlane A' B' C' c).vprod g g').map h (twoPlaneOneIso F G H hc g h).hom
          (twoPlaneOneIso F G H hc g' h).hom ≫
        ((twoPlaneHom F G H c).vμ g g' h _ _).hom ≫
          ((twoPlaneHom F G H c).box (g.trans g') h).map
            ((twoPlaneOne A B C hc).vcompIso g g' h).hom := by
  subst hc
  exact colourOneIso_comp (CollageHom.id (trivialCollage k Q)) rfl g g'

/-- The comparison of the points respects units along `Q`. -/
theorem twoPlaneOneIso_vunit {c : Option TwoPart} (hc : c = none) (p : Q) :
    ((twoPlaneOne A' B' C' hc).vunitIso p h).hom ≫
        (twoPlaneOneIso F G H hc le_rfl h).hom =
      ((twoPlaneHom F G H c).vε p h).hom ≫
        ((twoPlaneHom F G H c).box le_rfl h).map ((twoPlaneOne A B C hc).vunitIso p h).hom := by
  subst hc
  exact colourOneIso_unit (CollageHom.id (trivialCollage k Q)) rfl p

/-- The comparisons respect associativity. -/
theorem twoPlaneν_α (p₁ : TwoSplit t u tu) (p₂ : TwoSplit tu v w) (p₃ : TwoSplit u v uv)
    (p₄ : TwoSplit t uv w) (X : (twoPlane A B C t).Cell i j h p q g)
    (Y : (twoPlane A B C u).Cell i j h p q g) (Z : (twoPlane A B C v).Cell i j h p q g) :
    (twoPlaneProd Ψ p₂).map g h (twoPlaneν e p₁ g h X Y).hom (𝟙 _) ≫
        (twoPlaneν e p₂ g h _ Z).hom ≫
          ((twoPlaneHom F G H w).box g h).map (twoPlaneα Φ p₁ p₂ p₃ p₄ g h X Y Z).hom =
      (twoPlaneα Ψ p₁ p₂ p₃ p₄ g h _ _ _).hom ≫
        (twoPlaneProd Ψ p₄).map g h (𝟙 _) (twoPlaneν e p₃ g h Y Z).hom ≫
          (twoPlaneν e p₄ g h X _).hom := by
  have d := twoν_α (e.row p q g) p₁ p₂ p₃ p₄ h
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄ <;>
    (try casesm* Option TwoPart, TwoPart)
  all_goals exact d X Y Z

/-- The comparisons respect symmetry. -/
theorem twoPlaneν_σ (p₁ : TwoSplit t u w) (p₂ : TwoSplit u t w)
    (X : (twoPlane A B C t).Cell i j h p q g) (Y : (twoPlane A B C u).Cell i j h p q g) :
    (twoPlaneν e p₁ g h X Y).hom ≫
        ((twoPlaneHom F G H w).box g h).map (twoPlaneσ Φ p₁ p₂ g h X Y).hom =
      (twoPlaneσ Ψ p₁ p₂ g h _ _).hom ≫ (twoPlaneν e p₂ g h Y X).hom := by
  have d := twoν_σ (e.row p q g) p₁ p₂ h
  cases p₁ <;> cases p₂ <;> (try casesm* Option TwoPart, TwoPart)
  all_goals exact d X Y

/-- The comparisons respect the unit isomorphisms. -/
theorem twoPlaneν_υ (ht : t = none) (c : TwoSplit t u u)
    (X : (twoPlane A B C u).Cell i j h p q g) :
    (twoPlaneProd Ψ c).map g h (twoPlaneOneIso F G H ht g h).hom (𝟙 _) ≫
        (twoPlaneν e c g h _ X).hom ≫
          ((twoPlaneHom F G H u).box g h).map (twoPlaneυ Φ ht c g h X).hom =
      (twoPlaneυ Ψ ht c g h _).hom := by
  have d := twoν_υ (e.row p q g) ht c h
  subst ht
  cases c
  casesm* Option TwoPart, TwoPart
  all_goals exact d X

end Laws

section Icon

variable {e} {F' : PlaneHom A A'} {G' : PlaneHom B B'} {H' : PlaneHom C C'}
  {e' : PlaneProductHom Φ Ψ F' G' H'} (η : F ⟶ F') (η' : G ⟶ G') (ζ : H ⟶ H')

/-- The icon of a colour of two points. -/
def twoPlaneIcon : ∀ c, twoPlaneHom F G H c ⟶ twoPlaneHom F' G' H' c
  | none => 𝟙 (PlaneHom.id (trivialPlane k P Q))
  | some .fst => η
  | some .snd => η'
  | some .both => ζ

variable {η η' ζ}

/-- Compatible icons commute with the comparisons of products. -/
theorem twoPlaneIcon_ν
    (he : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : A.Cell i j h p q g)
      (Y : B.Cell i j h p q g),
      ((e.row p q g).iso h X Y).hom ≫ PlaneHom.Icon.cellApp ζ g h (Φ.obj g h X Y) =
        Ψ.map g h (PlaneHom.Icon.cellApp η g h X) (PlaneHom.Icon.cellApp η' g h Y) ≫
          ((e'.row p q g).iso h X Y).hom)
    {t u w : Option TwoPart} (c : TwoSplit t u w) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)
    (X : (twoPlane A B C t).Cell i j h p q g) (Y : (twoPlane A B C u).Cell i j h p q g) :
    (twoPlaneν e c g h X Y).hom ≫ PlaneHom.Icon.cellApp (twoPlaneIcon η η' ζ w) g h
        ((twoPlaneProd Φ c).obj g h X Y) =
      (twoPlaneProd Ψ c).map g h (PlaneHom.Icon.cellApp (twoPlaneIcon η η' ζ t) g h X)
          (PlaneHom.Icon.cellApp (twoPlaneIcon η η' ζ u) g h Y) ≫
        (twoPlaneν e' c g h X Y).hom := by
  have d := twoIcon_ν (e.row p q g) (η := η.app p q g) (η' := η'.app p q g)
    (ζ := ζ.app p q g) (e'.row p q g) (fun h X Y ↦ he g h X Y) c h
  cases c <;> (try casesm* Option TwoPart, TwoPart)
  all_goals exact d X Y

/-- Icons commute with the comparisons of the points. -/
theorem twoPlaneIcon_one {c : Option TwoPart} (hc : c = none) {p q : Q} (g : p ≤ q) {i j : P}
    (h : i ≤ j) :
    (twoPlaneOneIso F G H hc g h).hom ≫ PlaneHom.Icon.cellApp (twoPlaneIcon η η' ζ c) g h
        ((twoPlaneOne A B C hc).cell i j h p q g) =
      (twoPlaneOneIso F' G' H' hc g h).hom := by
  subst hc
  exact Category.id_comp _

end Icon

/-- On one colour the morphism of a colour is that of the colour's morphism. -/
theorem twoPlaneHom_colourAt (F : PlaneHom A A') (G : PlaneHom B B') (H : PlaneHom C C')
    (p : TwoPart) (b : Bool) :
    HEq (twoPlaneHom F G H (colourAt (some p) b))
      (colourPlaneHom (twoPlaneHom F G H (some p)) b) := by
  cases b <;> rfl

/-- On one colour the comparisons of products are those of its morphism. -/
theorem twoPlaneν_colourAt (p : TwoPart) {t u w : Option TwoPart} {b₁ b₂ b : Bool}
    (c : TwoSplit t u w) (c' : ColourSplit b₁ b₂ b) (ht : t = colourAt (some p) b₁)
    (hu : u = colourAt (some p) b₂) (hw : w = colourAt (some p) b) {q q' : Q} (g : q ≤ q')
    {i j : P} (h : i ≤ j) (X : (twoPlane A B C t).Cell i j h q q' g)
    (Y : (twoPlane A B C u).Cell i j h q q' g)
    (X' : (colourPlane (twoPlane A B C (some p)) b₁).Cell i j h q q' g)
    (Y' : (colourPlane (twoPlane A B C (some p)) b₂).Cell i j h q q' g) (hX : HEq X X')
    (hY : HEq Y Y') :
    HEq (twoPlaneν e c g h X Y)
      (colourPlaneν (twoPlaneHom F G H (some p)) g h c' X' Y') := by
  subst ht hu hw
  cases c' with
  | left =>
    obtain rfl : c = .left _ := Subsingleton.elim _ _
    cases b₂ <;> cases p <;> cases eq_of_heq hX <;> cases eq_of_heq hY <;> rfl
  | right =>
    obtain rfl : c = .right p := Subsingleton.elim _ _
    cases p <;> cases eq_of_heq hX <;> cases eq_of_heq hY <;> rfl

/-- Restriction of a product of morphisms along monotone maps of both preorders. -/
def PlaneProductHom.restrict {P' Q' : Type} [Preorder P'] [Preorder Q'] (f : P' →o P)
    (d : Q' →o Q) :
    PlaneProductHom (Φ.restrict f d) (Ψ.restrict f d) (F.restrict f d) (G.restrict f d)
      (H.restrict f d) where
  row p q g := (e.row (d p) (d q) (d.monotone g)).restrict f
  iso_vcomp g g' _ _ h := e.iso_vcomp (d.monotone g) (d.monotone g') (f.monotone h)
  iso_vunit p _ _ h := e.iso_vunit (d p) (f.monotone h)

/-- The morphism of a colour restricts to that of the restricted morphisms. -/
theorem twoPlaneHom_restrict {P' Q' : Type} [Preorder P'] [Preorder Q'] (f : P' →o P)
    (d : Q' →o Q) (F : PlaneHom A A') (G : PlaneHom B B') (H : PlaneHom C C')
    (c : Option TwoPart) :
    HEq ((twoPlaneHom F G H c).restrict f d)
      (twoPlaneHom (F.restrict f d) (G.restrict f d) (H.restrict f d) c) := by
  obtain _ | _ | _ | _ := c <;> rfl

namespace GridHom

/-- The morphism of grids on two points of a product of morphisms of planes. -/
def ofProductHom : GridHom (GridData.ofProduct Φ) (GridData.ofProduct Ψ) where
  hom S := twoPlaneHom F G H (twoColour S)
  ν s _ _ g _ _ h := twoPlaneν e (.ofSum s) g h
  oneIso hS _ _ g _ _ h := twoPlaneOneIso F G H (twoColour_eq_none hS) g h
  ν_naturality _ _ _ g _ _ h _ _ f _ _ f' := twoPlaneν_naturality g h _ f f'
  ν_comp _ _ _ g _ _ _ h h' := twoPlaneν_comp g h _ h'
  ν_unit _ _ _ g i := twoPlaneν_unit g _ i
  ν_vcomp _ _ _ _ g g' _ _ h := twoPlaneν_vcomp g h _ g'
  ν_vunit _ p _ _ h := twoPlaneν_vunit h _ p
  oneIso_comp hS _ _ g _ _ _ h h' := twoPlaneOneIso_comp g h (twoColour_eq_none hS) h'
  oneIso_unit hS _ _ g i := twoPlaneOneIso_unit g (twoColour_eq_none hS) i
  oneIso_vcomp hS _ _ _ g g' _ _ h := twoPlaneOneIso_vcomp g h (twoColour_eq_none hS) g'
  oneIso_vunit hS p _ _ h := twoPlaneOneIso_vunit h (twoColour_eq_none hS) p
  ν_α _ _ _ _ _ _ g _ _ h := twoPlaneν_α g h _ _ _ _
  ν_σ _ _ _ _ g _ _ h := twoPlaneν_σ g h _ _
  ν_υ _ _ _ _ g _ _ h := twoPlaneν_υ g h _ _

/-- Compatible icons as an icon of the products of morphisms. -/
def ofProductIcon {F' : PlaneHom A A'} {G' : PlaneHom B B'} {H' : PlaneHom C C'} {η : F ⟶ F'}
    {η' : G ⟶ G'} {ζ : H ⟶ H'} (e' : PlaneProductHom Φ Ψ F' G' H')
    (he : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : A.Cell i j h p q g)
      (Y : B.Cell i j h p q g),
      ((e.row p q g).iso h X Y).hom ≫ PlaneHom.Icon.cellApp ζ g h (Φ.obj g h X Y) =
        Ψ.map g h (PlaneHom.Icon.cellApp η g h X) (PlaneHom.Icon.cellApp η' g h Y) ≫
          ((e'.row p q g).iso h X Y).hom) :
    ofProductHom e ⟶ ofProductHom e' where
  app S := twoPlaneIcon η η' ζ (twoColour S)
  ν_comm s _ _ g _ _ h X Y := twoPlaneIcon_ν he (.ofSum s) g h X Y
  oneIso_comm hS _ _ g _ _ h := twoPlaneIcon_one (twoColour_eq_none hS) g h

/-- A product of morphisms restricts to that of the restricted morphisms. -/
theorem pullback_id_ofProductHom {P' Q' : Type} [Preorder P'] [Preorder Q'] (f : P' →o P)
    (d : Q' →o Q) :
    HEq ((ofProductHom e).pullback (ColourMap.id 2) f d) (ofProductHom (e.restrict f d)) := by
  refine heq_of_heq (GridData.pullback_id_ofProduct Φ f d) (GridData.pullback_id_ofProduct Ψ f d)
    (fun S ↦ twoPlaneHom_restrict f d F G H (twoColour S))
    (fun {T U W} s p q g i j h X Y X' Y' hX hY ↦ ?_) fun {S} hS p q g i j h ↦ ?_
  · change HEq (twoPlaneν e (.ofSum s) (d.monotone g) (f.monotone h) X Y)
      (twoPlaneν (e.restrict f d) (.ofSum s) g h X' Y')
    generalize TwoSplit.ofSum s = c
    revert c X Y X' Y'
    change ∀ (X : (twoPlane A B C (twoColour T)).Cell (f i) (f j) (f.monotone h) (d p) (d q)
        (d.monotone g)) (Y : (twoPlane A B C (twoColour U)).Cell (f i) (f j) (f.monotone h) (d p)
        (d q) (d.monotone g))
      (X' : (twoPlane (A.restrict f d) (B.restrict f d) (C.restrict f d) (twoColour T)).Cell i j h
        p q g)
      (Y' : (twoPlane (A.restrict f d) (B.restrict f d) (C.restrict f d) (twoColour U)).Cell i j h
        p q g), HEq X X' → HEq Y Y' →
        ∀ c : TwoSplit (twoColour T) (twoColour U) (twoColour W), _
    generalize twoColour T = t, twoColour U = u, twoColour W = w
    intro X Y X' Y' hX hY c
    cases c <;> (try casesm* Option TwoPart, TwoPart) <;>
      cases eq_of_heq hX <;> cases eq_of_heq hY <;> rfl
  · change HEq (twoPlaneOneIso F G H (twoColour_eq_none hS) (d.monotone g) (f.monotone h))
      (twoPlaneOneIso (F.restrict f d) (G.restrict f d) (H.restrict f d) (twoColour_eq_none hS)
        g h)
    generalize twoColour_eq_none hS = hc
    revert hc
    generalize twoColour S = c
    rintro rfl
    rfl

section Colour

variable (φ : ColourMap 1 2) (p : TwoPart)

/-- On one colour the grid of a product is that of the plane of the colour. -/
theorem _root_.BraidedDualizability.BrTensModel.GridData.pullback_colour_ofProduct
    {A B C : Plane k P Q} (Φ : PlaneProduct A B C)
    (hc : twoColour (φ.toFun (fullColour 1)) = some p) :
    (GridData.ofProduct Φ).pullback φ OrderHom.id OrderHom.id =
      GridData.ofPlane (twoPlane A B C (some p)) :=
  ((GridData.hasCanonicalUnits_ofProduct Φ).pullback _ _ _).eq_ofPlane.trans
    (congrArg (fun c ↦ GridData.ofPlane (twoPlane A B C c)) hc)

/-- On one colour a product of morphisms is the morphism of that colour. -/
theorem pullback_ofProductHom (hc : twoColour (φ.toFun (fullColour 1)) = some p) :
    HEq ((ofProductHom e).pullback φ OrderHom.id OrderHom.id)
      (ofPlaneHom (twoPlaneHom F G H (some p))) := by
  have hs : ∀ S : Fin 1 → Bool, twoColour (φ.toFun S) = colourAt (some p) (S 0) := fun S ↦ by
    rw [LevelData.twoColour_toFun φ S, hc]
  refine heq_of_heq (GridData.pullback_colour_ofProduct φ p Φ hc)
    (GridData.pullback_colour_ofProduct φ p Ψ hc) (fun S ↦ ?_)
    (fun {T U W} s _ _ g _ _ h X Y X' Y' hX hY ↦
      twoPlaneν_colourAt e p _ (.ofSum (s 0)) (hs T) (hs U) (hs W) g h X Y X' Y' hX hY)
    fun {S} hS q q' g i j h ↦ ?_
  · refine (PlaneHom.heq_restrict_id (twoPlaneHom F G H (twoColour (φ.toFun S)))).trans ?_
    rw [hs S]
    exact twoPlaneHom_colourAt F G H p (S 0)
  · change HEq (twoPlaneOneIso F G H (twoColour_eq_none (φ.map_empty hS)) g h)
      (colourPlaneOneIso (twoPlaneHom F G H (some p)) g h (hS 0))
    generalize twoColour_eq_none (φ.map_empty hS) = h₁, hS 0 = h₂
    revert h₁ h₂
    generalize twoColour (φ.toFun S) = a, S 0 = b
    rintro rfl rfl
    rfl

end Colour

end GridHom

end BraidedDualizability.BrTensModel

end
