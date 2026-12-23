import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Zigzag

/-!
# Elbows, Morse cells and cusps, with the relations between them

The data carried by the point of a 2-dimensional bordism bicategory, in any symmetric monoidal
bicategory: elbows in each of the two orders of their ends, saddles, cups, caps and cusps.
The boundaries of the relations among them (Morse, cusp inversion, swallowtail, cusp flip) are
formed here once, for the oriented and the unoriented presentations.
-/

namespace Canon.Bord2

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B]

/-- Two 2-morphisms in opposite directions, not asked to be inverse. -/
abbrev CellPair {x y : B} (f g : x ⟶ y) : Type w :=
  (f ⟶ g) × (g ⟶ f)

/-- From the first to the second. -/
abbrev CellPair.hom {x y : B} {f g : x ⟶ y} (p : CellPair f g) : f ⟶ g :=
  p.1

/-- From the second to the first. -/
abbrev CellPair.inv {x y : B} {f g : x ⟶ y} (p : CellPair f g) : g ⟶ f :=
  p.2

/-- The two cells of a pair with the boundary moved along 2-isomorphisms. -/
abbrev CellPair.congr {x y : B} {f f' g g' : x ⟶ y} (p : CellPair f g) (i : f' ≅ f)
    (j : g' ≅ g) : CellPair f' g' :=
  ⟨i.hom ≫ p.hom ≫ j.inv, j.hom ≫ p.inv ≫ i.inv⟩

/-- Objects `a`, `b` with elbows in both orders of their ends, and for each order the Morse cells
and a pair of cusp cells on each zigzag: the 2-morphism generators of 2-dimensional bordisms with
either orientation. For a cusp pair, `hom` cancels a zigzag and `inv` creates one; for a saddle,
`hom` separates two elbows and `inv` creates them; `cup` creates a circle and `cap` removes one.


-/
structure ElbowCells (a b : B) (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj a b)
    (e' : tensorObj b a ⟶ unit) (c' : unit ⟶ tensorObj b a) where
  /-- The saddles on the first elbows. -/
  saddle : CellPair (e ≫ c) (𝟙 (tensorObj a b))
  /-- The saddles on the turned elbows. -/
  saddle' : CellPair (e' ≫ c') (𝟙 (tensorObj b a))
  /-- The creation of a circle. -/
  cup : 𝟙 unit ⟶ c ≫ e
  /-- The removal of a circle. -/
  cap : c ≫ e ⟶ 𝟙 unit
  /-- The cusps on the zigzag of `a`. -/
  cuspFst : CellPair (zigzagFst e c') (𝟙 a)
  /-- The cusps on the zigzag of `b`. -/
  cuspSnd : CellPair (zigzagSnd e c') (𝟙 b)
  /-- The cusps on the turned zigzag of `a`. -/
  cuspFst' : CellPair (zigzagSnd e' c) (𝟙 a)
  /-- The cusps on the turned zigzag of `b`. -/
  cuspSnd' : CellPair (zigzagFst e' c) (𝟙 b)
  /-- The creation of a circle on the turned elbows. -/
  cup' : 𝟙 unit ⟶ c' ≫ e'
  /-- The removal of a circle on the turned elbows. -/
  cap' : c' ≫ e' ⟶ 𝟙 unit

namespace ElbowCells

variable {a b : B} {e : tensorObj a b ⟶ unit} {c : unit ⟶ tensorObj a b}
  {e' : tensorObj b a ⟶ unit} {c' : unit ⟶ tensorObj b a} (d : ElbowCells a b e c e' c')

/-- The same cells with the roles of the two objects exchanged. -/
abbrev turn : ElbowCells b a e' c' e c where
  saddle := d.saddle'
  saddle' := d.saddle
  cup := d.cup'
  cap := d.cap'
  cuspFst := d.cuspSnd'
  cuspSnd := d.cuspFst'
  cuspFst' := d.cuspSnd
  cuspSnd' := d.cuspFst
  cup' := d.cup
  cap' := d.cap

/-- A circle is born and a saddle removes it: a 2-morphism from the coevaluation to itself. -/
abbrev cupSaddle : c ⟶ c :=
  (λ_ c).inv ≫ d.cup ▷ c ⊗≫ c ◁ d.saddle.hom ≫ (ρ_ c).hom

/-- A circle is born and a saddle removes it: a 2-morphism from the evaluation to itself. -/
abbrev cupSaddleEv : e ⟶ e :=
  (ρ_ e).inv ≫ e ◁ d.cup ⊗≫ d.saddle.hom ▷ e ≫ (λ_ e).hom

/-- A saddle makes a circle, which dies: a 2-morphism from the coevaluation to itself. -/
abbrev saddleCap : c ⟶ c :=
  (ρ_ c).inv ≫ c ◁ d.saddle.inv ⊗≫ d.cap ▷ c ≫ (λ_ c).hom

/-- A saddle makes a circle, which dies: a 2-morphism from the evaluation to itself. -/
abbrev saddleCapEv : e ⟶ e :=
  (λ_ e).inv ≫ d.saddle.inv ▷ e ⊗≫ e ◁ d.cap ≫ (ρ_ e).hom

/-- The swallowtail composite on the coevaluation which begins by creating a zigzag on `a`.


-/
abbrev swallowtail : c' ⟶ c' :=
  (ρ_ c').inv ≫
    c' ◁ ((tensorId b a).inv ≫ tensorHom₂ (𝟙 (𝟙 b)) d.cuspFst.inv) ≫
      (zigzagCoevIso e c').hom ≫
        c' ◁ (tensorHom₂ d.cuspSnd.hom (𝟙 (𝟙 a)) ≫ (tensorId b a).hom) ≫ (ρ_ c').hom

/-- The swallowtail composite on the coevaluation which begins by creating a zigzag on `b` and ends by
cancelling one on `a`.


-/
abbrev swallowtailRev : c' ⟶ c' :=
  (ρ_ c').inv ≫
    c' ◁ ((tensorId b a).inv ≫ tensorHom₂ d.cuspSnd.inv (𝟙 (𝟙 a))) ≫
      (zigzagCoevIso e c').inv ≫
        c' ◁ (tensorHom₂ (𝟙 (𝟙 b)) d.cuspFst.hom ≫ (tensorId b a).hom) ≫ (ρ_ c').hom

/-- The swallowtail composite on the evaluation which begins by creating a zigzag on `a`.


-/
abbrev swallowtailEv : e ⟶ e :=
  (λ_ e).inv ≫
    ((tensorId a b).inv ≫ tensorHom₂ d.cuspFst.inv (𝟙 (𝟙 b))) ▷ e ≫
      (zigzagEvIso e c').hom ≫
        (tensorHom₂ (𝟙 (𝟙 a)) d.cuspSnd.hom ≫ (tensorId a b).hom) ▷ e ≫ (λ_ e).hom

/-- The swallowtail composite on the evaluation which begins by creating a zigzag on `b` and ends by
cancelling one on `a`.


-/
abbrev swallowtailEvRev : e ⟶ e :=
  (λ_ e).inv ≫
    ((tensorId a b).inv ≫ tensorHom₂ (𝟙 (𝟙 a)) d.cuspSnd.inv) ▷ e ≫
      (zigzagEvIso e c').inv ≫
        (tensorHom₂ d.cuspFst.hom (𝟙 (𝟙 b)) ≫ (tensorId a b).hom) ▷ e ≫ (λ_ e).hom

/-- The evaluation on the first two of three strands `a`, `b`, `a`. -/
abbrev foldLeft (e : tensorObj a b ⟶ unit) : tensorObj (tensorObj a b) a ⟶ a :=
  tensorHom e (𝟙 a) ≫ (leftUnitor a).hom

/-- The turned evaluation on the last two of three strands `a`, `b`, `a`. -/
abbrev foldRight (e' : tensorObj b a ⟶ unit) : tensorObj (tensorObj a b) a ⟶ a :=
  (associator a b a).hom ≫ tensorHom (𝟙 a) e' ≫ (rightUnitor a).inv

/-- The first side of the cusp flip: a zigzag is born, then a saddle acts on the left. -/
abbrev flipCuspSaddle : foldLeft e ⟶ foldRight e' :=
  (ρ_ (foldLeft e)).inv ≫ foldLeft e ◁ d.cuspFst'.inv ⊗≫
    tensorHom e (𝟙 a) ◁ (leftUnitor a).unit.inv ▷
      (tensorHom c (𝟙 a) ≫ foldRight e') ⊗≫
    ((compTensorRight e c a).hom ≫ tensorHom₂ d.saddle.hom (𝟙 (𝟙 a)) ≫
      (tensorId (tensorObj a b) a).hom) ▷ foldRight e' ⊗≫
    𝟙 (foldRight e')

/-- The second side of the cusp flip: a saddle acts on the right, then a zigzag dies. -/
abbrev flipSaddleCusp : foldLeft e ⟶ foldRight e' :=
  (λ_ (foldLeft e)).inv ≫ (associator a b a).unit.hom ▷ foldLeft e ⊗≫
    (associator a b a).hom ◁
      ((tensorId a (tensorObj b a)).inv ≫ tensorHom₂ (𝟙 (𝟙 a)) d.saddle'.inv ≫
        (compTensorLeft a e' c').inv) ▷ ((associator a b a).inv ≫ foldLeft e) ⊗≫
    ((associator a b a).hom ≫ tensorHom (𝟙 a) e') ◁ (rightUnitor a).counit.inv ▷
      (tensorHom (𝟙 a) c' ≫ (associator a b a).inv ≫ foldLeft e) ⊗≫
    foldRight e' ◁ d.cuspFst.hom ≫ (ρ_ (foldRight e')).hom

/-- The first side of the reversed cusp flip: a zigzag is born, then a saddle acts on the right. -/
abbrev flipCuspSaddleRev : foldRight e' ⟶ foldLeft e :=
  (ρ_ (foldRight e')).inv ≫ foldRight e' ◁ d.cuspFst.inv ⊗≫
    ((associator a b a).hom ≫ tensorHom (𝟙 a) e') ◁ (rightUnitor a).counit.hom ▷
      (tensorHom (𝟙 a) c' ≫ (associator a b a).inv ≫ foldLeft e) ⊗≫
    (associator a b a).hom ◁
      ((compTensorLeft a e' c').hom ≫ tensorHom₂ (𝟙 (𝟙 a)) d.saddle'.hom ≫
        (tensorId a (tensorObj b a)).hom) ▷ ((associator a b a).inv ≫ foldLeft e) ⊗≫
    (associator a b a).unit.inv ▷ foldLeft e ⊗≫ 𝟙 (foldLeft e)

/-- The second side of the reversed cusp flip: a saddle acts on the left, then a zigzag dies. -/
abbrev flipSaddleCuspRev : foldRight e' ⟶ foldLeft e :=
  (λ_ (foldRight e')).inv ≫
    ((tensorId (tensorObj a b) a).inv ≫ tensorHom₂ d.saddle.inv (𝟙 (𝟙 a)) ≫
      (compTensorRight e c a).inv) ▷ foldRight e' ⊗≫
    tensorHom e (𝟙 a) ◁ (leftUnitor a).unit.hom ▷
      (tensorHom c (𝟙 a) ≫ foldRight e') ⊗≫
    foldLeft e ◁ d.cuspFst'.hom ≫ (ρ_ (foldLeft e)).hom

/-- The coevaluation on the first two of three strands `a`, `b`, `a`. -/
abbrev unfoldLeft (c : unit ⟶ tensorObj a b) : a ⟶ tensorObj (tensorObj a b) a :=
  (leftUnitor a).inv ≫ tensorHom c (𝟙 a)

/-- The turned coevaluation on the last two of three strands `a`, `b`, `a`. -/
abbrev unfoldRight (c' : unit ⟶ tensorObj b a) : a ⟶ tensorObj (tensorObj a b) a :=
  (rightUnitor a).hom ≫ tensorHom (𝟙 a) c' ≫ (associator a b a).inv

/-- The first side of the cusp flip on coevaluations: a zigzag is born, then a saddle acts on the
left. -/
abbrev flipCoevCuspSaddle : unfoldLeft c ⟶ unfoldRight c' :=
  (λ_ (unfoldLeft c)).inv ≫ d.cuspFst.inv ▷ unfoldLeft c ⊗≫
    (unfoldRight c' ≫ tensorHom e (𝟙 a)) ◁ (leftUnitor a).unit.inv ▷ tensorHom c (𝟙 a) ⊗≫
    unfoldRight c' ◁ ((compTensorRight e c a).hom ≫ tensorHom₂ d.saddle.hom (𝟙 (𝟙 a)) ≫
      (tensorId (tensorObj a b) a).hom) ⊗≫
    𝟙 (unfoldRight c')

/-- The second side of the cusp flip on coevaluations: a saddle acts on the right, then a zigzag
dies. -/
abbrev flipCoevSaddleCusp : unfoldLeft c ⟶ unfoldRight c' :=
  (ρ_ (unfoldLeft c)).inv ≫ unfoldLeft c ◁ (associator a b a).unit.hom ⊗≫
    (unfoldLeft c ≫ (associator a b a).hom) ◁
      ((tensorId a (tensorObj b a)).inv ≫ tensorHom₂ (𝟙 (𝟙 a)) d.saddle'.inv ≫
        (compTensorLeft a e' c').inv) ▷ (associator a b a).inv ⊗≫
    (unfoldLeft c ≫ (associator a b a).hom ≫ tensorHom (𝟙 a) e') ◁ (rightUnitor a).counit.inv ▷
      (tensorHom (𝟙 a) c' ≫ (associator a b a).inv) ⊗≫
    d.cuspFst'.hom ▷ unfoldRight c' ≫ (λ_ (unfoldRight c')).hom

/-- The first side of the reversed cusp flip on coevaluations: a zigzag is born, then a saddle acts
on the right. -/
abbrev flipCoevCuspSaddleRev : unfoldRight c' ⟶ unfoldLeft c :=
  (λ_ (unfoldRight c')).inv ≫ d.cuspFst'.inv ▷ unfoldRight c' ⊗≫
    (unfoldLeft c ≫ (associator a b a).hom ≫ tensorHom (𝟙 a) e') ◁ (rightUnitor a).counit.hom ▷
      (tensorHom (𝟙 a) c' ≫ (associator a b a).inv) ⊗≫
    (unfoldLeft c ≫ (associator a b a).hom) ◁
      ((compTensorLeft a e' c').hom ≫ tensorHom₂ (𝟙 (𝟙 a)) d.saddle'.hom ≫
        (tensorId a (tensorObj b a)).hom) ▷ (associator a b a).inv ⊗≫
    unfoldLeft c ◁ (associator a b a).unit.inv ≫ (ρ_ (unfoldLeft c)).hom

/-- The second side of the reversed cusp flip on coevaluations: a saddle acts on the left, then a
zigzag dies. -/
abbrev flipCoevSaddleCuspRev : unfoldRight c' ⟶ unfoldLeft c :=
  (ρ_ (unfoldRight c')).inv ≫
    unfoldRight c' ◁ ((tensorId (tensorObj a b) a).inv ≫ tensorHom₂ d.saddle.inv (𝟙 (𝟙 a)) ≫
      (compTensorRight e c a).inv) ⊗≫
    (unfoldRight c' ≫ tensorHom e (𝟙 a)) ◁ (leftUnitor a).unit.hom ▷ tensorHom c (𝟙 a) ⊗≫
    d.cuspFst.hom ▷ unfoldLeft c ≫ (λ_ (unfoldLeft c)).hom

/-- The 2D Morse relations: a cup and a saddle, or a saddle and a cap, cancel on each of the four
elbows.


-/
inductive MorseRelation : ∀ {x y : B} {f g : x ⟶ y}, (f ⟶ g) → (f ⟶ g) → Prop
  /-- A cup and a saddle cancel on the coevaluation. -/
  | cupSaddle : MorseRelation d.cupSaddle (𝟙 c)
  /-- A cup and a saddle cancel on the evaluation. -/
  | cupSaddleEv : MorseRelation d.cupSaddleEv (𝟙 e)
  /-- A saddle and a cap cancel on the coevaluation. -/
  | saddleCap : MorseRelation d.saddleCap (𝟙 c)
  /-- A saddle and a cap cancel on the evaluation. -/
  | saddleCapEv : MorseRelation d.saddleCapEv (𝟙 e)
  /-- A cup and a saddle cancel on the turned coevaluation. -/
  | cupSaddleTurned : MorseRelation d.turn.cupSaddle (𝟙 c')
  /-- A cup and a saddle cancel on the turned evaluation. -/
  | cupSaddleEvTurned : MorseRelation d.turn.cupSaddleEv (𝟙 e')
  /-- A saddle and a cap cancel on the turned coevaluation. -/
  | saddleCapTurned : MorseRelation d.turn.saddleCap (𝟙 c')
  /-- A saddle and a cap cancel on the turned evaluation. -/
  | saddleCapEvTurned : MorseRelation d.turn.saddleCapEv (𝟙 e')

/-- The cusp flips: a zigzag born beside a saddle on one pair of strands equals a saddle on the
other pair followed by the death of a zigzag, and the same with directions reversed, on composites
from three strands to one and from one to three, at either of the two objects.


-/
inductive CuspFlip : ∀ {x y : B} {f g : x ⟶ y}, (f ⟶ g) → (f ⟶ g) → Prop
  /-- At the first object, three strands to one, from the fold on the left to that on the right. -/
  | flip : CuspFlip d.flipCuspSaddle d.flipSaddleCusp
  /-- At the first object, three strands to one, from the fold on the right to that on the left. -/
  | flipRev : CuspFlip d.flipCuspSaddleRev d.flipSaddleCuspRev
  /-- At the second object, three strands to one, from the fold on the left to that on the right. -/
  | flipTurned : CuspFlip d.turn.flipCuspSaddle d.turn.flipSaddleCusp
  /-- At the second object, three strands to one, from the fold on the right to that on the left. -/
  | flipTurnedRev : CuspFlip d.turn.flipCuspSaddleRev d.turn.flipSaddleCuspRev
  /-- At the first object, one strand to three, from the left to the right. -/
  | flipCoev : CuspFlip d.flipCoevCuspSaddle d.flipCoevSaddleCusp
  /-- At the first object, one strand to three, from the right to the left. -/
  | flipCoevRev : CuspFlip d.flipCoevCuspSaddleRev d.flipCoevSaddleCuspRev
  /-- At the second object, one strand to three, from the left to the right. -/
  | flipCoevTurned : CuspFlip d.turn.flipCoevCuspSaddle d.turn.flipCoevSaddleCusp
  /-- At the second object, one strand to three, from the right to the left. -/
  | flipCoevTurnedRev : CuspFlip d.turn.flipCoevCuspSaddleRev d.turn.flipCoevSaddleCuspRev

end ElbowCells

end Canon.Bord2
