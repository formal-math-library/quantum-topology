import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.SerreComparison
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorAdjunction
import Canon.Other.Proofs.TQFT.Extended.ElbowCells

/-!
# Cusp flips on coevaluations

In elbow cells which satisfy the 2D Morse relations and whose cusps are inverse, the cusp flips
between composites from one strand to three follow from those from three strands to one. Two
1-morphisms `fL`, `fR` have sections `uL`, `uR` up to invertible cusps; an equation between cells
from `fL` to `fR` made of a cusp and a saddle gives the equation between the cells from `uL` to
`uR` made in the same way, as soon as one of the saddles is part of an adjunction.

## Main results

* `Bord2.ElbowCells.cuspFlip_eq_of_folds`: all cusp flips, from those on three strands to one.
-/

namespace Canon.Bord2

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData

universe w v u

section Turn

variable {B : Type u} [Bicategory.{w, v} B] {X a : B} {fL fR : X ⟶ a} {uL uR : a ⟶ X}
  {S : fL ≫ uL ⟶ 𝟙 X} {Si : 𝟙 X ⟶ fL ≫ uL} {T : fR ≫ uR ⟶ 𝟙 X} {Ti : 𝟙 X ⟶ fR ≫ uR}
  {p : uR ≫ fL ⟶ 𝟙 a} {pi : 𝟙 a ⟶ uR ≫ fL} {q : uL ≫ fR ⟶ 𝟙 a} {qi : 𝟙 a ⟶ uL ≫ fR}

/-- A flip turned, when the first saddle is the counit of an adjunction. -/
theorem turnFlip_of_counit (hp : p ≫ pi = 𝟙 _) (hq : qi ≫ q = 𝟙 _)
    (hflip : 𝟙 fL ⊗≫ fL ◁ qi ⊗≫ S ▷ fR ⊗≫ 𝟙 fR = 𝟙 fL ⊗≫ Ti ▷ fL ⊗≫ fR ◁ p ⊗≫ 𝟙 fR)
    {η : 𝟙 a ⟶ uL ≫ fL} (hη : 𝟙 uL ⊗≫ η ▷ uL ⊗≫ uL ◁ S ⊗≫ 𝟙 uL = 𝟙 uL) :
    𝟙 uL ⊗≫ pi ▷ uL ⊗≫ uR ◁ S ⊗≫ 𝟙 uR = 𝟙 uL ⊗≫ uL ◁ Ti ⊗≫ q ▷ uR ⊗≫ 𝟙 uR := by
  have key : Ti ▷ fL = 𝟙 _ ⊗≫ (𝟙 fL ⊗≫ fL ◁ qi ⊗≫ S ▷ fR ⊗≫ 𝟙 fR) ⊗≫ fR ◁ pi ⊗≫ 𝟙 _ := by
    rw [hflip]
    calc _ = 𝟙 _ ⊗≫ Ti ▷ fL ⊗≫ fR ◁ (p ≫ pi) ⊗≫ 𝟙 _ := by rw [hp]; bicategory
      _ = _ := by bicategory
  symm
  calc _ = 𝟙 uL ⊗≫ (𝟙 uL ⊗≫ η ▷ uL ⊗≫ uL ◁ S ⊗≫ 𝟙 uL) ⊗≫ uL ◁ Ti ⊗≫ q ▷ uR ⊗≫ 𝟙 uR := by
        rw [hη]; bicategory
    _ = 𝟙 uL ⊗≫ η ▷ uL ⊗≫ uL ◁ ((𝟙 X) ◁ S ≫ Ti ▷ 𝟙 X) ⊗≫ q ▷ uR ⊗≫ 𝟙 uR := by bicategory
    _ = 𝟙 uL ⊗≫ η ▷ uL ⊗≫ uL ◁ (Ti ▷ fL) ▷ uL ⊗≫ (uL ≫ fR ≫ uR) ◁ S ⊗≫ q ▷ uR ⊗≫ 𝟙 uR := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 uL ⊗≫ (η ▷ 𝟙 a ≫ (uL ≫ fL) ◁ qi) ▷ uL ⊗≫ uL ◁ S ▷ fR ▷ uL ⊗≫
        (uL ≫ fR) ◁ pi ▷ uL ⊗≫ (uL ≫ fR ≫ uR) ◁ S ⊗≫ q ▷ uR ⊗≫ 𝟙 uR := by
        rw [key]; bicategory
    _ = 𝟙 uL ⊗≫ qi ▷ uL ⊗≫ (𝟙 uL ⊗≫ η ▷ uL ⊗≫ uL ◁ S ⊗≫ 𝟙 uL) ▷ fR ▷ uL ⊗≫
        (uL ≫ fR) ◁ pi ▷ uL ⊗≫ (uL ≫ fR ≫ uR) ◁ S ⊗≫ q ▷ uR ⊗≫ 𝟙 uR := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 uL ⊗≫ qi ▷ uL ⊗≫ (uL ≫ fR) ◁ pi ▷ uL ⊗≫ ((uL ≫ fR) ◁ (uR ◁ S) ≫ q ▷ (uR ≫ 𝟙 X)) ⊗≫
        𝟙 uR := by rw [hη]; bicategory
    _ = 𝟙 uL ⊗≫ qi ▷ uL ⊗≫ ((uL ≫ fR) ◁ pi ≫ q ▷ (uR ≫ fL)) ▷ uL ⊗≫ uR ◁ S ⊗≫ 𝟙 uR := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 uL ⊗≫ (qi ≫ q) ▷ uL ⊗≫ pi ▷ uL ⊗≫ uR ◁ S ⊗≫ 𝟙 uR := by
        rw [whisker_exchange]; bicategory
    _ = _ := by rw [hq]; bicategory

/-- A flip turned, when the second saddle is the unit of an adjunction. -/
theorem turnFlip_of_cap (hp : pi ≫ p = 𝟙 _) (hq : q ≫ qi = 𝟙 _)
    (hflip : 𝟙 fL ⊗≫ fL ◁ qi ⊗≫ S ▷ fR ⊗≫ 𝟙 fR = 𝟙 fL ⊗≫ Ti ▷ fL ⊗≫ fR ◁ p ⊗≫ 𝟙 fR)
    {ε : uR ≫ fR ⟶ 𝟙 a} (hε : 𝟙 uR ⊗≫ uR ◁ Ti ⊗≫ ε ▷ uR ⊗≫ 𝟙 uR = 𝟙 uR) :
    𝟙 uL ⊗≫ pi ▷ uL ⊗≫ uR ◁ S ⊗≫ 𝟙 uR = 𝟙 uL ⊗≫ uL ◁ Ti ⊗≫ q ▷ uR ⊗≫ 𝟙 uR := by
  have key : S ▷ fR = 𝟙 _ ⊗≫ fL ◁ q ⊗≫ (𝟙 fL ⊗≫ Ti ▷ fL ⊗≫ fR ◁ p ⊗≫ 𝟙 fR) ⊗≫ 𝟙 _ := by
    rw [← hflip]
    calc _ = 𝟙 _ ⊗≫ fL ◁ (q ≫ qi) ⊗≫ S ▷ fR ⊗≫ 𝟙 _ := by rw [hq]; bicategory
      _ = _ := by bicategory
  calc _ = 𝟙 uL ⊗≫ pi ▷ uL ⊗≫ uR ◁ S ⊗≫ (𝟙 uR ⊗≫ uR ◁ Ti ⊗≫ ε ▷ uR ⊗≫ 𝟙 uR) := by
        rw [hε]
    _ = 𝟙 uL ⊗≫ pi ▷ uL ⊗≫ uR ◁ (S ▷ 𝟙 X ≫ (𝟙 X) ◁ Ti) ⊗≫ ε ▷ uR ⊗≫ 𝟙 uR := by bicategory
    _ = 𝟙 uL ⊗≫ pi ▷ uL ⊗≫ (uR ≫ fL ≫ uL) ◁ Ti ⊗≫ uR ◁ (S ▷ fR) ▷ uR ⊗≫ ε ▷ uR ⊗≫ 𝟙 uR := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 uL ⊗≫ pi ▷ uL ⊗≫ (uR ≫ fL ≫ uL) ◁ Ti ⊗≫ (uR ≫ fL) ◁ q ▷ uR ⊗≫
        uR ◁ Ti ▷ fL ▷ uR ⊗≫ ((uR ≫ fR) ◁ p ≫ ε ▷ 𝟙 a) ▷ uR ⊗≫ 𝟙 uR := by
        rw [key]; bicategory
    _ = 𝟙 uL ⊗≫ pi ▷ uL ⊗≫ (uR ≫ fL ≫ uL) ◁ Ti ⊗≫ (uR ≫ fL) ◁ q ▷ uR ⊗≫
        (𝟙 uR ⊗≫ uR ◁ Ti ⊗≫ ε ▷ uR ⊗≫ 𝟙 uR) ▷ fL ▷ uR ⊗≫ p ▷ uR ⊗≫ 𝟙 uR := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 uL ⊗≫ pi ▷ uL ⊗≫ (uR ≫ fL ≫ uL) ◁ Ti ⊗≫
        ((uR ≫ fL) ◁ q ≫ p ▷ 𝟙 a) ▷ uR ⊗≫ 𝟙 uR := by rw [hε]; bicategory
    _ = 𝟙 uL ⊗≫ pi ▷ uL ⊗≫ ((uR ≫ fL) ◁ (uL ◁ Ti) ≫ p ▷ (uL ≫ fR ≫ uR)) ⊗≫
        q ▷ uR ⊗≫ 𝟙 uR := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 uL ⊗≫ (pi ≫ p) ▷ uL ⊗≫ uL ◁ Ti ⊗≫ q ▷ uR ⊗≫ 𝟙 uR := by
        rw [whisker_exchange]; bicategory
    _ = _ := by rw [hp]; bicategory

end Turn

section Triangles

variable {B : Type u} [Bicategory.{w, v} B]

/-- The first triangle identity, with the counit given up to coherence. -/
theorem exists_counit_triangle {X a : B} {f : a ⟶ X} {g : X ⟶ a} (adj : f ⊣ g) {S : g ≫ f ⟶ 𝟙 X}
    (hS : adj.counit = S) :
    ∃ η : 𝟙 a ⟶ f ≫ g, 𝟙 f ⊗≫ η ▷ f ⊗≫ f ◁ S ⊗≫ 𝟙 f = 𝟙 f := by
  subst hS
  refine ⟨adj.unit, ?_⟩
  calc _ = (λ_ f).inv ≫ leftZigzag adj.unit adj.counit ≫ (ρ_ f).hom := by
        dsimp [leftZigzag]; bicategory
    _ = _ := by rw [adj.left_triangle]; simp

/-- The second triangle identity, with the unit given up to coherence. -/
theorem exists_cap_triangle {X a : B} {f : a ⟶ X} {g : X ⟶ a} (adj : g ⊣ f) {T : 𝟙 X ⟶ g ≫ f}
    (hT : adj.unit = T) :
    ∃ ε : f ≫ g ⟶ 𝟙 a, 𝟙 f ⊗≫ f ◁ T ⊗≫ ε ▷ f ⊗≫ 𝟙 f = 𝟙 f := by
  subst hT
  refine ⟨adj.counit, ?_⟩
  calc _ = (ρ_ f).inv ≫ rightZigzag adj.unit adj.counit ≫ (λ_ f).hom := by
        dsimp [rightZigzag]; bicategory
    _ = _ := by rw [adj.right_triangle]; simp

end Triangles

namespace ElbowCells

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B]
  {a b : B} {e : tensorObj a b ⟶ unit} {c : unit ⟶ tensorObj a b}
  {e' : tensorObj b a ⟶ unit} {c' : unit ⟶ tensorObj b a} (d : ElbowCells a b e c e' c')

/-- Saddles on the left of a strand, between a fold and the opposite one. -/
abbrev leftSaddle : foldLeft e ≫ unfoldLeft c ⟶ 𝟙 _ :=
  𝟙 _ ⊗≫ tensorHom e (𝟙 a) ◁ (leftUnitor a).unit.inv ▷ tensorHom c (𝟙 a) ⊗≫
    ((compTensorRight e c a).hom ≫ tensorHom₂ d.saddle.hom (𝟙 (𝟙 a)) ≫
      (tensorId (tensorObj a b) a).hom)

/-- The reverse of `leftSaddle`. -/
abbrev leftSaddleInv : 𝟙 _ ⟶ foldLeft e ≫ unfoldLeft c :=
  ((tensorId (tensorObj a b) a).inv ≫ tensorHom₂ d.saddle.inv (𝟙 (𝟙 a)) ≫
      (compTensorRight e c a).inv) ⊗≫
    tensorHom e (𝟙 a) ◁ (leftUnitor a).unit.hom ▷ tensorHom c (𝟙 a) ⊗≫ 𝟙 _

/-- Saddles on the right of a strand, between a fold and the opposite one. -/
abbrev rightSaddle : foldRight e' ≫ unfoldRight c' ⟶ 𝟙 _ :=
  𝟙 _ ⊗≫ ((associator a b a).hom ≫ tensorHom (𝟙 a) e') ◁ (rightUnitor a).counit.hom ▷
      (tensorHom (𝟙 a) c' ≫ (associator a b a).inv) ⊗≫
    (associator a b a).hom ◁
      ((compTensorLeft a e' c').hom ≫ tensorHom₂ (𝟙 (𝟙 a)) d.saddle'.hom ≫
        (tensorId a (tensorObj b a)).hom) ▷ (associator a b a).inv ⊗≫
    (associator a b a).unit.inv

/-- The reverse of `rightSaddle`. -/
abbrev rightSaddleInv : 𝟙 _ ⟶ foldRight e' ≫ unfoldRight c' :=
  (associator a b a).unit.hom ⊗≫
    (associator a b a).hom ◁
      ((tensorId a (tensorObj b a)).inv ≫ tensorHom₂ (𝟙 (𝟙 a)) d.saddle'.inv ≫
        (compTensorLeft a e' c').inv) ▷ (associator a b a).inv ⊗≫
    ((associator a b a).hom ≫ tensorHom (𝟙 a) e') ◁ (rightUnitor a).counit.inv ▷
      (tensorHom (𝟙 a) c' ≫ (associator a b a).inv) ⊗≫ 𝟙 _

/-- The flip on coevaluations, from the adjunction of the left saddle. -/
theorem flipCoev_eq_of_counit (hp : d.cuspFst.hom ≫ d.cuspFst.inv = 𝟙 _)
    (hq : d.cuspFst'.inv ≫ d.cuspFst'.hom = 𝟙 _)
    (hflip : d.flipCuspSaddle = d.flipSaddleCusp)
    (adj : unfoldLeft c ⊣ foldLeft e) (hadj : adj.counit = d.leftSaddle) :
    d.flipCoevCuspSaddle = d.flipCoevSaddleCusp := by
  obtain ⟨η, hη⟩ := exists_counit_triangle adj hadj
  have h := turnFlip_of_counit (S := d.leftSaddle) (Ti := d.rightSaddleInv)
    (p := 𝟙 _ ⊗≫ d.cuspFst.hom) (pi := d.cuspFst.inv ⊗≫ 𝟙 _)
    (q := 𝟙 _ ⊗≫ d.cuspFst'.hom) (qi := d.cuspFst'.inv ⊗≫ 𝟙 _)
    (by
      calc _ = 𝟙 _ ⊗≫ (d.cuspFst.hom ≫ d.cuspFst.inv) ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [hp]; bicategory)
    (by
      calc _ = d.cuspFst'.inv ≫ d.cuspFst'.hom := by bicategory
        _ = _ := hq)
    (by
      calc _ = d.flipCuspSaddle := by
            dsimp only [flipCuspSaddle, leftSaddle, rightSaddleInv,
              compTensorRight, compTensorLeft, Iso.trans_hom, Iso.trans_inv,
              Iso.symm_hom, Iso.symm_inv]
            bicategory
        _ = _ := hflip
        _ = _ := by
          dsimp only [flipSaddleCusp, leftSaddle, rightSaddleInv,
            compTensorRight, compTensorLeft, Iso.trans_hom, Iso.trans_inv,
            Iso.symm_hom, Iso.symm_inv]
          bicategory) hη
  refine Eq.trans ?_ (h.trans ?_) <;>
    (dsimp only [flipCoevCuspSaddle, flipCoevSaddleCusp, leftSaddle, rightSaddleInv,
        compTensorRight, compTensorLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
     bicategory)

/-- The reversed flip on coevaluations, from the other adjunction of the left saddle. -/
theorem flipCoevRev_eq_of_cap (hp : d.cuspFst.hom ≫ d.cuspFst.inv = 𝟙 _)
    (hq : d.cuspFst'.inv ≫ d.cuspFst'.hom = 𝟙 _)
    (hflip : d.flipCuspSaddleRev = d.flipSaddleCuspRev)
    (adj : foldLeft e ⊣ unfoldLeft c) (hadj : adj.unit = d.leftSaddleInv) :
    d.flipCoevCuspSaddleRev = d.flipCoevSaddleCuspRev := by
  obtain ⟨ε, hε⟩ := exists_cap_triangle adj hadj
  have h := turnFlip_of_cap (S := d.rightSaddle) (Ti := d.leftSaddleInv)
    (p := 𝟙 _ ⊗≫ d.cuspFst'.hom) (pi := d.cuspFst'.inv ⊗≫ 𝟙 _)
    (q := 𝟙 _ ⊗≫ d.cuspFst.hom) (qi := d.cuspFst.inv ⊗≫ 𝟙 _)
    (by
      calc _ = d.cuspFst'.inv ≫ d.cuspFst'.hom := by bicategory
        _ = _ := hq)
    (by
      calc _ = 𝟙 _ ⊗≫ (d.cuspFst.hom ≫ d.cuspFst.inv) ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [hp]; bicategory)
    (by
      calc _ = d.flipCuspSaddleRev := by
            dsimp only [flipCuspSaddleRev, rightSaddle, leftSaddleInv,
              compTensorRight, compTensorLeft, Iso.trans_hom, Iso.trans_inv,
              Iso.symm_hom, Iso.symm_inv]
            bicategory
        _ = _ := hflip
        _ = _ := by
          dsimp only [flipSaddleCuspRev, rightSaddle, leftSaddleInv,
            compTensorRight, compTensorLeft, Iso.trans_hom, Iso.trans_inv,
            Iso.symm_hom, Iso.symm_inv]
          bicategory) hε
  refine Eq.trans ?_ (h.trans ?_) <;>
    (dsimp only [flipCoevCuspSaddleRev, flipCoevSaddleCuspRev, rightSaddle, leftSaddleInv,
        compTensorRight, compTensorLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
     bicategory)

/-- The flip on coevaluations, from the adjunction of the right saddle. -/
theorem flipCoev_eq_of_cap (hp : d.cuspFst.inv ≫ d.cuspFst.hom = 𝟙 _)
    (hq : d.cuspFst'.hom ≫ d.cuspFst'.inv = 𝟙 _)
    (hflip : d.flipCuspSaddle = d.flipSaddleCusp)
    (adj : foldRight e' ⊣ unfoldRight c') (hadj : adj.unit = d.rightSaddleInv) :
    d.flipCoevCuspSaddle = d.flipCoevSaddleCusp := by
  obtain ⟨ε, hε⟩ := exists_cap_triangle adj hadj
  have h := turnFlip_of_cap (S := d.leftSaddle) (Ti := d.rightSaddleInv)
    (p := 𝟙 _ ⊗≫ d.cuspFst.hom) (pi := d.cuspFst.inv ⊗≫ 𝟙 _)
    (q := 𝟙 _ ⊗≫ d.cuspFst'.hom) (qi := d.cuspFst'.inv ⊗≫ 𝟙 _)
    (by
      calc _ = d.cuspFst.inv ≫ d.cuspFst.hom := by bicategory
        _ = _ := hp)
    (by
      calc _ = 𝟙 _ ⊗≫ (d.cuspFst'.hom ≫ d.cuspFst'.inv) ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [hq]; bicategory)
    (by
      calc _ = d.flipCuspSaddle := by
            dsimp only [flipCuspSaddle, leftSaddle, rightSaddleInv,
              compTensorRight, compTensorLeft, Iso.trans_hom, Iso.trans_inv,
              Iso.symm_hom, Iso.symm_inv]
            bicategory
        _ = _ := hflip
        _ = _ := by
          dsimp only [flipSaddleCusp, leftSaddle, rightSaddleInv,
            compTensorRight, compTensorLeft, Iso.trans_hom, Iso.trans_inv,
            Iso.symm_hom, Iso.symm_inv]
          bicategory) hε
  refine Eq.trans ?_ (h.trans ?_) <;>
    (dsimp only [flipCoevCuspSaddle, flipCoevSaddleCusp, leftSaddle, rightSaddleInv,
        compTensorRight, compTensorLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
     bicategory)

/-- The reversed flip on coevaluations, from the other adjunction of the right saddle. -/
theorem flipCoevRev_eq_of_counit (hp : d.cuspFst.inv ≫ d.cuspFst.hom = 𝟙 _)
    (hq : d.cuspFst'.hom ≫ d.cuspFst'.inv = 𝟙 _)
    (hflip : d.flipCuspSaddleRev = d.flipSaddleCuspRev)
    (adj : unfoldRight c' ⊣ foldRight e') (hadj : adj.counit = d.rightSaddle) :
    d.flipCoevCuspSaddleRev = d.flipCoevSaddleCuspRev := by
  obtain ⟨η, hη⟩ := exists_counit_triangle adj hadj
  have h := turnFlip_of_counit (S := d.rightSaddle) (Ti := d.leftSaddleInv)
    (p := 𝟙 _ ⊗≫ d.cuspFst'.hom) (pi := d.cuspFst'.inv ⊗≫ 𝟙 _)
    (q := 𝟙 _ ⊗≫ d.cuspFst.hom) (qi := d.cuspFst.inv ⊗≫ 𝟙 _)
    (by
      calc _ = 𝟙 _ ⊗≫ (d.cuspFst'.hom ≫ d.cuspFst'.inv) ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [hq]; bicategory)
    (by
      calc _ = d.cuspFst.inv ≫ d.cuspFst.hom := by bicategory
        _ = _ := hp)
    (by
      calc _ = d.flipCuspSaddleRev := by
            dsimp only [flipCuspSaddleRev, rightSaddle, leftSaddleInv,
              compTensorRight, compTensorLeft, Iso.trans_hom, Iso.trans_inv,
              Iso.symm_hom, Iso.symm_inv]
            bicategory
        _ = _ := hflip
        _ = _ := by
          dsimp only [flipSaddleCuspRev, rightSaddle, leftSaddleInv,
            compTensorRight, compTensorLeft, Iso.trans_hom, Iso.trans_inv,
            Iso.symm_hom, Iso.symm_inv]
          bicategory) hη
  refine Eq.trans ?_ (h.trans ?_) <;>
    (dsimp only [flipCoevCuspSaddleRev, flipCoevSaddleCuspRev, rightSaddle, leftSaddleInv,
        compTensorRight, compTensorLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
     bicategory)

variable (f : tensorObj a b ⟶ unit) (g : unit ⟶ tensorObj a b)

/-- The counit of an adjunction beside a strand. -/
theorem tensor_id_counit {x : B} (adj : g ⊣ f) :
    (BicatAdjunction.tensor adj (Adjunction.id x)).counit =
      (compTensorRight f g x).hom ≫ tensorHom₂ adj.counit (𝟙 (𝟙 x)) ≫ (tensorId _ x).hom := by
  dsimp [BicatAdjunction.tensor, BicatAdjunction.prod, Adjunction.id]
  simp [CategoryTheory.Prod.mkHom, ← PrelaxFunctor.map₂_comp_assoc]

/-- The unit of an adjunction beside a strand. -/
theorem tensor_id_unit {x : B} (adj : f ⊣ g) :
    (BicatAdjunction.tensor adj (Adjunction.id x)).unit =
      (tensorId _ x).inv ≫ tensorHom₂ adj.unit (𝟙 (𝟙 x)) ≫ (compTensorRight f g x).inv := by
  dsimp [BicatAdjunction.tensor, BicatAdjunction.prod, Adjunction.id]
  simp [CategoryTheory.Prod.mkHom, ← PrelaxFunctor.map₂_comp_assoc]

/-- The counit of an adjunction beside a strand on the other side. -/
theorem id_tensor_counit {x : B} (adj : g ⊣ f) :
    (BicatAdjunction.tensor (Adjunction.id x) adj).counit =
      (compTensorLeft x f g).hom ≫ tensorHom₂ (𝟙 (𝟙 x)) adj.counit ≫ (tensorId x _).hom := by
  dsimp [BicatAdjunction.tensor, BicatAdjunction.prod, Adjunction.id]
  simp [CategoryTheory.Prod.mkHom, ← PrelaxFunctor.map₂_comp_assoc]

/-- The unit of an adjunction beside a strand on the other side. -/
theorem id_tensor_unit {x : B} (adj : f ⊣ g) :
    (BicatAdjunction.tensor (Adjunction.id x) adj).unit =
      (tensorId x _).inv ≫ tensorHom₂ (𝟙 (𝟙 x)) adj.unit ≫ (compTensorLeft x f g).inv := by
  dsimp [BicatAdjunction.tensor, BicatAdjunction.prod, Adjunction.id]
  simp [CategoryTheory.Prod.mkHom, ← PrelaxFunctor.map₂_comp_assoc]

omit [SymmetricMonoidalBicategoryData B] in
/-- Cusps moved along isomorphisms are inverse if the cusps are. -/
theorem congr_inv_hom {x y : B} {z z' w w' : x ⟶ y} (p : CellPair z w) (i : z' ≅ z) (j : w' ≅ w)
    (h : p.inv ≫ p.hom = 𝟙 _) : (p.congr i j).inv ≫ (p.congr i j).hom = 𝟙 _ := by
  show (j.hom ≫ p.inv ≫ i.inv) ≫ (i.hom ≫ p.hom ≫ j.inv) = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h, Iso.hom_inv_id]

/-- All cusp flips hold if those on three strands do, the cusps are inverse and the saddles are
part of adjunctions. -/
theorem cuspFlip_eq_of_folds
    (hM : ∀ {x y : B} {k l : x ⟶ y} {η θ : k ⟶ l}, d.MorseRelation η θ → η = θ)
    (hFst : d.cuspFst.hom ≫ d.cuspFst.inv = 𝟙 _) (hFst' : d.cuspFst'.inv ≫ d.cuspFst'.hom = 𝟙 _)
    (hSnd : d.cuspSnd.hom ≫ d.cuspSnd.inv = 𝟙 _) (hSnd' : d.cuspSnd'.inv ≫ d.cuspSnd'.hom = 𝟙 _)
    (h₁ : d.flipCuspSaddle = d.flipSaddleCusp) (h₂ : d.flipCuspSaddleRev = d.flipSaddleCuspRev)
    (h₃ : d.turn.flipCuspSaddle = d.turn.flipSaddleCusp)
    (h₄ : d.turn.flipCuspSaddleRev = d.turn.flipSaddleCuspRev)
    {x y : B} {k l : x ⟶ y} {η θ : k ⟶ l} (h : d.CuspFlip η θ) : η = θ := by
  let cAdj : c ⊣ e :=
    { unit := d.cup
      counit := d.saddle.hom
      left_triangle := by
        calc _ = (λ_ c).hom ≫ d.cupSaddle ≫ (ρ_ c).inv := by dsimp [leftZigzag]; bicategory
          _ = _ := by rw [hM .cupSaddle, Category.id_comp]
      right_triangle := by
        calc _ = (ρ_ e).hom ≫ d.cupSaddleEv ≫ (λ_ e).inv := by dsimp [rightZigzag]; bicategory
          _ = _ := by rw [hM .cupSaddleEv, Category.id_comp] }
  let eAdj : e ⊣ c :=
    { unit := d.saddle.inv
      counit := d.cap
      left_triangle := by
        calc _ = (λ_ e).hom ≫ d.saddleCapEv ≫ (ρ_ e).inv := by dsimp [leftZigzag]; bicategory
          _ = _ := by rw [hM .saddleCapEv, Category.id_comp]
      right_triangle := by
        calc _ = (ρ_ c).hom ≫ d.saddleCap ≫ (λ_ c).inv := by dsimp [rightZigzag]; bicategory
          _ = _ := by rw [hM .saddleCap, Category.id_comp] }
  cases h with
  | flip => exact h₁
  | flipRev => exact h₂
  | flipTurned => exact h₃
  | flipTurnedRev => exact h₄
  | flipCoev =>
    refine d.flipCoev_eq_of_counit hFst hFst' h₁
      ((Canon.Equivalence.invAdjunction (leftUnitor a)).comp
        (BicatAdjunction.tensor cAdj (Adjunction.id a))) ?_
    simp only [Adjunction.comp, Adjunction.compCounit, tensor_id_counit]
    rfl
  | flipCoevRev =>
    refine d.flipCoevRev_eq_of_cap hFst hFst' h₂
      ((BicatAdjunction.tensor eAdj (Adjunction.id a)).comp
        (Canon.Equivalence.homAdjunction (leftUnitor a))) ?_
    simp only [Adjunction.comp, Adjunction.compUnit, tensor_id_unit]
    rfl
  | flipCoevTurned =>
    refine d.turn.flipCoev_eq_of_cap hSnd' hSnd h₃
      (BicatAdjunction.ofIsoRight ((Canon.Equivalence.homAdjunction (associator b a b)).comp
        ((BicatAdjunction.tensor (Adjunction.id b) eAdj).comp
          (Canon.Equivalence.invAdjunction (rightUnitor b)))) (α_ _ _ _)) ?_
    simp only [BicatAdjunction.ofIsoRight, Adjunction.comp, Adjunction.compUnit, id_tensor_unit]
    (dsimp only [leftSaddle, leftSaddleInv, rightSaddle, rightSaddleInv, compTensorRight,
        compTensorLeft, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv]; bicategory)
  | flipCoevTurnedRev =>
    refine d.turn.flipCoevRev_eq_of_counit hSnd' hSnd h₄
      (BicatAdjunction.ofIsoRight ((Canon.Equivalence.homAdjunction (rightUnitor b)).comp
        ((BicatAdjunction.tensor (Adjunction.id b) cAdj).comp
          (Canon.Equivalence.invAdjunction (associator b a b)))) (α_ _ _ _)) ?_
    simp only [BicatAdjunction.ofIsoRight, Adjunction.comp,
      Adjunction.compCounit, id_tensor_counit]
    (dsimp only [leftSaddle, leftSaddleInv, rightSaddle, rightSaddleInv, compTensorRight,
        compTensorLeft, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv]; bicategory)

end ElbowCells

end Canon.Bord2
