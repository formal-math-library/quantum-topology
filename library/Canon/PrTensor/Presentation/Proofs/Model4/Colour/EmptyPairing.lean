import Canon.PrTensor.Presentation.Proofs.Model.TuplingUnit
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.CopowerPlane
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PlanePairing
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.TrivialSpan

/-!
# Pairings of spans of planes with an empty colour

Copowers pair a span of planes with the trivial span of an empty colour, on either side. Their
rows and columns are the copower pairings of spans of collages.

## Main definitions

* `BraidedDualizability.BrTensModel.PlanePairing.emptyLeft`,
  `BraidedDualizability.BrTensModel.PlanePairing.emptyRight`: the pairings.
-/

noncomputable section

open CategoryTheory

namespace BraidedDualizability.BrTensModel

open Canon TensModel TensModel.UnitVect TensModel.UnitVect.Copower

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {B : Fin m → Plane k P Q} {E S : Fin m → Bool}

/-- Copowers pair the span of the empty colour with a span. -/
def PlanePairing.emptyLeft (hE : IsColourEmpty E) (X : PlaneSpan B S)
    (c : ∀ (i j : P) (h : i ≤ j) (p q : Q) (g : p ≤ q), Copower k (X.plane.Cell i j h p q g))
    (d : IsColourSum E S S) : PlanePairing d (PlaneSpan.trivial B hE) X X where
  prod := leftPlaneProduct X.plane c
  isDeligneProduct i j h p q g := (c i j h p q g).isDeligneKellyProduct
  ν {i j} h {p q} g x := (c i j h p q g).unitIso ((X.pure i j h p q g).obj x)
  ν_naturality {_ _} h {p q} g _ _ f :=
    (CollageSpan.emptyLeftPairing hE (X.rowSpan p q g) (fun i j h ↦ c i j h p q g) d).ν_naturality
      h f
  ν_comp {_ _ _} h h' {p q} g :=
    (CollageSpan.emptyLeftPairing hE (X.rowSpan p q g) (fun i j h ↦ c i j h p q g) d).ν_comp h h'
  ν_unit i {p q} g :=
    (CollageSpan.emptyLeftPairing hE (X.rowSpan p q g) (fun i j h ↦ c i j h p q g) d).ν_unit i
  vν_comp {_ _ _} g g' {i j} h :=
    (CollageSpan.emptyLeftPairing hE (X.colSpan i j h) (fun p q g ↦ c i j h p q g) d).ν_comp g g'
  vν_unit p {i j} h :=
    (CollageSpan.emptyLeftPairing hE (X.colSpan i j h) (fun p q g ↦ c i j h p q g) d).ν_unit p

/-- Copowers pair a span with the span of the empty colour. -/
def PlanePairing.emptyRight (hE : IsColourEmpty E) (X : PlaneSpan B S)
    (c : ∀ (i j : P) (h : i ≤ j) (p q : Q) (g : p ≤ q), Copower k (X.plane.Cell i j h p q g))
    (d : IsColourSum S E S) : PlanePairing d X (PlaneSpan.trivial B hE) X where
  prod := rightPlaneProduct X.plane c
  isDeligneProduct i j h p q g :=
    (CollageSpan.emptyRightPairing hE (X.rowSpan p q g) (fun i j h ↦ c i j h p q g)
      d).isDeligneProduct i j h
  ν {i j} h {p q} g x := (c i j h p q g).unitIso ((X.pure i j h p q g).obj x)
  ν_naturality {_ _} h {p q} g _ _ f :=
    (CollageSpan.emptyRightPairing hE (X.rowSpan p q g) (fun i j h ↦ c i j h p q g) d).ν_naturality
      h f
  ν_comp {_ _ _} h h' {p q} g :=
    (CollageSpan.emptyRightPairing hE (X.rowSpan p q g) (fun i j h ↦ c i j h p q g) d).ν_comp h h'
  ν_unit i {p q} g :=
    (CollageSpan.emptyRightPairing hE (X.rowSpan p q g) (fun i j h ↦ c i j h p q g) d).ν_unit i
  vν_comp {_ _ _} g g' {i j} h :=
    (CollageSpan.emptyRightPairing hE (X.colSpan i j h) (fun p q g ↦ c i j h p q g) d).ν_comp g g'
  vν_unit p {i j} h :=
    (CollageSpan.emptyRightPairing hE (X.colSpan i j h) (fun p q g ↦ c i j h p q g) d).ν_unit p

end BraidedDualizability.BrTensModel

end
