import Canon.Other.Proofs.Knot.Diagram.MorseMove
import Canon.Other.Proofs.LinkHomology.Khovanov.ChainMap
import Canon.Other.Proofs.LinkHomology.Khovanov.Resolution

/-!
# The chain maps of relabellings and Morse moves

A relabelling permutes the generators of the Khovanov complex, with the sign by which it reorders
the `1`-smoothed crossings of each state. The three Morse moves apply the Frobenius algebra at
each vertex of the cube: a birth the unit, a death the counit, and a saddle the multiplication or
the comultiplication. They shift the quantum degree by `1`, `1` and `-1`.
-/

namespace Canon.LinkHomology

open UnorientedDiagram

/-- The number of pairs in a set whose order a map reverses. -/
def inversionsOn {m n : ℕ} (e : Fin m → Fin n) (B : Finset (Fin m)) : ℕ :=
  ∑ x ∈ B, ∑ y ∈ B, if x < y ∧ e y < e x then 1 else 0

variable (R : Type*) [CommRing R] {D D' : LinkDiagram}

/-- The chain map of a relabelling: each generator goes to the one with the corresponding
smoothings and labels, times `-1` to the number of pairs of `1`-smoothed crossings whose order
the relabelling reverses.


-/
def relabelChains (M : D.Relabelling D') :
    (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R) :=
  transferChains R ∅ ∅ ∅ ∅ M.crossing M.point ∘ₗ
    LinearMap.pi fun g => (-1 : R) ^ inversionsOn M.crossing g.state • LinearMap.proj g

variable (D)

/-- A point of `D` as a point of `D` with one more circle. -/
def keptPoint : MarkedPoint D.toUnorientedDiagram → MarkedPoint D.addCircle.toUnorientedDiagram :=
  Sum.map id fun i : Fin D.numFreeCircles => (i.castSucc : Fin (D.numFreeCircles + 1))

/-- The generators `g` and `g'` have the same smoothings and the same labels on the circles of
`D`, `g'` being a generator of `D` with one more circle. -/
def AgreeOffNewCircle (g : KhovanovGenerator D.toUnorientedDiagram)
    (g' : KhovanovGenerator D.addCircle.toUnorientedDiagram) : Prop :=
  @Eq (Finset (Fin D.numCrossings)) g'.state g.state ∧ ∀ p : MarkedPoint D.toUnorientedDiagram,
    g'.label (markedCircle (keptPoint D p) g'.state) =
      g.label (markedCircle p g.state)

instance (g : KhovanovGenerator D.toUnorientedDiagram)
    (g' : KhovanovGenerator D.addCircle.toUnorientedDiagram) :
    Decidable (AgreeOffNewCircle D g g') :=
  @instDecidableAnd _ _ ((inferInstance : DecidableEq (Finset (Fin D.numCrossings))) _ _) inferInstance

/-- The chain map of the birth of a circle, from a diagram to the diagram with one more free
circle, the last: at each vertex of the cube the unit `ι` on the new circle, tensored with the
identity of the other circles.

-/
def birthChains :
    (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D.addCircle.toUnorientedDiagram → R) :=
  Matrix.mulVecLin (Matrix.of fun g' g =>
    if AgreeOffNewCircle D g g' then frobeniusUnit (g'.label (.inr (Fin.last D.numFreeCircles)))
    else 0)

/-- The chain map of the death of the last free circle: at each vertex of the cube the counit
`ε` on that circle, tensored with the identity of the other circles.

-/
def deathChains :
    (KhovanovGenerator D.addCircle.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D.toUnorientedDiagram → R) :=
  Matrix.mulVecLin (Matrix.of fun g g' =>
    if AgreeOffNewCircle D g g' then frobeniusCounit (g'.label (.inr (Fin.last D.numFreeCircles)))
    else 0)

variable {D}

/-- The two generators have the same smoothings and the same label on every circle that avoids
the band. -/
def AgreeOffBand (b : D.SaddleBand) (g : KhovanovGenerator D.toUnorientedDiagram)
    (g' : KhovanovGenerator (D.saddle b).toUnorientedDiagram) : Prop :=
  @Eq (Finset (Fin D.numCrossings)) g'.state g.state ∧ ∀ z : MarkedPoint D.toUnorientedDiagram,
    markedCircle z g.state ≠ markedCircle b.ends.1 g.state →
    markedCircle z g.state ≠ markedCircle b.ends.2 g.state →
      g'.label (markedCircle (b.point z) g'.state) = g.label (markedCircle z g.state)

instance (b : D.SaddleBand) (g : KhovanovGenerator D.toUnorientedDiagram)
    (g' : KhovanovGenerator (D.saddle b).toUnorientedDiagram) :
    Decidable (AgreeOffBand b g g') :=
  @instDecidableAnd _ _ ((inferInstance : DecidableEq (Finset (Fin D.numCrossings))) _ _) inferInstance

/-- The chain map of a saddle move. At each vertex of the cube the two ends of the band lie on
two circles, which the move merges by the multiplication, or on one, which it splits by the
comultiplication; the other circles keep their labels.


-/
def saddleChains (h t : R) (b : D.SaddleBand) :
    (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator (D.saddle b).toUnorientedDiagram → R) :=
  Matrix.mulVecLin (Matrix.of fun g' g =>
    let l := fun z : MarkedPoint D.toUnorientedDiagram => g.label (markedCircle z g.state)
    let l' := fun z : MarkedPoint (D.saddle b).toUnorientedDiagram =>
      g'.label (markedCircle z g'.state)
    if AgreeOffBand b g g' then
      if markedCircle b.ends.1 g.state ≠ markedCircle b.ends.2 g.state then
        frobeniusMul h t (l b.ends.1) (l b.ends.2) (l' b.newEnds.1)
      else if markedCircle b.newEnds.1 g'.state ≠ markedCircle b.newEnds.2 g'.state then
        frobeniusComul h t (l b.ends.1) (l' b.newEnds.1) (l' b.newEnds.2)
      else 0
    else 0)

end Canon.LinkHomology
