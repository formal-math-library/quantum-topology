import Canon.Other.Proofs.LinkHomology.Khovanov.ChainMap
import Canon.Other.Proofs.LinkHomology.Khovanov.ReidemeisterI
import Canon.Other.Proofs.LinkHomology.Khovanov.ReidemeisterII
import Canon.Other.Proofs.LinkHomology.Khovanov.ReidemeisterIII
import Mathlib.Data.Matrix.Mul

/-!
# The chain maps of the Reidemeister moves

Each Reidemeister move comes with an isomorphism `ρ` between a subcomplex of the Khovanov
complex of one diagram and a subcomplex of that of the other, both with acyclic complements. A
chain map associated to the move is one that agrees with `ρ`, and one associated to the inverse
move inverts it there; this fixes both up to homotopy. The second configuration of the triangle is
the first one seen in a mirror, where the complexes are the dual ones.
-/

namespace Canon.LinkHomology

open UnorientedDiagram KhovanovGenerator

/-- A first Reidemeister move from `D` to `D'` with ordered crossings: `D'` has the crossings of
`D`, in their order and with their signs, followed by one crossing that carries a curl; the loop
of the curl joins the slots `s` and `s + 1`, and erasing it gives `D`.


-/
structure ReidemeisterOneData (D D' : LinkDiagram) where
  /-- Exactly one crossing is added. -/
  numCrossings_eq : D.numCrossings + 1 = D'.numCrossings
  /-- The slot at which the loop starts. -/
  s : Fin 4
  /-- The last crossing carries a loop. -/
  isKink : D'.IsKink (Fin.cast numCrossings_eq (Fin.last _)) s
  /-- Erasing the curl gives `D`. -/
  isErasure : D'.IsErasure {Fin.cast numCrossings_eq (Fin.last _)} D.toUnorientedDiagram
    (fun c => Fin.cast numCrossings_eq c.castSucc)
  /-- The crossings of `D` keep their signs. -/
  isPositive_eq : ∀ c : Fin D.numCrossings,
    D.isPositive c = D'.isPositive (Fin.cast numCrossings_eq c.castSucc)

variable (R : Type*) [CommRing R]

/-- Multiplication of each generator by `-1` to its height, the number of `1`-smoothings less that
of negative crossings. -/
def heightSign (D : LinkDiagram) : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
    (KhovanovGenerator D.toUnorientedDiagram → R) :=
  LinearMap.pi fun g => (-1 : R) ^ (g.state.card + D.numNegative) • LinearMap.proj g

namespace ReidemeisterOneData

variable {D D' : LinkDiagram} (M : ReidemeisterOneData D D')

/-- A crossing of `D` as a crossing of `D'`. -/
def old (c : Fin D.numCrossings) : Fin D'.numCrossings := Fin.cast M.numCrossings_eq c.castSucc

/-- The crossing of the curl. -/
def crossing : Fin D'.numCrossings := Fin.cast M.numCrossings_eq (Fin.last _)

/-- For a loop cut off by the `1`-resolution: a chain of `D` with `1` on the small circle, in the
part where the curl has the `1`-smoothing. -/
def unitOnLoop : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
    (KhovanovGenerator D'.toUnorientedDiagram → R) :=
  adjoinCircle R D'.toUnorientedDiagram {M.crossing} ∅ {M.crossing} (.inl (M.crossing, M.s)) .one
    ∘ₗ transferChains R ∅ ∅ {M.crossing} ∅ M.old (mapPoint M.old (kinkPoint M.crossing M.s))

/-- The relation `w = ρ₁ v`. If the loop is cut off by the `0`-resolution, `w` is the chain
`y ⊗ 1 + v ⊗ x` that the edge at the curl kills; otherwise it is `(-1)^i (v ⊗ 1)` in the other
part, where `i` is the height of `v`. -/
def Corresponds (v : KhovanovGenerator D.toUnorientedDiagram → R)
    (w : KhovanovGenerator D'.toUnorientedDiagram → R) : Prop :=
  if (M.s : ℕ) % 2 = 0 then
    ∃ y, w = kinkTensor R M.old M.crossing M.s .one y + kinkTensor R M.old M.crossing M.s .x v ∧
      crossingDifferential R D'.toUnorientedDiagram M.crossing w = 0
  else w = M.unitOnLoop R (heightSign R D v)

end ReidemeisterOneData

namespace ReidemeisterTwoData

variable {D D' : LinkDiagram} (M : ReidemeisterTwoData D D')

/-- The relation `w = ρ₂ v`, that is `w = (-1)^i (z + α z)` where `z` is the copy of `v` in the
part `01` and `i` is the height of `z`. -/
def Corresponds (v : KhovanovGenerator D.toUnorientedDiagram → R)
    (w : KhovanovGenerator D'.toUnorientedDiagram → R) : Prop :=
  let z := M.transfer R (heightSign R D v)
  w = z - M.onSmallCircle R .one (differentialComponent R D'.toUnorientedDiagram
    {M.crossingA, M.crossingB} {M.crossingB} {M.crossingA, M.crossingB} z)

end ReidemeisterTwoData

namespace ReidemeisterThreeData

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')

/-- The relation `w = ρ₃ v` on the summand `{x + β x + y}`. -/
def Corresponds (v : KhovanovGenerator D.toUnorientedDiagram → R)
    (w : KhovanovGenerator D'.toUnorientedDiagram → R) : Prop :=
  ∃ x ∈ M.part R {M.crossingA},
    ∃ y ∈ resolutionPart R D.toUnorientedDiagram {M.crossingC} {M.crossingC},
      v = x + M.correctionMap R x + y ∧
        w = M.bigonTransfer R x + M.correctionMap' R (M.bigonTransfer R x) + M.isotopyTransfer R y

end ReidemeisterThreeData

/-- The point of a diagram at a point of its mirror image. -/
def mirrorPoint (D : LinkDiagram) :
    MarkedPoint D.mirror.toUnorientedDiagram → MarkedPoint D.toUnorientedDiagram :=
  Sum.map (D.rotateSlots fun c => if D.isPositive c then 3 else 1) id

/-- The identification of the chains of a diagram with those of its mirror image that makes the
differential of the one the transpose of that of the other: smoothings and labels are exchanged,
and a generator of the mirror image is multiplied by `-1` to the number of pairs of a
`1`-smoothed crossing and a later crossing. -/
def mirrorDual (D : LinkDiagram) :
    (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D.mirror.toUnorientedDiagram → R) :=
  Matrix.mulVecLin (Matrix.of fun g' g =>
    let B : Finset (Fin D.numCrossings) := g'.state
    if B = g.stateᶜ ∧ ∀ p, g'.label (markedCircle p g'.state) =
        Equiv.swap .one .x (g.label (markedCircle (mirrorPoint D p) g.state))
    then (-1) ^ (∑ c ∈ B, (D.numCrossings - 1 - c.val)) else 0)

/-- A Reidemeister move from `D` to `D'` in the form in which its map on Khovanov complexes is
given: a first move that adds a curl, a second that adds a bigon, or a third in either of the two
configurations of the triangle, the crossings of the move coming last.


-/
inductive ReidemeisterMove (D D' : LinkDiagram) : Type
  /-- A first move. -/
  | one (M : ReidemeisterOneData D D')
  /-- A second move. -/
  | two (M : ReidemeisterTwoData D D')
  /-- A third move in the first configuration. -/
  | three (M : ReidemeisterThreeData D D')
  /-- A third move in the second configuration. -/
  | mirrorThree (M : ReidemeisterThreeData D.mirror D'.mirror)

namespace ReidemeisterMove

variable {D D' : LinkDiagram}

/-- A chain map associated to a Reidemeister move: one of bidegree `(0, 0)` that agrees with `ρ` of
the move on the summand on which that is defined; in the second configuration of the triangle,
one whose dual inverts the `ρ` of the mirror image.


-/
def IsMoveMap (m : ReidemeisterMove D D')
    (φ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)) : Prop :=
  IsKhovanovChainMap R D D' 0 φ ∧
    match m with
    | .one M => ∀ v w, M.Corresponds R v w → φ v = w
    | .two M => ∀ v w, M.Corresponds R v w → φ v = w
    | .three M => ∀ v w, M.Corresponds R v w → φ v = w
    | .mirrorThree M => ∀ v v' w', M.Corresponds R v' w' →
        mirrorDual R D' (φ v) ⬝ᵥ w' = mirrorDual R D v ⬝ᵥ v'

/-- A chain map associated to the inverse of a Reidemeister move: one of bidegree `(0, 0)` that
inverts `ρ` of the move on its image; in the second configuration of the triangle, one whose dual
agrees with the `ρ` of the mirror image.


-/
def IsInverseMoveMap (m : ReidemeisterMove D D')
    (φ : (KhovanovGenerator D'.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D.toUnorientedDiagram → R)) : Prop :=
  IsKhovanovChainMap R D' D 0 φ ∧
    match m with
    | .one M => ∀ v w, M.Corresponds R v w → φ w = v
    | .two M => ∀ v w, M.Corresponds R v w → φ w = v
    | .three M => ∀ v w, M.Corresponds R v w → φ w = v
    | .mirrorThree M => ∀ w v' w', M.Corresponds R v' w' →
        mirrorDual R D (φ w) ⬝ᵥ v' = mirrorDual R D' w ⬝ᵥ w'

end ReidemeisterMove

end Canon.LinkHomology
