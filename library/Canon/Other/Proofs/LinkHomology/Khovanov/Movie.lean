import Canon.Other.Proofs.Knot.Cobordism.Elementary
import Canon.Other.Proofs.LinkHomology.Khovanov.MorseMoves
import Canon.Other.Proofs.LinkHomology.Khovanov.MoveMaps
import Canon.Other.Proofs.Manifold.EulerCharacteristic

/-!
# Movies of link cobordisms and their maps

A movie presents a cobordism by finitely many drawings, each got from the one before by a
relabelling along an isotopy of the plane, a Reidemeister move, or a birth, death or saddle. The
maps of these steps compose to a chain map of the Khovanov complexes of the first and last drawing.

## Main definitions

* `MovieStep`, `MovieStep.IsStepMap`: the steps and their chain maps;
* `Movie`, `Movie.IsMovieMap`: movies sweeping out a cobordism, and their chain maps;
* `LinkCobordism.Representation`: a movie of a cobordism up to isotopy relative to the boundary.
-/

noncomputable section

open Set

namespace Canon

namespace LinkHomology

namespace ReidemeisterMove

variable {D D' : LinkDiagram} {L L' : Link}

/-- The sides of the triangle of a third move, as slots of `D`; a loop or bigon has none there. -/
def oldSides : ReidemeisterMove D D' → List (Fin D.numCrossings × Fin 4)
  | .one _ | .two _ => []
  | .three M => [(M.crossingA, M.s), (M.crossingB, M.t + cornerTurn M.s),
      (M.crossingC, M.u + cornerTurn M.s)]
  | .mirrorThree M =>
      let slot : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 :=
        D.rotateSlots fun c => if D.isPositive c then 3 else 1
      [slot (M.crossingA, M.s), slot (M.crossingB, M.t + cornerTurn M.s),
        slot (M.crossingC, M.u + cornerTurn M.s)]

/-- The sides of the loop, bigon or new triangle of a move, as slots of `D'`: in a third move
they are what the sides of the old triangle become in the slide. -/
def newSides : ReidemeisterMove D D' → List (Fin D'.numCrossings × Fin 4)
  | .one M => [(M.crossing, M.s)]
  | .two M => [(M.crossingA, M.s), (M.crossingA, M.s + 3)]
  | .three M =>
      [(M.crossingA, M.s), (M.crossingB, M.t + cornerTurn M.s),
        (M.crossingC, M.u + cornerTurn M.s)].map
        (slidSlot M.numCrossings_eq M.three_le M.s M.t M.u)
  | .mirrorThree M =>
      [(M.crossingA, M.s), (M.crossingB, M.t + cornerTurn M.s),
        (M.crossingC, M.u + cornerTurn M.s)].map fun x =>
        D'.rotateSlots (fun c => if D'.isPositive c then 3 else 1)
          (slidSlot M.numCrossings_eq M.three_le M.s M.t M.u x)

/-- The move is made over `U`: its crossings and the sides of its loop, bigon or triangle are
drawn there, each other edge at these crossings leaves the closure of `U`, and the two drawings
agree outside, with the correspondence of crossings and free circles that the data of the move
state.

-/
def IsDrawnOver (m : ReidemeisterMove D D') (V : D.Drawing L) (V' : D'.Drawing L')
    (U : Set (ℝ × ℝ)) : Prop :=
  (match m with
  | .one M => V.AgreesOutside V' U ∅ {M.crossing} M.old
        (fun k => kinkPoint M.crossing M.s k)
  | .two M => V.AgreesOutside V' U ∅ {M.crossingA, M.crossingB} M.old M.freeCircle
  | .three M => V.AgreesOutside V' U {M.crossingA, M.crossingB, M.crossingC}
        {M.samePlace M.crossingA, M.samePlace M.crossingB, M.samePlace M.crossingC} M.samePlace
        (fun k => .inr (Fin.cast M.numFreeCircles_eq k))
  | .mirrorThree M =>
      let a : Fin D.numCrossings := M.crossingA
      let b : Fin D.numCrossings := M.crossingB
      let c : Fin D.numCrossings := M.crossingC
      V.AgreesOutside V' U {a, b, c} {M.samePlace a, M.samePlace b, M.samePlace c} M.samePlace
        (fun k => .inr (Fin.cast M.numFreeCircles_eq k))) ∧
    (∀ x ∈ m.oldSides, V.EdgeInside x U) ∧ (∀ x ∈ m.newSides, V'.EdgeInside x U) ∧
    (∀ x, V.crossingPoint x.1 ∈ U → V.EdgeInside x (closure U) →
      x ∈ m.oldSides ∨ D.edge x ∈ m.oldSides) ∧
    ∀ x, V'.crossingPoint x.1 ∈ U → V'.EdgeInside x (closure U) →
      x ∈ m.newSides ∨ D'.edge x ∈ m.newSides

end ReidemeisterMove

/-- One step of a movie: a relabelling, a Reidemeister move or its inverse, a birth or a death of
the last free circle, or a saddle.

-/
inductive MovieStep : LinkDiagram → LinkDiagram → Type
  /-- A relabelling, along an isotopy of the plane. -/
  | relabel {D D' : LinkDiagram} (M : D.Relabelling D') : MovieStep D D'
  /-- A Reidemeister move. -/
  | move {D D' : LinkDiagram} (m : ReidemeisterMove D D') : MovieStep D D'
  /-- The inverse of a Reidemeister move. -/
  | unmove {D D' : LinkDiagram} (m : ReidemeisterMove D D') : MovieStep D' D
  /-- The birth of a circle. -/
  | birth (D : LinkDiagram) : MovieStep D D.addCircle
  /-- The death of the last free circle. -/
  | death (D : LinkDiagram) : MovieStep D.addCircle D
  /-- A saddle. -/
  | saddle (D : LinkDiagram) (band : D.SaddleBand) : MovieStep D (D.saddle band)

namespace MovieStep

variable (R : Type*) [CommRing R]

/-- The quantum degree of the map of a step: `1` for a birth or a death, `-1` for a saddle and `0`
otherwise.
-/
def degree {D D' : LinkDiagram} : MovieStep D D' → ℤ
  | .relabel _ | .move _ | .unmove _ => 0
  | .birth _ | .death _ => 1
  | .saddle _ _ => -1

/-- The chain map of a step: for a Reidemeister move or its inverse one that agrees with `ρ` or
inverts it, for the others the signed relabelling, the unit, the counit, or the merge-or-split map.

-/
def IsStepMap {D D' : LinkDiagram} (step : MovieStep D D')
    (φ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)) : Prop :=
  match step with
  | .relabel M => φ = relabelChains R M
  | .move m => m.IsMoveMap R φ
  | .unmove m => m.IsInverseMoveMap R φ
  | .birth D => φ = birthChains R D
  | .death D => φ = deathChains R D
  | .saddle _ band => φ = saddleChains R 0 0 band

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- The step is what the cobordism `T` does between times `a` and `b`, from the drawing `V` to
the drawing `V'`.

-/
def IsSweptOut {D D' : LinkDiagram} {L L' : Link} (step : MovieStep D D') (a b : ℝ)
    (V : D.Drawing L) (V' : D'.Drawing L') : Prop :=
  match step, V, V' with
  | .relabel M, V, V' => T.IsPlanarIsotopyPiece a b V V' M
  | .move m, V, V' => ∃ centre radius,
      T.IsLocalIsotopyPiece a b L L' (openRoundDisc centre radius) ∧
        m.IsDrawnOver V V' (openRoundDisc centre radius)
  | .unmove m, V, V' => ∃ centre radius,
      T.IsLocalIsotopyPiece a b L L' (openRoundDisc centre radius) ∧
        m.IsDrawnOver V' V (openRoundDisc centre radius)
  | .birth _, V, V' => (T.IsSliceAt a L ∧ T.IsSliceAt b L') ∧ T.IsCirclePiece a b V V'
  | .death _, V, V' => (T.IsSliceAt a L ∧ T.IsSliceAt b L') ∧ T.IsCirclePiece a b V' V
  | .saddle _ band, V, V' => T.IsSaddlePiece a b band V V'

end MovieStep

/-- A movie of the cobordism `T` from the drawing `V` at time `a` to the drawing `V'` at time `b`:
drawings of slices at increasing times, each step of which is what `T` does in that interval.

-/
inductive Movie {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁) :
    ∀ {D : LinkDiagram} {L : Link}, ℝ → D.Drawing L →
      ∀ {D' : LinkDiagram} {L' : Link}, ℝ → D'.Drawing L' → Type
  /-- The movie of no steps. -/
  | nil {D : LinkDiagram} {L : Link} {a : ℝ} (V : D.Drawing L) : Movie T a V a V
  /-- A movie followed by one more step. -/
  | cons {D D' D'' : LinkDiagram} {L L' L'' : Link} {a b c : ℝ} {V : D.Drawing L}
      {W : D'.Drawing L'} {V' : D''.Drawing L''} (init : Movie T a V b W)
      (step : MovieStep D' D'') (lt : b < c) (isSliceAt : T.IsSliceAt c L'')
      (isSweptOut : step.IsSweptOut T b c W V') : Movie T a V c V'

namespace Movie

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- The sum of the degrees of the steps.
-/
def degree : ∀ {D : LinkDiagram} {L : Link} {a : ℝ} {V : D.Drawing L} {D' : LinkDiagram}
    {L' : Link} {b : ℝ} {V' : D'.Drawing L'}, Movie T a V b V' → ℤ
  | _, _, _, _, _, _, _, _, .nil _ => 0
  | _, _, _, _, _, _, _, _, .cons init step _ _ _ => init.degree + step.degree

/-- A chain map of a movie: a composite of chain maps of its steps, in their order.

-/
def IsMovieMap (R : Type*) [CommRing R] : ∀ {D : LinkDiagram} {L : Link} {a : ℝ}
    {V : D.Drawing L} {D' : LinkDiagram} {L' : Link} {b : ℝ} {V' : D'.Drawing L'},
    Movie T a V b V' → ((KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)) → Prop
  | _, _, _, _, _, _, _, _, .nil _, φ => φ = LinearMap.id
  | _, _, _, _, _, _, _, _, .cons init step _ _ _, φ =>
      ∃ ψ χ, init.IsMovieMap R ψ ∧ step.IsStepMap R χ ∧ φ = χ ∘ₗ ψ

end Movie

end LinkHomology

namespace LinkCobordism

open LinkHomology

/-- A representation of the cobordism `S`: a diagram of each end, drawn on it, and a movie
between them sweeping out a cobordism isotopic to `S` relative to the boundary.

-/
structure Representation {L₀ L₁ : Link} (S : LinkCobordism L₀ L₁) where
  /-- The surface swept out. -/
  sweptSurface : LinkCobordism L₀ L₁
  isotopic : S.IsIsotopicRelBoundary sweptSurface
  /-- The first diagram. -/
  first : LinkDiagram
  /-- The last diagram. -/
  last : LinkDiagram
  /-- The first diagram depicts the initial link. -/
  firstDrawing : first.Drawing L₀
  /-- The last diagram depicts the final link. -/
  lastDrawing : last.Drawing L₁
  /-- The moves. -/
  movie : Movie sweptSurface 0 firstDrawing 1 lastDrawing

end LinkCobordism

end Canon
