import Canon.Diagram.BottomTangleLinkingMatrix
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Representation

/-!
# Diagrams of bottom tangles

A bottom tangle is drawn by rows of fundamental tangles, listed from the top row down.  The
strings of such a picture are traced from the bottom line, which gives the events met along each
component; from these come the words of the universal invariant.  The same picture is a word of
sliced diagrams, from which the linking matrix is read off.

## Main definitions

* `FundamentalTangle`: the five pieces that a diagram is pasted from.
* `FundamentalTangle.Label`: an event on a string at which an element of a Hopf algebra is put.
* `BottomTangleDiagram n`: a diagram of a bottom tangle with `n` components.
* `BottomTangleDiagram.slicedWord`: the picture of a diagram as a word of sliced diagrams.
* `BottomTangleDiagram.linkingMatrix`: the linking matrix of the bottom tangle of a diagram.
-/

open PowerSeries QuantumSl2

noncomputable section

/-- The five fundamental tangles of unoriented diagrams: the vertical line, the two crossings, the
local minimum and the local maximum.  Their end points, on top and at the bottom, are counted by
`FundamentalTangle.arity`; in `positive` the strand between the bottom left and the top right end
points passes over, in `negative` the other one does.

See more: habiro-le-unified-simple-lie p.19, cdm-vassiliev-book p.31
Convention: the pieces are only their five kinds; `positive` and `negative` are `X₊` and `X₋`, so `positive` is a positive crossing when its two strands point the same way, up or down. -/
inductive FundamentalTangle | vertical | positive | negative | localMin | localMax
  deriving DecidableEq

namespace FundamentalTangle

def arity : FundamentalTangle → ℕ × ℕ
  | vertical => (1, 1) | localMin => (2, 0) | localMax => (0, 2) | _ => (2, 2)

/-- The piece of a sliced diagram with the same picture. -/
def toElementary : FundamentalTangle → Diagram.Elementary
  | .vertical => .id
  | .positive => .crossPos
  | .negative => .crossNeg
  | .localMin => .min
  | .localMax => .max

def locate :
    List FundamentalTangle → ℕ → Bool → ℕ → ℕ → ℕ → Option (ℕ × FundamentalTangle × ℕ × ℕ × ℕ)
  | [], _, _, _, _, _ => none
  | t :: ts, p, b, j, o₁, o₂ => let w := if b then t.arity.2 else t.arity.1
    if p < w then some (j, t, p, o₁, o₂)
    else locate ts (p - w) b (j + 1) (o₁ + t.arity.1) (o₂ + t.arity.2)

/-- An event met along a string of a diagram at which an element of a Hopf algebra is put: a leg
`s` of the crossing number `c`, passed upwards when `up`, or a local extremum, passed to the right
or to the left.

See more: habiro-le-unified-simple-lie p.19
Convention: only the place of an element is recorded, its value given by evaluating labels; vertical lines carry `1`, no label; crossings are numbered from `0` by rows top down, left to right, legs `0`, `1` by top end points left to right; the sign is read from the diagram. -/
inductive Label | crossing (c s : ℕ) (up : Bool) | turn (isMax rightward : Bool)
  deriving DecidableEq

/-- The element that an event puts on its string, `a (2c + s)` being given at the leg `s` of the
crossing `c`: that element on a strand directed downwards and its antipode on a strand directed
upwards; at an extremum passed from right to left `1`, at a minimum passed from left to right `κ`,
at a maximum passed from left to right `S κ = κ⁻¹`.

See more: habiro-le-unified-simple-lie p.19
Convention: `a` holds the legs of `R` at a positive and of its inverse at a negative crossing. -/
def Label.eval (S : HopfStructure) (a : ℕ → Uh) : Label → Uh
  | .crossing c s up => if up then (S.antipode (a (2 * c + s))).unop else a (2 * c + s)
  | .turn isMax true => if isMax then (S.antipode S.ribbonGrouplike).unop else S.ribbonGrouplike
  | .turn _ false => 1

def traceString (ls : List (List FundamentalTangle)) :
    ℕ → ℕ → ℕ → Bool → List Label × Option ℕ
  | 0, _, _, _ => ([], none)
  | _ + 1, 0, _, true => ([], none)
  | f + 1, ℓ + 1, p, true => match locate (ls.getD ℓ []) p true 0 0 0 with
    | some (_, vertical, _, o₁, _) => traceString ls f ℓ o₁ true
    | some (_, localMax, e, _, o₂) =>
      Prod.map (.turn true (e = 0) :: ·) id (traceString ls f (ℓ + 1) (o₂ + 1 - e) false)
    | some (j, _, e, o₁, _) =>
      Prod.map (.crossing ((((ls.take ℓ).flatten ++ (ls.getD ℓ []).take j).filter
        fun t => t.arity = (2, 2)).length) (1 - e) true :: ·) id
        (traceString ls f ℓ (o₁ + 1 - e) true)
    | none => ([], none)
  | f + 1, ℓ, p, false => if ℓ = ls.length then ([], some p) else
    match locate (ls.getD ℓ []) p false 0 0 0 with
    | some (_, vertical, _, _, o₂) => traceString ls f (ℓ + 1) o₂ false
    | some (_, localMin, e, o₁, _) =>
      Prod.map (.turn false (e = 0) :: ·) id (traceString ls f ℓ (o₁ + 1 - e) true)
    | some (j, _, e, _, o₂) =>
      Prod.map (.crossing ((((ls.take ℓ).flatten ++ (ls.getD ℓ []).take j).filter
        fun t => t.arity = (2, 2)).length) e false :: ·) id
        (traceString ls f (ℓ + 1) (o₂ + 1 - e) false)
    | none => ([], none)

def traceComponent (ls : List (List FundamentalTangle)) (i : ℕ) : List Label × Option ℕ :=
  traceString ls (ls.flatten.length + ls.flatten.length.succ) ls.length (2 * i + 1) true

end FundamentalTangle

open FundamentalTangle

/-- A diagram of an `n`-component bottom tangle, pasted from fundamental tangles: consecutive
rows fit, there are no end points on top and `2n` on the bottom line, the string that enters at
the end point `2i + 1` leaves at `2i`, and these `n` strings run through every piece, so that
there is no closed component.

See more: habiro-le-unified-simple-lie p.18
See more: habiro-unified-wrt p.4
Convention: given by its diagram with blackboard framing, rows listed top down; end points and components are counted from `0`, so component `i` runs from end point `2i + 1` to `2i` (the source's `2i` to `2i - 1`). The isotopy classes are `BottomTangle n`. -/
structure BottomTangleDiagram (n : ℕ) where
  rows : List (List FundamentalTangle)
  widths : rows.map (fun r => (r.map fun t => t.arity.1).sum) ++ [2 * n] =
    0 :: rows.map fun r => (r.map fun t => t.arity.2).sum
  ends : ∀ i : Fin n, (traceComponent rows i).2 = some (2 * (i : ℕ))
  covers : (List.ofFn fun i : Fin n => (traceComponent rows i).1.length).sum =
    (rows.flatten.map fun t => if t = .vertical then 0 else (t.arity.1 + t.arity.2) / 2).sum

namespace BottomTangleDiagram

variable {n : ℕ} (D : BottomTangleDiagram n)

def word (i : Fin n) : List Label := (traceComponent D.rows i).1

def crossings : List FundamentalTangle := D.rows.flatten.filter fun t => t.arity = (2, 2)

/-- The picture of the diagram as a word of sliced diagrams. -/
def slicedWord : List (List Diagram.Elementary) := D.rows.map (List.map toElementary)

/-- The linking matrix of the bottom tangle drawn by the diagram, which is that of its closure:
off the diagonal the linking numbers of two components, on it the framing of one.  The tangle is
algebraically split when this matrix is diagonal and algebraically split and `0`-framed, an
element of `BT⁰`, when it is zero.  It is the matrix of the picture as a sliced word.

See more: habiro-unified-wrt p.15
See more: habiro-le-unified-simple-lie p.19
Convention: read from any diagram of the tangle with the blackboard framing, as `Diagram.Sliced.bottomTangleLinkingMatrix` reads it from a sliced word: half the signed crossings of two components, the signed self-crossings of one. -/
def linkingMatrix : Matrix (Fin n) (Fin n) ℤ :=
  Diagram.Sliced.bottomTangleLinkingMatrix D.slicedWord n

structure LabelProduct (S : HopfStructure) (N n : ℕ) (w : Fin n → List Label) where
  factor (m : ℕ) : Fin m → Uh →ₐ[ℚ⟦X⟧] TensorPower m
  factor_gen (m : ℕ) (i : Fin m) (g : Generator) : factor m i (gen 0 g) = gen i g
  toLinearMap : TensorPower N →ₗ[ℚ⟦X⟧] TensorPower n
  apply_prod (a : ℕ → Uh) : toLinearMap (List.ofFn fun k : Fin N => factor N k (a k)).prod =
    (List.ofFn fun i => factor n i (((w i).reverse.map (Label.eval S a)).prod)).prod

def cPlus : BottomTangleDiagram 2 where
  rows := [[.localMax, .localMax], [.vertical, .positive, .vertical],
    [.vertical, .positive, .vertical]]
  widths := by decide
  ends := by decide
  covers := by decide

end BottomTangleDiagram

end
