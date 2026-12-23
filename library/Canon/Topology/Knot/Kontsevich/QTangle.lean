import Canon.Topology.Knot.Kontsevich.HorizontalChord
import Canon.CategoryTheory.Monoidal.Traced.Compact
import Canon.Topology.Knot.Tangle.Category

open Function Set Real
open scoped ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace TangleSkeleton

/-- An orientation-preserving reparametrisation of the components: increasing homeomorphisms,
lifted to `ℝ` and commuting with `t ↦ t + 2π` on circles, fixing `0` and `1` on arcs.
A device of the parametrised model, not printed; the printed notion is rendered by
`TangleDiagram.Equivalent`. Components: `circ` lifts the circles, `arc` reparametrises the arcs.
The maps are only asked continuous and increasing; between pictures of regular curves nothing
more is needed, as only the pictures are compared. The components are fixed, as a diagram numbers
them by its skeleton. The data is not extensional: shifting a circle lift by `2π` or changing an
arc off `[0, 1]` does not change `toFun`.
Composition of reparametrisations: `QTangleFurtherChecks4.exists_reparam_comp`; that
`TangleDiagram.Equivalent` is an equivalence relation: `TangleDiagram.equivalent_equivalence`.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-def-equivalence-of-tangle-diagrams.

See more: le-murakami-universal-vk p.6
See more: le-murakami-universal-vk p.6
Convention: the part defined is auxiliary to equivalence of tangle diagrams: a diagram is the image of a parametrised tangle, so two diagrams are compared after a change of parameter on each component, keeping its orientation and number; the moves (a)–(c) are in `TangleDiagram.Equivalent`. -/
structure Reparam (X : TangleSkeleton) where
  circ : Fin X.circles → ℝ → ℝ
  arc : Fin X.arcs → ℝ → ℝ
  circ_continuous : ∀ i, Continuous (circ i)
  circ_strictMono : ∀ i, StrictMono (circ i)
  circ_add : ∀ i t, circ i (t + 2 * π) = circ i t + 2 * π
  arc_continuous : ∀ j, Continuous (arc j)
  arc_strictMono : ∀ j, StrictMono (arc j)
  arc_zero : ∀ j, arc j 0 = 0
  arc_one : ∀ j, arc j 1 = 1

/-- The action of a reparametrisation on the points of the skeleton.
A device of the parametrised model, not printed: the self-map of `X.Point` induced by a
componentwise, orientation-preserving reparametrisation. Its users are `Tangle.SameDiagram` and
`TangleDiagram.Equivalent`.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-def-equivalence-of-tangle-diagrams.

See more: le-murakami-universal-vk p.6
See more: le-murakami-universal-vk p.6
Convention: the part defined is auxiliary to equivalence of tangle diagrams: the change of parameter read as a map of the points of the skeleton, componentwise, so that the planar pictures are compared point by point; the moves (a)–(c) are in `TangleDiagram.Equivalent`. -/
noncomputable def Reparam.toFun {X : TangleSkeleton} (σ : X.Reparam) : X.Point → X.Point :=
  Sum.map (fun p => (p.1, Circle.exp (σ.circ p.1 (Complex.arg p.2))))
    fun p => (p.1, projIcc 0 1 zero_le_one (σ.arc p.1 p.2))

end TangleSkeleton

namespace Tangle

variable {X : TangleSkeleton}

/-- `p` passes over `q` at a double point: same projection, `p` nearer the viewer (`y` smaller).
Convention: over = smaller `y`: the viewer is at `y = -∞`, on the side of the normal vector
`(0, -1, 0)`; the source does not print the side.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-def-tangle-diagram-2. -/
def PassesOver (T : Tangle X) (p q : X.Point) : Prop :=
  T.projection p = T.projection q ∧ T.toFun p 1 < T.toFun q 1

/-- Generic position: `(0, 1, 0)` is never a multiple of the velocity, so the projection is an
immersion; double points are transverse, and there are no triple points.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-def-tangle-diagram-2. -/
structure IsInGeneralPosition (T : Tangle X) : Prop where
  circ_regular : ∀ i t (c : ℝ),
    (!₂[0, 1, 0] : ℝ³) ≠ c • deriv (fun t => T.circ i (Circle.exp t)) t
  arc_regular : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ c : ℝ, (!₂[0, 1, 0] : ℝ³) ≠ c • deriv (T.arc j) s
  transverse : ∀ p q, T.PassesOver p q → T.velocity p 0 * T.velocity q 2 ≠
    T.velocity p 2 * T.velocity q 0
  no_triple : ∀ p q r, T.PassesOver p q → ¬ T.PassesOver q r

/-- Two tangles have the same diagram: the same height and, after an orientation-preserving
reparametrisation `σ` of the components, the same projection and the same crossings.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-def-tangle-diagram-2. -/
def SameDiagram (T T' : Tangle X) : Prop :=
  T.height = T'.height ∧ ∃ σ : X.Reparam, T'.projection ∘ σ.toFun = T.projection ∧
    ∀ p q, T'.PassesOver (σ.toFun p) (σ.toFun q) ↔ T.PassesOver p q

/-- The number of points of the diagram strictly left of `p` at the height of `p`.
Counts skeleton points; 0 if that set is infinite.
See more: Le–Murakami–Ohtsuki, On a universal perturbative invariant of 3-manifolds, Figure 2, §1.3.
Catalogue: qt-def-elementary-tangle-diagram. -/
noncomputable def leftCount (T : Tangle X) (p : X.Point) : ℕ :=
  {r | (T.projection r).2 = (T.projection p).2 ∧ (T.projection r).1 < (T.projection p).1}.ncard

/-- The sign of the crossing of `p` over `q` with both strands turned downwards.
Viewer at y = −∞, over strand = smaller y. With `p` over `q`: 1 iff the slope `dx/dt` of `p`
exceeds that of `q`, whatever the orientations; −1 also at horizontal or non-transverse input.
For non-horizontal strands this is `QTangleFurtherChecks.downSign_eq_one_iff_slope`.
See more: Le–Murakami–Ohtsuki, On a universal perturbative invariant of 3-manifolds, Figure 2, §1.3.
Catalogue: qt-def-elementary-tangle-diagram. -/
noncomputable def downSign (T : Tangle X) (p q : X.Point) : ℤˣ :=
  let v := T.velocity
  if 0 < (v p 0 * v q 2 - v p 2 * v q 0) * (v p 2 * v q 2) then 1 else -1

/-- The blackboard framing `(0, 1, 0)` of a tangle in general position.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-con-the-framed-tangle-l-t-associated-to-a-tangle-diagram-t. -/
noncomputable def blackboardFramed (T : Tangle X) (hT : T.IsInGeneralPosition) :
    FramedTangle X :=
  { T with
    circFrame := fun _ _ => !₂[0, 1, 0]
    arcFrame := fun _ _ => !₂[0, 1, 0]
    circFrame_contDiff := fun _ => contDiff_const
    arcFrame_contDiff := fun _ => contDiff_const
    circFrame_ne := hT.circ_regular
    arcFrame_ne := hT.arc_regular
    arcFrame_end := fun _ _ => rfl }

end Tangle

/-- A tangle diagram with skeleton `X`: a tangle in generic position up to its unparametrised
projection to the `(x, t)`-plane with the over/under mark at every double point (and its height).
Generic position is taken as `Tangle.IsInGeneralPosition`. It does not ask that `t` be Morse on
the curve, nor that crossings and critical points lie at distinct levels.
Convention: a diagram is a drawn picture numbered by `X`; plane moves are apart, in `Equivalent`.
Renumbering the circles is a bijection of diagrams
(`TangleDiagramSanity.relabel_sameDiagram_iff`).
The elements of this type are the classes under `Tangle.SameDiagram`: reparametrisation of the
components, with the same picture in the plane and the same height. The equivalence of diagrams
of the source, by isotopies of the plane that keep the horizontal lines and by rescaling, is not
divided out here: it is the relation `TangleDiagram.Equivalent` on this type, which is coarser
than equality.
Catalogue: qt-def-tangle-diagram-2. -/
def TangleDiagram (X : TangleSkeleton) : Type :=
  Quot fun T T' : {T : Tangle X // T.IsInGeneralPosition} => T.1.SameDiagram T'.1

/-- The diagram of a tangle in generic position.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-def-tangle-diagram-2. -/
def TangleDiagram.mk {X : TangleSkeleton} (T : {T : Tangle X // T.IsInGeneralPosition}) :
    TangleDiagram X :=
  Quot.mk _ T

namespace TangleSkeleton

/-- The symbols on the top line, left to right: `+1` where an arc starts there, `-1` where one
ends. Orthogonality at the ends is not imposed, so this is not claimed to be the direction of
the tangent; at a horizontal end tangent it is not. The match with a non-horizontal end tangent
(down for `+1`) is `Tangle.deriv_arc_boundary_sign`.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-def-tangle-diagram-2. -/
def topWord (X : TangleSkeleton) : FreeMonoid ℤˣ :=
  FreeMonoid.ofList (List.ofFn fun k => if (X.ends.symm (.inl k)).2 then -1 else 1)

/-- The symbols on the bottom line, left to right: `+1` where an arc ends there, `-1` where one
starts. Orthogonality at the ends is not imposed, so this is not claimed to be the direction of
the tangent; at a horizontal end tangent it is not. The match with a non-horizontal end tangent
(down for `+1`) is `Tangle.deriv_arc_boundary_sign`.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-def-tangle-diagram-2. -/
def bottomWord (X : TangleSkeleton) : FreeMonoid ℤˣ :=
  FreeMonoid.ofList (List.ofFn fun k => if (X.ends.symm (.inr k)).2 then 1 else -1)

end TangleSkeleton

namespace TangleDiagram

variable {X : TangleSkeleton}

/-- Equivalence of tangle diagrams: a diffeomorphism `(x, t) ↦ (f (x, t), b t)` of the plane
(`f` smooth, `∂f/∂x > 0`, `f (·, t)` onto, `b > 0`) carries the picture of `D`, crossings
included, onto that of `D'`. These maps are exactly the results of the moves of the plane: an
isotopy keeping each horizontal line, followed by a rescaling.
Convention: isotopies of the plane are smooth, as the tangles are. The bottom line of a diagram is
at `t = 0`, so a translation in `t` has nothing left to do.
The straight segment from the identity to `f` stays among these maps
(`QTangleFurtherChecks.TangleDiagram.Equivalent.exists_interpolation`); the relation is an
equivalence relation (`TangleDiagram.equivalent_equivalence`).
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-def-equivalence-of-tangle-diagrams. -/
def Equivalent (D D' : TangleDiagram X) : Prop :=
  ∃ (T T' : {T : Tangle X // T.IsInGeneralPosition}) (σ : X.Reparam) (f : ℝ × ℝ → ℝ) (b : ℝ),
    mk T = D ∧ mk T' = D' ∧ 0 < b ∧ T'.1.height = b * T.1.height ∧ ContDiff ℝ ∞ f ∧
    (∀ x t, 0 < deriv (fun x => f (x, t)) x) ∧ (∀ t, Surjective fun x => f (x, t)) ∧
    ∀ p q, T'.1.projection (σ.toFun p) = (f (T.1.projection p), b * (T.1.projection p).2) ∧
      (T'.1.PassesOver (σ.toFun p) (σ.toFun q) ↔ T.1.PassesOver p q)

/-- `D` is `X^ε_{k,n}` (any orientations): `n` strands, no critical point of `t`, one crossing,
`k - 1` points left of it, of sign `ε` with both strands turned downwards.
Figure 2 reading of `X⁺` (ε = 1): arrows down, with the unbroken (over) strand running down to the
lower left. Here, for non-horizontal strands, `ε = 1` exactly when the slope `dx/dt` of
the over strand exceeds that of the under strand
(`QTangleFurtherChecks.downSign_eq_one_iff_slope`), which holds in that picture
(`QTangleFurtherChecks.downSign_down_over_to_lower_left`).
See more: Le–Murakami–Ohtsuki, On a universal perturbative invariant of 3-manifolds, Figure 2, §1.3.
Catalogue: qt-def-elementary-tangle-diagram. -/
def IsXPiece (D : TangleDiagram X) (ε : ℤˣ) (k n : ℕ) : Prop :=
  X.top = n ∧ X.bottom = n ∧ ∃ T, mk T = D ∧ (∀ p, T.1.velocity p 2 ≠ 0) ∧
    ∃ p q, {c | T.1.PassesOver c.1 c.2} = {(p, q)} ∧ T.1.leftCount p + 1 = k ∧
      T.1.downSign p q = ε

/-- `D` is `U_{k,n}` (any orientations): `n` top and `n - 2` bottom points, no crossing, one
critical point of `t` (a minimum), `k - 1` points left of it.
See more: Le–Murakami–Ohtsuki, On a universal perturbative invariant of 3-manifolds, Figure 2, §1.3.
Catalogue: qt-def-elementary-tangle-diagram. -/
def IsUPiece (D : TangleDiagram X) (k n : ℕ) : Prop :=
  X.top = n ∧ X.bottom + 2 = n ∧ ∃ T, mk T = D ∧ (∀ p q, ¬ T.1.PassesOver p q) ∧
    ∃ p, {r | T.1.velocity r 2 = 0} = {p} ∧ T.1.leftCount p + 1 = k

/-- `D` is `V_{k,n}` (any orientations): `n - 2` top and `n` bottom points, no crossing, one
critical point of `t` (a maximum), `k - 1` points left of it.
See more: Le–Murakami–Ohtsuki, On a universal perturbative invariant of 3-manifolds, Figure 2, §1.3.
Catalogue: qt-def-elementary-tangle-diagram. -/
def IsVPiece (D : TangleDiagram X) (k n : ℕ) : Prop :=
  X.top + 2 = n ∧ X.bottom = n ∧ ∃ T, mk T = D ∧ (∀ p q, ¬ T.1.PassesOver p q) ∧
    ∃ p, {r | T.1.velocity r 2 = 0} = {p} ∧ T.1.leftCount p + 1 = k

/-- The framed tangles that are lifts of `D` with the blackboard framing `(0, 1, 0)`.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-con-the-framed-tangle-l-t-associated-to-a-tangle-diagram-t. -/
def IsBlackboardLift (D : TangleDiagram X) (L : FramedTangle X) : Prop :=
  ∃ h : L.IsInGeneralPosition, mk ⟨L.toTangle, h⟩ = D ∧
    (∀ i z, L.circFrame i z = !₂[0, 1, 0]) ∧ ∀ j s, L.arcFrame j s = !₂[0, 1, 0]

/-- `L(T)`: the isotopy class of the blackboard lift of a representative of `D`.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §3,
unnumbered, p. 45.
Catalogue: qt-con-the-framed-tangle-l-t-associated-to-a-tangle-diagram-t. -/
noncomputable def framedTangle (D : TangleDiagram X) : Quot (FramedTangle.Isotopic (X := X)) :=
  Quot.mk _ ((Quot.out D).1.blackboardFramed (Quot.out D).2)

end TangleDiagram

/-- The `n`-string configuration `X_n`: strings `x = a₁ < ⋯ < aₙ` between `t = b₁ < t = b₂`.
This structure is the parameter record `(a, b₁, b₂)` (`pos`, `bottom`, `top`) of `X_n`, not the
set; the set `X_n` itself is `Set.range C.string`. The index is 0-based: the print's `aᵢ` is
`pos (i - 1)`, so Lean's index `i` is the print's string `i + 1`.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §1,
unnumbered, p. 42.
Catalogue: qt-def-the-n-string-configuration-x-n. -/
structure StringConfiguration (n : ℕ) where
  pos : Fin n → ℝ
  bottom : ℝ
  top : ℝ
  pos_strictMono : StrictMono pos
  bottom_lt_top : bottom < top

/-- The string `i` of `X_n`, oriented downwards: `s ↦ (aᵢ, b₂ - s (b₂ - b₁))`, `s ∈ [0, 1]`.
`C.string` parametrises all of `X_n`, not one string as a set: the string of `i : Fin n` is the
image of `{i} × [0, 1]`, and `t` increases upward. The index is 0-based: here `aᵢ` is
`C.pos i`, the print's `a_{i+1}`, so Lean's `i` is the print's string `i + 1`.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §1,
unnumbered, p. 42.
Catalogue: qt-def-the-n-string-configuration-x-n. -/
def StringConfiguration.string {n : ℕ} (C : StringConfiguration n) (p : Fin n × unitInterval) :
    ℝ × ℝ :=
  (C.pos p.1, C.top - p.2 * (C.top - C.bottom))
