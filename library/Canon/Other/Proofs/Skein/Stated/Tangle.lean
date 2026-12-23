import Canon.Other.Proofs.Skein.FramedLink
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Stated tangles over a surface with boundary

A tangle over a surface `F` lives in `F × (0,1)`. It consists of framed loops in the interior and
of framed arcs whose ends lie over the boundary of `F`, transversally, with vertical framing
there; over one boundary edge the ends have different heights. A state puts a sign on every end.

The surface is any smooth surface with boundary. For a marked surface it is the complement of the
marked points, whose boundary components are then the boundary edges.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The model with corners of the thickening `F × ℝ` of a surface with boundary. -/
abbrev thickeningModel : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)
    (ModelProd (EuclideanHalfSpace 2) ℝ) :=
  (𝓡∂ 2).prod 𝓘(ℝ, ℝ)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

variable (F) in
/-- Framed points of `F × ℝ`: a point with a vector there. -/
abbrev FramedPoint := TangentBundle thickeningModel (F × ℝ)

/-- The velocity of an arc in `F × ℝ`, taken within the parameter interval `[0,1]`. -/
def arcVelocity (γ : ℝ → F × ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  mfderivWithin 𝓘(ℝ) thickeningModel γ (Icc 0 1) t (1 : ℝ)

/-- The parameter of an end of an arc: `0` for `false` and `1` for `true`. -/
def endTime (b : Bool) : ℝ := cond b 1 0

/-- The height in `F × ℝ` of a framed point. -/
def FramedPoint.height (p : FramedPoint F) : ℝ := p.proj.2

/-- The vector of a framed point, in the coordinates of the chart at its point. -/
def FramedPoint.vector (p : FramedPoint F) : EuclideanSpace ℝ (Fin 2) × ℝ := p.2

/-- Two points lie on the same boundary edge: they are in one connected component of the boundary
of the surface.

-/
def SameBoundaryEdge (x y : F) : Prop :=
  y ∈ connectedComponentIn ((𝓡∂ 2).boundary F) x

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- The conditions on the loops and arcs of a tangle over `F`. Arcs are considered on `[0,1]`
only. The loops form a framed link; everything has height in `(0,1)`; exactly the ends of the
arcs lie over the boundary, which the arcs meet transversally; the framing is nowhere tangent and
points vertically upwards at the ends; two ends over one boundary edge differ in height.
-/
structure IsTangleBand {n m : ℕ} (loop : Fin n → ℝ → FramedPoint F)
    (arc : Fin m → ℝ → FramedPoint F) : Prop where
  loops : IsFramedLinkBand loop
  smooth : ∀ i, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (arc i) (Icc 0 1)
  injective : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    (arc i s).proj = (arc j t).proj → i = j ∧ s = t
  disjoint : ∀ i j s, ∀ t ∈ Icc (0 : ℝ) 1, (loop i s).proj ≠ (arc j t).proj
  loop_height : ∀ i t, (loop i t).height ∈ Ioo (0 : ℝ) 1
  arc_height : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (arc i t).height ∈ Ioo (0 : ℝ) 1
  loop_interior : ∀ i t, (𝓡∂ 2).IsInteriorPoint (loop i t).proj.1
  arc_interior : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (arc i t).proj.1
  end_boundary : ∀ i b, (𝓡∂ 2).IsBoundaryPoint (arc i (endTime b)).proj.1
  transverse : ∀ i b, (arcVelocity (fun u => (arc i u).proj) (endTime b)).1 0 ≠ 0
  independent : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![arcVelocity (fun u => (arc i u).proj) t, (arc i t).vector]
  vertical : ∀ i b, ∃ c > (0 : ℝ), (arc i (endTime b)).vector = (0, c)
  heights_ne : ∀ p q : Fin m × Bool, p ≠ q →
    SameBoundaryEdge (arc p.1 (endTime p.2)).proj.1 (arc q.1 (endTime q.2)).proj.1 →
    (arc p.1 (endTime p.2)).height ≠ (arc q.1 (endTime q.2)).height

variable (F) in
/-- A tangle over the surface `F`: a compact framed unoriented curve properly embedded in
`F × (0,1)`, with vertical framing at its ends and different heights of the ends over each
boundary edge. It has finitely many, possibly no, loops and arcs.

-/
structure Tangle where
  /-- The number of loops. -/
  numLoops : ℕ
  /-- The number of arcs. -/
  numArcs : ℕ
  /-- The loops, each a point with its framing vector. -/
  loop : Fin numLoops → ℝ → FramedPoint F
  /-- The arcs, each a point with its framing vector. -/
  arc : Fin numArcs → ℝ → FramedPoint F
  isTangleBand : IsTangleBand loop arc

namespace Tangle

/-- An end of a tangle, given by an arc and one of its two sides. -/
abbrev End (T : Tangle F) : Type := Fin T.numArcs × Bool

/-- The framed point at an end. -/
def endPoint (T : Tangle F) (p : T.End) : FramedPoint F := T.arc p.1 (endTime p.2)

/-- The set of framed points of a tangle. -/
def support (T : Tangle F) : Set (FramedPoint F) :=
  (⋃ i, range (T.loop i)) ∪ ⋃ i, T.arc i '' Icc 0 1

/-- The points covered by a tangle. -/
def image (T : Tangle F) : Set (F × ℝ) := Bundle.TotalSpace.proj '' T.support

/-- The closed components of a tangle, as a framed link. -/
def closedPart (T : Tangle F) : FramedLink thickeningModel (F × ℝ) :=
  ⟨T.numLoops, T.loop, T.isTangleBand.loops⟩

variable (F) in
/-- The empty tangle. -/
protected def empty : Tangle F where
  numLoops := 0
  numArcs := 0
  loop i := i.elim0
  arc i := i.elim0
  isTangleBand :=
    { loops := (FramedLink.emptyLink thickeningModel (F × ℝ)).isFramedLinkBand
      smooth := fun i => i.elim0
      injective := fun i => i.elim0
      disjoint := fun i => i.elim0
      loop_height := fun i => i.elim0
      arc_height := fun i => i.elim0
      loop_interior := fun i => i.elim0
      arc_interior := fun i => i.elim0
      end_boundary := fun i => i.elim0
      transverse := fun i => i.elim0
      independent := fun i => i.elim0
      vertical := fun i => i.elim0
      heights_ne := fun p => p.1.elim0 }

/-- A smooth one-parameter family of tangles carries `T` to `T'`, the arcs being matched by `e`
and turned round where `r` says so; loops may also be renumbered and turned round. -/
def IsotopicVia (T T' : Tangle F) (e : Fin T.numArcs ≃ Fin T'.numArcs)
    (r : Fin T.numArcs → Bool) : Prop :=
  ∃ (e' : Fin T.numLoops ≃ Fin T'.numLoops) (r' : Fin T.numLoops → Bool)
    (Φ : Fin T.numLoops → ℝ × ℝ → FramedPoint F) (Ψ : Fin T.numArcs → ℝ × ℝ → FramedPoint F),
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ i)) ∧
    (∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ i) (univ ×ˢ Icc 0 1)) ∧
    (∀ s, IsTangleBand (fun i t => Φ i (s, t)) fun i t => Ψ i (s, t)) ∧
    (∀ i t, Φ i (0, t) = T.loop i t) ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (0, t) = T.arc i t) ∧
    (∀ i t, Φ i (1, t) = T'.loop (e' i) (if r' i then -t else t)) ∧
    ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (1, t) = T'.arc (e i) (if r i then 1 - t else t)

/-- One step of isotopy of tangles without states. -/
def IsotopyStep (T T' : Tangle F) : Prop := ∃ e r, T.IsotopicVia T' e r

/-- Isotopy of unoriented framed tangles: generated by smooth families of tangles, renumbering of
components and change of their direction.

-/
def IsIsotopic (T T' : Tangle F) : Prop := Relation.EqvGen IsotopyStep T T'

end Tangle

variable (F) in
/-- A tangle with a state: a sign at each of its ends.

-/
structure StatedTangle extends Tangle F where
  /-- The sign at each end. -/
  state : toTangle.End → ℤˣ

namespace StatedTangle

/-- The set of ends with their signs, as points of `F × ℝ`. -/
def statedEnds (α : StatedTangle F) : Set ((F × ℝ) × ℤˣ) :=
  range fun p : α.End => ((α.endPoint p).proj, α.state p)

variable (F) in
/-- The empty tangle with its only state. -/
protected def empty : StatedTangle F := ⟨Tangle.empty F, fun p => p.1.elim0⟩

/-- All signs are `+`. -/
def IsPlus (α : StatedTangle F) : Prop := ∀ p, α.state p = 1

/-- One step of isotopy of stated tangles: a family of tangles that carries every sign to the
same sign. -/
def IsotopyStep (α β : StatedTangle F) : Prop :=
  ∃ e r, α.toTangle.IsotopicVia β.toTangle e r ∧
    ∀ i b, β.state (e i, xor (r i) b) = α.state (i, b)

/-- Isotopy of stated tangles.

-/
def IsIsotopic (α β : StatedTangle F) : Prop := Relation.EqvGen IsotopyStep α β

variable (F) in
/-- Isotopy as a setoid on stated tangles. -/
def isotopySetoid : Setoid (StatedTangle F) := Relation.EqvGen.setoid IsotopyStep

end StatedTangle

variable (F) in
/-- An isotopy class of stated tangles.
-/
def TangleClass : Type _ := Quotient (StatedTangle.isotopySetoid F)

/-- The isotopy class of a stated tangle. -/
def TangleClass.mk (α : StatedTangle F) : TangleClass F := Quotient.mk _ α

end Canon.Skein
