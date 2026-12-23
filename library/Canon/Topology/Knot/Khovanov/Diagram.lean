/-
Diagrams of links, given by smooth closed curves in space whose vertical projection is generic.
-/
import Canon.Skein.Diagram.Curve
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Sign.Defs
import Mathlib.Topology.Path

/-!
# Link diagrams in the plane: isotopy, Reidemeister moves, smoothings

We record a diagram by a smooth link in `(ℝ × ℝ) × ℝ`.  Forgetting the last coordinate gives the
drawing, which is required to be generic, and the last coordinate itself is a height: at a double
point the higher branch is the one passing over.  Components are parametrized with period `1`, and
their orientation is the one in which the parameter grows.

## Main definitions

* `Khovanov.PlaneDiagram`: a diagram.  Its double points are `crossings`, `IsCrossing` says which
  branch is over and which under, and `crossingSign` is the sign of a crossing.
* `Khovanov.PlaneDiagram.Isotopic`: two diagrams agree up to planar isotopy.  The variant
  `IsotopicIn B` is for isotopies of the link fixing everything off the cylinder over `B`.
* `Khovanov.PlaneDiagram.IsCurlMove`, `IsTangencyMove`, `IsTriangleMove`: the local moves of the
  three kinds; `ReidemeisterMove` is a single move of any kind, forwards or backwards.
* `Khovanov.PlaneDiagram.IsResolution`, `bracket`, `unnormalizedJones`: the complete smoothings of
  a diagram, their state sum, and the state sum multiplied by the customary monomial depending on
  how many crossings there are of each sign.
-/

open Set LaurentPolynomial
open scoped ContDiff

namespace Khovanov

/-- A diagram in the plane of an oriented link.  The data are `n ≥ 0` smooth closed curves,
embedded in space without meeting each other, and the vertical projection is generic: it immerses
the curves, a vertical line contains at most two points of the link, the branches through two such
points cross transversally in the plane, and only finitely many vertical lines contain two points.
The branch of greater height is the one that passes over.

See more: bar-natan-khovanov-2002 p.2
See more: cdm-vassiliev-book p.21
See more: cdm-vassiliev-book p.21
See more: bar-natan-khovanov-2002 p.2
Convention: the structure is one drawing (components numbered, parameters of period 1); the identification of drawings that differ by a planar isotopy is the equivalence relation `PlaneDiagram.Isotopic`, and notions defined on drawings are used up to it. -/
structure PlaneDiagram where
  /-- How many components the link has. -/
  n : ℕ
  /-- The parametrized components; a value is a point of the plane paired with a height. -/
  toFun : Fin n → ℝ → (ℝ × ℝ) × ℝ
  /-- Every component is a smooth curve. -/
  smooth : ∀ c, ContDiff ℝ ∞ (toFun c)
  /-- Every component closes up after time `1`. -/
  periodic : ∀ c, Function.Periodic (toFun c) 1
  /-- No point of space is visited twice, except by the same component after whole periods. -/
  eq : ∀ c d s t, toFun c s = toFun d t → c = d ∧ ∃ m : ℤ, t = s + m
  /-- The projected curves never have zero velocity. -/
  deriv_ne_zero : ∀ c s, deriv (fun r => (toFun c r).1) s ≠ 0
  /-- Three points of the link on a common vertical line cannot be pairwise distinct. -/
  no_triple : ∀ c d e r s t, (toFun c r).1 = (toFun d s).1 → (toFun c r).1 = (toFun e t).1 →
    toFun c r = toFun d s ∨ toFun c r = toFun e t ∨ toFun d s = toFun e t
  /-- Where two branches cross in the plane, their velocities are linearly independent. -/
  transverse : ∀ c d s t, (toFun c s).1 = (toFun d t).1 → toFun c s ≠ toFun d t →
    (deriv (fun r => (toFun c r).1) s).1 * (deriv (fun r => (toFun d r).1) t).2 -
      (deriv (fun r => (toFun c r).1) s).2 * (deriv (fun r => (toFun d r).1) t).1 ≠ 0
  /-- The set of double points is finite. -/
  finite : {z | ∃ c d s t, (toFun c s).1 = z ∧ (toFun d t).1 = z ∧ toFun c s ≠ toFun d t}.Finite

namespace PlaneDiagram

variable (D : PlaneDiagram)

/-! ### The drawing and its crossings -/

/-- The planar velocity vector of the component `c` at time `r`, which gives the direction of
the orientation.

See more: bar-natan-khovanov-2002 p.2
See more: cdm-vassiliev-book p.21 -/
noncomputable def velocity (c : Fin D.n) (r : ℝ) :
    ℝ × ℝ := deriv (fun s => (D.toFun c s).1) r

/-- The drawing as a subset of the plane, that is, the vertical projection of the whole link.

See more: bar-natan-khovanov-2002 p.2
See more: cdm-vassiliev-book p.21 -/
def image : Set (ℝ × ℝ) :=
  ⋃ c, range fun s => (D.toFun c s).1

/-- The set of points of the plane over which the link has two different points.

See more: bar-natan-khovanov-2002 p.2
See more: cdm-vassiliev-book p.21 -/
def crossings : Set (ℝ × ℝ) :=
  {z | ∃ c d s t, (D.toFun c s).1 = z ∧ (D.toFun d t).1 = z ∧ D.toFun c s ≠ D.toFun d t}

/-- The set `crossings` turned into a `Finset`, so that the crossings can be counted.

See more: bar-natan-khovanov-2002 p.2
See more: cdm-vassiliev-book p.21 -/
noncomputable def crossingFinset :
    Finset (ℝ × ℝ) := @Set.Finite.toFinset (ℝ × ℝ) D.crossings D.finite

/-- At the point `z` of the plane, component `c` at time `s` passes over component `d` at
time `t`: both project to `z`, and the first has the greater height.

See more: bar-natan-khovanov-2002 p.2
See more: cdm-vassiliev-book p.21 -/
def IsCrossing (z : ℝ × ℝ) (c : Fin D.n) (s : ℝ)
    (d : Fin D.n) (t : ℝ) : Prop :=
  (D.toFun c s).1 = z ∧
    (D.toFun d t).1 = z ∧ (D.toFun d t).2 < (D.toFun c s).2

/-- The sign of the crossing where `c` at time `s` is over `d` at time `t`.  It is the sign of the
determinant whose first vector is the velocity of the over branch and whose second is that of the
under branch, so right-handed crossings get `1`. -/
noncomputable def crossingSign (c : Fin D.n) (s : ℝ)
    (d : Fin D.n) (t : ℝ) : SignType :=
  SignType.sign ((D.velocity c s).1 * (D.velocity d t).2 -
    (D.velocity c s).2 * (D.velocity d t).1)

/-- There is a crossing at `z`, and its sign is `δ`. -/
def HasSign (z : ℝ × ℝ) (δ : SignType) :
    Prop := ∃ c s d t, D.IsCrossing z c s d t ∧ D.crossingSign c s d t = δ

open Classical in
/-- How many crossings are right-handed; this is the number written `n₊`. -/
noncomputable def numPos : ℕ :=
  (D.crossingFinset.filter fun z => D.HasSign z 1).card

open Classical in
/-- How many crossings are left-handed; this is the number written `n₋`.  At such a crossing,
someone travelling along the upper branch sees the lower one go from left to right.

See more: bar-natan-khovanov-2002 p.2 -/
noncomputable def numNeg : ℕ :=
  (D.crossingFinset.filter fun z => D.HasSign z (-1)).card

/-! ### Isotopies of diagrams -/

/-- `D` and `E` differ by a planar isotopy.  This is a continuous family of homeomorphisms of
space which starts at the identity and at all times sends vertical lines to vertical lines,
keeping the upward direction; the final homeomorphism maps the components of `D` bijectively to
those of `E` and preserves their orientations.

See more: bar-natan-khovanov-2002 p.2
See more: cdm-vassiliev-book p.21 -/
def Isotopic (E : PlaneDiagram) :
    Prop := ∃ H : unitInterval → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ),
    Continuous (fun w : unitInterval × ((ℝ × ℝ) × ℝ) => H w.1 w.2) ∧
    H 0 = Homeomorph.refl _ ∧
    (∀ r y z, ((H r y).1 = (H r z).1 ↔ y.1 = z.1) ∧
      (y.1 = z.1 → y.2 < z.2 → (H r y).2 < (H r z).2)) ∧
    ∃ e : Fin D.n ≃ Fin E.n, ∀ c, ∃ θ : ℝ ≃ₜ ℝ,
      StrictMono θ ∧ (∀ t, θ (t + 1) = θ t + 1) ∧
      ∀ t, H 1 (D.toFun c t) = E.toFun (e c) (θ t)

/-- The links of `D` and `E` are isotopic by a motion supported over `B`.  The motion is a
continuous family of homeomorphisms of space starting at the identity, all of them fixing every
point that does not lie over the interior of `B`, and the last one maps the oriented link of `D`
to that of `E`.  Since vertical lines may be bent, the crossings over `B` can change.

See more: standard notion (ambient isotopy of links supported in a given region) -/
def IsotopicIn (B : Set (ℝ × ℝ)) (E : PlaneDiagram) :
    Prop := ∃ H : unitInterval → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ),
    Continuous (fun w : unitInterval × ((ℝ × ℝ) × ℝ) => H w.1 w.2) ∧
    H 0 = Homeomorph.refl _ ∧
    (∀ r z, z.1 ∉ interior B → H r z = z) ∧
    ∃ e : Fin D.n ≃ Fin E.n, ∀ c, ∃ θ : ℝ ≃ₜ ℝ,
      StrictMono θ ∧ (∀ t, θ (t + 1) = θ t + 1) ∧
      ∀ t, H 1 (D.toFun c t) = E.toFun (e c) (θ t)

/-! ### Curls, tangencies and triangles -/

/-- Passing from `D` to `E` adds a curl of sign `δ` inside the closed disc `B`.  Before the move
the part of the drawing in `B` is one simple arc joining two boundary points; afterwards it is
connected and has exactly one crossing, whose sign is `δ`.  The two links are related by an
isotopy supported over `B`.

See more: khovanov-functor-valued-tangles p.29
See more: cdm-vassiliev-book p.21
Convention: the relation is directed, from the diagram without the curl to the one with it; taking the curl away is the converse relation, and `ReidemeisterMove` has both. -/
def IsCurlMove (δ : SignType) (B : Set (ℝ × ℝ))
    (E : PlaneDiagram) : Prop :=
  CurveDiagram.IsClosedDisc (ℝ × ℝ) B ∧
    D.IsotopicIn B E ∧
    D.crossings ∩ B = ∅ ∧ (D.image ∩ frontier B).ncard = 2 ∧
    IsConnected (D.image ∩ B) ∧
    IsConnected (E.image ∩ B) ∧
    ∃ z, E.crossings ∩ B = {z} ∧ E.HasSign z δ ∧
      ∃ (i : Fin D.n) (u v : ℝ),
        D.image ∩ B = (fun s => (D.toFun i s).1) '' Icc u v ∧
        u < v ∧
        InjOn (fun s => (D.toFun i s).1) (Icc u v) ∧
        (∀ s ∈ Ioo u v, (D.toFun i s).1 ∈ interior B) ∧
        D.image ∩ frontier B = {(D.toFun i u).1, (D.toFun i v).1}

/-- Between the times `u` and `v`, which are less than one period apart, the component `i` runs
through `B` along a simple arc whose two ends, and no other points, are on the boundary. -/
def IsArcIn (B : Set (ℝ × ℝ)) (i : Fin D.n) (u v : ℝ) :
    Prop := u < v ∧ v < u + 1 ∧
    (D.toFun i u).1 ∈ frontier B ∧ (D.toFun i v).1 ∈ frontier B ∧
    (∀ s ∈ Ioo u v, (D.toFun i s).1 ∈ interior B) ∧
    InjOn (fun s => (D.toFun i s).1) (Icc u v)

/-- The drawing inside `B` is the union of `m` given arcs stacked by index: at each double point
in `B` some arc of the list passes over one of smaller index.  The arcs are not assumed to be
different from each other, though the notion is meant for lists where they are, such as the three
sides of a triangle. -/
def HasLayersIn (B : Set (ℝ × ℝ)) {m : ℕ}
    (e : Fin m → Fin D.n) (u v : Fin m → ℝ) : Prop :=
  (∀ i, D.IsArcIn B (e i) (u i) (v i)) ∧
    D.image ∩ B = ⋃ i, (fun s => (D.toFun (e i) s).1) '' Icc (u i) (v i) ∧
    ∀ z ∈ D.crossings ∩ B, ∃ i j, j < i ∧ ∃ s ∈ Icc (u i) (v i), ∃ t ∈ Icc (u j) (v j),
      D.IsCrossing z (e i) s (e j) t

/-- Passing from `D` to `E` is a tangency move inside the closed disc `B`.  At first the drawing
in `B` consists of two arcs that do not meet; at the end it is connected and has two double
points.  The links are related by an isotopy supported over `B`.

See more: khovanov-functor-valued-tangles p.40
See more: khovanov-functor-valued-tangles p.29
Convention: the relation is directed, from the diagram with the disjoint arcs to the one with two more crossings; the way back is the converse relation, and `ReidemeisterMove` has both. -/
def IsTangencyMove (B : Set (ℝ × ℝ)) (E : PlaneDiagram) :
    Prop := CurveDiagram.IsClosedDisc (ℝ × ℝ) B ∧
    D.IsotopicIn B E ∧
    D.crossings ∩ B = ∅ ∧ (D.image ∩ frontier B).ncard = 4 ∧
    CurveDiagram.ncomp (D.image ∩ B) = 2 ∧
    (E.crossings ∩ B).ncard = 2 ∧
    IsConnected (E.image ∩ B) ∧
    ∃ (e : Fin 2 → Fin D.n) (u v : Fin 2 → ℝ),
      D.image ∩ B = ⋃ i, (fun s => (D.toFun (e i) s).1) '' Icc (u i) (v i) ∧
      (∀ i, u i < v i ∧
        InjOn (fun s => (D.toFun (e i) s).1) (Icc (u i) (v i)) ∧
        ∀ s ∈ Ioo (u i) (v i), (D.toFun (e i) s).1 ∈ interior B) ∧
      Disjoint ((fun s => (D.toFun (e 0) s).1) '' Icc (u 0) (v 0))
        ((fun s => (D.toFun (e 1) s).1) '' Icc (u 1) (v 1)) ∧
      D.image ∩ frontier B = ⋃ i, {(D.toFun (e i) (u i)).1, (D.toFun (e i) (v i)).1}

/-- Inside `B` the drawing looks like a triangle with its sides prolonged to the boundary: it is
made of three arcs, any two of which have exactly one common point, so that there are three
double points in `B` and six points on its boundary. -/
def IsTriangleIn (B : Set (ℝ × ℝ)) :
    Prop := ∃ (e : Fin 3 → Fin D.n) (u v : Fin 3 → ℝ),
    D.image ∩ B = ⋃ i, (fun s => (D.toFun (e i) s).1) '' Icc (u i) (v i) ∧
    (D.crossings ∩ B).ncard = 3 ∧
    (D.image ∩ frontier B).ncard = 6 ∧
    (∀ i, u i < v i ∧
      InjOn (fun s => (D.toFun (e i) s).1) (Icc (u i) (v i)) ∧
      ∀ s ∈ Ioo (u i) (v i), (D.toFun (e i) s).1 ∈ interior B) ∧
    (∀ i j, i ≠ j →
      Disjoint (D.toFun (e i) '' Icc (u i) (v i)) (D.toFun (e j) '' Icc (u j) (v j))) ∧
    D.image ∩ frontier B = ⋃ i, {(D.toFun (e i) (u i)).1, (D.toFun (e i) (v i)).1} ∧
    ∃ z : Fin 3 → ℝ × ℝ, D.crossings ∩ B = range z ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        (fun s => (D.toFun (e i) s).1) '' Icc (u i) (v i) ∩
          (fun s => (D.toFun (e j) s).1) '' Icc (u j) (v j) = {z k}

/-- `D` and `E` are related by a triangle move inside the closed disc `B`.  Each drawing is a
triangle there, formed by three arcs lying in layers, and corresponding arcs have the same end
points.  An isotopy supported over `B` relates the links, and along every arc the crossings with
the two others come in reversed order after the move.

See more: khovanov-functor-valued-tangles p.29
See more: cdm-vassiliev-book p.21 -/
def IsTriangleMove (B : Set (ℝ × ℝ)) (E : PlaneDiagram) :
    Prop := CurveDiagram.IsClosedDisc (ℝ × ℝ) B ∧
    (D.IsotopicIn B E ∨ E.IsotopicIn B D) ∧
    D.IsTriangleIn B ∧ E.IsTriangleIn B ∧
    ∃ e u v e' u' v', D.HasLayersIn B (m := 3) e u v ∧
      E.HasLayersIn B (m := 3) e' u' v' ∧ ∀ i,
        (D.toFun (e i) (u i)).1 = (E.toFun (e' i) (u' i)).1 ∧
        (D.toFun (e i) (v i)).1 = (E.toFun (e' i) (v' i)).1 ∧
        ∀ j k, i ≠ j → i ≠ k → j ≠ k →
          ∀ s ∈ Icc (u i) (v i), ∀ t ∈ Icc (u i) (v i),
          ∀ s' ∈ Icc (u' i) (v' i), ∀ t' ∈ Icc (u' i) (v' i),
          (D.toFun (e i) s).1 ∈ (fun r => (D.toFun (e j) r).1) '' Icc (u j) (v j) →
          (D.toFun (e i) t).1 ∈ (fun r => (D.toFun (e k) r).1) '' Icc (u k) (v k) →
          (E.toFun (e' i) s').1 ∈ (fun r => (E.toFun (e' j) r).1) '' Icc (u' j) (v' j) →
          (E.toFun (e' i) t').1 ∈ (fun r => (E.toFun (e' k) r).1) '' Icc (u' k) (v' k) →
          (s < t ↔ t' < s')

/-- `D` and `E` are related by a single Reidemeister move.  In some disc one of the following
happens: a curl, positive or negative, appears or disappears; a tangency move is performed
forwards or backwards; or a triangle move is performed.  Only closed diagrams are treated here,
which are the tangles with no end points; `TangleB.IsReidemeisterMove` is the notion for diagrams
of tangles that do have end points.

See more: cdm-vassiliev-book p.21
See more: khovanov-functor-valued-tangles p.29
Convention: diagrams of links, tangles with `m = n = 0`; that one arc of a tangency move is over at both its crossings is no separate clause, being forced by the isotopy inside the cylinder over the disc, as two alternating arcs ending on the rim are linked; isotopy of the plane is `Isotopic`, not a move. -/
def ReidemeisterMove (E : PlaneDiagram) :
    Prop := ∃ B, D.IsCurlMove 1 B E ∨ E.IsCurlMove 1 B D ∨
    D.IsCurlMove (-1) B E ∨ E.IsCurlMove (-1) B D ∨
    D.IsTangencyMove B E ∨ E.IsTangencyMove B D ∨
    D.IsTriangleMove B E

/-! ### Smoothing the crossings -/

/-- How a leg of a crossing exits a disc: start on the component `c` at time `a` and let the
parameter run in the direction `ε`; the curve stays over the interior of `B` until it leaves it
for the first time, and at that moment it lies above `z`.

See more: standard notion (first exit point of a curve from a region) -/
def LegExit (B : Set (ℝ × ℝ)) (c : Fin D.n)
    (a : ℝ) (ε : SignType) (z : ℝ × ℝ) :
    Prop := ∃ r > 0, (D.toFun c (a + ε * r)).1 = z ∧ z ∉ interior B ∧
    ∀ s ∈ Ioo 0 r, (D.toFun c (a + ε * s)).1 ∈ interior B

/-- The set `S` looks in the disc `B` around the crossing `z` like the smoothing `k`, where `false`
stands for the 0-smoothing and `true` for the 1-smoothing.  That is, `S` consists there of two arcs
without common points, and each of them connects an end of the over branch with an end of the under
branch; which ends go together is determined by `k` and by the sign of the crossing. -/
def IsSmoothingAt (z : ℝ × ℝ) (k : Bool)
    (B S : Set (ℝ × ℝ)) :
    Prop := CurveDiagram.IsClosedDisc (ℝ × ℝ) B ∧
    z ∈ interior B ∧
    D.crossings ∩ B = {z} ∧
    (D.image ∩ frontier B).ncard = 4 ∧
    CurveDiagram.ncomp ((D.image ∩ B) \ {z}) = 4 ∧
    ∃ i u j v, D.IsCrossing z i u j v ∧
      ∃ (over under : SignType → ℝ × ℝ) (arc : ∀ e, Path (over e) (under e)),
        (∀ e ∈ ({1, -1} : Set SignType),
          D.LegExit B i u e (over e) ∧
          D.LegExit B j v ((if k then 1 else -1) * D.crossingSign i u j v * e) (under e) ∧
          Function.Injective (arc e)) ∧
        Disjoint (range (arc 1)) (range (arc (-1))) ∧
        S ∩ B = range (arc 1) ∪ range (arc (-1)) ∧
        ∃ u₀ u₁ v₀ v₁ : ℝ, u ∈ Ioo u₀ u₁ ∧ v ∈ Ioo v₀ v₁ ∧
          D.image ∩ B =
            (fun s => (D.toFun i s).1) '' Icc u₀ u₁ ∪ (fun s => (D.toFun j s).1) '' Icc v₀ v₁ ∧
          InjOn (fun s => (D.toFun i s).1) (Icc u₀ u₁) ∧
          InjOn (fun s => (D.toFun j s).1) (Icc v₀ v₁) ∧
          (∀ s ∈ Ioo u₀ u₁, (D.toFun i s).1 ∈ interior B) ∧
          (∀ s ∈ Ioo v₀ v₁, (D.toFun j s).1 ∈ interior B) ∧
          (fun s => (D.toFun i s).1) '' Icc u₀ u₁ ∩
            (fun s => (D.toFun j s).1) '' Icc v₀ v₁ = {z} ∧
          D.image ∩ frontier B =
            {(D.toFun i u₀).1, (D.toFun i u₁).1, (D.toFun j v₀).1, (D.toFun j v₁).1}

open Classical in
/-- `S` is a complete smoothing of `D`, with the 1-smoothing at the crossings belonging to `A` and
the 0-smoothing at all others.  Around the crossings there are pairwise disjoint discs; `S` agrees
with the picture of `D` outside them and is the prescribed smoothing inside each one.

See more: bar-natan-khovanov-2002 p.3
See more: khovanov-functor-valued-tangles p.29
See more: khovanov-functor-valued-tangles p.33
Convention: the 0-smoothing is the A-smoothing, swept out by turning the upper branch counterclockwise onto the lower one; resolutions are taken of diagrams of closed links. -/
def IsResolution (A : Finset (ℝ × ℝ))
    (S : Set (ℝ × ℝ)) :
    Prop := ↑A ⊆ D.crossings ∧
    ∃ disc : ℝ × ℝ → Set (ℝ × ℝ),
      D.crossings.PairwiseDisjoint disc ∧
      S \ ⋃ y ∈ D.crossings, interior (disc y) =
        D.image \ ⋃ y ∈ D.crossings, interior (disc y) ∧
      ∀ y ∈ D.crossings, D.IsSmoothingAt y (decide (y ∈ A)) (disc y) S

/-- How many circles make up the resolution of `D` that belongs to `A`.

See more: bar-natan-khovanov-2002 p.3
Convention: one resolution is chosen; all resolutions along one set of crossings have equally many components. Outside the vertices of the cube, that is when `L` has a point that is no crossing of `D`, there is no resolution and the value is an unspecified default; `bracket` takes only sets of crossings. -/
noncomputable def numCircles (A : Finset (ℝ × ℝ)) :
    ℕ := CurveDiagram.ncomp <| Classical.epsilon <| D.IsResolution A

/-- The sum over all states of `D`.  Writing `q` for the variable `T`, the contribution of a state
is `(-q)^r (q + q⁻¹)^k` when it has `r` 1-smoothings and consists of `k` circles. -/
noncomputable def bracket :
    ℤ[T;T⁻¹] := ∑ A ∈ D.crossingFinset.powerset,
    (-T 1) ^ A.card * (T 1 + T (-1)) ^ D.numCircles A

end PlaneDiagram

/-- The normalizing factor of the state sum, `(-1)^(n₋) q^(n₊ - 2 n₋)`, as a function of the
numbers `a = n₊` and `b = n₋` of right-handed and left-handed crossings. -/
noncomputable def jonesFactor (a b : ℕ) :
    ℤ[T;T⁻¹] := (-1) ^ b * T ((a : ℤ) - 2 * b)

/-- The Jones polynomial of a diagram in its unnormalized form, with `q = T`: one multiplies the
state sum by `(-1)^(n₋) q^(n₊ - 2 n₋)`.  A circle drawn without crossings has the value `q + q⁻¹`.

See more: bar-natan-khovanov-2002 p.2
See more: bar-natan-khovanov-2002 p.3 -/
noncomputable def PlaneDiagram.unnormalizedJones
    (E : PlaneDiagram) :
    ℤ[T;T⁻¹] := jonesFactor E.numPos E.numNeg * E.bracket

end Khovanov
