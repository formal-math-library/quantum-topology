import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# The double of a complementary region of a track in a surface

Let `τ` be a closed subset of a surface `S` which is a union of `C¹` arcs that meet only
tangentially, and let `R` be a component of its complement.  A point `x` of `τ` has two smooth
sides, namely the two sides of the common tangent line.  The double of `R` is made of two copies
of `R` and of those smooth sides that face into `R`, each such side being shared by the two
copies.  The cusps between tangent arcs are not smooth sides, so they become punctures.

A smooth side is described by a vector `v` that crosses the tangent line: it is the side into
which the short segments `x + t v`, `t > 0`, of the chart at `x` point.
-/

open Filter Set Topology

universe u

namespace Surface.TrackDouble

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The point `x + t v` of the chart at `x`, for `p = (x, v)`. -/
noncomputable def ray (p : S × EuclideanSpace ℝ (Fin 2)) (t : ℝ) : S :=
  (chartAt (EuclideanSpace ℝ (Fin 2)) p.1).symm
    (chartAt (EuclideanSpace ℝ (Fin 2)) p.1 p.1 + t • p.2)

/-- The vector `v` at `x` crosses `τ`: all short segments through `x` in directions close to `v`
or to `-v` meet `τ` at most at `x`.  At a point where finitely many `C¹` arcs of `τ` leave
tangentially to one line, in both directions, these are the vectors outside that line. -/
def IsTransverse (τ : Set S) (x : S) (v : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ ε > (0 : ℝ), ∀ t : ℝ, t ≠ 0 → |t| < ε → ∀ w, dist w v < ε → ray (x, w) t ∉ τ

/-- The segments of `p = (x, v)` start inside the set `C`. -/
def StartsIn (p : S × EuclideanSpace ℝ (Fin 2)) (C : Set S) : Prop :=
  ∀ᶠ t in 𝓝[>] 0, ray p t ∈ C

/-- The points of `R` cut open along the smooth sides of `τ`, with a direction at each: a pair
`(x, v)` whose segments start inside `R`, where `x` lies in `R`, or `x` lies on `τ` and `v`
crosses `τ` there. -/
def CutPoint (τ R : Set S) : Type u :=
  {p : S × EuclideanSpace ℝ (Fin 2) //
    StartsIn p R ∧ (p.1 ∈ R ∨ p.1 ∈ τ ∧ IsTransverse τ p.1 p.2)}

variable {τ R : Set S}

/-- Two pairs give the same point of the cut open region: they have the same foot `x` and, in
every open set around `x`, their segments start in the same component of its intersection with
`R`. -/
def SameSide (p q : CutPoint τ R) : Prop :=
  p.1.1 = q.1.1 ∧ ∀ W : Set S, IsOpen W → p.1.1 ∈ W →
    ∃ y, StartsIn p.1 (connectedComponentIn (W ∩ R) y) ∧
      StartsIn q.1 (connectedComponentIn (W ∩ R) y)

/-- The topology of the cut open region: the points near a given one have their feet in a given
open set `W` and their segments in a given component of `W ∩ R`. -/
instance : TopologicalSpace (CutPoint τ R) :=
  .generateFrom {N | ∃ (W : Set S) (y : S), IsOpen W ∧
    N = {p | p.1.1 ∈ W ∧ StartsIn p.1 (connectedComponentIn (W ∩ R) y)}}

variable (τ R) in
/-- The double of `R`: two copies of the cut open region, glued along the smooth sides on `τ`. -/
abbrev Double : Type u :=
  Quot fun p q : CutPoint τ R × Bool => SameSide p.1 q.1 ∧ (p.2 = q.2 ∨ p.1.1.1 ∈ τ)

end Surface.TrackDouble
