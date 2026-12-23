/-
The integral over a face of the configurations of points on a moving knot and in space.
-/
import Canon.Published3.Jacobi.KnotFace
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The integral over a face

While a knot moves, the configuration space integral of a graph changes.  By Stokes' theorem the
change is the sum, over the faces of the compactified configuration space, of the integrals of the
same form over the product of the face with the interval of times.

The points of a face are given by coordinates up to dilations of the screen.  Here the dilations
serve to keep the time: coordinates whose part in the screen has the norm `exp (-τ)` stand for a
point of the face at the time `τ`.  So the product of the face with an interval is a set of
coordinates, and these orient it as a part of the boundary of the configurations.

## Main definitions

* `Published3.edgeVectorForm D x c`: the form `∧_e φ_e^* ω` when the edges have the directions `x`.
* `Published3.KnotFace.edgeVector F γ c v w`: the vector between two vertices, seen on the face.
* `Published3.KnotFace.track F D γ a b`: the product of the face with the interval from `a` to `b`.
* `Published3.KnotFace.variation F D γ a b`: the integral over it.
-/

noncomputable section

namespace Published3

open Filter Jacobi Jacobi.Diagram MeasureTheory Topology

variable {t s : ℕ}

/-- The basis of the space of the coordinates of configurations, named by the half-edges: a leg
stands for its parameter on the knot, the slot `(v, i)` for the `i`-th coordinate of the vertex. -/
def coordinateBasis : HalfEdge (Fin t) (Fin s) → (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3)) :=
  Sum.elim (fun a => (0, Pi.single a.1 (EuclideanSpace.single a.2 1))) fun l => (Pi.single l 1, 0)

/-- The form `∧_e φ_e^* ω` of a graph `D` when its edges have the directions of given vectors:
`ω` is the rotation-invariant area form of total mass one on the sphere, and at the coordinates `c`
the edge with the tail `h` has the direction `φ_e` of `x h c`.  The value is taken on the basis of
the coordinates, listed edge by edge, each tail before its head.

See more: thurston-integral-expressions-vassiliev p.26; poirier-configuration-space-integral p.3
Convention: only the vectors of the tails `Jacobi.Diagram.edgeTails` matter; where such a vector is zero the value is zero. -/
def edgeVectorForm (D : Diagram (Fin t) (Fin s))
    (x : HalfEdge (Fin t) (Fin s) → (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3)) →
      EuclideanSpace ℝ (Fin 3))
    (c : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) : ℝ :=
  ((2 : ℝ) ^ D.edgeTails.card)⁻¹ * ∑ σ : Equiv.Perm (HalfEdge (Fin t) (Fin s)),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ h ∈ D.edgeTails, Manifold.solidAngleForm (x h c)
      ![lineDeriv ℝ (x h) c (coordinateBasis (σ h)),
        lineDeriv ℝ (x h) c (coordinateBasis (σ (D.pair h)))]

namespace KnotFace

/-- The vector from the vertex `v` to the vertex `w`, **seen on the face**: if both collide, it is
the difference of their vectors in the screen, otherwise that of the limits of their points.

See more: thurston-integral-expressions-vassiliev p.26; poirier-configuration-space-integral p.11 -/
def edgeVector (F : KnotFace t s) (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (c : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) (v w : Fin t ⊕ Fin s) :
    EuclideanSpace ℝ (Fin 3) :=
  if v ∈ F.colliding ∧ w ∈ F.colliding then F.screen γ c w - F.screen γ c v
  else F.collapsed γ c w - F.collapsed γ c v

/-- The time for which the coordinates `c` stand: `-log` of the norm of their part in the screen,
the coordinates of the colliding vertices other than the anchor. -/
def time (F : KnotFace t s) (c : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) : ℝ :=
  -Real.log (Real.sqrt (∑ v ∈ F.colliding.erase F.anchor,
    Sum.elim (fun i => ‖c.2 i‖ ^ 2) (fun l => c.1 l ^ 2) v))

/-- A configuration near the point of the face with the coordinates `c`: the colliding vertices are
moved away from the anchor by `ε` times their coordinates. -/
def expand (F : KnotFace t s) (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (c : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) (ε : ℝ) :
    (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3)) :=
  (fun l => if Sum.inr l ∈ F.colliding ∧ Sum.inr l ≠ F.anchor then
      F.anchorParameter c + ε * c.1 l else c.1 l,
    fun v => if Sum.inl v ∈ F.colliding ∧ Sum.inl v ≠ F.anchor then
      knotPosition γ c F.anchor + ε • c.2 v else c.2 v)

/-- The product of the open face with the interval of the times from `a` to `b`, for a graph `D` and
a moving knot `γ`, by coordinates.  The nearby configurations have the legs of `D` in their cyclic
order on the knot. -/
def track (F : KnotFace t s) (D : Diagram (Fin t) (Fin s))
    (γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (a b : ℝ) :
    Set ((Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) :=
  {c | F.time c ∈ Set.Icc a b ∧ c ∈ F.domain (γ (F.time c)) ∧
    ∀ᶠ ε in 𝓝[>] 0, F.expand (γ (F.time c)) c ε ∈ D.knotConfigurationDomain (γ (F.time c))}

/-- The **integral over a face**, its contribution to the change of the configuration space integral
of a graph `D` while the knot moves as `γ τ` from the time `a` to the time `b`: the integral of
`∧_e φ_e^* ω` over the product of the interval with the face.  On the face the direction `φ_e` of an
edge whose ends collide is that of its vector in the screen.

See more: thurston-integral-expressions-vassiliev p.26
Convention: the curves `γ τ` have period `2π`; the face is oriented as a part of the boundary, after the time, so that the contributions add up to the integral at `b` minus that at `a`; it is read as zero where it does not converge absolutely. -/
def variation (F : KnotFace t s) (D : Diagram (Fin t) (Fin s))
    (γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (a b : ℝ) : ℝ :=
  ∫ c in F.track D γ a b, edgeVectorForm D
    (fun h c => F.edgeVector (γ (F.time c)) c (vertexOf h) (vertexOf (D.pair h))) c

end KnotFace

end Published3

end
