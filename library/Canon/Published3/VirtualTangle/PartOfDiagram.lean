/-
Tangle diagrams as parts of link diagrams.
-/
import Canon.Diagram.Plane
import Canon.Published3.VirtualTangle.Oriented

/-!
# The part of a link diagram in a disc

A tangle is a part of a link diagram, cut out by a disc whose boundary meets the diagram
transversally and away from the crossings.  Here the link diagram is a picture, made of closed
curves in the plane, the disc is round, and the tangle diagram is the combinatorial record of the
part.

## Main definitions

* `Published3.OrientedVirtualTangleDiagram.IsPartOf T D x r b`: the tangle diagram `T` is the part
  of the plane diagram `D` in the disc with centre `x` and radius `r`, whose ends are numbered from
  the angle `b` on.
-/

open BarNatan Diagram

namespace Published3.OrientedVirtualTangleDiagram

variable {k n : ℕ}

/-- The functions `comp` and `par` place the tangle diagram `T` on the plane diagram `D`, inside the
disc with centre `x` and radius `r`.  The marked points of `T`, which are its ends and the darts of
its crossings, sit on the curves of `D`: the marked point `y` at the parameter `par y` of the
component `comp y`.

See more: bar-natan-tangles-cobordisms p.9
See more: przytycki-search-different-links p.3
Convention: the disc is round and its ends are numbered counterclockwise from the point at the angle `b`, which is not on the curves; the link diagram is directed. -/
structure IsPlacement (T : OrientedVirtualTangleDiagram k) (D : PlaneDiagram n)
    (x : EuclideanSpace ℝ (Fin 2)) (r b : ℝ)
    (comp : ArcEnd (Fin T.numCrossings) (fun _ => 4) k → Fin n)
    (par : ArcEnd (Fin T.numCrossings) (fun _ => 4) k → ℝ) : Prop where
  /-- The ends lie on the boundary of the disc, counterclockwise from the angle `b` on. -/
  ends : ∃ θ : Fin k → ℝ, StrictMono θ ∧ ∀ q, θ q ∈ Set.Ioo b (b + 2 * Real.pi) ∧
    D (comp (Sum.inl q)) (par (Sum.inl q)) = x + r • !₂[Real.cos (θ q), Real.sin (θ q)]
  /-- Every point of `D` on the boundary of the disc is an end. -/
  boundary : ∀ i t, dist (D i t) x = r → ∃ q, SameParam (comp (Sum.inl q)) i (par (Sum.inl q)) t
  /-- The curves run into the disc at the ends where the strands of `T` come in. -/
  enter : ∀ q, T.start (Sum.inl q) = true →
    inner ℝ (deriv (D (comp (Sum.inl q))) (par (Sum.inl q)))
      (D (comp (Sum.inl q)) (par (Sum.inl q)) - x) < 0
  /-- The curves run out of the disc at the ends where the strands of `T` go out. -/
  leave : ∀ q, T.start (Sum.inl q) = false →
    0 < inner ℝ (deriv (D (comp (Sum.inl q))) (par (Sum.inl q)))
      (D (comp (Sum.inl q)) (par (Sum.inl q)) - x)
  /-- The two darts of a strand through a crossing sit at one point of the curves. -/
  opposite : ∀ c p, comp (Sum.inr ⟨c, p + 2⟩) = comp (Sum.inr ⟨c, p⟩) ∧
    par (Sum.inr ⟨c, p + 2⟩) = par (Sum.inr ⟨c, p⟩)
  /-- The two strands through a crossing of `T` are the two branches through a crossing of `D`. -/
  double : ∀ c, D (comp (Sum.inr ⟨c, 0⟩)) (par (Sum.inr ⟨c, 0⟩)) =
      D (comp (Sum.inr ⟨c, 1⟩)) (par (Sum.inr ⟨c, 1⟩)) ∧
    ¬ SameParam (comp (Sum.inr ⟨c, 0⟩)) (comp (Sum.inr ⟨c, 1⟩)) (par (Sum.inr ⟨c, 0⟩))
      (par (Sum.inr ⟨c, 1⟩))
  /-- The same strand passes over. -/
  over : ∀ c, T.oddOver c = true ↔ D.IsOver (comp (Sum.inr ⟨c, 1⟩)) (par (Sum.inr ⟨c, 1⟩))
  /-- The darts of a crossing leave it counterclockwise in their order: the velocities of the
  strands through the darts `0` and `1` form a positive pair if and only if both strands leave, or
  both arrive, along these darts. -/
  turn : ∀ c, T.start (Sum.inr ⟨c, 0⟩) = T.start (Sum.inr ⟨c, 1⟩) ↔
    0 < planeDet (deriv (D (comp (Sum.inr ⟨c, 0⟩))) (par (Sum.inr ⟨c, 0⟩)))
      (deriv (D (comp (Sum.inr ⟨c, 1⟩))) (par (Sum.inr ⟨c, 1⟩)))
  /-- The crossings of `T` are the crossings of `D` in the disc. -/
  crossings : Set.BijOn (fun c => D (comp (Sum.inr ⟨c, 0⟩)) (par (Sum.inr ⟨c, 0⟩))) Set.univ
    (D.crossings ∩ Metric.ball x r)
  /-- From a marked point where a strand starts, the curve runs inside the disc, without a crossing,
  to the other end of the arc. -/
  arc : ∀ y, T.start y = true → ∃ δ > 0,
    SameParam (comp (T.arcs.pair y)) (comp y) (par (T.arcs.pair y)) (par y + δ) ∧
      ∀ s ∈ Set.Ioo 0 δ, D (comp y) (par y + s) ∈ Metric.ball x r \ D.crossings
  /-- The closed curves of `T` without crossings are those of `D` in the disc. -/
  loops : T.arcs.loops = Nat.card {i : Fin n // ∀ t, D i t ∈ Metric.ball x r \ D.crossings}

/-- The tangle diagram `T` is **the part of the plane diagram `D` in a round disc**, the disc with
centre `x` and radius `r`.  The boundary of the disc meets the curves of `D` transversally and away
from the crossings, at the ends of `T`.  The crossings of `T` are those of `D` inside the disc, with
the same strand on top and with their darts in counterclockwise order.  The strands have the
directions of the curves, two marked points of `T` are joined by an arc when a curve runs from one
to the other inside the disc without a crossing, and as many closed curves without crossings belong
to `T` as lie in the disc.

See more: bar-natan-tangles-cobordisms p.9
See more: przytycki-search-different-links p.3
Convention: the disc is round and its ends are numbered counterclockwise from the point at the angle `b`, which is not on the curves; the link diagram is directed; `T` is determined up to the numbering of its crossings and of their darts. -/
def IsPartOf (T : OrientedVirtualTangleDiagram k) (D : PlaneDiagram n)
    (x : EuclideanSpace ℝ (Fin 2)) (r b : ℝ) : Prop :=
  0 < r ∧ ∃ comp par, T.IsPlacement D x r b comp par

end Published3.OrientedVirtualTangleDiagram
