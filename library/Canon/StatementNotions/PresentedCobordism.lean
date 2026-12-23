/-
The 3-dimensional relative cobordism that a Kirby tangle presents.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Presents
import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery
import Canon.Lemmas.Topology.GluedSpace
import Canon.StatementNotions.DrawnTangle
import Canon.StatementNotions.ErasedDots

/-!
# The cobordism presented by a Kirby tangle

A Kirby tangle from `2 s` to `2 t` ends with one arc on each pair of ends represents a 4-dimensional
relative 2-handlebody: a collar of the 3-dimensional handlebody `M_{s,t}` with handles attached to
its front.  The front boundary of that is a cobordism from `F_s` to `F_t`, which the tangle presents.

## Main definitions

* `StatementNotions.baseHandlebody s t`: the 3-dimensional handlebody `M_{s,t}`.
* `StatementNotions.RelativeHandlebody τ`: a collar with 2-handles attached along the solid tori `τ`.
* `StatementNotions.RelativeHandlebody.frontBoundary τ`: its front boundary.
* `StatementNotions.PresentsCobordism D x`: the diagram `D` presents the class `x` of cobordisms.
-/

open CategoryTheory TangleB FiniteTypeFoundations Kirby Metric
open scoped unitInterval Real

noncomputable section

namespace StatementNotions

/-- Reflection in the horizontal plane through the origin. -/
def mirrored (q : Space) : Space :=
  !₂[q 0, q 1, -q 2]

/-- The 3-dimensional handlebody `M_{s,t}`: the cube `[-1, 1]³` with the `t` handles of the
handlebody of genus `t` on its top face and, upside down, the `s` handles of that of genus `s` on
its bottom face. -/
def baseHandlebody (s t : ℕ) : Set Space :=
  (fun q => q + vertical) '' standardHandlebody t ∪
    (fun q => mirrored q - vertical) '' standardHandlebody s

section Handles

variable {M ι : Type}

/-- The 4-dimensional relative 2-handlebody built on the 3-manifold `M` with the attaching maps `τ`:
the collar `M × [0, 1]` with 2-handles `D² × D²`, the point `(a, b)` of the handle `i`, for `|a| = 1`,
being glued to the point `τ (i, a, b)` of the front `M × 1` of the collar. -/
abbrev RelativeHandlebody (τ : ι × Circle × closedBall (0 : ℂ) 1 → M) : Type :=
  GluedSpace (fun p => ((τ p, 1) : M × I)) fun p =>
    ((p.1, ⟨p.2.1, mem_closedBall_zero_iff.2 p.2.1.norm_coe.le⟩, p.2.2) :
      ι × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1)

namespace RelativeHandlebody

variable (τ : ι × Circle × closedBall (0 : ℂ) 1 → M)

/-- The point `(q, 1)` of the front of the collar. -/
def front (q : M) : RelativeHandlebody τ :=
  GluedSpace.inl _ _ (q, 1)

/-- The front boundary: the part of the front `M × 1` of the collar that no handle covers, and the
free parts `D² × ∂D²` of the handles. -/
def frontBoundary : Set (RelativeHandlebody τ) :=
  front τ '' {q | ∀ i a b, τ (i, a, b) = q → ‖(b : ℂ)‖ = 1} ∪
    GluedSpace.inr _ _ '' {p | ‖(p.2.2 : ℂ)‖ = 1}

end RelativeHandlebody

end Handles

variable {s t : ℕ}

/-- The point of the solid handle `i` of the handlebody of genus `n` with the parameter `x` along the
handle, from the right foot to the left one, and the disc coordinate `w`. -/
def solidHandlePoint {n : ℕ} (i : Fin n) (x : ℝ) (w : ℂ) : Space :=
  handlePoint i ((1 / 4 + w.im / 12) * Real.cos (π * x)) (-(w.re / 12))
    ((1 / 4 + w.im / 12) * Real.sin (π * x))

/-- The point with the disc coordinate `w` of the handle of `M_{s,t}` on which the arc `a` ends, over
the point of the arc with the parameter `u`: like the arc, the handle is run from its beginning to its
end. -/
def overArc : ArcIndex t s → ℝ → ℂ → Space
  | .inl i, u, w => solidHandlePoint i (1 - u) w + vertical
  | .inr i, u, w => mirrored (solidHandlePoint i u w) - vertical

/-- The solid tori `τ` in `M_{s,t}` are tubes round the closed components of the framed tangle `S`
and round its arcs, each of which is closed by running back over the handle on which it ends; these
have half the width of the handle and lie inside it. -/
def AreAttachingMaps {k : ℕ} (S : FramedTangleB (t + s) k)
    (τ : (ArcIndex t s ⊕ Fin k) × Circle × closedBall (0 : ℂ) 1 → baseHandlebody s t) : Prop :=
  ∃ (K : ArcIndex t s → ℝ × ℂ → Space) (J : Fin k → ℝ × ℂ → Space), AreTubesOf S K J ∧
    (∀ j (u : ℝ) w, (τ (.inr j, Circle.exp (2 * π * u), w) : Space) = J j (u, w)) ∧
    ∀ a (u : I) w, (τ (.inl a, Circle.exp (π * u), w) : Space) = K a (u, w / 2) ∧
      (τ (.inl a, Circle.exp (-(π * u)), w) : Space) = overArc a u (w / 2)

/-- The cobordism `M` is the front boundary of the relative 2-handlebody with the attaching maps `τ`:
they are homeomorphic so that the boundary of `M` goes to that of `M_{s,t}`, the surface `F_t` to the
top and `F_s` to the bottom. -/
def IsFrontBoundaryOf {ι : Type} [TopologicalSpace ι]
    (τ : ι × Circle × closedBall (0 : ℂ) 1 → baseHandlebody s t) (M : Cobordism t s) : Prop :=
  ∃ e : M.carrier ≃ₜ RelativeHandlebody.frontBoundary τ,
    (∀ (p : sideFaces) (q : baseHandlebody s t), (q : Space) = p →
      (e (M.side p) : RelativeHandlebody τ) = RelativeHandlebody.front τ q) ∧
    (∀ (p : standardSurface t) (q : baseHandlebody s t), (q : Space) = p + vertical →
      (e (M.top p) : RelativeHandlebody τ) = RelativeHandlebody.front τ q) ∧
    ∀ (p : standardSurface s) (q : baseHandlebody s t), (q : Space) = mirrored p - vertical →
      (e (M.bottom p) : RelativeHandlebody τ) = RelativeHandlebody.front τ q

/-- The diagram `D` of a Kirby tangle from `2 s` to `2 t` ends **presents** the class `x` of relative
cobordisms from `F_s` to `F_t`: it is the class of the front boundary of the 4-dimensional relative
2-handlebody built on `M_{s,t}` that a Kirby tangle drawn by `D` represents.  The dots are erased
first, which keeps the front boundary (p. 41).

See more: bbrp-algebraic-presentation-4 p.44
See more: bbrp-algebraic-presentation-4 p.40
Convention: an open component stands for half of a 2-handle (p. 37), closed up through `M_{s,t}`; only admissible tangles (p. 38) present anything; dots are erased (p. 41); the classes are those of `CobordismClass t s`, with `F_t` at the top and `F_s` at the bottom, as the source reads its cobordisms upwards. -/
def PresentsCobordism {s t : ℕ} (D : KirbyDiagram (2 * s) (2 * t)) (x : CobordismClass t s) :
    Prop :=
  ∃ (c m : ℕ) (K : KirbyTangle (t + s) c m) (S : FramedTangleB (t + s) (c + m))
    (τ : (ArcIndex t s ⊕ Fin (c + m)) × Circle × closedBall (0 : ℂ) 1 → baseHandlebody s t)
    (M : Cobordism t s), Draws D K ∧ K.eraseDots.FreeEndIsotopic S ∧ AreAttachingMaps S τ ∧
      IsFrontBoundaryOf τ M ∧ CobordismClass.mk M = x

end StatementNotions

end
