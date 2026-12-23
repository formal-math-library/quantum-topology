/-
The link in Euclidean 3-space over a plane diagram with a height function.
-/
import Canon.Diagram.Plane
import Canon.Knot.Basic
import Canon.Lemmas.Analysis.EuclideanDeriv

/-!
# The link over a plane diagram

A plane diagram becomes a link in `ℝ³` as soon as heights are chosen for the points of its curves,
at every crossing the greater one for the branch that passes over.  The diagram is then the
vertical projection of the link.

## Main definitions

* `Published3.IsCompatibleHeight D h`: the functions `h` are heights for the diagram `D`.
* `Published3.heightLift hh`: the link over the diagram with these heights.
-/

open scoped Manifold ContDiff

namespace Published3

open Diagram

variable {n : ℕ} {D : PlaneDiagram n} {h : Fin n → ℝ → ℝ}

/-- The functions `h i`, one for every curve of the plane diagram `D`, are a *compatible height
function* of `D`: they are smooth functions on the circles, written with a parameter of period
`2π`, and at every crossing of `D` the branch that passes over has the greater height.

See more: piergallini-bobtcheva-four-dimensional-2 p.102
See more: piergallini-bobtcheva-four-dimensional-2 p.19
Convention: the height is the coordinate along which the link is projected, and the diagram is seen from above. -/
structure IsCompatibleHeight (D : PlaneDiagram n) (h : Fin n → ℝ → ℝ) : Prop where
  /-- The heights are smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (h i)
  /-- The heights are functions on the circles. -/
  periodic : ∀ i, Function.Periodic (h i) (2 * Real.pi)
  /-- At a crossing the branch with the greater height passes over. -/
  isOver_iff : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t → (D.IsOver i s ↔ h j t < h i s)

/-- The `i`-th curve of a plane diagram, lifted to the height `h i`. -/
noncomputable def liftedCurve (D : PlaneDiagram n) (h : Fin n → ℝ → ℝ) (i : Fin n) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[D i t 0, D i t 1, h i t]

namespace IsCompatibleHeight

/-- The lifted curves are smooth. -/
theorem contDiff_liftedCurve (hh : IsCompatibleHeight D h) (i : Fin n) :
    ContDiff ℝ ∞ (liftedCurve D h i) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  exacts [contDiff_euclidean.1 (D.contDiff i) 0, contDiff_euclidean.1 (D.contDiff i) 1,
    hh.contDiff i]

/-- The lifted curves have period `2π`. -/
theorem periodic_liftedCurve (hh : IsCompatibleHeight D h) (i : Fin n) :
    Function.Periodic (liftedCurve D h i) (2 * Real.pi) := by
  intro t
  rw [liftedCurve, D.periodic i t, hh.periodic i t, liftedCurve]

/-- The velocity of the lifted curves vanishes nowhere, since that of the plane curves does not. -/
theorem deriv_liftedCurve_ne_zero (hh : IsCompatibleHeight D h) (i : Fin n) (t : ℝ) :
    deriv (liftedCurve D h i) t ≠ 0 := by
  intro h0
  have hd := (hh.contDiff_liftedCurve i).differentiable (by simp) t
  refine D.deriv_ne_zero i t (PiLp.ext fun k => ?_)
  rw [deriv_euclidean_apply ((D.contDiff i).differentiable (by simp) t) k]
  have e := deriv_euclidean_apply hd k.castSucc
  rw [h0] at e
  fin_cases k <;> exact e.symm

/-- The lifted curves are simple and disjoint: at a crossing the heights are different. -/
theorem liftedCurve_injective (hh : IsCompatibleHeight D h) (i j : Fin n) (s t : ℝ)
    (e : liftedCurve D h i s = liftedCurve D h j t) : SameParam i j s t := by
  have e0 (k : Fin 3) : liftedCurve D h i s k = liftedCurve D h j t k := by rw [e]
  have hst : D i s = D j t := PiLp.ext fun k => by
    fin_cases k
    exacts [e0 0, e0 1]
  have hz : h i s = h j t := e0 2
  by_contra hne
  have hne' : ¬ SameParam j i t s := fun ⟨h1, k, h2⟩ =>
    hne ⟨h1.symm, -k, by push_cast; linarith⟩
  have h1 := hh.isOver_iff i j s t hst hne
  have h2 := hh.isOver_iff j i t s hst.symm hne'
  have h3 := D.isOver_xor hst hne
  rw [hz] at h1 h2
  simp only [lt_irrefl, iff_false] at h1 h2
  exact h1 (h3.2 h2)

end IsCompatibleHeight

/-- The link in `ℝ³` given by a plane diagram `D` and a compatible height function `h`: its `i`-th
component is the curve `t ↦ (x(t), y(t), h i t)`, where `t ↦ (x(t), y(t))` is the `i`-th curve of
`D`.  The diagram is the projection of this link, and up to a vertical isotopy the link does not
depend on the heights.

See more: piergallini-bobtcheva-four-dimensional-2 p.102
See more: piergallini-bobtcheva-four-dimensional-2 p.19
See more: bbrp-algebraic-presentation-4 p.50
Convention: the link is parametrized, with the parameters and the numbering of the curves of the diagram. -/
noncomputable def heightLift (hh : IsCompatibleHeight D h) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  Knot.Link.ofContDiff (liftedCurve D h) hh.contDiff_liftedCurve hh.periodic_liftedCurve
    hh.deriv_liftedCurve_ne_zero hh.liftedCurve_injective

end Published3
