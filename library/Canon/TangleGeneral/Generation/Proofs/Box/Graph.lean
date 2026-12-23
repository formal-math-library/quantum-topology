import Canon.Lemmas.Tangle.Higher.BoxFamily
import Canon.Lemmas.Tangle.Higher.TangSimplex
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Families of curves that are graphs over a moving line

Near a horizontal point a family of framed curves in `ℝ^(k+1)` is a graph over a line: with a
covector `u x` of `ℝ^(k+1)` for every parameter `x`, the member over `x` consists of the points
`curve (τ, x)` whose pairing with `u x` is `τ`.  The velocities `∂ curve / ∂τ` of such a graph
never vanish.

## Main definitions

* `TangleGeneral.Generation.Graph k l`: the graphs over moving lines.
* `TangleGeneral.Generation.Graph.param`, `Graph.velocity`, `Graph.carrier`.
-/

open Filter Module Set
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ}

/-- A smooth function on an open subset of a finite-dimensional space agrees near each point of
the subset with a function smooth everywhere. -/
theorem exists_contDiff_eventuallyEq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U : Set E}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  let χ : ContDiffBump x := ⟨ε / 3, ε / 2, by positivity, by linarith⟩
  refine ⟨fun z => χ z • f z, contDiff_iff_contDiffAt.2 fun z => ?_, ?_⟩
  · by_cases hz : dist z x < ε
    · exact χ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds (hball hz)))
    · have hz' : z ∉ tsupport χ := by
        rw [χ.tsupport_eq, Metric.mem_closedBall]
        change ¬ dist z x ≤ ε / 2
        linarith
      exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.1 hz').mono fun w hw => by simp [hw])
  · filter_upwards [χ.eventuallyEq_one] with z hz
    simp [hz]

/-- A family of curves in `ℝ^(k+1)` given as a graph over a moving line: a covector `u x` for each
parameter and a curve whose pairing with the covector is the time. -/
structure Graph (k l : ℕ) where
  /-- The covector of the line at each parameter. -/
  u : (Fin (l + 1) → ℝ) → Fin (k + 1) → ℝ
  /-- The point at each time and parameter. -/
  curve : ℝ × (Fin (l + 1) → ℝ) → Fin (k + 1) → ℝ
  /-- The times and parameters at which the graph is given. -/
  dom : Set (ℝ × (Fin (l + 1) → ℝ))
  /-- The covector is smooth. -/
  smooth_u : ContDiff ℝ ∞ u
  /-- The times and parameters form an open set. -/
  isOpen_dom : IsOpen dom
  /-- The points depend smoothly on the time and the parameter. -/
  smooth_curve : ContDiffOn ℝ ∞ curve dom
  /-- The pairing of a point with the covector is its time. -/
  pairing : ∀ q ∈ dom, dotProduct (u q.2) (curve q) = q.1

namespace Graph

variable (g : Graph k l)

/-- The time of a point over a parameter, its pairing with the covector. -/
def param (p : (Fin (k + 1) → ℝ) × (Fin (l + 1) → ℝ)) : ℝ × (Fin (l + 1) → ℝ) :=
  (dotProduct (g.u p.2) p.1, p.2)

/-- The points on the graph. -/
def carrier : Set ((Fin (k + 1) → ℝ) × (Fin (l + 1) → ℝ)) :=
  {p | g.param p ∈ g.dom ∧ p.1 = g.curve (g.param p)}

/-- The velocity of the curve in time. -/
def velocity (q : ℝ × (Fin (l + 1) → ℝ)) : Fin (k + 1) → ℝ :=
  fderiv ℝ g.curve q (1, 0)

/-- A point of the curve has its time. -/
theorem param_curve {q : ℝ × (Fin (l + 1) → ℝ)} (hq : q ∈ g.dom) :
    g.param (g.curve q, q.2) = q :=
  Prod.ext (g.pairing q hq) rfl

/-- A point of the curve is on the graph. -/
theorem curve_mem_carrier {q : ℝ × (Fin (l + 1) → ℝ)} (hq : q ∈ g.dom) :
    (g.curve q, q.2) ∈ g.carrier := by
  rw [carrier, mem_ofPred_eq, g.param_curve hq]
  exact ⟨hq, rfl⟩

/-- The time is smooth. -/
theorem contDiff_param : ContDiff ℝ ∞ g.param := by
  refine ContDiff.prodMk ?_ contDiff_snd
  exact ContDiff.sum fun j _ => ((contDiff_apply ℝ ℝ j).comp (g.smooth_u.comp contDiff_snd)).mul
    ((contDiff_apply ℝ ℝ j).comp contDiff_fst)

/-- The curve is differentiable. -/
theorem differentiableAt_curve {q : ℝ × (Fin (l + 1) → ℝ)} (hq : q ∈ g.dom) :
    DifferentiableAt ℝ g.curve q :=
  (g.smooth_curve.contDiffAt (g.isOpen_dom.mem_nhds hq)).differentiableAt (by simp)

/-- The velocity is continuous. -/
theorem continuousOn_velocity : ContinuousOn g.velocity g.dom :=
  (g.smooth_curve.continuousOn_fderiv_of_isOpen g.isOpen_dom (by simp)).clm_apply
    continuousOn_const

/-- The derivative of a pairing. -/
theorem hasFDerivAt_dotProduct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → Fin (k + 1) → ℝ} {A B : E →L[ℝ] Fin (k + 1) → ℝ} {x : E} (ha : HasFDerivAt a A x)
    (hb : HasFDerivAt b B x) {L : E →L[ℝ] ℝ}
    (hL : HasFDerivAt (fun y => dotProduct (a y) (b y)) L x) (v : E) :
    L v = dotProduct (A v) (b x) + dotProduct (a x) (B v) := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasFDerivAt_pi'.1 ha j).mul (hasFDerivAt_pi'.1 hb j)
  rw [hL.unique h]
  simp [dotProduct, Finset.sum_add_distrib, mul_comm, add_comm]

/-- The covector pairs the derivative of the curve to the derivative of the time. -/
theorem pairing_fderiv {q : ℝ × (Fin (l + 1) → ℝ)} (hq : q ∈ g.dom)
    (a : ℝ × (Fin (l + 1) → ℝ)) :
    dotProduct (fderiv ℝ g.u q.2 a.2) (g.curve q) +
      dotProduct (g.u q.2) (fderiv ℝ g.curve q a) = a.1 := by
  have hev : (fun r => dotProduct (g.u r.2) (g.curve r)) =ᶠ[𝓝 q] Prod.fst :=
    Filter.eventuallyEq_of_mem (g.isOpen_dom.mem_nhds hq) g.pairing
  exact (hasFDerivAt_dotProduct
    (((g.smooth_u.differentiable (by simp) q.2).hasFDerivAt).comp q hasFDerivAt_snd)
    (g.differentiableAt_curve hq).hasFDerivAt
    (hasFDerivAt_fst.congr_of_eventuallyEq hev) a).symm

/-- The covector pairs the velocity to one. -/
theorem pairing_velocity {q : ℝ × (Fin (l + 1) → ℝ)} (hq : q ∈ g.dom) :
    dotProduct (g.u q.2) (g.velocity q) = 1 := by
  have h := g.pairing_fderiv hq ((1 : ℝ), 0)
  simpa [velocity] using h

end Graph

end TangleGeneral.Generation
