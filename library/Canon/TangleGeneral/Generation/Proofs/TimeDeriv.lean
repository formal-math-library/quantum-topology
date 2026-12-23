import Canon.TangleGeneral.Generation.Proofs.Box.Graph

/-!
# Derivatives in the time

The derivative in the first coordinate of a function of a time and of a parameter, with its
smoothness, and the height of a graph with its derivative, the last velocity.

## Main definitions

* `TangleGeneral.Generation.timeDeriv`: the derivative in the time.
* `TangleGeneral.Generation.Graph.height`: the height of the points of a graph.
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Generation

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {h g : ℝ × P → ℝ}

/-- The derivative in the time, the first coordinate. -/
def timeDeriv (h : ℝ × P → ℝ) (q : ℝ × P) : ℝ :=
  fderiv ℝ h q (1, 0)

/-- The derivative in the time of a smooth function is smooth. -/
theorem contDiff_timeDeriv (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (timeDeriv h) :=
  (hh.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-- It is the derivative along the lines of time. -/
theorem hasDerivAt_timeDeriv (hh : ContDiff ℝ ∞ h) (τ : ℝ) (p : P) :
    HasDerivAt (fun t ↦ h (t, p)) (timeDeriv h (τ, p)) τ :=
  (hh.differentiable (by simp) (τ, p)).hasFDerivAt.comp_hasDerivAt τ
    ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ p))

/-- The derivative in the time is smooth where the function is. -/
theorem contDiffOn_timeDeriv {U : Set (ℝ × P)} (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) :
    ContDiffOn ℝ ∞ (timeDeriv h) U :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hh).2.clm_apply contDiffOn_const

/-- It is the derivative along the lines of time where the function is smooth. -/
theorem hasDerivAt_timeDeriv_of_contDiffOn {U : Set (ℝ × P)} (hU : IsOpen U)
    (hh : ContDiffOn ℝ ∞ h U) {τ : ℝ} {p : P} (hq : (τ, p) ∈ U) :
    HasDerivAt (fun t ↦ h (t, p)) (timeDeriv h (τ, p)) τ :=
  ((hh.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ
    ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ p))

namespace Graph

variable {k l : ℕ} (C : Graph k l)

/-- The height of the points of a graph: their last coordinate. -/
def height (q : ℝ × (Fin (l + 1) → ℝ)) : ℝ :=
  C.curve q (Fin.last k)

/-- The height is smooth where the graph is given. -/
theorem contDiffOn_height : ContDiffOn ℝ ∞ C.height C.dom :=
  (contDiff_apply ℝ ℝ (Fin.last k)).comp_contDiffOn C.smooth_curve

/-- Its derivative in the time is the last velocity: it vanishes at horizontal points. -/
theorem timeDeriv_height {q : ℝ × (Fin (l + 1) → ℝ)} (hq : q ∈ C.dom) :
    timeDeriv C.height q = C.velocity q (Fin.last k) := by
  have h : HasFDerivAt C.height
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).comp
        (fderiv ℝ C.curve q)) q :=
    hasFDerivAt_pi'.1 (C.differentiableAt_curve hq).hasFDerivAt (Fin.last k)
  rw [timeDeriv, h.fderiv]
  rfl

end Graph

end TangleGeneral.Generation
