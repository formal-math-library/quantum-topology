import Canon.TangleGeneral.Higher.Proofs.Birth.Canonical
import Canon.TangleGeneral.Higher.Proofs.Birth.FoldTangent
import Canon.Lemmas.TangleGeneral.AxisFamily

/-!
# The inflection of a birth chart

The second derivative of the profile of a birth chart increases, so it has at most one zero at
each parameter, the inflection.  The parameters at which it lies in the domain form an open set on
which it, its point and its value move smoothly.  The points of the axis of a chart of a part of a
family are points of the fold of the family.

## Main definitions

* `TangleGeneral.Higher.axisInflection p F w`: the zero of the second derivative of the profile.
* `TangleGeneral.Higher.inflectionParams p dom F`: the parameters with it in the domain.

## Main results

* `TangleGeneral.Higher.IsBirthChart.eq_of_iteratedDeriv_two`: there is at most one inflection.
* `TangleGeneral.Higher.IsBirthChart.contDiffOn_axisInflection`: it moves smoothly.
* `TangleGeneral.Higher.IsBirthChart.isFoldTangent_single`: the axis is in the fold.
-/

open Set Filter HigherBord
open CobordismGeneral (axisRestriction)
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ}

/-- The zero of the second derivative of the profile at a parameter; it is the only one in a birth
chart, and an arbitrary number where there is none. -/
def axisInflection (p : Fin (n + 1)) (F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
    (w : Fin (l + 1) → ℝ) : ℝ :=
  Function.invFun (iteratedDeriv 2 (axisRestriction (fun y ↦ F (y, w)) p)) 0

/-- The parameters at which the axis in the domain has an inflection. -/
def inflectionParams (p : Fin (n + 1)) (dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)))
    (F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ) : Set (Fin (l + 1) → ℝ) :=
  {w | ∃ X : ℝ, (Pi.single p X, w) ∈ dom ∧
    iteratedDeriv 2 (axisRestriction (fun y ↦ F (y, w)) p) X = 0}

variable {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}

namespace IsBirthChart

variable {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} {M : Set (Total 0 (k + (n + 1)) l)}
  (h : IsBirthChart p M dom φ F sh)
include h

/-- The second derivative of the profile is injective. -/
theorem injective_iteratedDeriv_two (w : Fin (l + 1) → ℝ) :
    Function.Injective (iteratedDeriv 2 (axisRestriction (fun y ↦ F (y, w)) p)) := by
  simpa [iteratedDeriv_eq_iterate] using (h.strictMono_deriv_deriv w).injective

/-- **There is at most one inflection.** -/
theorem eq_of_iteratedDeriv_two {w : Fin (l + 1) → ℝ} {X Y : ℝ}
    (hX : iteratedDeriv 2 (axisRestriction (fun y ↦ F (y, w)) p) X = 0)
    (hY : iteratedDeriv 2 (axisRestriction (fun y ↦ F (y, w)) p) Y = 0) : X = Y :=
  h.injective_iteratedDeriv_two w (hX.trans hY.symm)

/-- A zero of the second derivative is the inflection. -/
theorem axisInflection_eq {w : Fin (l + 1) → ℝ} {X : ℝ}
    (hX : iteratedDeriv 2 (axisRestriction (fun y ↦ F (y, w)) p) X = 0) :
    axisInflection p F w = X := by
  unfold axisInflection
  rw [← hX]
  exact Function.leftInverse_invFun (h.injective_iteratedDeriv_two w) X

/-- Over these parameters the inflection is in the domain. -/
theorem axisInflection_spec {w : Fin (l + 1) → ℝ} (hw : w ∈ inflectionParams p dom F) :
    (Pi.single p (axisInflection p F w), w) ∈ dom ∧
      iteratedDeriv 2 (axisRestriction (fun y ↦ F (y, w)) p) (axisInflection p F w) = 0 := by
  obtain ⟨X, hX, h₂⟩ := hw
  rw [h.axisInflection_eq h₂]
  exact ⟨hX, h₂⟩

/-- The inflection is a smooth function near each of its parameters. -/
theorem exists_ball_inflection {w : Fin (l + 1) → ℝ} (hw : w ∈ inflectionParams p dom F) :
    ∃ η > 0, Metric.ball w η ⊆ inflectionParams p dom F ∧
      ContDiffOn ℝ ∞ (axisInflection p F) (Metric.ball w η) := by
  obtain ⟨hdom, h₂⟩ := h.axisInflection_spec hw
  obtain ⟨θ, η, c, -, hη, hc, -, hball, hzero⟩ := TangleGeneral.exists_inflectionSection h.isOpen
    h.contDiff_height.contDiffOn hdom h₂ ((h.isAxisFunction w).third _).ne'
  have key : ∀ t ∈ Metric.ball w η, (Pi.single p (c t), t) ∈ dom ∧
      iteratedDeriv 2 (axisRestriction (fun y ↦ F (y, t)) p) (c t) = 0 := fun t ht ↦
    ⟨(hzero t ht _ (hball t ht)).1, (hzero t ht _ (hball t ht)).2.2.2 rfl⟩
  exact ⟨η, hη, fun t ht ↦ ⟨c t, key t ht⟩,
    hc.congr fun t ht ↦ h.axisInflection_eq (key t ht).2⟩

/-- **The parameters with an inflection form an open set.** -/
theorem isOpen_inflectionParams : IsOpen (inflectionParams p dom F) :=
  Metric.isOpen_iff.2 fun _ hw ↦
    let ⟨η, hη, hsub, _⟩ := h.exists_ball_inflection hw
    ⟨η, hη, hsub⟩

/-- **The inflection moves smoothly.** -/
theorem contDiffOn_axisInflection :
    ContDiffOn ℝ ∞ (axisInflection p F) (inflectionParams p dom F) := fun w hw ↦
  let ⟨_, hη, _, hc⟩ := h.exists_ball_inflection hw
  (hc.contDiffAt (Metric.ball_mem_nhds w hη)).contDiffWithinAt

/-- Its point moves smoothly. -/
theorem contDiffOn_inflectionPoint :
    ContDiffOn ℝ ∞ (fun w ↦ φ (Pi.single p (axisInflection p F w), w))
      (inflectionParams p dom F) :=
  h.contDiffOn.comp (((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin (n + 1) ↦ ℝ) ∞
    p).comp_contDiffOn h.contDiffOn_axisInflection).prodMk contDiffOn_id)
    fun _ hw ↦ (h.axisInflection_spec hw).1

/-- Its value moves smoothly. -/
theorem contDiffOn_inflectionValue :
    ContDiffOn ℝ ∞ (fun w ↦ axisRestriction (fun y ↦ F (y, w)) p (axisInflection p F w))
      (inflectionParams p dom F) :=
  h.contDiff_height.comp_contDiffOn (((contDiff_single (𝕜 := ℝ)
    (F' := fun _ : Fin (n + 1) ↦ ℝ) ∞ p).comp_contDiffOn h.contDiffOn_axisInflection).prodMk
      contDiffOn_id)

variable (hn : 1 ≤ n) (hM : M ⊆ σ.M) {s : ExtSimplex l} {X : ℝ}
include hn hM

/-- A point of the axis is a point of the fold of the family. -/
theorem isFoldTangent_single (hx : (Pi.single p X, s.1) ∈ dom) :
    IsFoldTangent σ.M ((0 : Fin 0 → ℝ), φ (Pi.single p X, s.1), s) := by
  have key : ∀ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), φ (Pi.single p X, s.1), s),
      v.2 (Fin.last (k + n)) = v.2 (axisDir k n) *
        deriv (axisRestriction (fun y ↦ F (y, s.1)) p) X := fun v hv ↦ by
    obtain ⟨u, hu⟩ : v.2 ∈ LinearMap.range
        (fderiv ℝ (fun y ↦ φ (y, s.1)) (Pi.single p X)).toLinearMap := by
      rw [← h.verticalCoords_eq_range hM hx]
      exact ⟨v, hv, rfl⟩
    have hd := (h.contDiff_height.comp
      (contDiff_id.prodMk contDiff_const : ContDiff ℝ ∞ fun y ↦ (y, s.1))).differentiable (by simp)
    have hrow : ∀ y, (y, s.1) ∈ dom → φ (y, s.1) (axisDir k n) = y p := fun y hy ↦
      (congrArg _ (Fin.ext (by simp [axisDir]; omega))).trans (h.axis_row hn hy)
    have hproj : fderiv ℝ (fun y : Fin (n + 1) → ℝ ↦ y p) (Pi.single p X) u = u p :=
      DFunLike.congr_fun (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (n + 1) ↦ ℝ) p).hasFDerivAt.fderiv u
    rw [← hu, ContinuousLinearMap.coe_coe, h.fderiv_coord hx _ (fun y hy ↦ h.last_eq _ hy),
      h.fderiv_coord hx _ hrow, hproj]
    exact ((h.isAxisFunction s.1).fderiv_single hd X u)
  intro v hv w hw
  rw [key v hv, key w hw]
  ring

end IsBirthChart

end TangleGeneral.Higher
