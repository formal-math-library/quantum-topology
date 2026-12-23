import Canon.TangleGeneral.Higher.Proofs.Charts.Marked
import Canon.TangleGeneral.Higher.Proofs.Morse.Chart

/-!
# Vertical vectors and horizontal points in an aligned Morse chart

The velocities of an aligned Morse chart along the coordinates are the vertical vectors of the
family at the point.  They read the differential of the height in the last time and, below the top
index, the first coordinates in the rows.  So a point is horizontal exactly when the height is
critical there, and the horizontal points of a chart have the same coordinates at each parameter.

## Main results

* `TangleGeneral.Higher.IsMorseChart.fibreDeriv_last`, `fibreDeriv_row`: the velocities.
* `TangleGeneral.Higher.IsMorseChart.verticalCoords_eq_range`: they are the vertical vectors.
* `TangleGeneral.Higher.IsMorseChart.horizontal_iff`: horizontal means critical.
* `TangleGeneral.Higher.IsMorseChart.eq_of_horizontal`: one horizontal point at a parameter.
* `TangleGeneral.Higher.mem_centredBox_of_horizontal`: horizontal points lie in the centred box.
-/

open Set Filter Canon.Bordism HigherBord
open scoped ContDiff Topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- A horizontal point of the last time lies in the box between the centres of the outer
intervals. -/
theorem mem_centredBox_of_horizontal {r n d l : ℕ} {K : Fin (d + 1) → ℕ}
    (σ : PBordSimplex r n (d + 1) K l) {x : Total r (d + 1) l} (hx : x ∈ σ.M)
    (hh : ∀ v ∈ verticalSpace σ.M x, v.2 (Fin.last d) = 0) :
    x.2.1 ∈ centredBox (fun i a ↦ (σ.I i).a a x.2.2) fun i a ↦ (σ.I i).b a x.2.2 := fun i _ ↦ by
  obtain ⟨h₁, h₂⟩ : (σ.I i).a 0 x.2.2 < x.2.1 i ∧ x.2.1 i < (σ.I i).b (Fin.last _) x.2.2 :=
    σ.subset_box x hx i
  have hnot := fun c ↦ not_mem_interval_of_horizontal σ hx (Fin.le_last i) hh c
  have h₀ : (σ.I i).b 0 x.2.2 < x.2.1 i := not_le.1 fun h ↦ hnot 0 ⟨h₁.le, h⟩
  have h₃ : x.2.1 i < (σ.I i).a (Fin.last _) x.2.2 := not_le.1 fun h ↦ hnot _ ⟨h, h₂.le⟩
  have := (σ.I i).lt 0 x.2.2
  have := (σ.I i).lt (Fin.last _) x.2.2
  constructor <;> linarith

namespace IsMorseChart

variable {k n l j : ℕ} {P : Type} [TopologicalSpace P]
  {T : Set ((Fin (k + (n + 1)) → ℝ) × P)} {S : Set P} {dom : Set ((Fin (n + 1) → ℝ) × P)}
  {φ : (Fin (n + 1) → ℝ) × P → Fin (k + (n + 1)) → ℝ} {F : (Fin (n + 1) → ℝ) × P → ℝ}
  (h : IsMorseChart j T S dom φ F) {q : (Fin (n + 1) → ℝ) × P}
include h

/-- Near a point of the domain the coordinates at its parameter stay in it. -/
theorem eventually_mem (hq : q ∈ dom) : ∀ᶠ p in 𝓝 q.1, (p, q.2) ∈ dom :=
  (h.isOpen.preimage (Continuous.prodMk_left q.2)).mem_nhds hq

/-- The last time of a velocity is the differential of the height. -/
theorem fibreDeriv_last (hq : q ∈ dom) (v : Fin (n + 1) → ℝ) :
    fibreDeriv φ q v (Fin.last (k + n)) = fibreDeriv F q v :=
  DFunLike.congr_fun ((hasFDerivAt_pi'.1 (h.smooth.hasFDerivAt hq) (Fin.last (k + n))).unique
    ((h.smooth_height.hasFDerivAt (mem_univ q)).congr_of_eventuallyEq
      ((h.eventually_mem hq).mono fun p hp ↦ h.last_eq (p, q.2) hp))) v

/-- Below the top index the rows of a velocity are its first coordinates. -/
theorem fibreDeriv_row (hq : q ∈ dom) (hj : j ≤ n) (i : Fin j) (v : Fin (n + 1) → ℝ) :
    fibreDeriv φ q v ⟨k + n - j + i, by omega⟩ = v ⟨i, by omega⟩ :=
  DFunLike.congr_fun ((hasFDerivAt_pi'.1 (h.smooth.hasFDerivAt hq) ⟨k + n - j + i, by omega⟩).unique
    ((hasFDerivAt_apply (⟨i, by omega⟩ : Fin (n + 1)) q.1).congr_of_eventuallyEq
      ((h.eventually_mem hq).mono fun p hp ↦ h.row_eq (p, q.2) hp hj i))) v

variable {K : Fin (k + (n + 1)) → ℕ} (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
  {s : ExtSimplex l} (hT : ∀ y, (y, q.2) ∈ T → ((0 : Fin 0 → ℝ), y, s) ∈ σ.M)
include hT

/-- **The vertical vectors are the velocities**, at a point of a family which holds the members
of the chart at the parameter. -/
theorem verticalCoords_eq_range (hq : q ∈ dom) :
    verticalCoords σ.M ((0 : Fin 0 → ℝ), φ q, s) =
      LinearMap.range (fibreDeriv φ q).toLinearMap := by
  have hmem : ∀ p, (p, q.2) ∈ dom → ((0 : Fin 0 → ℝ), φ (p, q.2), s) ∈ σ.M := fun p hp ↦
    hT _ ((h.mem_iff _ q.2 (h.snd_mem (p, q.2) hp)).2 ⟨p, hp, rfl⟩)
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rintro _ ⟨v, rfl⟩
    refine ⟨((0 : Fin 0 → ℝ), fibreDeriv φ q v), ?_, rfl⟩
    show (((0 : Fin 0 → ℝ), fibreDeriv φ q v, (0 : Fin (l + 1) → ℝ)) :
      HigherBord.Ambient 0 (k + (n + 1)) l) ∈ tangentSpace _ _
    have hline : HasDerivAt (fun t : ℝ ↦ q.1 + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q.1
    refine mem_tangentSpace_of_hasDerivAt
      (γ := fun t : ℝ ↦ ((0 : Fin 0 → ℝ), φ (q.1 + t • v, q.2), s.1))
      ((hasDerivAt_const (0 : ℝ) (0 : Fin 0 → ℝ)).prodMk
        (((h.smooth.hasFDerivAt hq).comp_hasDerivAt_of_eq 0 hline (by simp)).prodMk
          (hasDerivAt_const (0 : ℝ) s.1))) (by simp [Total.toAmbient]) ?_
    filter_upwards [(hline.continuousAt.tendsto.mono_right (by simp)).eventually
      (h.eventually_mem hq)] with t ht
    exact ⟨((0 : Fin 0 → ℝ), φ (q.1 + t • v, q.2), s), hmem _ ht, rfl⟩
  · rw [LinearMap.finrank_range_of_inj (h.injective_fibreDeriv q hq), Module.finrank_fin_fun,
      finrank_verticalCoords σ (hmem q.1 hq)]

/-- **A point is horizontal exactly when the height is critical there.** -/
theorem horizontal_iff (hq : q ∈ dom) :
    (∀ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), φ q, s), v.2 (Fin.last (k + n)) = 0) ↔
      fibreDeriv F q = 0 := by
  refine ⟨fun hh ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun hF w hw ↦ ?_⟩
  · obtain ⟨w, hw, hwv⟩ : fibreDeriv φ q v ∈ verticalCoords σ.M ((0 : Fin 0 → ℝ), φ q, s) :=
      h.verticalCoords_eq_range σ hT hq ▸ LinearMap.mem_range_self _ v
    exact (h.fibreDeriv_last hq v).symm.trans ((congrFun hwv.symm _).trans (hh w hw))
  · obtain ⟨v, hv⟩ : w.2 ∈ LinearMap.range (fibreDeriv φ q).toLinearMap :=
      h.verticalCoords_eq_range σ hT hq ▸ Submodule.mem_map_of_mem hw
    rw [← congrFun hv, ContinuousLinearMap.coe_coe, h.fibreDeriv_last hq, hF]
    rfl

/-- **The horizontal points of a chart at a parameter have the same coordinates.** -/
theorem eq_of_horizontal (hj : j ≤ n + 1) (hq : q ∈ dom) {p : Fin (n + 1) → ℝ}
    (hp : (p, q.2) ∈ dom)
    (hh : ∀ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), φ q, s), v.2 (Fin.last (k + n)) = 0)
    (hh' : ∀ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), φ (p, q.2), s),
      v.2 (Fin.last (k + n)) = 0) : p = q.1 :=
  h.eq_of_critical hj q.2 ((h.horizontal_iff σ hT hq).1 hh)
    ((h.horizontal_iff (q := (p, q.2)) σ hT hp).1 hh')

end IsMorseChart

end TangleGeneral.Higher
