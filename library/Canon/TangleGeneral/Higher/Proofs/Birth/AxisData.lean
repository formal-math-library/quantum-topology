import Canon.CobordismGeneral.Generation.Proofs.Forms.AxisClasses
import Canon.TangleGeneral.Higher.Proofs.Charts.Data

/-!
# Allowed data at the points of an axis

Let the Hessian of data be that of an axis function at a point of the axis, read in a frame of the
coordinates.  If the data are allowed at the end of the step of index `p + 1`, then they are in its
middle exactly when the restriction to the axis is not degenerate there, and those of the step
before exactly when it has a minimum there: only the Hessian and the labels matter.

## Main results

* `TangleGeneral.Higher.isBeforeBirths_iff_axis`, `isAllowed_iff_axis`: the two classes.
-/

open Matrix Set CobordismGeneral CobordismGeneral.Generation
open scoped ContDiff

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {n : ℕ} {p : Fin (n + 1)} {f : (Fin (n + 1) → ℝ) → ℝ} {X : ℝ}
  {N : Fin (n + 1) → Fin (n + 1) → ℝ} {J : CriticalData (n + 1)}
  (hJ : J.IsRegular) (hf : ContDiff ℝ 2 f) (hfold : IsAxisFunction f p)
  (hN : LinearIndependent ℝ N)
  (hH : ∀ u w, J.hessian u w =
    fderiv ℝ (fderiv ℝ f) (Pi.single p X) (frameMap N u) (frameMap N w))
  (ha : J.IsAllowed ((p : ℕ) + 1))

include hH in
/-- The Hessian is that of the jet on the axis with the curvature of the restriction. -/
theorem hessian_axisJet_eq :
    (ofJet (axisJet f p X 0 N J.label (deriv (deriv (axisRestriction f p)) X))).hessian =
      J.hessian := by
  funext u w
  show (axisJet f p X 0 N J.label _).1 u w = _
  rw [axisJet_hessian, hH, sub_self]
  simp

include hf hfold hN hH ha in
/-- Where the restriction is not degenerate the data are a Morse point of index `p` or `p + 1` by
the sign of its curvature. -/
theorem isMorse_of_axis_ne (hc : deriv (deriv (axisRestriction f p)) X ≠ 0) :
    (0 < deriv (deriv (axisRestriction f p)) X → J.IsMorse p) ∧
      (deriv (deriv (axisRestriction f p)) X < 0 → J.IsMorse ((p : ℕ) + 1)) := by
  set c := deriv (deriv (axisRestriction f p)) X with hcdef
  set J₀ := ofJet (axisJet f p X 0 N J.label c)
  have hh : J₀.hessian = J.hessian := hessian_axisJet_eq hH
  have ha₀ : J₀.IsAllowed ((p : ℕ) + 1) := by
    rcases ha with ⟨i, hi, hm⟩ | ⟨i, hi, -, P, v, z, -, -, hv, hker, -⟩
    · exact Or.inl ⟨i, hi, hm.congr hh rfl⟩
    · refine absurd (eq_zero_of_axisJet_hessian hf hfold hN (A := 0) (L := J.label) (X := X) hc
        fun w ↦ ?_) hv
      show J₀.hessian v w = 0
      rw [hh]
      exact hker w
  exact ⟨fun h ↦ (isMorse_axisJet_of_pos hf hfold hN h ha₀).congr hh.symm rfl,
    fun h ↦ (isMorse_axisJet_of_neg hf hfold hN h ha₀).congr hh.symm rfl⟩

include hJ hf hfold hN hH in
/-- Where the restriction is degenerate the data are neither Morse nor a birth of lower index. -/
theorem not_isBeforeBirths_of_axis (hc : deriv (deriv (axisRestriction f p)) X = 0) :
    ¬ J.IsBeforeBirths ((p : ℕ) + 1) := by
  set J₀ := ofJet (axisJet f p X 0 N J.label (deriv (deriv (axisRestriction f p)) X))
  have hh : J₀.hessian = J.hessian := hessian_axisJet_eq hH
  rintro (⟨i, -, hm⟩ | ⟨i, hi, hb⟩)
  · obtain ⟨e, he⟩ := (bijective_frameMap hN).2 (Pi.single p 1)
    have he0 : e ≠ 0 := fun h0 ↦ by simpa [h0] using congrFun he p
    obtain ⟨w, hw⟩ := hm.exists_hessian_ne_zero hJ he0
    refine hw ?_
    rw [← hh, axisJet_hessian_eq hf hfold, he, hc, zero_mul, add_zero,
      show Function.update (Pi.single p (1 : ℝ) : Coord (n + 1)) p 0 = 0 from funext fun i ↦ by
        rcases eq_or_ne i p with rfl | h <;> simp [*]]
    simp
  · obtain ⟨g, hg, hg₀⟩ := exists_comp_frameMap hN (Fin.castLE_injective p.isLt)
    have hle := hb.le_succ_of_nonpos hg fun x ↦ by
      rw [← hh, axisJet_hessian_eq hf hfold, hc, zero_mul, add_zero]
      set u := Function.update (frameMap N (g x)) p 0 with hu
      rcases eq_or_ne u 0 with h0 | h0
      · simp [h0]
      · refine (hfold.neg (Pi.single p X) u h0 fun i hi ↦ ?_).le
        rcases hi.eq_or_lt with rfl | hi
        · simp [hu]
        · rw [hu, Function.update_of_ne hi.ne']
          refine hg₀ x i fun r hr ↦ ?_
          have h₁ := congrArg Fin.val hr
          have h₂ := r.isLt
          simp only [Fin.val_castLE] at h₁
          have := Fin.lt_def.1 hi
          omega
    omega

include hJ hf hfold hN hH ha in
/-- **The middle of the step**: the restriction is not degenerate. -/
theorem isBeforeBirths_iff_axis :
    J.IsBeforeBirths ((p : ℕ) + 1) ↔ deriv (deriv (axisRestriction f p)) X ≠ 0 := by
  refine ⟨fun hb hc ↦ not_isBeforeBirths_of_axis hJ hf hfold hN hH hc hb, fun hc ↦ ?_⟩
  obtain ⟨hp, hn⟩ := isMorse_of_axis_ne hf hfold hN hH ha hc
  rcases hc.lt_or_gt with h | h
  · exact Or.inl ⟨_, le_rfl, hn h⟩
  · exact Or.inl ⟨_, p.val.le_succ, hp h⟩

include hJ hf hfold hN hH ha in
/-- **The step before**: the restriction has a minimum. -/
theorem isAllowed_iff_axis :
    J.IsAllowed p ↔ 0 < deriv (deriv (axisRestriction f p)) X := by
  refine ⟨fun h ↦ ?_, fun hc ↦
    Or.inl ⟨_, le_rfl, (isMorse_of_axis_ne hf hfold hN hH ha hc.ne').1 hc⟩⟩
  rcases lt_trichotomy (deriv (deriv (axisRestriction f p)) X) 0 with hc | hc | hc
  · have hm := (isMorse_of_axis_ne hf hfold hN hH ha hc.ne).2 hc
    rcases h with ⟨i, hi, hi'⟩ | ⟨i, -, hb⟩
    · exact absurd (hm.eq_index hJ hi') (by omega)
    · exact absurd hb (hm.not_isBirth hJ)
  · exact absurd h.isBeforeBirths (not_isBeforeBirths_of_axis hJ hf hfold hN hH hc)
  · exact hc

end TangleGeneral.Higher
