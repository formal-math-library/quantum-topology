import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The lower half of a round shell

The lower half of a shell about the origin, a sphere included, is a retract of the lower half space
without the origin, which is star shaped. So it is simply connected, and any two of its points are
joined in it. Two adjacent shells make one.

## Main results

* `Canon.PantsShell.isSimplyConnected_lowerShell`
* `Canon.PantsShell.joinedIn_lowerShell`
* `Canon.PantsShell.shell_union_shell`
-/

noncomputable section

open Set Function Topology

namespace Canon.PantsShell

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {a b c : ℝ}

/-- The lower half of a shell about the origin is simply connected. -/
theorem isSimplyConnected_lowerShell (ha : 0 < a) (hab : a ≤ b) :
    IsSimplyConnected ({y : E3 | ‖y‖ ∈ Icc a b} ∩ {y | y 2 ≤ 0}) := by
  set L : Set E3 := {x | x 2 ≤ 0 ∧ x ≠ 0}
  set d : E3 := -EuclideanSpace.single (2 : Fin 3) (1 : ℝ) with hd
  have hd2 : d 2 = -1 := by simp [hd]
  have hstar : StarConvex ℝ d L := fun x hx s t hs ht hst ↦ by
    rcases hs.eq_or_lt with rfl | hs
    · rw [zero_add] at hst
      simpa [hst] using hx
    · have hlt : (s • d + t • x) 2 < 0 := by
        show s * d 2 + t * x 2 < 0
        rw [hd2]
        nlinarith [hx.1]
      exact ⟨hlt.le, fun e ↦ hlt.ne (by simp [e])⟩
  have hdL : d ∈ L := ⟨by rw [hd2]; norm_num, fun e ↦ by simp [e] at hd2⟩
  have := hstar.contractibleSpace ⟨d, hdL⟩
  let push : E3 → E3 := fun x ↦ (max a (min b ‖x‖) / ‖x‖) • x
  have hpos : ∀ x : E3, 0 < max a (min b ‖x‖) := fun x ↦ lt_max_of_lt_left ha
  have hmem : MapsTo push L ({y : E3 | ‖y‖ ∈ Icc a b} ∩ {y | y 2 ≤ 0}) := fun x hx ↦ by
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx.2
    refine ⟨?_, ?_⟩
    · show ‖(max a (min b ‖x‖) / ‖x‖) • x‖ ∈ Icc a b
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hpos x) hn),
        div_mul_cancel₀ _ hn.ne']
      exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    · show (max a (min b ‖x‖) / ‖x‖) * x 2 ≤ 0
      exact mul_nonpos_of_nonneg_of_nonpos (div_pos (hpos x) hn).le hx.1
  have hne : ∀ y ∈ {y : E3 | ‖y‖ ∈ Icc a b}, y ≠ 0 := fun y hy ↦
    norm_pos_iff.1 (ha.trans_le hy.1)
  have hcont : ContinuousOn push L :=
    ((continuous_const.max (continuous_const.min continuous_norm)).continuousOn.div
      continuous_norm.continuousOn fun x hx ↦ norm_ne_zero_iff.2 hx.2).smul continuousOn_id
  let back : C(↥({y : E3 | ‖y‖ ∈ Icc a b} ∩ {y | y 2 ≤ 0}), L) :=
    ⟨fun y ↦ ⟨y, y.2.2, hne y y.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  let ret : C(L, ↥({y : E3 | ‖y‖ ∈ Icc a b} ∩ {y | y 2 ≤ 0})) :=
    ⟨hmem.restrict push L _, hcont.mapsToRestrict hmem⟩
  have hid : ContinuousMap.id _ = ret.comp back := ContinuousMap.ext fun y ↦ Subtype.ext <| by
    show (y : E3) = (max a (min b ‖(y : E3)‖) / ‖(y : E3)‖) • (y : E3)
    rw [min_eq_right y.2.1.2, max_eq_right y.2.1.1,
      div_self (norm_ne_zero_iff.2 (hne y y.2.1)), one_smul]
  have : ContractibleSpace ↥({y : E3 | ‖y‖ ∈ Icc a b} ∩ {y | y 2 ≤ 0}) := by
    rw [contractible_iff_id_nullhomotopic, hid]
    obtain ⟨z, hz⟩ := id_nullhomotopic L
    exact ⟨ret z, ((ContinuousMap.Homotopic.refl ret).comp hz).comp (.refl back)⟩
  show SimplyConnectedSpace ↥({y : E3 | ‖y‖ ∈ Icc a b} ∩ {y | y 2 ≤ 0})
  infer_instance

/-- Two points of the lower half of a shell are joined in it. -/
theorem joinedIn_lowerShell (ha : 0 < a) {x y : E3} (hx : ‖x‖ ∈ Icc a b) (hx' : x 2 ≤ 0)
    (hy : ‖y‖ ∈ Icc a b) (hy' : y 2 ≤ 0) :
    JoinedIn ({y : E3 | ‖y‖ ∈ Icc a b} ∩ {y | y 2 ≤ 0}) x y :=
  (isSimplyConnected_lowerShell ha (hx.1.trans hx.2)).isPathConnected.joinedIn x ⟨hx, hx'⟩ y
    ⟨hy, hy'⟩

/-- Two adjacent shells make one shell. -/
theorem shell_union_shell (hab : a ≤ b) (hbc : b ≤ c) :
    {y : E3 | ‖y‖ ∈ Icc a b} ∪ {y : E3 | ‖y‖ ∈ Icc b c} = {y : E3 | ‖y‖ ∈ Icc a c} := by
  rw [← Icc_union_Icc_eq_Icc hab hbc]
  rfl

end Canon.PantsShell

end
