import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.DualIn
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightReach
import Canon.TangleGeneral.Higher.Proofs.Meets.DualMeetData

/-!
# The data along the axes at the chosen maps with any factor

Over intervals whose span in the direction of the axis is within four times the entry of the chosen
map, the second derivatives of the cubic of the end are at most twelve over the square of the
entry.  So at the time one the graphs of moves to the chosen maps have their data along the axes in
the class of the slopes of the meet with any factors of at least one at both ends: the factor at
the end can come down once the intervals have moved in.

## Main results

* `TangleGeneral.Higher.IsMeetEndAt.abs_deriv_deriv_endProfile_mul_le`: the bound.
* `TangleGeneral.Higher.IsMeetEndAt.exists_hasMemberAxisData_one`: **the data at the time one.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open CobordismGeneral.Generation (rowDir)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- The second derivative of a function read at quotients by a number. -/
theorem deriv_deriv_comp_div (f : ℝ → ℝ) (c x : ℝ) :
    deriv (deriv fun x ↦ f (x / c)) x = deriv (deriv f) (x / c) / c / c := by
  simp only [div_eq_inv_mul]
  rw [show (deriv fun x ↦ f (c⁻¹ * x)) = fun x ↦ c⁻¹ * deriv f (c⁻¹ * x) from
    funext fun x ↦ deriv_comp_mul_left .., deriv_const_mul_field, deriv_comp_mul_left]
  simp

variable {k m : ℕ} {p : Fin (m + 1 + 1)} {ι : Type} [Fintype ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {a₀ : ι} (hp : (p : ℕ) ≤ m)
  (ha₀ : g a₀ = 1) {L : SimplexCategoryᵒᵖ} {D : DualEnds k (m + 1) (p : ℕ) L.unop.len}
  {z : (meetFrameSet p g : SSet.{0}).obj L} {s : ExtSimplex L.unop.len}

/-- **Within four times the entry the second derivatives of the cubic of the end are at most twelve
over its square.** -/
theorem IsMeetEndAt.abs_deriv_deriv_endProfile_mul_le (he : IsMeetEndAt ⟨a₀, ha₀⟩ D z s) {Y : ℝ}
    (hY : |Y| ≤ 4 * axisEntry (meetMap p ⟨a₀, ha₀⟩ (startDir (smoothPoint z s).1))) :
    |deriv (deriv fun X ↦ D.endProfile (X, s.1)) Y| *
        axisEntry (meetMap p ⟨a₀, ha₀⟩ (startDir (smoothPoint z s).1)) ^ 2 ≤ 12 := by
  set a := axisEntry (meetMap p ⟨a₀, ha₀⟩ (startDir (smoothPoint z s).1))
  obtain ⟨δ, hA⟩ := exists_isRowPositive_meetMap ⟨a₀, ha₀⟩ (smoothPoint z s).2
  have ha : 0 < a := hA.axisEntry_pos
  have hc : |TangleGeneral.Generation.chirality true| = 1 := by
    simp [TangleGeneral.Generation.chirality]
  rw [show (fun X ↦ D.endProfile (X, s.1)) =
      fun X ↦ (fun x ↦ pairAxisProfile true (fun _ ↦ 0) (x, s.1)) (X / a) from funext he.profile,
    deriv_deriv_comp_div (fun x ↦ pairAxisProfile true (fun _ ↦ 0) (x, s.1)) a Y,
    (deriv_pairAxisProfile true (fun _ ↦ 0) s.1 (Y / a)).2.1]
  rw [abs_div, abs_div, abs_mul, abs_mul, hc, abs_div, abs_of_pos ha,
    abs_of_pos (show (0 : ℝ) < 3 by norm_num), mul_one]
  field_simp
  nlinarith

variable {ax : Fin (k + (m + 1))} {Y : Type} [TopologicalSpace Y]
  {π : C(Y, Plane k (m + 1 + 1))} {kk kk' : Fin (k + (m + 1 + 1)) → ℕ}
  {ρ : LabelledSimplex (r := 0) (e := k) (n := m + 1 + 1) (pathStart (markProj π (Mark k (m + 1))))
    kk' L.unop.len}
  {o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (m + 1 + 1))))}
  (ho : ∀ s, o s ∈ fibre ρ.M s) (m₁ : C(ExtSimplex L.unop.len, Mark k (m + 1)))

include hp in
/-- **The data along the axes at the time one** over intervals within four times the entry in the
direction of the axis, for factors of at least one at both ends. -/
theorem IsMeetEndAt.exists_hasMemberAxisData_one (he : IsMeetEndAt ⟨a₀, ha₀⟩ D z s)
    (h : IsDualEnds (fun a ↦ slopeMatrix p (g a)) a₀ D) (hax : (ax : ℕ) + 1 = k + (m + 1))
    (hv : ∀ s, (sourcePlanes ho s).1 (verticalVector k (m + 1)) ≠ 0)
    {J : ∀ a, IntSimplex (kk a) L.unop.len}
    (hJ : IsPlanePlaced (D.timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ fun _ ↦ 1).centre
      (D.timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ fun _ ↦ 1).plane
      ((D.timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ fun _ ↦ 1).timedHeight ax fun _ ↦ 0) J)
    (hU : ∀ u : ExtSimplex L.unop.len, IsSourcePlane (D.plane u.1) ax
      (pathStart (markProj π (Mark k (m + 1))) (ρ.label ⟨(o u, u), ho u⟩)))
    {a : ExtSimplex L.unop.len → ℝ}
    (hsrc : ∀ v, (pathStart (markProj π (Mark k (m + 1))) (ρ.label ⟨(o s, s), ho s⟩)).1 v = 0 ↔
      ∃ y, D.plane s.1 y = y ∧ euclidVectorL (k + (m + 1 + 1)) (slopeLift ax (a s) *ᵥ y) = v)
    (hwt₀ : (ρ.label ⟨(o s, s), ho s⟩).1.1.2.2.2 = 0) (hwt₁ : (m₁ s).2.2 = 0)
    (hlo : -(4 * axisEntry (meetMap p ⟨a₀, ha₀⟩ (startDir (smoothPoint z s).1))) ≤
      (J ax.castSucc).a 0 s)
    (hhi : (J ax.castSucc).b (Fin.last _) s ≤
      4 * axisEntry (meetMap p ⟨a₀, ha₀⟩ (startDir (smoothPoint z s).1)))
    (hstart : 1 ≤ D.startFactor s.1) (hfinish : 1 ≤ D.endFactor s.1) :
    ∃ dom φ G sh, IsBirthChart (l := 0) p
        (memberOverPoint (dualGraph h (markTwistAction k (m + 1)) hJ
          (changeValues (D.valueMap h ho hv m₁ fun _ ↦ 1) ρ) o ho hU).M s) dom φ G sh ∧
      HasMemberAxisData p (IsPairClass g (p : ℕ))
        (simplexMembers (dualGraph h (markTwistAction k (m + 1)) hJ
          (changeValues (D.valueMap h ho hv m₁ fun _ ↦ 1) ρ) o ho hU) s) dom φ G := by
  set A := axisEntry (meetMap p ⟨a₀, ha₀⟩ (startDir (smoothPoint z s).1))
  obtain ⟨δ, hA⟩ := exists_isRowPositive_meetMap ⟨a₀, ha₀⟩ (smoothPoint z s).2
  have hA₀ : 0 < A := hA.axisEntry_pos
  have hτ : StraightFrame.moveTime (fun _ ↦ (1 : ℝ)) s.1 = 1 := by
    simp [StraightFrame.moveTime, acrossScale_one]
  have hR₀ : ∀ (b : Fin ((p : ℕ) + 1)) (r : Fin (k + (m + 1))), (p : ℕ) + 1 ≤ m + 1 + b →
      (r : ℕ) = k + (m + 1) + b - ((p : ℕ) + 1) → ∀ y,
        (slopeMatrix p (g a₀) *ᵥ y) b = y r := fun b r _ hr y ↦ by
    rw [ha₀]
    exact slopeMatrix_one_mulVec hp b hr y
  refine h.exists_hasMemberAxisData_valueMap (C := 12 / A ^ 2) ho m₁ rfl (Nat.succ_pos m) hax hR₀
    hv (fun b y c _ ↦ slopeMatrix_mulVec_rowDir hp (g b) c y) hJ hU hsrc hwt₀ hwt₁ (fun X hX ↦ ?_)
    (fun hσ ↦ absurd hσ ?_) fun hc1 c hc _ b ↦ ?_
  · simp only [IsDualEnds.profile_timedFrame_one]
    rw [le_div_iff₀ (pow_pos hA₀ 2)]
    refine he.abs_deriv_deriv_endProfile_mul_le ha₀ ?_
    have hX' := mem_Ioo.2 (hX (axisDir k (m + 1)))
    dsimp only at hX'
    rw [(h.isStraightFrame_timedFrame _).axisPoint_axisDir (Nat.succ_pos m) hax a₀
      (fun c r hc hr ↦ IsDualEnds.readSlopes_apply _ (hR₀ c r hc hr) s.1)] at hX'
    rw [show axisDir k (m + 1) = ax.castSucc from Fin.ext (by simp [axisDir]; omega)] at hX'
    exact abs_le.2 ⟨hlo.trans hX'.1.le, hX'.2.le.trans hhi⟩
  · show pieceClock 1 (StraightFrame.moveTime (fun _ ↦ (1 : ℝ)) s.1) ≠ 0
    rw [hτ, pieceClock_one (show 1 ≤ 2 by norm_num)]
    exact one_ne_zero
  · have hbound : ∀ f : ℝ, 1 ≤ f → -(meetConeBound * f) ≤ c * A ^ 2 := fun f hf ↦ by
      rw [le_div_iff₀ (pow_pos hA₀ 2)] at hc
      simp only [meetConeBound]
      nlinarith [neg_abs_le c, sq_nonneg A]
    refine ⟨?_, he.isSlopeForm_endModel hp ha₀ h hc1 (hbound _ hfinish) b⟩
    refine h.isSlopeForm_meetEnd hp ⟨a₀, ha₀⟩ (smoothPoint z s).2 (by simp [ha₀]) hc1 he.framing
      he.product (b := b) (a := b) rfl ?_ ?_ (h.startFactor_pos _) (hbound _ hstart)
    · exact ((h.isDualFields_fieldsAt _ (DualEnds.contDiff_moveTime _)).scale_pos _).le
    · refine ((h.isDualFields_fieldsAt _ (DualEnds.contDiff_moveTime _)).scale_le _).trans ?_
      exact (slopeScale_le_one _ _).trans (by norm_num [meetConeBound])

end TangleGeneral.Higher
