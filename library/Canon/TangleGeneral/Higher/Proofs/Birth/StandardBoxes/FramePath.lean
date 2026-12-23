import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.FarWalls
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightFrame
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.StagedPath

/-!
# The saddles of a straight move

Where a slope reads the horizontal coordinates with a time, the members of a straight move are
saddles: across the axis the span meets the vanishing of the rows with the sign of the complement,
and stationary off the rows the form is negative.  So walls far enough hold all of them, and over
intervals between walls the move is placed at all times.

## Main definitions

* `TangleGeneral.Higher.StraightFrame.unitSpeed`, `acrossMap`, `restMap`: the fields.
* `TangleGeneral.Higher.IsStraightFrame.saddlePath`: the path of the members.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.isSaddle_saddlePath`: **they are saddles.**
* `TangleGeneral.Higher.IsStraightFrame.isPlanePlaced_of_walled`: **placed between walls.**
-/

open Matrix Set HigherBord
open scoped ContDiff unitInterval

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ}

/-- The sign of the forms where the rows vanish, negative only when no direction is after them. -/
def straightRestSign (n i : ℕ) : ℝ :=
  if i < n then 1 else -1

/-- **On the span across the axis an aligned form is negative.** -/
theorem IsAlignedBirthForm.neg_of_mem_span {d : ℕ} {B : Matrix (Fin (i + 1)) (Fin d) ℝ}
    {v : Fin d → ℝ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : IsAlignedBirthForm B v H)
    (hv : rowProjection B *ᵥ v = v) {u : Fin d → ℝ} (hu : rowProjection B *ᵥ u = u)
    (hne : ∀ a : ℝ, u ≠ a • v) : u ⬝ᵥ H *ᵥ u < 0 := by
  have hv0 : v ⬝ᵥ v = 0 → v = 0 := dotProduct_self_eq_zero.1
  set a := (u ⬝ᵥ v) / (v ⬝ᵥ v)
  set m := u - a • v with hm
  have hfix : Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ m)) = m := by
    rw [mulVec_mulVec, mulVec_mulVec, ← rowProjection, hm, mulVec_sub, mulVec_smul, hu, hv]
  have hmv : m ⬝ᵥ v = 0 := by
    rcases eq_or_ne (v ⬝ᵥ v) 0 with h0 | h0
    · simp [hv0 h0]
    · rw [hm, sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ h0, sub_self]
  have hkv : v ⬝ᵥ H *ᵥ m = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hH.symm, hH.kernel, zero_dotProduct]
  have hm0 : m ≠ 0 := fun h0 ↦ hne a (sub_eq_zero.1 h0)
  have := hH.neg ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ m)) (by rwa [hfix]) (by rwa [hfix])
  rw [hfix] at this
  rwa [show u = m + a • v by rw [hm, sub_add_cancel], mulVec_add, mulVec_smul, hH.kernel,
    smul_zero, add_zero, add_dotProduct, smul_dotProduct, hkv, smul_zero, add_zero]

namespace StraightFrame

variable (F : StraightFrame k n i l) (ax : Fin (k + n))

/-- The velocity along the axis with unit axis coordinate. -/
def unitSpeed (τ : ℝ) (u : Fin (l + 1) → ℝ) : Fin (k + n) → ℝ :=
  let v := F.lift u (straightPathAxis (F.rows u) (F.axis u) (pieceClock 1 τ))
  (v ax)⁻¹ • v

/-- The map onto the plane across the axis. -/
def acrossMap (τ : ℝ) (u : Fin (l + 1) → ℝ) : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) :=
  F.plane u - ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + n) ↦ ℝ) ax).comp
    (F.plane u)).smulRight (F.unitSpeed ax τ u)

variable (R : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ)

/-- The values of the slope which read horizontal coordinates with a time. -/
def timedRows (u : Fin (l + 1) → ℝ) : (Fin (k + n) → ℝ) →L[ℝ] (Fin (i + 1) → ℝ) :=
  ContinuousLinearMap.pi fun a ↦ if i + 1 ≤ n + (a : ℕ) then
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (i + 1) ↦ ℝ) a).comp
      ((LinearMap.toContinuousLinearMap R.mulVecLin).comp (F.read u)) else 0

/-- The vectors of the span with given values of the slope. -/
def spanLift (u : Fin (l + 1) → ℝ) : (Fin (i + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) :=
  (F.lift u).comp
    (LinearMap.toContinuousLinearMap ((F.rows u)ᵀ * (R * (F.rows u)ᵀ)⁻¹).mulVecLin)

/-- The map onto the vectors across the axis which vanish at the rows. -/
def restMap (τ : ℝ) (u : Fin (l + 1) → ℝ) : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) :=
  (ContinuousLinearMap.id ℝ _ - (F.spanLift R u).comp (F.timedRows R u)).comp
    (F.acrossMap ax τ u)

/-- The form across the axis on horizontal vectors. -/
def rawForm (τ : ℝ) (u : Fin (l + 1) → ℝ) :
    (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) →L[ℝ] ℝ :=
  (matrixForm ((1 / 2 : ℝ) • F.formAt τ u)).bilinearComp (F.read u) (F.read u)

/-- Its values. -/
theorem rawForm_apply (τ : ℝ) (u : Fin (l + 1) → ℝ) (z z' : Fin (k + n) → ℝ) :
    F.rawForm τ u z z' = 1 / 2 * (F.read u z ⬝ᵥ F.formAt τ u *ᵥ F.read u z') := by
  simp [rawForm, matrixForm_apply, smul_mulVec, dotProduct_smul]

end StraightFrame

namespace IsStraightFrame

variable {ι : Type*} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i l} (h : IsStraightFrame R F) {ax : Fin (k + n)} {a₀ : ι}

include h

/-- The values of the slope on a vector of the span. -/
theorem timedRows_spanLift (u : Fin (l + 1) → ℝ) (y : Fin (i + 1) → ℝ) (a : Fin (i + 1)) :
    (R u a₀ *ᵥ F.read u (F.spanLift (R u a₀) u y)) a = y a := by
  have hp : PairsPositively (R u a₀) (F.rows u) :=
    (h.isAligned u).pairsPositively (h.axis_span u)
      (fun e ↦ by simpa [e] using h.axis_dual u) (h.isUnit_det u) (h.isSlopeForm u a₀)
  simp only [StraightFrame.spanLift, ContinuousLinearMap.comp_apply, h.read_lift,
    LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc,
    mul_nonsing_inv _ hp.isUnit_det, one_mulVec]

variable (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
  (hR : ∀ (s : ExtSimplex l) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
include hax hn hR

/-- The axis moves along the axis coordinate. -/
theorem lift_axis_pos (τ : ℝ) (s : ExtSimplex l) :
    0 < F.lift s.1 (straightPathAxis (F.rows s.1) (F.axis s.1) (pieceClock 1 τ)) ax := by
  have := ((h.straightPath_mem τ s.1).1 a₀).2.1
  rwa [hR s (Fin.last i) ax (by simp; omega) (by simp; omega)] at this

/-- Its unit velocity has unit axis coordinate. -/
theorem unitSpeed_axis (τ : ℝ) (s : ExtSimplex l) : F.unitSpeed ax τ s.1 ax = 1 :=
  inv_mul_cancel₀ (h.lift_axis_pos hax hn hR τ s).ne'

omit hax hn hR in
/-- It lies in the plane. -/
theorem plane_unitSpeed (τ : ℝ) (s : ExtSimplex l) :
    F.plane s.1 (F.unitSpeed ax τ s.1) = F.unitSpeed ax τ s.1 := by
  simp only [StraightFrame.unitSpeed, map_smul, h.plane_straightPathAxis]

omit hax hn hR in
/-- The form kills it. -/
theorem rawForm_unitSpeed (τ : ℝ) (s : ExtSimplex l) (z : Fin (k + n) → ℝ) :
    F.rawForm τ s.1 z (F.unitSpeed ax τ s.1) = 0 := by
  simp [StraightFrame.rawForm_apply, StraightFrame.unitSpeed, h.read_lift,
    (h.straightPath_mem τ s.1).2.1.kernel]

omit hax hn hR in
/-- The form is symmetrical. -/
theorem rawForm_comm (τ : ℝ) (u : Fin (l + 1) → ℝ) (z z' : Fin (k + n) → ℝ) :
    F.rawForm τ u z z' = F.rawForm τ u z' z := by
  rw [StraightFrame.rawForm_apply, StraightFrame.rawForm_apply, dotProduct_comm,
    ← vecMul_transpose, (h.straightPath_mem τ u).2.1.symm, ← dotProduct_mulVec]

/-- **The vectors which the map onto the plane across the axis fixes.** -/
theorem acrossMap_eq_self_iff (τ : ℝ) (s : ExtSimplex l) (z : Fin (k + n) → ℝ) :
    F.acrossMap ax τ s.1 z = z ↔ F.plane s.1 z = z ∧ z ax = 0 := by
  have e : ∀ z, F.acrossMap ax τ s.1 z =
      F.plane s.1 z - F.plane s.1 z ax • F.unitSpeed ax τ s.1 := fun z ↦ rfl
  refine ⟨fun hz ↦ ⟨?_, ?_⟩, fun ⟨hP, h0⟩ ↦ by rw [e, hP, h0, zero_smul, sub_zero]⟩
  · conv_lhs => rw [← hz, e]
    rw [map_sub, map_smul, h.isPlaneField.idem, h.plane_unitSpeed, ← e, hz]
  · rw [← hz, e]
    simp [h.unitSpeed_axis hax hn hR]

omit hax hn hR in
/-- Vectors of the span lie in the plane. -/
theorem plane_spanLift (s : ExtSimplex l) (R' : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ)
    (y : Fin (i + 1) → ℝ) : F.plane s.1 (F.spanLift R' s.1 y) = F.spanLift R' s.1 y := by
  simp only [StraightFrame.spanLift, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, ← mulVec_mulVec, h.span_mem]

omit [Fintype ι] h hax hn in
/-- The rows of the slope at horizontal directions with a time. -/
theorem slope_row (s : ExtSimplex l) {p : Fin (n + 1)} (hp : (p : ℕ) = i) {r : Fin (k + n)}
    (hr : k ≤ (r : ℕ) ∧ k + n ≤ (r : ℕ) + p + 1) :
    ∃ a : Fin (i + 1), i + 1 ≤ n + (a : ℕ) ∧ (a : ℕ) = (r : ℕ) + p + 1 - (k + n) ∧
      ∀ x, (R s.1 a₀ *ᵥ x) a = F.lift s.1 x r := by
  have := r.isLt
  refine ⟨⟨(r : ℕ) + p + 1 - (k + n), by omega⟩, by simp only []; omega, rfl,
    hR s _ r (by simp only []; omega) (by simp only []; omega)⟩

omit hax hn in
/-- On vectors which vanish at the rows and at the axis the timed rows vanish. -/
theorem timedRows_eq_zero (s : ExtSimplex l) {p : Fin (n + 1)} (hp : (p : ℕ) = i)
    (hax : (ax : ℕ) + 1 = k + n) {z : Fin (k + n) → ℝ} (h0 : z ax = 0)
    (hz : ∀ r, IsLowerRow p r → z r = 0) : F.timedRows (R s.1 a₀) s.1 z = 0 := by
  funext a
  simp only [StraightFrame.timedRows, ContinuousLinearMap.coe_pi', Pi.zero_apply]
  split_ifs with ha
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', mulVecLin_apply]
    have := a.isLt
    rw [hR s a ⟨k + n + a - (i + 1), by omega⟩ ha rfl, h.lift_read]
    rcases eq_or_ne (a : ℕ) i with e | e
    · rwa [show (⟨k + n + a - (i + 1), by omega⟩ : Fin (k + n)) = ax from
        Fin.ext (by simp only []; omega)]
    · exact hz _ ⟨by simp only []; omega, by simp only []; omega, by simp only []; omega⟩
  · rfl

/-- **In the span across the axis the form is negative.** -/
theorem rawForm_neg (τ : ℝ) (s : ExtSimplex l) {z : Fin (k + n) → ℝ} (h0 : z ax = 0)
    (hne : z ≠ 0) (hspan : rowProjection (F.rows s.1) *ᵥ F.read s.1 z = F.read s.1 z) :
    F.rawForm τ s.1 z z < 0 := by
  obtain ⟨hv, hH, -⟩ := h.straightPath_mem τ s.1
  rw [StraightFrame.rawForm_apply]
  have := hH.neg_of_mem_span (hv a₀).1 hspan fun a ha ↦ by
    have e₁ : z ax = a * F.lift s.1 (straightPathAxis (F.rows s.1) (F.axis s.1)
        (pieceClock 1 τ)) ax := by
      rw [← h.lift_read s.1 z, ha, map_smul]
      rfl
    rw [h0] at e₁
    rcases mul_eq_zero.1 e₁.symm with rfl | e₂
    · rw [zero_smul] at ha
      exact hne (by rw [← h.lift_read s.1 z, ha, map_zero])
    · exact (h.lift_axis_pos hax hn hR τ s).ne' e₂
  linarith

variable {p : Fin (n + 1)} (hp : (p : ℕ) = i)
include hp

omit hax hn hR in
/-- When no direction is after the rows the plane is the span. -/
theorem rowProjection_read (hin : ¬i < n) (s : ExtSimplex l) {z : Fin (k + n) → ℝ}
    (hz : F.plane s.1 z = z) :
    rowProjection (F.rows s.1) *ᵥ F.read s.1 z = F.read s.1 z := by
  have hB := h.isUnit_det s.1
  let f : (Fin (i + 1) → ℝ) →ₗ[ℝ] (Fin (k + n) → ℝ) :=
    (F.lift s.1).toLinearMap.comp (F.rows s.1)ᵀ.mulVecLin
  have hf : Function.Injective f := fun c c' e ↦ by
    have e' := congrArg (fun y ↦ F.rows s.1 *ᵥ F.read s.1 y) e
    simp only [f, LinearMap.comp_apply, mulVecLin_apply, ContinuousLinearMap.coe_coe,
      h.read_lift, mulVec_mulVec] at e'
    exact mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hB) e'
  have hle : LinearMap.range f ≤ LinearMap.range (F.plane s.1).toLinearMap := by
    rintro _ ⟨c, rfl⟩
    exact ⟨_, h.span_mem s c⟩
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [LinearMap.finrank_range_of_inj hf, h.isPlaneField.finrank_range, Module.finrank_fin_fun]
    omega)
  obtain ⟨c, hc⟩ : z ∈ LinearMap.range f := heq.ge ⟨z, hz⟩
  rw [← hc]
  simp only [f, LinearMap.comp_apply, mulVecLin_apply, ContinuousLinearMap.coe_coe, h.read_lift]
  exact rowProjection_mulVec_transpose hB c

/-- **What the map onto the vectors off the rows gives.** -/
theorem restMap_mem (τ : ℝ) (s : ExtSimplex l) (z : Fin (k + n) → ℝ) :
    F.acrossMap ax τ s.1 (F.restMap ax (R s.1 a₀) τ s.1 z) =
        F.restMap ax (R s.1 a₀) τ s.1 z ∧
      ∀ r, IsLowerRow p r → F.restMap ax (R s.1 a₀) τ s.1 z r = 0 := by
  set z' := F.acrossMap ax τ s.1 z with hz'
  set m := F.timedRows (R s.1 a₀) s.1 z' with hm
  have e : F.restMap ax (R s.1 a₀) τ s.1 z = z' - F.spanLift (R s.1 a₀) s.1 m := rfl
  have hz : F.plane s.1 z' = z' ∧ z' ax = 0 := by
    have hA : z' = F.plane s.1 z - F.plane s.1 z ax • F.unitSpeed ax τ s.1 := rfl
    constructor
    · rw [hA, map_sub, map_smul, h.isPlaneField.idem, h.plane_unitSpeed]
    · rw [hA]
      simp [h.unitSpeed_axis hax hn hR]
  have hread : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + (a : ℕ) →
      (r : ℕ) = k + n + a - (i + 1) → F.restMap ax (R s.1 a₀) τ s.1 z r = 0 := fun a r ha hr ↦ by
    have e₁ := hR s a r ha hr
    have hl : ∀ y, y r = (R s.1 a₀ *ᵥ F.read s.1 y) a := fun y ↦ by rw [e₁, h.lift_read]
    refine (hl _).trans ?_
    rw [e, map_sub, mulVec_sub, Pi.sub_apply, h.timedRows_spanLift]
    simp [hm, StraightFrame.timedRows, show i < n + (a : ℕ) by omega]
  refine ⟨(h.acrossMap_eq_self_iff hax hn hR τ s _).2 ⟨?_, ?_⟩, fun r hr ↦ ?_⟩
  · rw [e, map_sub, hz.1, h.plane_spanLift]
  · exact hread (Fin.last i) ax (by simp; omega) (by simp; omega)
  · obtain ⟨a, ha, hav, -⟩ := slope_row (p := p) hR s hp ⟨hr.1, hr.2.1⟩
    exact hread a r ha (by have := hr.2.1; omega)

/-- **Off the rows the form has the sign.** -/
theorem rest_pos (τ : ℝ) (s : ExtSimplex l) {z : Fin (k + n) → ℝ}
    (hz : F.plane s.1 z = z) (h0 : z ax = 0) (hrows : ∀ r, IsLowerRow p r → z r = 0)
    (hne : z ≠ 0) : 0 < straightRestSign n i * F.rawForm τ s.1 z z := by
  set u := F.read s.1 z with hu
  have hu0 : u ≠ 0 := fun e ↦ hne (by rw [← h.lift_read s.1 z, ← hu, e, map_zero])
  obtain ⟨hv, hH, hS⟩ := h.straightPath_mem τ s.1
  rw [StraightFrame.rawForm_apply, ← hu, straightRestSign]
  split_ifs with hin
  · -- the slope kills it
    have hRu : R s.1 a₀ *ᵥ u = 0 := funext fun a ↦ by
      have := congrFun (h.timedRows_eq_zero hR s hp hax h0 hrows) a
      simpa [StraightFrame.timedRows, show i < n + (a : ℕ) by omega, hu] using this
    have hpos : 0 < u ⬝ᵥ F.formAt τ s.1 *ᵥ u := by
      by_contra hle
      have := hS a₀ u hu0 (not_lt.1 hle)
      simp [hRu] at this
    linarith
  · have := h.rawForm_neg hax hn hR τ s h0 hne (h.rowProjection_read hp hin s hz)
    rw [StraightFrame.rawForm_apply, ← hu] at this
    linarith

/-- **Where it is stationary off the rows the form is negative.** -/
theorem neg_of_stationary (τ : ℝ) (s : ExtSimplex l) {z : Fin (k + n) → ℝ}
    (hz : F.plane s.1 z = z) (h0 : z ax = 0)
    (hst : ∀ w, F.rawForm τ s.1 z (F.restMap ax (R s.1 a₀) τ s.1 w) = 0) (hne : z ≠ 0) :
    F.rawForm τ s.1 z z < 0 := by
  rcases lt_or_ge i n with hin | hin
  swap
  · exact h.rawForm_neg hax hn hR τ s h0 hne (h.rowProjection_read hp (not_lt.2 hin) s hz)
  obtain ⟨hv, hH, -⟩ := h.straightPath_mem τ s.1
  set r := F.restMap ax (R s.1 a₀) τ s.1 z with hr
  set b := F.spanLift (R s.1 a₀) s.1 (F.timedRows (R s.1 a₀) s.1 z) with hb
  have hA := (h.acrossMap_eq_self_iff hax hn hR τ s z).2 ⟨hz, h0⟩
  have hsum : z = b + r := by
    rw [hr, hb]
    simp [StraightFrame.restMap, hA]
  have hbspan : rowProjection (F.rows s.1) *ᵥ F.read s.1 b = F.read s.1 b := by
    simp only [hb, StraightFrame.spanLift, ContinuousLinearMap.comp_apply, h.read_lift,
      LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, ← mulVec_mulVec]
    exact rowProjection_mulVec_transpose (h.isUnit_det _) _
  rcases eq_or_ne r 0 with hr' | hr'
  · refine h.rawForm_neg hax hn hR τ s h0 hne ?_
    rwa [hsum, hr', add_zero]
  obtain ⟨hrA, hrows⟩ := h.restMap_mem hax hn hR hp τ s z
  obtain ⟨hrP, hr0⟩ := (h.acrossMap_eq_self_iff hax hn hR τ s _).1 hrA
  have hpos := h.rest_pos hax hn hR hp τ s hrP hr0 hrows hr'
  rw [straightRestSign, if_pos hin, one_mul] at hpos
  have hzr : F.rawForm τ s.1 z r = 0 := hst z
  have e₁ : F.rawForm τ s.1 b r = -F.rawForm τ s.1 r r := by
    rw [hsum, map_add, _root_.add_apply] at hzr
    linarith
  have hb_le : F.rawForm τ s.1 b b ≤ 0 := by
    rw [StraightFrame.rawForm_apply]
    linarith [hH.nonpos (hv a₀).1 (ne_zero_of_mem_slopeCone (hv a₀)) hbspan]
  rw [hsum]
  simp only [map_add, _root_.add_apply]
  rw [h.rawForm_comm τ s.1 r b, e₁]
  linarith

omit hax hn hR hp in
/-- The axes on the way vary continuously. -/
theorem continuous_axisAt : Continuous fun q : ExtSimplex l × I ↦
    straightPathAxis (F.rows q.1.1) (F.axis q.1.1) (pieceClock 1 q.2) := by
  refine continuous_pi fun e ↦ ?_
  have hd : ∀ u : Fin (l + 1) → ℝ, ContinuousAt (fun u ↦ dualRow (F.rows u) (Fin.last i) e) u :=
    fun u ↦ (contDiffAt_dualRow (fun a b ↦ (h.contDiff_rows a b).contDiffAt) (h.isUnit_det u)
      (Fin.last i) e).continuousAt
  have hb : Continuous fun q : ExtSimplex l × I ↦ pieceClock 1 (q.2 : ℝ) :=
    (contDiff_pieceClock 1).continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hs : Continuous fun q : ExtSimplex l × I ↦ q.1.1 :=
    continuous_subtype_val.comp continuous_fst
  simp only [straightPathAxis, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ((continuous_const.sub hb).mul ((h.contDiff_axis e).continuous.comp hs)).add
    (hb.mul ((continuous_iff_continuousAt.2 hd).comp hs))

omit hp in
/-- The unit velocities vary continuously. -/
theorem continuous_unitSpeed :
    Continuous fun q : ExtSimplex l × I ↦ F.unitSpeed ax q.2 q.1.1 := by
  have hv := (h.continuous_lift.comp (continuous_subtype_val.comp continuous_fst)).clm_apply
    h.continuous_axisAt
  exact (Continuous.inv₀ ((continuous_apply ax).comp hv)
    fun q ↦ (h.lift_axis_pos hax hn hR q.2 q.1).ne').smul hv

omit hp in
/-- The maps across vary continuously. -/
theorem continuous_acrossMap :
    Continuous fun q : ExtSimplex l × I ↦ F.acrossMap ax q.2 q.1.1 := by
  have hP : Continuous fun q : ExtSimplex l × I ↦ F.plane q.1.1 :=
    h.isPlaneField.contDiff.continuous.comp (continuous_subtype_val.comp continuous_fst)
  refine continuous_clm_apply.2 fun z ↦ ?_
  have hz := hP.clm_apply (continuous_const (y := z))
  exact hz.sub (((continuous_apply ax).comp hz).smul (h.continuous_unitSpeed hax hn hR))

omit hp in
/-- So do those onto the vectors off the rows. -/
theorem continuous_restMap
    (hRc : ∀ a b, Continuous fun s : ExtSimplex l ↦ R s.1 a₀ a b) :
    Continuous fun q : ExtSimplex l × I ↦ F.restMap ax (R q.1.1 a₀) q.2 q.1.1 := by
  have hs : Continuous fun q : ExtSimplex l × I ↦ q.1.1 :=
    continuous_subtype_val.comp continuous_fst
  have hM : Continuous fun q : ExtSimplex l × I ↦ R q.1.1 a₀ :=
    continuous_pi fun a ↦ continuous_pi fun b ↦ (hRc a b).comp continuous_fst
  have hB : Continuous fun q : ExtSimplex l × I ↦ F.rows q.1.1 :=
    continuous_pi fun a ↦ continuous_pi fun b ↦ (h.contDiff_rows a b).continuous.comp hs
  have hRB := hM.matrix_mul hB.matrix_transpose
  have hdet : ∀ q : ExtSimplex l × I,
      (R q.1.1 a₀ * (F.rows q.1.1)ᵀ).det ≠ 0 := fun q ↦
    isUnit_iff_ne_zero.1 ((h.isAligned _).pairsPositively (h.axis_span _)
      (fun e ↦ by simpa [e] using h.axis_dual q.1.1) (h.isUnit_det _)
      (h.isSlopeForm _ a₀)).isUnit_det
  have hinv : Continuous fun q : ExtSimplex l × I ↦ (R q.1.1 a₀ * (F.rows q.1.1)ᵀ)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hRB.matrix_det.inv₀ hdet).smul hRB.matrix_adjugate
  refine continuous_clm_apply.2 fun z ↦ ?_
  have hz := (h.continuous_acrossMap hax hn hR).clm_apply (continuous_const (y := z))
  refine hz.sub (((h.continuous_lift.comp hs).clm_apply ((hB.matrix_transpose.matrix_mul
    hinv).matrix_mulVec ?_)))
  refine continuous_pi fun a ↦ ?_
  have e : ∀ (M : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) (u : Fin (l + 1) → ℝ)
      (x : Fin (k + n) → ℝ),
      F.timedRows M u x a = if i + 1 ≤ n + (a : ℕ) then (M *ᵥ F.read u x) a else 0 :=
    fun M u x ↦ by
      simp only [StraightFrame.timedRows, ContinuousLinearMap.pi_apply]
      split_ifs <;> rfl
  refine Continuous.congr ?_ fun q ↦ (e _ _ _).symm
  split_ifs
  · exact (continuous_apply a).comp
      (hM.matrix_mulVec ((h.contDiff_read.continuous.comp hs).clm_apply hz))
  · exact continuous_const

omit hp in
/-- **The path of the members of a straight move.** -/
def saddlePath (hRc : ∀ a b, Continuous fun s : ExtSimplex l ↦ R s.1 a₀ a b) :
    SaddlePath k n (ExtSimplex l) I where
  centre := ⟨fun q ↦ F.centre q.1.1 - F.centre q.1.1 ax • F.unitSpeed ax q.2 q.1.1, by
    have hc := h.contDiff_centre.continuous.comp
      ((continuous_subtype_val.comp continuous_fst) :
        Continuous fun q : ExtSimplex l × I ↦ q.1.1)
    exact hc.sub (((continuous_apply ax).comp hc).smul (h.continuous_unitSpeed hax hn hR))⟩
  speed := ⟨fun q ↦ F.unitSpeed ax q.2 q.1.1, h.continuous_unitSpeed hax hn hR⟩
  acrossProj := ⟨fun q ↦ F.acrossMap ax q.2 q.1.1, h.continuous_acrossMap hax hn hR⟩
  restProj := ⟨fun q ↦ F.restMap ax (R q.1.1 a₀) q.2 q.1.1,
    h.continuous_restMap hax hn hR hRc⟩
  form := ⟨fun q ↦ F.rawForm q.2 q.1.1, continuous_clm_apply.2 fun z ↦
    continuous_clm_apply.2 fun z' ↦ by
      have hs : Continuous fun q : ExtSimplex l × I ↦ q.1.1 :=
        continuous_subtype_val.comp continuous_fst
      have hu := fun z ↦ (h.contDiff_read.continuous.comp hs).clm_apply (continuous_const (y := z))
      simp only [StraightFrame.rawForm_apply]
      exact continuous_const.mul ((hu z).dotProduct ((h.continuous_formAt.comp (hs.prodMk
        (continuous_subtype_val.comp continuous_snd))).matrix_mulVec (hu z')))⟩
  profile := ⟨fun x ↦ F.profileAt x.2.2 x.1 x.2.1.1, by
    have hτ : Continuous fun x : ℝ × (ExtSimplex l × I) ↦ pieceClock 2 (x.2.2 : ℝ) :=
      (contDiff_pieceClock 2).continuous.comp (continuous_subtype_val.comp continuous_snd.snd)
    have hX : Continuous fun x : ℝ × (ExtSimplex l × I) ↦
        ((x.1, x.2.1.1) : ℝ × (Fin (l + 1) → ℝ)) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd.fst)
    exact ((continuous_const.sub hτ).mul (h.contDiff_profile.continuous.comp hX)).add
      (hτ.mul (h.contDiff_model.continuous.comp hX))⟩

/-- **They are saddles.** -/
theorem isSaddle_saddlePath (hRc : ∀ a b, Continuous fun s : ExtSimplex l ↦ R s.1 a₀ a b) :
    (h.saddlePath hax hn hR hRc).IsSaddle p (straightRestSign n i) where
  pos := hn
  abs_sign := by
    rw [straightRestSign]
    split_ifs <;> simp
  centre_axis q r hr := by
    obtain rfl : r = ax := Fin.ext (by omega)
    show F.centre q.1.1 r - F.centre q.1.1 r * F.unitSpeed r q.2 q.1.1 r = 0
    rw [h.unitSpeed_axis hax hn hR, mul_one, sub_self]
  speed_axis q r hr := by
    obtain rfl : r = ax := Fin.ext (by omega)
    exact h.unitSpeed_axis hax hn hR q.2 q.1
  across_axis q z hz r hr := by
    obtain rfl : r = ax := Fin.ext (by omega)
    exact ((h.acrossMap_eq_self_iff hax hn hR q.2 q.1 z).1 hz).2
  onto q v := by
    let m : Fin (i + 1) → ℝ := fun a ↦ if hi : (a : ℕ) < i ∧ i + 1 ≤ n + (a : ℕ) then
      v ⟨k + n + a - (i + 1), by omega⟩ else 0
    refine ⟨F.spanLift (R q.1.1 a₀) q.1.1 m,
      (h.acrossMap_eq_self_iff hax hn hR q.2 q.1 _).2 ⟨h.plane_spanLift q.1 _ m, ?_⟩,
      fun r hr ↦ ?_⟩
    · have e := hR q.1 (Fin.last i) ax (by simp; omega) (by simp; omega)
        (F.read q.1.1 (F.spanLift (R q.1.1 a₀) q.1.1 m))
      rw [h.lift_read, h.timedRows_spanLift] at e
      rw [← e]
      simp [m]
    · obtain ⟨a, ha, hav, e⟩ := slope_row (p := p) hR q.1 hp ⟨hr.1, hr.2.1⟩
      have e' := e (F.read q.1.1 (F.spanLift (R q.1.1 a₀) q.1.1 m))
      rw [h.lift_read, h.timedRows_spanLift] at e'
      rw [← e']
      have h₁ := hr.2.2
      simp only [m, dif_pos (show (a : ℕ) < i ∧ i + 1 ≤ n + (a : ℕ) from ⟨by omega, ha⟩)]
      exact congrArg v (Fin.ext (by simp only []; omega))
  symm q := h.rawForm_comm q.2 q.1.1
  rest_mem q := h.restMap_mem hax hn hR hp q.2 q.1
  rest_fix q z hz hrows := by
    obtain ⟨-, h0⟩ := (h.acrossMap_eq_self_iff hax hn hR q.2 q.1 z).1 hz
    show F.restMap ax (R q.1.1 a₀) q.2 q.1.1 z = z
    simp only [StraightFrame.restMap, ContinuousLinearMap.comp_apply]
    rw [show F.acrossMap ax q.2 q.1.1 z = z from hz]
    simp [h.timedRows_eq_zero hR q.1 hp hax h0 hrows]
  rest_pos q z hz hne := by
    have hm := h.restMap_mem hax hn hR hp q.2 q.1 z
    rw [show F.restMap ax (R q.1.1 a₀) q.2 q.1.1 z = z from hz] at hm
    obtain ⟨hP, h0⟩ := (h.acrossMap_eq_self_iff hax hn hR q.2 q.1 z).1 hm.1
    exact h.rest_pos hax hn hR hp q.2 q.1 hP h0 hm.2 hne
  neg q z hz hst hne := by
    obtain ⟨hP, h0⟩ := (h.acrossMap_eq_self_iff hax hn hR q.2 q.1 z).1 hz
    exact h.neg_of_stationary hax hn hR hp q.2 q.1 hP h0 hst hne

omit hp in
/-- **Between walls at its times the move is placed.** -/
theorem isPlanePlaced_of_walled (hRc : ∀ a b, Continuous fun s : ExtSimplex l ↦ R s.1 a₀ a b)
    (w : Fin (l + 1) → ℝ) {K : Fin (k + (n + 1)) → ℕ} (J : ∀ a, IntSimplex (K a) l)
    (hw : ∀ (s : ExtSimplex l) (τ : I), (τ : ℝ) = StraightFrame.moveTime w s.1 →
      ∃ (side : ∀ a, Fin (K a + 1) → Bool) (B : WallBudget),
      IsWalled p side B ((h.saddlePath hax hn hR hRc).member (s, τ) (fun a b ↦ (J a).a b s)
          fun a b ↦ (J a).b b s) ∧
        IsWalledFold side ((h.saddlePath hax hn hR hRc).member (s, τ) (fun a b ↦ (J a).a b s)
          fun a b ↦ (J a).b b s)) :
    IsPlanePlaced F.centre F.plane (F.timedHeight ax w) J := by
  have hplaced := TangleGeneral.Higher.isPlanePlaced_of_walled (p := p)
    (c := fun u ↦ F.centre u - F.centre u ax • F.unitSpeed ax (StraightFrame.moveTime w u) u)
    (P := F.plane) (h := F.timedHeight ax w) (h.contDiff_timedHeight ax w) J hax fun s ↦ by
    let τ : I := ⟨StraightFrame.moveTime w s.1, by
      obtain ⟨e₁, e₂⟩ := acrossScale_mem w s.1
      exact ⟨sub_nonneg.2 e₂, sub_le_self _ e₁⟩⟩
    obtain ⟨side, B, hB, hF⟩ := hw s τ rfl
    refine ⟨side, B, _, hB, hF, fun _ _ ↦ ⟨rfl, rfl⟩, rfl, fun u ↦ ?_, ?_, fun y ↦ ?_⟩
    · have hPe := h.plane_unitSpeed (ax := ax) (StraightFrame.moveTime w s.1) s
      show F.plane s.1 u = u ↔ F.acrossMap ax τ s.1 (u - u ax • F.unitSpeed ax τ s.1) =
        u - u ax • F.unitSpeed ax τ s.1
      rw [h.acrossMap_eq_self_iff hax hn hR, map_sub, map_smul, hPe]
      refine ⟨fun e ↦ ⟨by rw [e], by simp [τ, h.unitSpeed_axis hax hn hR]⟩, fun e ↦ ?_⟩
      have := e.1
      rwa [sub_left_inj] at this
    · show Differentiable ℝ fun X ↦ (1 - pieceClock 2 (τ : ℝ)) * F.profile (X, s.1) +
        pieceClock 2 (τ : ℝ) * F.model (X, s.1)
      exact ((contDiff_const.mul (h.contDiff_profile.comp (contDiff_id.prodMk
        (contDiff_const (c := s.1))))).add (contDiff_const.mul (h.contDiff_model.comp
          (contDiff_id.prodMk (contDiff_const (c := s.1)))))).differentiable (by simp)
    · show F.timedHeight ax w (y, s.1) = F.profileAt τ (y ax) s.1 + F.rawForm τ s.1 _ _
      set e := F.unitSpeed ax τ s.1 with he
      have hk : ∀ z, F.rawForm τ s.1 z e = 0 := fun z ↦ h.rawForm_unitSpeed τ s z
      have hk' : ∀ z, F.rawForm τ s.1 e z = 0 := fun z ↦ (h.rawForm_comm τ s.1 e z).trans (hk z)
      have hy : y - (F.centre s.1 - F.centre s.1 ax • e) - y ax • e =
          (y - F.centre s.1) - (y ax - F.centre s.1 ax) • e := by
        module
      show _ = F.profileAt τ (y ax) s.1 +
        F.rawForm τ s.1 (y - (F.centre s.1 - F.centre s.1 ax • e) - y ax • e)
          (y - (F.centre s.1 - F.centre s.1 ax • e) - y ax • e)
      rw [hy]
      simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, hk, hk', smul_zero,
        sub_zero, StraightFrame.rawForm_apply, StraightFrame.timedHeight, τ]
      simp only [mulVec_sub, dotProduct_sub, sub_dotProduct]
      ring
  intro x hx
  refine hplaced x ⟨hx.1, ?_, hx.2.2⟩
  have e := hx.2.1
  have hPe := h.plane_unitSpeed (ax := ax) (StraightFrame.moveTime w x.2.2.1) x.2.2
  rw [← sub_add, map_add, map_smul, hPe, e]

end IsStraightFrame

end TangleGeneral.Higher
