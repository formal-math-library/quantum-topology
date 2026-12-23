import Canon.TangleGeneral.Higher.Proofs.Birth.Normalise
import Canon.TangleGeneral.Higher.Proofs.Birth.PlaneGraphZoom
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightChoices

/-!
# The straight member at the end, normalised

The end of a straight move is the graph of a cubic along its axis and of a weighted model form
across it.  The zoom about the point of the axis over the inflection, by the radius of the cubic,
takes it back to the graph through the origin over the same plane with the standard profile and the
weight divided by the radius.

## Main definitions

* `TangleGeneral.Higher.StraightFrame.endSpeed`, `endBase`: the line of the axis at the end.
* `TangleGeneral.Higher.StraightFrame.endInflection`, `endValue`, `endSlope`: the cubic.
* `TangleGeneral.Higher.StraightFrame.normalised`: **the fields of the normalised member.**

## Main results

* `TangleGeneral.Higher.IsStraightFrame.model_eq_inflectionCubic`: the chosen model is the cubic.
* `TangleGeneral.Higher.IsStraightFrame.isStraightFrame_normalised`: its hypotheses.
* `TangleGeneral.Higher.IsStraightFrame.zoomedCentre_end`, `zoomedPlane_end`, `zoomedHeight_end`:
  **the end zoomed.**
-/

open Matrix Set HigherBord
open CobordismLow.Sites (pairProfile)
open TangleGeneral (spanInflection)
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ}

namespace StraightFrame

variable (F : StraightFrame k n i l) (ax : Fin (k + n)) (u : Fin (l + 1) → ℝ)

/-- The velocity along the axis at the end, with coordinate one. -/
def endSpeed : Fin (k + n) → ℝ :=
  (F.lift u (dualRow (F.rows u) (Fin.last i)) ax)⁻¹ • F.lift u (dualRow (F.rows u) (Fin.last i))

/-- The point of the axis at the end with coordinate zero. -/
def endBase : Fin (k + n) → ℝ :=
  F.centre u - F.centre u ax • F.endSpeed ax u

/-- The inflection at the end. -/
def endInflection : ℝ :=
  spanInflection F.model u

/-- The value there. -/
def endValue : ℝ :=
  F.model (F.endInflection u, u)

/-- The slope there. -/
def endSlope : ℝ :=
  deriv (fun X ↦ F.model (X, u)) (F.endInflection u)

/-- **The fields of the normalised member**: centre zero, the standard profile and the weight over
the radius. -/
def normalised : StraightFrame k n i l :=
  { F with
    centre := fun _ ↦ 0
    profile := fun z ↦ pairProfile 0 z.1
    model := fun z ↦ pairProfile 0 z.1
    weight := fun u ↦ F.weight u / inflectionRadius (F.endSlope u) }

end StraightFrame

namespace IsStraightFrame

variable {ι : Type*} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i l} (h : IsStraightFrame R F) {ax : Fin (k + n)}
include h

/-- **The chosen model is the cubic of the numbers at the end.** -/
theorem model_eq_inflectionCubic (hm : F.model = modelProfile F.profile) (u : Fin (l + 1) → ℝ)
    (X : ℝ) : F.model (X, u) =
      inflectionCubic (F.endInflection u) (F.endValue u) (F.endSlope u) X := by
  obtain ⟨x₀, hx, -⟩ := h.inflected u
  have e := modelProfile_eq (μ := F.profile) (s := u) hx
  have hx' : IsInflectedProfile (fun X ↦ F.model (X, u)) x₀ :=
    hm ▸ (isInflectedProfile_modelProfile hx).1
  have hi : F.endInflection u = x₀ := hx'.spanInflection_eq rfl
  rw [StraightFrame.endSlope, StraightFrame.endValue, hi, hm, e,
    show modelProfile F.profile (X, u) = _ from congrFun e X,
    show modelProfile F.profile (x₀, u) = _ from congrFun e x₀,
    (isInflectedProfile_inflectionCubic _ _ _).2.1, (isInflectedProfile_inflectionCubic _ _ _).2.2]

/-- **The slope at the end is negative where the profile descends at the inflection.** -/
theorem endSlope_neg (hm : F.model = modelProfile F.profile) {u : Fin (l + 1) → ℝ}
    (hd : ∃ X, deriv (fun X ↦ F.profile (X, u)) X < 0) : F.endSlope u < 0 := by
  obtain ⟨x₀, hx, -⟩ := h.inflected u
  obtain ⟨X, hX⟩ := hd
  have e := modelProfile_eq (μ := F.profile) (s := u) hx
  have hx' : IsInflectedProfile (fun X ↦ F.model (X, u)) x₀ :=
    hm ▸ (isInflectedProfile_modelProfile hx).1
  rw [StraightFrame.endSlope, show F.endInflection u = x₀ from hx'.spanInflection_eq rfl, hm, e,
    (isInflectedProfile_inflectionCubic _ _ _).2.1]
  exact modelSlope_neg ((hx.deriv_le X).trans_lt hX)

/-- The lifts are smooth. -/
theorem contDiff_lift : ContDiff ℝ ∞ F.lift := by
  have hu : ∀ u, (F.read u : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) * F.lift u = 1 ∧
      F.lift u * F.read u = 1 := fun u ↦
    ⟨ContinuousLinearMap.ext (h.read_lift u), ContinuousLinearMap.ext (h.lift_read u)⟩
  have he : F.lift = fun u ↦ Ring.inverse (F.read u) := funext fun u ↦
    (Ring.inverse_unit (⟨F.read u, F.lift u, (hu u).1, (hu u).2⟩ : (_)ˣ)).symm
  rw [he]
  exact contDiff_iff_contDiffAt.2 fun u ↦
    ContDiffAt.comp (g := Ring.inverse) u
      (contDiffAt_ringInverse ℝ (⟨F.read u, F.lift u, (hu u).1, (hu u).2⟩ : (_)ˣ))
      h.contDiff_read.contDiffAt

/-- **The numbers at the end are smooth.** -/
theorem contDiff_endNumbers
    (hne : ∀ u, F.lift u (dualRow (F.rows u) (Fin.last i)) ax ≠ 0)
    (hneg : ∀ u, F.endSlope u < 0) :
    ContDiff ℝ ∞ (F.endBase ax) ∧ ContDiff ℝ ∞ (F.endSpeed ax) ∧
      ContDiff ℝ ∞ F.endInflection ∧ ContDiff ℝ ∞ F.endValue ∧
      ContDiff ℝ ∞ fun u ↦ inflectionRadius (F.endSlope u) := by
  have hd : ContDiff ℝ ∞ fun u ↦ F.lift u (dualRow (F.rows u) (Fin.last i)) :=
    h.contDiff_lift.clm_apply (contDiff_pi.2 fun b ↦ contDiff_iff_contDiffAt.2 fun u ↦
      contDiffAt_dualRow (fun a b ↦ (h.contDiff_rows a b).contDiffAt) (h.isUnit_det u) _ b)
  have he : ContDiff ℝ ∞ (F.endSpeed ax) := ((contDiff_pi.1 hd ax).inv hne).smul hd
  have hx : ContDiff ℝ ∞ F.endInflection :=
    contDiff_spanInflection h.contDiff_model fun u ↦
      let ⟨x₀, _, h₂, _⟩ := h.inflected u
      ⟨x₀, h₂⟩
  have hs : ContDiff ℝ ∞ F.endSlope := by
    have e := (contDiff_iteratedDeriv_slice h.contDiff_model 1).comp (hx.prodMk contDiff_id)
    unfold StraightFrame.endSlope
    simpa [Function.comp_def, iteratedDeriv_one] using e
  exact ⟨h.contDiff_centre.sub (((contDiff_pi.1 h.contDiff_centre ax)).smul he), he, hx,
    h.contDiff_model.comp (hx.prodMk contDiff_id), contDiff_iff_contDiffAt.2 fun u ↦
      (contDiffAt_inflectionRadius (hneg u)).comp u hs.contDiffAt⟩

/-- **The normalised member satisfies the hypotheses of straight moves.** -/
theorem isStraightFrame_normalised
    (hne : ∀ u, F.lift u (dualRow (F.rows u) (Fin.last i)) ax ≠ 0)
    (hneg : ∀ u, F.endSlope u < 0) : IsStraightFrame R F.normalised :=
  have hr := (h.contDiff_endNumbers hne hneg).2.2.2.2
  have hp : ContDiff ℝ ∞ fun z : ℝ × (Fin (l + 1) → ℝ) ↦ pairProfile 0 z.1 := by
    unfold pairProfile
    fun_prop
  { h with
    contDiff_centre := contDiff_const
    contDiff_profile := hp
    contDiff_model := hp
    contDiff_weight := h.contDiff_weight.div hr fun u ↦ (inflectionRadius_pos (hneg u)).ne'
    weight_pos := fun u ↦ div_pos (h.weight_pos u) (inflectionRadius_pos (hneg u))
    inflected := fun u ↦ by
      have e : (fun X ↦ pairProfile 0 X) = inflectionCubic 0 0 (-(3 * (1 - 2 * 0)) / 2) :=
        funext fun X ↦ (inflectionCubic_zero 0 X).symm
      refine ⟨0, ?_, ?_, Iff.rfl⟩ <;>
      · show IsInflectedProfile (fun X ↦ pairProfile 0 X) 0
        rw [e]
        exact (isInflectedProfile_inflectionCubic _ _ _).1 }

omit h in
/-- The height at the end, by the form at the end. -/
private theorem timedHeight_end (G : StraightFrame k n i l) (y : Fin (k + n) → ℝ)
    (s : ExtSimplex l) :
    G.timedHeight ax (fun _ ↦ 1) (y, s.1) = G.model (y ax, s.1) +
      1 / 2 * (G.read s.1 (y - G.centre s.1) ⬝ᵥ
        G.formAt 1 s.1 *ᵥ G.read s.1 (y - G.centre s.1)) := by
  simp [StraightFrame.timedHeight, StraightFrame.moveTime, acrossScale_one,
    StraightFrame.profileAt, pieceClock_one]

omit h in
/-- The shifted point of the normalising zoom, from the centre. -/
private theorem shift_end (s : ExtSimplex l) (y : Fin (k + n) → ℝ) :
    (fun c : Fin (k + n) ↦
      normalShift (F.endBase ax) (F.endSpeed ax) F.endInflection F.endValue s.1 c.castSucc +
        normalSize k n (fun u ↦ inflectionRadius (F.endSlope u)) s.1 c.castSucc * y c) -
        F.centre s.1 =
      (F.endInflection s.1 - F.centre s.1 ax) • F.endSpeed ax s.1 +
        inflectionRadius (F.endSlope s.1) • y := by
  funext c
  simp [normalShift, normalSize, StraightFrame.endBase]
  ring

omit h in
/-- **The centre of the normalised end**: on the axis, at the origin where the centre was over the
inflection. -/
theorem zoomedCentre_end (s : ExtSimplex l) :
    zoomedCentre (normalShift (F.endBase ax) (F.endSpeed ax) F.endInflection F.endValue)
        (normalSize k n fun u ↦ inflectionRadius (F.endSlope u)) F.centre s.1 =
      ((F.centre s.1 ax - F.endInflection s.1) / inflectionRadius (F.endSlope s.1)) •
        F.endSpeed ax s.1 := by
  funext c
  simp [zoomedCentre, normalShift, normalSize, StraightFrame.endBase]
  ring

omit h in
/-- **Its plane is kept**, the sizes of all positions being one. -/
theorem zoomedPlane_end (hneg : ∀ u, F.endSlope u < 0) (u : Fin (l + 1) → ℝ) :
    zoomedPlane (normalSize k n fun u ↦ inflectionRadius (F.endSlope u)) F.plane u = F.plane u := by
  refine ContinuousLinearMap.ext fun y ↦ funext fun c ↦ ?_
  have e : ((fun _ : Fin (k + n) ↦ inflectionRadius (F.endSlope u)) * y) =
      inflectionRadius (F.endSlope u) • y := funext fun _ ↦ rfl
  simp [zoomedPlane, normalSize, e, (inflectionRadius_pos (hneg u)).ne']

/-- **Its height is that of the normalised member.** -/
theorem zoomedHeight_end
    (hcubic : ∀ u X, F.model (X, u) =
      inflectionCubic (F.endInflection u) (F.endValue u) (F.endSlope u) X)
    (hne : ∀ u, F.lift u (dualRow (F.rows u) (Fin.last i)) ax ≠ 0)
    (hneg : ∀ u, F.endSlope u < 0) (s : ExtSimplex l) (y : Fin (k + n) → ℝ) :
    zoomedHeight (normalShift (F.endBase ax) (F.endSpeed ax) F.endInflection F.endValue)
        (normalSize k n fun u ↦ inflectionRadius (F.endSlope u))
        (F.timedHeight ax fun _ ↦ 1) (y, s.1) =
      F.normalised.timedHeight ax (fun _ ↦ 1) (y, s.1) := by
  have hshift := shift_end (F := F) (ax := ax) s y
  set r := inflectionRadius (F.endSlope s.1) with hr
  set x₀ := F.endInflection s.1
  set e := F.endSpeed ax s.1 with he
  set v := dualRow (F.rows s.1) (Fin.last i) with hv
  have hr0 : r ≠ 0 := (inflectionRadius_pos (hneg s.1)).ne'
  have hax : normalShift (F.endBase ax) (F.endSpeed ax) F.endInflection F.endValue s.1 ax.castSucc +
      normalSize k n (fun u ↦ inflectionRadius (F.endSlope u)) s.1 ax.castSucc * y ax =
      x₀ + r * y ax := by
    simp [normalShift, normalSize, StraightFrame.endBase, StraightFrame.endSpeed, x₀, hr,
      inv_mul_cancel₀ (hne s.1)]
  have hlast : normalShift (F.endBase ax) (F.endSpeed ax) F.endInflection F.endValue s.1
        (Fin.last (k + n)) = F.endValue s.1 ∧
      normalSize k n (fun u ↦ inflectionRadius (F.endSlope u)) s.1 (Fin.last (k + n)) = r ^ 3 := by
    simp [normalShift, normalSize, hr]
  set H := F.weight s.1 • birthModelForm (F.scale s.1) (F.rows s.1) v with hH
  have hform : F.formAt 1 s.1 = H := by
    simp [StraightFrame.formAt, pieceClock_one, (straightPath_one _ _ _ _ _).2, hH, hv]
  have hform' : F.normalised.formAt 1 s.1 = r⁻¹ • H := by
    simp [StraightFrame.formAt, StraightFrame.normalised, pieceClock_one,
      (straightPath_one _ _ _ _ _).2, hH, hv, hr, smul_smul, div_eq_inv_mul]
  obtain ⟨hsymm, hker⟩ : Hᵀ = H ∧ H *ᵥ v = 0 := by
    have := (h.straightPath_mem 1 s.1).2.1
    rw [pieceClock_one (by norm_num), (straightPath_one 0 0 _ _ 0).1, hform] at this
    exact ⟨this.symm, this.kernel⟩
  have hread : F.read s.1 e = (F.lift s.1 v ax)⁻¹ • v := by
    rw [he, StraightFrame.endSpeed, map_smul, h.read_lift]
  have hquad : ∀ (c : ℝ) (y : Fin (k + n) → ℝ),
      F.read s.1 (c • e + r • y) ⬝ᵥ H *ᵥ F.read s.1 (c • e + r • y) =
        r ^ 2 * (F.read s.1 y ⬝ᵥ H *ᵥ F.read s.1 y) := fun c y ↦ by
    have hleft : ∀ x, v ⬝ᵥ H *ᵥ x = 0 := fun x ↦ by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, hker, zero_dotProduct]
    rw [map_add, map_smul, map_smul, hread, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul,
      hker, smul_zero, smul_zero, zero_add, dotProduct_smul, add_dotProduct, smul_dotProduct,
      smul_dotProduct, smul_dotProduct, hleft]
    simp only [smul_eq_mul, mul_zero, zero_add]
    ring
  have e' := inflectionCubic_normal x₀ (F.endValue s.1) r (y ax)
  rw [hr, ← eq_of_inflectionRadius (hneg s.1), ← hr] at e'
  simp only [zoomedHeight]
  rw [timedHeight_end, timedHeight_end, hform, hform', hshift, hax, hquad, hcubic, e']
  simp only [StraightFrame.normalised, sub_zero, smul_mulVec, dotProduct_smul, smul_eq_mul,
    hlast.1, hlast.2]
  field_simp
  ring

end IsStraightFrame

end TangleGeneral.Higher
