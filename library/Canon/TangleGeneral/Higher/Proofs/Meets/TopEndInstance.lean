import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndChart
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndMark
import Canon.TangleGeneral.Higher.Proofs.Meets.TopZoomedEnd

/-!
# The fields at the end over zoomed straight ends at the top axis

A straight end at the top axis scaled by factors has a plane, an axis in it of unit coordinate, a
form negative on the plane off the axis and the standard profile scaled.  Over parameters of a meet
whose starting frames span this plane these are, with the chosen dual framing and factor and the
cubic before the chosen map as model, fields at the end, naturally in the parameters.  A mark read
as by the straight frame and following the scaling is in the class of the births at the velocities
of the chart, and its covectors take the axis to the last coordinate.

## Main definitions

* `TangleGeneral.Higher.StraightFrame.zoomedFields F c P q e`: **the fields of a zoomed end.**
* `TangleGeneral.Higher.meetEndFields hone z F c P q`: **those over parameters of a meet.**

## Main results

* `TangleGeneral.Higher.IsStraightFrame.isTopEndFields_zoomedFields`: they are fields at the end.
* `TangleGeneral.Higher.isTopEndFields_meetEndFields`: **over parameters of a meet.**
* `TangleGeneral.Higher.frame_fixed_meetEndFields_congr`: **naturality.**
* `TangleGeneral.Higher.StraightFrame.IsEndMark.isTopBirthMark_topEndVelocity`: **the zoomed mark
  is in the class of the births.**
* `TangleGeneral.Higher.StraightFrame.IsEndMark.covectorValues_zoomed_axis`: **its covectors take
  the axis to the last coordinate.**
-/

open CategoryTheory Opposite Matrix Set Function HigherBord HigherTangle CobordismGeneral
open CobordismGeneral.Generation (Coord)
open CobordismLow.Sites (pairProfile)
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ}

/-- **The standard profile scaled at source and target** is inflected at zero, descending there. -/
theorem isInflectedProfile_mul_pairProfile {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    IsInflectedProfile (fun X ↦ r * pairProfile 0 (X / a)) 0 ∧
      deriv (fun X ↦ r * pairProfile 0 (X / a)) 0 < 0 := by
  obtain ⟨hi, hd, -⟩ := isInflectedProfile_inflectionCubic 0 0 (-(3 * a ^ 2 / 2))
  have hs : 0 < r / a ^ 3 := by positivity
  rw [show (fun X ↦ r * pairProfile 0 (X / a)) =
      fun X ↦ r / a ^ 3 * inflectionCubic 0 0 (-(3 * a ^ 2 / 2)) X from funext fun X ↦ by
    rw [← inflectionCubic_zero]
    simp only [inflectionCubic]
    field_simp
    ring]
  have h₁ := fun f : ℝ → ℝ ↦ deriv_const_mul_field' (v := f) (r / a ^ 3)
  refine ⟨⟨contDiff_const.mul hi.contDiff, fun X ↦ ?_, ?_⟩, ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h₁, h₁, h₁]
    refine mul_pos hs ?_
    simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using hi.third X
  · rw [h₁, h₁]
    exact mul_eq_zero.2 (Or.inr hi.inflection)
  · rw [h₁]
    show r / a ^ 3 * _ < 0
    rw [hd]
    exact mul_neg_of_pos_of_neg hs (neg_lt_zero.2 (by positivity))

namespace StraightFrame

variable (F : StraightFrame k (n + 1) (n + 1) l)
  (c : (Fin (l + 1) → ℝ) → Fin (k + (n + 1 + 1)) → ℝ)
  (P : (Fin (l + 1) → ℝ) → (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
  (q : (Fin (l + 1) → ℝ) → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
  (e : (Fin (l + 1) → ℝ) → ℝ)

/-- **The fields of a zoomed end**, read at the projected parameters: centre zero, a given plane and
product, the axis and the form of the zoom, the standard profile scaled and, at the end, shrunk by
given factors.  They have no framing yet. -/
def zoomedFields : TopFields k (n + 1) n l where
  centre _ := 0
  plane := P
  framing _ := 0
  product := q
  axis u := F.zoomedAxis (Fin.last (k + n) : Fin (k + (n + 1))) c (toSimplex u).1
  hessian u := F.zoomedHessian c (toSimplex u).1
  profile z := c (toSimplex z.2).1 (Fin.last (k + (n + 1))) *
    pairProfile 0 (z.1 / c (toSimplex z.2).1 (Fin.last (k + n) : Fin (k + (n + 1))).castSucc)
  model z := pairProfile 0 (z.1 / e z.2)

variable {F c P q e} {ι : Type*} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (n + 1 + 1)) (Fin (k + (n + 1))) ℝ}
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} {a₀ : ℝ}
  {ε : Fin (n + 1 + 1) → ℝ} {w : Mark k (n + 1)} {ax : Fin (k + (n + 1))} {s : ExtSimplex l}

/-- **The zoomed axis rises along the matrices**, where the factors are multiples of the
exponentials of the halves of the weights of a mark read as by the frame. -/
theorem IsEndMark.zoomedAxis_rise (hw : F.IsEndMark ax s.1 R g a₀ ε w) (h : IsStraightFrame R F)
    (hc : ∀ r, 0 < c s.1 r) {ρ : ℝ} (hρ : 0 < ρ)
    (hrec : ∀ r : Fin (k + (n + 1)), c s.1 r.castSucc = ρ * Real.exp (w.2.2 r.castSucc / 2))
    (hup : 0 < F.lift s.1 (dualRow (F.rows s.1) (Fin.last (n + 1))) ax) (a : ι) :
    0 < (g a *ᵥ F.zoomedAxis ax c s.1) (Fin.natAdd k (Fin.last n)) := by
  set v := dualRow (F.rows s.1) (Fin.last (n + 1))
  have e₀ : F.zoomedAxis ax c s.1 = (ρ * (F.lift s.1 v ax)⁻¹ / c s.1 ax.castSucc) •
      fun r ↦ Real.exp (w.2.2 r.castSucc / 2) * F.lift s.1 v r := funext fun r ↦ by
    simp only [zoomedAxis, endSpeed, Pi.smul_apply, smul_eq_mul, v, hrec r]
    ring
  rw [e₀, mulVec_smul, Pi.smul_apply, smul_eq_mul, hw.slope a _ (h.plane_lift_dualRow s),
    h.read_lift, Fin.succ_last]
  exact mul_pos (div_pos (mul_pos hρ (inv_pos.2 hup)) (hc _))
    (mul_pos (hw.factor_pos _) ((h.isAligned_formAt_one s.1).2.1 a).2.1)

end StraightFrame

variable {ι : Type*} [Fintype ι] {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (n + 1 + 1)) (Fin (k + (n + 1))) ℝ}
  {F : StraightFrame k (n + 1) (n + 1) l}
  {c : (Fin (l + 1) → ℝ) → Fin (k + (n + 1 + 1)) → ℝ}
  {P : (Fin (l + 1) → ℝ) → (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  {q : (Fin (l + 1) → ℝ) → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {e : (Fin (l + 1) → ℝ) → ℝ}

/-- **The fields of a zoomed end are fields at the end** for frames spanning the zoomed plane, with
dual framings of a meet along which the axis rises. -/
theorem IsStraightFrame.isTopEndFields_zoomedFields (h : IsStraightFrame R F)
    {D : (Fin (l + 1) → ℝ) → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    {L : (Fin (l + 1) → ℝ) →
      (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)}
    {δ : (Fin (l + 1) → ℝ) → ℝ} (hc : ∀ u r, 0 < c u r) (hcs : ContDiff ℝ ∞ c)
    (hne : ∀ u, F.lift u (dualRow (F.rows u) (Fin.last (n + 1))) (Fin.last (k + n)) ≠ 0)
    (hP : IsPlaneField P) (hfix : ∀ (s : ExtSimplex l) y, P s.1 (D s.1 y) = D s.1 y)
    (hq : ∀ a b, ContDiff ℝ ∞ fun u ↦ q u a b) (hqpos : ∀ u, (q u).PosDef)
    (he : ContDiff ℝ ∞ e) (hepos : ∀ u, 0 < e u)
    (hD : ContDiff ℝ ∞ D) (hL : ContDiff ℝ ∞ L) (hδ : ContDiff ℝ ∞ δ)
    (hinj : ∀ u, Injective (D u)) (hdual : ∀ u, IsMeetDual (Fin.last (n + 1)) g (D u) (L u))
    (hδpos : ∀ u, 0 < δ u)
    (hrange : ∀ u y, zoomedPlane (fun w ↦ (c w)⁻¹) F.plane (toSimplex u).1 y = y ↔
      ∃ z, D u z = y)
    (hrise : ∀ u a, 0 < (g a *ᵥ F.zoomedAxis (Fin.last (k + n) : Fin (k + (n + 1))) c
      (toSimplex u).1) (Fin.last (k + n))) :
    IsTopEndFields g (F.zoomedFields c P q e) D L δ := by
  obtain ⟨haxis, hhess, -⟩ := h.contDiff_zoomedEnd hc hcs hne
  have hT : ContDiff ℝ ∞ fun u : Fin (l + 1) → ℝ ↦ (toSimplex u).1 := contDiff_toSimplex
  have hc₁ : ∀ r, ContDiff ℝ ∞ fun z : ℝ × (Fin (l + 1) → ℝ) ↦ c (toSimplex z.2).1 r :=
    fun r ↦ ((contDiff_pi.1 hcs r).comp hT).comp contDiff_snd
  have hpair : ContDiff ℝ ∞ (pairProfile 0) := by
    unfold pairProfile
    fun_prop
  exact
  { contDiff_centre := contDiff_const
    isPlaneField := hP
    contDiff_dir := hD
    contDiff_dual := hL
    contDiff_factor := hδ
    contDiff_product := hq
    contDiff_axis := fun a ↦ (haxis a).comp hT
    contDiff_hessian := fun a b ↦ (hhess a b).comp hT
    contDiff_profile := (hc₁ _).mul
      (hpair.comp (contDiff_fst.div (hc₁ _) fun z ↦ (hc _ _).ne'))
    contDiff_model := hpair.comp (contDiff_fst.div (he.comp contDiff_snd) fun z ↦ (hepos _).ne')
    injective := hinj
    plane_dir := hfix
    isMeetDual := hdual
    factor_pos := hδpos
    posDef := hqpos
    axis_mem := fun u ↦ (hrange u _).1 (h.zoomedPlane_zoomedAxis hc (toSimplex u))
    axis_unit := fun u ↦ StraightFrame.zoomedAxis_apply_axis (hc _) (hne _)
    axis_rise := hrise
    symm := fun u ↦ h.zoomedHessian_symm (toSimplex u).1
    kernel := fun u z ↦ by
      show D u z ⬝ᵥ F.zoomedHessian c (toSimplex u).1 *ᵥ _ = 0
      erw [h.zoomedHessian_axis hc]
      exact dotProduct_zero _
    neg := fun u z hz ↦ h.zoomedHessian_neg hc hne (toSimplex u) ((hrange u _).2 ⟨z, rfl⟩) hz
    inflected := fun u ↦ by
      obtain ⟨h₁, h₂⟩ := isInflectedProfile_mul_pairProfile (hc (toSimplex u).1
        (Fin.last (k + (n + 1))))
        (hc (toSimplex u).1 (Fin.last (k + n) : Fin (k + (n + 1))).castSucc)
      obtain ⟨h₃, h₄⟩ := isInflectedProfile_mul_pairProfile one_pos (hepos u)
      simp only [one_mul] at h₃ h₄
      exact ⟨0, h₁, h₃, iff_of_true h₂.le h₄.le⟩ }

section Meet

variable (hone : ∃ a, g a = 1) {L : SimplexCategoryᵒᵖ}
  (z : (meetFrameSet (Fin.last (n + 1)) g : SSet.{0}).obj L)

/-- The starting frames over the parameters. -/
abbrev meetEndDir : (Fin (L.unop.len + 1) → ℝ) →
    (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  startValue id z

/-- The dual framings of the chosen maps there. -/
abbrev meetEndDual : (Fin (L.unop.len + 1) → ℝ) →
    (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) :=
  startValue (meetFraming hone) z

/-- Their factors. -/
abbrev meetEndFactor : (Fin (L.unop.len + 1) → ℝ) → ℝ :=
  startValue (meetMapFactor (Fin.last (n + 1)) hone) z

variable (F : StraightFrame k (n + 1) (n + 1) L.unop.len)
  (c : (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1 + 1)) → ℝ)
  (P : (Fin (L.unop.len + 1) → ℝ) → (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
  (q : (Fin (L.unop.len + 1) → ℝ) → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)

/-- **The fields over parameters of a meet**: those of the zoomed end with the cubic before the
chosen map as model. -/
def meetEndFields : TopFields k (n + 1) n L.unop.len :=
  F.zoomedFields c P q fun u ↦ axisEntry (meetValue hone z u)

/-- The model is the cubic before the chosen map. -/
theorem model_meetEndFields (s : ExtSimplex L.unop.len) (Y : ℝ) :
    (meetEndFields hone z F c P q).model (Y, s.1) = pairProfile 0
      (Y / axisEntry (meetMap (Fin.last (n + 1)) hone (startDir (smoothPoint z s).1))) := by
  show pairProfile 0 (Y / axisEntry (meetValue hone z s.1)) = _
  rw [meetValue_eq]

variable {F c P q} {R : (Fin (L.unop.len + 1) → ℝ) → ι →
  Matrix (Fin (n + 1 + 1)) (Fin (k + (n + 1))) ℝ}

/-- **They are fields at the end** where the starting frames span the zoomed plane, a given plane
field fixes them and marks read as by the frames have the factors as weights. -/
theorem isTopEndFields_meetEndFields (h : IsStraightFrame R F) (hc : ∀ u r, 0 < c u r)
    (hcs : ContDiff ℝ ∞ c)
    (hne : ∀ u, F.lift u (dualRow (F.rows u) (Fin.last (n + 1))) (Fin.last (k + n)) ≠ 0)
    (hP : IsPlaneField P)
    (hfix : ∀ (s : ExtSimplex L.unop.len) y,
      P s.1 (startDir (smoothPoint z s).1 y) = startDir (smoothPoint z s).1 y)
    (hrange : ∀ (s : ExtSimplex L.unop.len) y,
      zoomedPlane (fun w ↦ (c w)⁻¹) F.plane s.1 y = y ↔
        ∃ x, startDir (smoothPoint z s).1 x = y)
    (hq : ∀ a b, ContDiff ℝ ∞ fun u ↦ q u a b) (hqpos : ∀ u, (q u).PosDef)
    (hmark : ∀ s : ExtSimplex L.unop.len, ∃ (a₀ ρ : ℝ) (ε : Fin (n + 1 + 1) → ℝ)
      (w : Mark k (n + 1)), F.IsEndMark (Fin.last (k + n)) s.1 R g a₀ ε w ∧ 0 < ρ ∧
        ∀ r : Fin (k + (n + 1)), c s.1 r.castSucc = ρ * Real.exp (w.2.2 r.castSucc / 2)) :
    IsTopEndFields g (meetEndFields hone z F c P q) (meetEndDir z) (meetEndDual hone z)
      (meetEndFactor hone z) := by
  obtain ⟨hLs, hδs, -⟩ :=
    (exists_contDiffOn_shiftedSlope (p := Fin.last (n + 1)) hone meetConeBound).choose_spec
      |>.choose_spec
  have hU := isOpen_meetFrames (k := k) (Fin.last (n + 1)) g
  have hspec := fun u ↦ meetMap_spec hone (smoothPoint z (toSimplex u)).2
  refine h.isTopEndFields_zoomedFields hc hcs hne hP (fun s y ↦ ?_) hq hqpos
    (contDiff_pi.1 ((contDiff_meetValue hone z).clm_apply contDiff_const) _)
    (fun u ↦ (exists_isRowPositive_meetValue hone z u).choose_spec.axisEntry_pos)
    (contDiff_startValue hU contDiffOn_id z) (contDiff_startValue hU hLs z)
    (contDiff_startValue hU hδs z)
    (fun u ↦ injective_of_horizontalIncl
      (horizontalIncl_comp_startDir (smoothPoint z (toSimplex u)).1 ▸
        (smoothPoint z (toSimplex u)).1.2.1 0))
    (fun u ↦ (hspec u).1) (fun u ↦ (hspec u).2.1) (fun u y ↦ hrange (toSimplex u) y) fun u a ↦ ?_
  · show P s.1 (startDir (smoothPoint z (toSimplex s.1)).1 y) = _
    rw [toSimplex_val]
    exact (hfix s y).trans (by rw [meetEndDir, startValue, toSimplex_val]; rfl)
  · obtain ⟨a₀, ρ, ε, w, hw, hρ, hrec⟩ := hmark (toSimplex u)
    refine (hw.zoomedAxis_rise h (hc _) hρ hrec (hw.lift_dualRow_pos h hone (by simp; omega))
      a).trans_eq (congrArg _ (Fin.ext (by simp)))

/-- **The fields at two parameters are one** where the data there are: frames, dual framings and
factors, axes and products, and the straight frames with the framing at the end. -/
theorem frame_fixed_meetEndFields_congr {κ : Type*} [Fintype κ]
    (R₀ : κ → Matrix (Fin (n + 2)) (Fin (k + (n + 1))) ℝ) {b b' : Bool} (hb : b' = b)
    {L' : SimplexCategoryᵒᵖ}
    {z' : (meetFrameSet (Fin.last (n + 1)) g : SSet.{0}).obj L'}
    {F' : StraightFrame k (n + 1) (n + 1) L'.unop.len}
    {c' : (Fin (L'.unop.len + 1) → ℝ) → Fin (k + (n + 1 + 1)) → ℝ}
    {P' : (Fin (L'.unop.len + 1) → ℝ) → (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    {q' : (Fin (L'.unop.len + 1) → ℝ) → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
    {s : ExtSimplex L.unop.len} {s' : ExtSimplex L'.unop.len}
    (hz : smoothPoint z' s' = smoothPoint z s) (hF : F'.fixed s'.1 = F.fixed s.1)
    (hc : c' s'.1 = c s.1) (hP : P' s'.1 = P s.1) (hq : q' s'.1 = q s.1) :
    let E := meetEndFields hone z F c P q
    let E' := meetEndFields hone z' F' c' P' q'
    (meetEndDir z' s'.1 = meetEndDir z s.1 ∧ meetEndDual hone z' s'.1 = meetEndDual hone z s.1 ∧
        meetEndFactor hone z' s'.1 = meetEndFactor hone z s.1 ∧
          E'.axis s'.1 = E.axis s.1 ∧ E'.product s'.1 = E.product s.1) ∧
      ((E'.withEndFraming b' (meetEndDir z') (meetEndDual hone z') (meetEndFactor hone z')).frame
          R₀).fixed s'.1 =
        ((E.withEndFraming b (meetEndDir z) (meetEndDual hone z) (meetEndFactor hone z)).frame
          R₀).fixed s.1 := by
  subst hb
  have hv : ∀ {T : Type} (f : ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) → T),
      startValue f z' s'.1 = startValue f z s.1 := fun f ↦ by
    simp only [startValue, toSimplex_val, hz]
  have hlift : F'.lift s'.1 = F.lift s.1 := congrArg (fun G ↦ G.lift 0) hF
  have hread : F'.read s'.1 = F.read s.1 := congrArg (fun G ↦ G.read 0) hF
  have hrows : F'.rows s'.1 = F.rows s.1 := congrArg (fun G ↦ G.rows 0) hF
  have hform : F'.formAt 1 s'.1 = F.formAt 1 s.1 := congrArg (fun G ↦ G.formAt 1 0) hF
  have haxis : (meetEndFields hone z' F' c' P' q').axis s'.1 =
      (meetEndFields hone z F c P q).axis s.1 := funext fun r ↦ by
    simp only [meetEndFields, StraightFrame.zoomedFields, StraightFrame.zoomedAxis,
      StraightFrame.endSpeed, toSimplex_val, hlift, hrows, hc]
  refine ⟨⟨hv _, hv _, hv _, haxis, hq⟩, TopFields.frame_fixed_congr R₀ rfl hP ?_ ?_ haxis ?_
    (fun X ↦ ?_) fun X ↦ ?_⟩
  · simp only [TopFields.withEndFraming, meetEndDir, meetEndDual, meetEndFactor, hv]
  · simp only [TopFields.withEndFraming, meetEndDir, meetEndDual, meetEndFactor, hv, haxis]
    rw [show (meetEndFields hone z' F' c' P' q').product s'.1 =
      (meetEndFields hone z F c P q).product s.1 from hq]
  · simp only [TopFields.withEndFraming, meetEndFields, StraightFrame.zoomedFields,
      StraightFrame.zoomedHessian, StraightFrame.zoomRead, toSimplex_val, hform, hread, hc]
  · simp only [TopFields.withEndFraming, meetEndFields, StraightFrame.zoomedFields, toSimplex_val,
      hc]
  · simp only [TopFields.withEndFraming, meetEndFields, StraightFrame.zoomedFields, meetValue, hv]

end Meet

namespace StraightFrame.IsEndMark

variable {ax : Fin (k + (n + 1))} {a₀ : ℝ} {ε : Fin (n + 1 + 1) → ℝ} {w w' : Mark k (n + 1)}
  {s : ExtSimplex l} (hw : F.IsEndMark ax s.1 R g a₀ ε w) (h : IsStraightFrame R F)
  (hc : ∀ u r, 0 < c u r) {a₁ : ℝ}
  (ha₁ : a₁ * c s.1 ax.castSucc = a₀ * c s.1 (Fin.last (k + (n + 1))))
  (hcov : w'.1 = (w.scale (c s.1)).1)
  (hup : 0 < F.lift s.1 (dualRow (F.rows s.1) (Fin.last (n + 1))) ax)
include hw h hc ha₁ hcov hup

/-- **The covectors of the zoomed mark take the axis to the last coordinate**, positively. -/
theorem covectorValues_zoomed_axis {V : Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ)} {d : ℝ}
    (hd : 0 < d) (hV : V (Pi.single (Fin.last (n + 1)) 1) =
      slopeLift ax a₁ *ᵥ (d • F.zoomedAxis ax c s.1)) :
    ∃ r : ℝ, 0 < r ∧ covectorValues w' V *ᵥ Pi.single (Fin.last (n + 1)) 1 =
      r • Pi.single (Fin.last (n + 1)) 1 := by
  set p := Fin.last (n + 1)
  set v := dualRow (F.rows s.1) p
  set κ := d * (c s.1 ax.castSucc)⁻¹ * (F.lift s.1 v ax)⁻¹
  refine ⟨κ * (ε p)⁻¹, mul_pos (mul_pos (mul_pos hd (inv_pos.2 (hc _ _))) (inv_pos.2 hup))
    (inv_pos.2 (hw.factor_pos p)), funext fun b ↦ ?_⟩
  have e₁ : (fun r : Fin (k + (n + 1)) ↦
      (c s.1)⁻¹ r.castSucc * (d • F.zoomedAxis ax c s.1) r) = κ • F.lift s.1 v := funext fun r ↦ by
    have := (hc s.1 r.castSucc).ne'
    simp [StraightFrame.zoomedAxis, StraightFrame.endSpeed, κ, v, p]
    field_simp
  have e₂ : F.plane s.1 (κ • F.lift s.1 v) = κ • F.lift s.1 v := by
    rw [map_smul, h.plane_lift_dualRow]
  rw [covectorValues_mulVec, hV, hcov,
    show (w.scale (c s.1)).1 b ⬝ᵥ (slopeLift ax a₁ *ᵥ (d • F.zoomedAxis ax c s.1)) =
      w.1 b ⬝ᵥ (slopeLift ax a₁ *ᵥ (d • F.zoomedAxis ax c s.1) / c s.1) from
      Finset.sum_congr rfl fun i _ ↦ by
        simp [Mark.scale, div_mul_eq_mul_div, mul_div_assoc],
    slopeLift_div hc ha₁, e₁, hw.covector _ e₂ b, map_smul, h.read_lift, mulVec_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mulVec_dualRow (h.isUnit_det s.1)]
  rcases eq_or_ne b p with rfl | hb
  · simp [mul_comm]
  · simp [Pi.single_eq_of_ne hb, p]

variable (hprod : w'.2.1 = (w.scale (c s.1)).2.1) {ρ : ℝ} (hρ : 0 < ρ)
  (hrec : ∀ r : Fin (k + (n + 1)), Real.exp (w'.2.2 r.castSucc / 2) * c s.1 r.castSucc =
    ρ * Real.exp (w.2.2 r.castSucc / 2))
include hprod hρ hrec

/-- **The zoomed mark is in the class of the births at the velocities of the chart** of frames
spanning the zoomed plane. -/
theorem isTopBirthMark_topEndVelocity (hax : ax = Fin.last (k + n))
    {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    {L : (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)} {δ : ℝ} (b : Bool)
    (hD : Injective D) (h1 : ∀ z, z ≠ 0 → 0 < meetPairing (k := k) (Fin.last (n + 1)) 1 D L z)
    (hδ : 0 < δ) (hrange : ∀ y, zoomedPlane (fun v ↦ (c v)⁻¹) F.plane s.1 y = y ↔ ∃ z, D z = y) :
    IsTopBirthMark g (topEndVelocity b D L δ (F.zoomedAxis ax c s.1) a₁) w' := by
  subst hax
  have hunit := StraightFrame.zoomedAxis_apply_axis (c := c) (hc s.1) hup.ne'
  obtain ⟨hinj, hmem, -, hlast⟩ := topEndChart_spec (b := b) hD h1 hδ
    ((hrange _).1 (h.zoomedPlane_zoomedAxis hc s)) hunit
  set T : Coord (n + 2) →L[ℝ] (Fin (k + (n + 1)) → ℝ) := LinearMap.toContinuousLinearMap
    (topEndChart b D L δ (F.zoomedAxis (Fin.last (k + n) : Fin (k + (n + 1))) c s.1)).mulVecLin
  have e : topEndVelocity b D L δ (F.zoomedAxis (Fin.last (k + n) : Fin (k + (n + 1))) c s.1) a₁ =
      (LinearMap.toContinuousLinearMap
        (slopeLift (Fin.last (k + n) : Fin (k + (n + 1))) a₁).mulVecLin).comp T := by
    refine ContinuousLinearMap.ext fun τ ↦ ?_
    show (slopeLift (Fin.last (k + n) : Fin (k + (n + 1))) a₁ * _) *ᵥ τ = _
    rw [← mulVec_mulVec]
    rfl
  rw [e]
  refine hw.isTopBirthMark_zoomed h hc ha₁ hcov hprod hρ hrec hup (T := T) hinj (fun τ ↦ ?_)
    one_pos (by rw [one_smul]; exact hlast)
  obtain ⟨y, hy⟩ := hmem τ
  obtain ⟨x, hx⟩ : topEndFraming b D L δ *ᵥ y ∈ LinearMap.range D.toLinearMap :=
    range_topEndFraming b hD h1 hδ ▸ ⟨y, rfl⟩
  exact (hrange _).2 ⟨x, hx.trans hy⟩

end StraightFrame.IsEndMark

end TangleGeneral.Higher

end
