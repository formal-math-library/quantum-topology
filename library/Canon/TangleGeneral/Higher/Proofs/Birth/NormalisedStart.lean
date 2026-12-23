import Canon.TangleGeneral.Higher.Proofs.Birth.StartFields
import Canon.TangleGeneral.Higher.Proofs.Birth.ZoomProducerEnd

/-!
# The ends of a move of framings at the normalised end of a straight move

The numbers at the end of a straight move and weights give at all parameters the shift and the
sizes of the normalising zoom with scaled weights.  They take the cubic at the end to the standard
profile over the factor along the axis, so the start fields there, with given fields at the end,
are ends of moves of framings and depend on the frame and the weights at the parameter alone.

## Main definitions

* `TangleGeneral.Higher.StraightFrame.normalisingShift`, `weightedNormalSize`: **the zoom.**
* `TangleGeneral.Higher.StraightFrame.normalisedEnds`: **the ends.**

## Main results

* `TangleGeneral.Higher.IsStraightFrame.model_normalising`: the zoomed profile.
* `TangleGeneral.Higher.StraightFrame.normalisedEnds_fixed_congr`: they depend on the fields there.
* `TangleGeneral.Higher.FrameChoice.weightedZoom_shift_size`: over the simplex they are the zoom.
* `TangleGeneral.Higher.IsStraightFrame.isDualEnds_normalisedEnds`: **they are ends of moves.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open CobordismLow.Sites (pairProfile)
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (pathStart Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- The standard profile over a positive factor has its inflection at zero. -/
theorem isInflectedProfile_pairProfile_div {f : ℝ} (hf : 0 < f) :
    IsInflectedProfile (fun X ↦ pairProfile 0 (X / f)) 0 := by
  obtain ⟨h, -⟩ := isInflectedProfile_inflectionCubic 0 0 (-(3 / 2))
  have e : (fun X ↦ pairProfile 0 (X / f)) = fun X ↦ inflectionCubic 0 0 (-(3 / 2)) (f⁻¹ * X) :=
    funext fun X ↦ by simp [inflectionCubic, pairProfile]; ring
  have h3 := iteratedDeriv_comp_const_mul h.contDiff f⁻¹
  refine ⟨?_, fun X ↦ ?_, ?_⟩
  · rw [e]
    exact h.contDiff.comp (contDiff_const.mul contDiff_id)
  · rw [e, h3]
    exact mul_pos (pow_pos (inv_pos.2 hf) 3) (h.third _)
  · have h2 := iteratedDeriv_comp_const_mul (n := 2) (h.contDiff.of_le (by norm_num)) f⁻¹
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
    rw [e, h2]
    simp only [mul_zero, iteratedDeriv_succ, iteratedDeriv_zero, h.inflection]

variable {k n i l : ℕ}

/-- The factors of the timed rows of weights. -/
def rowWeightFactor (hi : i + 1 ≤ n) (t : Fin (k + (n + 1)) → ℝ) (b : Fin (i + 1)) : ℝ :=
  halfWeightFactor t (⟨k + n - (i + 1) + b, by omega⟩ : Fin (k + n)).castSucc

namespace StraightFrame

variable (F : StraightFrame k n i l) (ax : Fin (k + n)) (hi : i + 1 ≤ n)
  (t : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)

/-- **The shift of the normalising zoom.** -/
def normalisingShift : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ :=
  normalShift (F.endBase ax) (F.endSpeed ax) F.endInflection F.endValue

/-- **Its sizes with scaled weights.** -/
def weightedNormalSize (u : Fin (l + 1) → ℝ) (r : Fin (k + (n + 1))) : ℝ :=
  normalSize k n (fun u ↦ inflectionRadius (F.endSlope u)) u r /
    horizontalFactor (halfWeightFactor (t u)) r

/-- **The ends of a move of framings at the normalised end**, with given fields at the end. -/
def normalisedEnds (M : (Fin (l + 1) → ℝ) → ℝ) (endProfile : ℝ × (Fin (l + 1) → ℝ) → ℝ)
    (endFraming : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (i + 1)) ℝ)
    (endProduct : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (endScale endFactor : (Fin (l + 1) → ℝ) → ℝ) : DualEnds k n i l where
  centre := zoomedCentre (F.normalisingShift ax) (F.weightedNormalSize t) F.centre
  plane := zoomedPlane (F.weightedNormalSize t) F.plane
  startProfile z := pairProfile 0 (z.1 / halfWeightFactor (t z.2) ax.castSucc)
  endProfile := endProfile
  startFraming := F.startFraming (F.weightedNormalSize t) fun u ↦ rowWeightFactor hi (t u)
  startRows := F.startRows (F.weightedNormalSize t) fun u ↦ rowWeightFactor hi (t u)
  startProduct := F.startProduct (F.weightedNormalSize t)
  startShare _ := 1
  startFactor := M
  endFraming := endFraming
  endProduct := endProduct
  endScale := endScale
  endFactor := endFactor

variable {F t} {m : ℕ} {F' : StraightFrame k n i m}
  {t' : (Fin (m + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {u : Fin (l + 1) → ℝ} {u' : Fin (m + 1) → ℝ}
  {M : (Fin (l + 1) → ℝ) → ℝ} {M' : (Fin (m + 1) → ℝ) → ℝ}
  {endProfile : ℝ × (Fin (l + 1) → ℝ) → ℝ} {endProfile' : ℝ × (Fin (m + 1) → ℝ) → ℝ}
  {endFraming : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (i + 1)) ℝ}
  {endFraming' : (Fin (m + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (i + 1)) ℝ}
  {endProduct : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {endProduct' : (Fin (m + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {endScale endFactor : (Fin (l + 1) → ℝ) → ℝ} {endScale' endFactor' : (Fin (m + 1) → ℝ) → ℝ}

/-- **They depend on the frame, the weights and the fields at the end at the parameter alone.** -/
theorem normalisedEnds_fixed_congr (hF : F.fixed u = F'.fixed u') (ht : t u = t' u')
    (hM : M u = M' u') (hprofile : ∀ X, endProfile (X, u) = endProfile' (X, u'))
    (hframing : endFraming u = endFraming' u') (hproduct : endProduct u = endProduct' u')
    (hscale : endScale u = endScale' u') (hfactor : endFactor u = endFactor' u') :
    (F.normalisedEnds ax hi t M endProfile endFraming endProduct endScale endFactor).fixed u =
      (F'.normalisedEnds ax hi t' M' endProfile' endFraming' endProduct' endScale'
        endFactor').fixed u' := by
  have e : ∀ {o : ℕ} (G : StraightFrame k n i o) w N P L Q S T v,
      (G.normalisedEnds ax hi w N P L Q S T).fixed v =
        ((G.fixed v).normalisedEnds ax hi (fun _ ↦ w v) (fun _ ↦ N v) (fun z ↦ P (z.1, v))
          (fun _ ↦ L v) (fun _ ↦ Q v) (fun _ ↦ S v) fun _ ↦ T v).fixed 0 :=
    fun _ _ _ _ _ _ _ _ _ ↦ rfl
  rw [e F, e F', hF, ht, hM, hframing, hproduct, hscale, hfactor,
    show (fun z : ℝ × (Fin (0 + 1) → ℝ) ↦ endProfile (z.1, u)) = fun z ↦ endProfile' (z.1, u') from
      funext fun z ↦ hprofile z.1]

end StraightFrame

namespace IsStraightFrame

variable {ι : Type} [Fintype ι] {F : StraightFrame k n i l}
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (h : IsStraightFrame R F) {ax : Fin (k + n)}
  (hne : ∀ u, F.lift u (dualRow (F.rows u) (Fin.last i)) ax ≠ 0)
  (hneg : ∀ u, F.endSlope u < 0)
  (hcubic : ∀ u X, F.model (X, u) =
    inflectionCubic (F.endInflection u) (F.endValue u) (F.endSlope u) X)
  {t : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}

include hneg in
omit [Fintype ι] h hne hcubic in
/-- The sizes are positive. -/
theorem _root_.TangleGeneral.Higher.StraightFrame.weightedNormalSize_pos (u : Fin (l + 1) → ℝ)
    (r : Fin (k + (n + 1))) : 0 < F.weightedNormalSize t u r := by
  refine div_pos (normalSize_pos (fun u ↦ inflectionRadius_pos (hneg u)) u r) ?_
  cases r using Fin.lastCases <;> simp [halfWeightFactor, Real.exp_pos]

include hne hneg hcubic in
omit [Fintype ι] h in
/-- **They take the cubic at the end to the standard profile over the factor along the axis.** -/
theorem _root_.TangleGeneral.Higher.StraightFrame.model_normalising (u : Fin (l + 1) → ℝ)
    (X : ℝ) :
    (F.model (F.normalisingShift ax u ax.castSucc +
        F.weightedNormalSize t u ax.castSucc * X, u) -
      F.normalisingShift ax u (Fin.last (k + n))) /
        F.weightedNormalSize t u (Fin.last (k + n)) =
      pairProfile 0 (X / halfWeightFactor (t u) ax.castSucc) := by
  have hr := (inflectionRadius_pos (hneg u)).ne'
  have e₁ : F.normalisingShift ax u ax.castSucc = F.endInflection u := by
    simp [StraightFrame.normalisingShift, normalShift, StraightFrame.endBase,
      StraightFrame.endSpeed, inv_mul_cancel₀ (hne u)]
  have e₂ : F.normalisingShift ax u (Fin.last (k + n)) = F.endValue u := by
    simp [StraightFrame.normalisingShift, normalShift]
  have e₃ : F.weightedNormalSize t u (Fin.last (k + n)) =
      inflectionRadius (F.endSlope u) ^ 3 := by
    simp [StraightFrame.weightedNormalSize, normalSize]
  have e₄ : F.weightedNormalSize t u ax.castSucc * X =
      inflectionRadius (F.endSlope u) * (X / halfWeightFactor (t u) ax.castSucc) := by
    simp [StraightFrame.weightedNormalSize, normalSize]
    ring
  have e₅ := inflectionCubic_normal (F.endInflection u) (F.endValue u)
    (inflectionRadius (F.endSlope u)) (X / halfWeightFactor (t u) ax.castSucc)
  rw [← eq_of_inflectionRadius (hneg u)] at e₅
  rw [e₁, e₂, e₃, e₄, hcubic, e₅, add_sub_cancel_left, mul_div_cancel_left₀ _ (pow_ne_zero 3 hr)]

variable (ht : ContDiff ℝ ∞ t)
include h hne hneg ht

/-- **The zoom is smooth.** -/
theorem contDiff_normalisingShift_size :
    ContDiff ℝ ∞ (F.normalisingShift ax) ∧ ContDiff ℝ ∞ (F.weightedNormalSize t) := by
  obtain ⟨hb, hs, hx, hv, hr⟩ := h.contDiff_endNumbers hne hneg
  refine ⟨contDiff_normalShift hb hs hx hv, contDiff_pi.2 fun r ↦ ?_⟩
  refine (contDiff_pi.1 (contDiff_normalSize hr) r).div ?_ fun u ↦ ?_
  · cases r using Fin.lastCases with
    | last => simpa using contDiff_const
    | cast r =>
      simpa [halfWeightFactor] using ((contDiff_pi.1 ht r.castSucc).div_const 2).exp
  · cases r using Fin.lastCases <;> simp [halfWeightFactor, (Real.exp_pos _).ne']

variable {hi : i + 1 ≤ n} {M : (Fin (l + 1) → ℝ) → ℝ}
  {endProfile : ℝ × (Fin (l + 1) → ℝ) → ℝ}
  {endFraming : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (i + 1)) ℝ}
  {endProduct : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {endScale endFactor : (Fin (l + 1) → ℝ) → ℝ}
  {P₀ : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι}
  (horth : ∀ u, (P₀ u)ᵀ * ((LinearMap.toMatrix' (F.read u).toLinearMap)ᵀ *
      LinearMap.toMatrix' (F.read u).toLinearMap) =
    (LinearMap.toMatrix' (F.read u).toLinearMap)ᵀ *
      LinearMap.toMatrix' (F.read u).toLinearMap * P₀ u)
  (hrows : ∀ u, F.rows u * LinearMap.toMatrix' (F.read u).toLinearMap * P₀ u =
    F.rows u * LinearMap.toMatrix' (F.read u).toLinearMap)
  (hR : ∀ u c, R u c * F.scaledRead (F.weightedNormalSize t) u =
    inflectionRadius (F.endSlope u) • (diagonal (rowWeightFactor hi (t u))⁻¹ * R₀ c *
      StraightFrame.startProjection (F.weightedNormalSize t) P₀ u))

include horth hrows hR in
/-- **They are ends of moves of framings**, for fields at the end of such moves. -/
theorem isDualEnds_normalisedEnds (hM : ContDiff ℝ ∞ M) (hM₀ : ∀ u, 0 < M u)
    (hprofile : ContDiff ℝ ∞ endProfile)
    (hinflected : ∀ u, IsInflectedProfile (fun X ↦ endProfile (X, u)) 0)
    (hframing : ∀ a b, ContDiff ℝ ∞ fun u ↦ endFraming u a b)
    (hproduct : ∀ a b, ContDiff ℝ ∞ fun u ↦ endProduct u a b)
    (hscale : ContDiff ℝ ∞ endScale) (hscale₀ : ∀ u, 0 < endScale u)
    (hfactor : ContDiff ℝ ∞ endFactor) (hfactor₀ : ∀ u, 0 < endFactor u)
    (hposDef : ∀ u, (endProduct u).PosDef)
    (hplane : ∀ (s : ExtSimplex l) z, zoomedPlane (F.weightedNormalSize t) F.plane s.1
      (endFraming s.1 *ᵥ z) = endFraming s.1 *ᵥ z)
    (hpair : ∀ u a z, z ≠ 0 → 0 < R₀ a *ᵥ (endFraming u *ᵥ z) ⬝ᵥ z)
    (hallowed : ∀ u a y, y ≠ 0 →
      let B := dualRows (R₀ a₀) (endFraming u)
      let z := y - (endFraming u * B) *ᵥ y
      let G := splitProduct (endFraming u) B (endProduct u)
      z ⬝ᵥ G *ᵥ z - endScale u *
          (B *ᵥ y ⬝ᵥ B *ᵥ y - (B *ᵥ y) (Fin.last i) * (B *ᵥ y) (Fin.last i)) ≤ 0 →
        0 < R₀ a *ᵥ y ⬝ᵥ B *ᵥ y) :
    IsDualEnds R₀ a₀
      (F.normalisedEnds ax hi t M endProfile endFraming endProduct endScale endFactor) :=
  let ⟨hb, ha⟩ := h.contDiff_normalisingShift_size hne hneg ht
  have hpos := StraightFrame.weightedNormalSize_pos hneg (t := t)
  have he₀ : ∀ u b, 0 < rowWeightFactor hi (t u) b := fun _ _ ↦ Real.exp_pos _
  have he : ∀ b, ContDiff ℝ ∞ fun u ↦ rowWeightFactor hi (t u) b := fun _ ↦
    ((contDiff_pi.1 ht _).div_const 2).exp
  { contDiff_centre := contDiff_zoomedCentre hb ha hpos h.contDiff_centre
    isPlaneField := h.isPlaneField.zoomed ha hpos
    contDiff_startProfile := by
      have hd : ContDiff ℝ ∞ fun z : ℝ × (Fin (l + 1) → ℝ) ↦
          z.1 / halfWeightFactor (t z.2) ax.castSucc :=
        contDiff_fst.div (((contDiff_pi.1 ht _).div_const 2).exp.comp contDiff_snd)
          fun _ ↦ (Real.exp_pos _).ne'
      exact (show ContDiff ℝ ∞ (pairProfile 0) by unfold pairProfile; fun_prop).comp hd
    contDiff_endProfile := hprofile
    contDiff_startFraming := h.contDiff_startFraming ha hpos he₀ he
    contDiff_startRows := h.contDiff_startRows ha he₀ he
    contDiff_startProduct := h.contDiff_startProduct ha
    contDiff_startShare := contDiff_const
    contDiff_startFactor := hM
    contDiff_endFraming := hframing
    contDiff_endProduct := hproduct
    contDiff_endScale := hscale
    contDiff_endFactor := hfactor
    posDef_start := h.posDef_startProduct hpos
    posDef_end := hposDef
    rows_framing := h.startRows_mul_startFraming hpos he₀
    start_orth := fun u c _ hy ↦ h.startFraming_orth hpos u c hy
    plane_start := h.plane_startFraming hpos
    plane_end := hplane
    pairing_start := fun u c _ hz ↦ h.pairing_startFraming hpos he₀ horth hrows
      (fun u ↦ inflectionRadius_pos (hneg u)) hR u c hz
    pairing_end := hpair
    startShare_pos := fun _ ↦ one_pos
    startShare_le := fun _ ↦ le_rfl
    startFactor_pos := hM₀
    endScale_pos := hscale₀
    endFactor_pos := hfactor₀
    end_allowed := hallowed
    inflected := fun u ↦ ⟨0, isInflectedProfile_pairProfile_div
      (f := halfWeightFactor (t u) ax.castSucc) (Real.exp_pos _), hinflected u⟩ }

end IsStraightFrame

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)} {ι : Type} [Fintype ι] {ax : Fin (k + n)}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} (C : FrameChoice S ax R)
  (hne : ∀ {L} (D : S.Data L) u,
    (C.frame D).lift u (dualRow ((C.frame D).rows u) (Fin.last i)) ax ≠ 0)
  (hneg : ∀ {L} (D : S.Data L) u, (C.frame D).endSlope u < 0) (K : CoordinateFactors k n S)
  (base : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
  (hbase : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (base D))

/-- **Over the simplex they are the zoom with the factors of the weights.** -/
theorem FrameChoice.weightedZoom_shift_size
    (hpoint : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
      C.point D s = euclidVectorL (k + (n + 1)) (base D s.1))
    {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len)
    {t : (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
    (ht : K.factor D s.1 = halfWeightFactor (t s.1)) :
    let G := (C.endNumbers hne hneg).weightedZoom K C.toGraphChoice base hbase hpoint
    G.shift (fun _ ↦ 1) D s.1 = (C.frame D).normalisingShift ax s.1 ∧
      G.size (fun _ ↦ 1) D s.1 = (C.frame D).weightedNormalSize t s.1 := by
  intro G
  constructor <;> funext r <;> cases r using Fin.lastCases <;>
    simp [G, StraightFrame.normalisingShift, StraightFrame.weightedNormalSize,
      NormalNumbers.weightedZoom, NormalNumbers.shift, normalShift, NormalNumbers.weightedSize,
      CoordinateFactors.rampFactor, NormalNumbers.rampRadius, normalSize, FrameChoice.endNumbers,
      ← ht]

end TangleGeneral.Higher

end
