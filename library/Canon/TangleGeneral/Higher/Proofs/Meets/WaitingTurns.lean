import Canon.TangleGeneral.Higher.Proofs.Meets.EndIntervals
import Canon.TangleGeneral.Higher.Proofs.Meets.TurnEnd

/-!
# Waiting turns after the zoom by the factors of the squeeze

An idempotent map onto the plane of a frame of a meet which is symmetric for the product of the
chosen map becomes, conjugated by the factors of the squeeze, the moved projection of the start.
So when the paths of planes of a family are waiting turns sheared after such maps by the
differentials of the height of the start at the coordinates times the factors, scaling the family
by the factors gives the waiting turns from which the homotopy to the turns of the starts begins.

## Main results

* `TangleGeneral.Higher.meetStartProjection_eq_conj`: **the moved projection.**
* `TangleGeneral.Higher.hasWaitingTurns_coordinateZoom`: **the waiting turns after the zoom.**
-/

open CategoryTheory Simplicial Opposite Set Matrix HigherBord HigherTangle
open TangleGeneral.Labels (baseMap LabelledSimplex pathStart points)
open TangleGeneral.Continuous
open scoped ContDiff unitInterval

noncomputable section

namespace TangleGeneral.Higher

open StartChange (onwardTime)

variable {k n : ℕ} {p : Fin (n + 2)} {ι : Type*} [Finite ι]
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  (hone : ∃ a, g a = 1)

/-- **The moved projection of a start** is the conjugate by the factors of the squeeze of the
idempotent map onto the plane of the frame which is symmetric for the product of the chosen
map. -/
theorem meetStartProjection_eq_conj {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hD : D ∈ meetFrames p g) (hinj : Function.Injective D)
    {P : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hidem : ∀ u, P (P u) = P u)
    (hrange : LinearMap.range P.toLinearMap = LinearMap.range D.toLinearMap)
    (hsymm : ∀ u v,
      P u ⬝ᵥ meetEndProduct D (meetFraming (p := p) hone D) (meetMapFactor p hone D) *ᵥ v =
        u ⬝ᵥ meetEndProduct D (meetFraming (p := p) hone D) (meetMapFactor p hone D) *ᵥ P v) :
    meetStartProjection p hone D = (scaleCoords (squeezeScale p (meetMap p hone D))).comp
      (P.comp (scaleCoords (squeezeScale p (meetMap p hone D))⁻¹)) := by
  obtain ⟨a, ha⟩ := id hone
  obtain ⟨hL, hδ, -⟩ := meetMap_spec hone hD
  have h1 := ha ▸ hL a
  have hA := isRowPositive_meetLinear h1 hδ
  set A := meetMap p hone D
  set W := shearedMap D (meetFraming (p := p) hone D) (meetMapFactor p hone D)
  set D' := D + (1 : ℝ) • shearOf p D
  have hc : ∀ r, squeezeScale p A r ≠ 0 := fun r ↦ (hA.squeezeScale_pos r).ne'
  have hS : IsUnit (squeezeLinear p A) := by
    rw [← squeezePath_one]
    exact isUnit_squeezePath hA 1
  have hSW : ∀ v r, squeezeLinear p A v r = squeezeScale p A r * W v r := fun v r ↦
    squeezeLinear_apply v r
  have hinj' : Function.Injective D' := injective_add_smul_shearOf hinj 1
  have hW : ∀ u, W (D' u) ∈ LinearMap.range D.toLinearMap := fun u ↦ by
    have h := (mem_range_meetStartMap_iff hone hD hinj _).1
      (LinearMap.mem_range_self _ u)
    have e : (fun r ↦ squeezeLinear p A (D' u) r / squeezeScale p A r) = W (D' u) :=
      funext fun r ↦ by rw [hSW, mul_div_cancel_left₀ _ (hc r)]
    rwa [← e]
  have hW' : ∀ y ∈ LinearMap.range D.toLinearMap, ∃ u, W (D' u) = y := fun y hy ↦ by
    obtain ⟨u, hu⟩ := (mem_range_meetStartMap_iff hone hD hinj
      fun r ↦ squeezeScale p A r * y r).2
      (mem_of_eq_of_mem (funext fun r ↦ mul_div_cancel_left₀ (y r) (hc r)) hy)
    exact ⟨u, funext fun r ↦ mul_left_cancel₀ (hc r) ((hSW _ r).symm.trans (congrFun hu r))⟩
  have hfix : ∀ y ∈ LinearMap.range D.toLinearMap, P y = y := fun y hy ↦ by
    obtain ⟨u, rfl⟩ := hrange ▸ hy
    exact hidem u
  refine ContinuousLinearMap.ext fun x ↦ ?_
  obtain ⟨v, rfl⟩ : ∃ v, squeezeLinear p A v = x :=
    ⟨Ring.inverse (squeezeLinear p A) x, DFunLike.congr_fun (Ring.mul_inverse_cancel _ hS) x⟩
  set v₀ := v - D' (leftInverse D' v) with hv₀
  have hinv : Ring.inverse (squeezeLinear p A) (squeezeLinear p A v) = v :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ hS) v
  have hrest : P (W v₀) = 0 := by
    obtain ⟨u, hu⟩ := hW' (P (W v₀)) (hrange ▸ LinearMap.mem_range_self P.toLinearMap _)
    have h := hsymm (W v₀) (P (W v₀))
    rw [hidem] at h
    have hrows : D' u ⬝ᵥ v₀ = 0 := by
      have e := congrArg (fun w ↦ ∑ j, u j * w j) (pairing_sub_leftInverse hinj' v)
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at e
      refine Eq.trans ?_ e
      conv_lhs => rw [pi_eq_sum_univ' u]
      simp [pairing, dotProduct, map_sum, Finset.mul_sum, Finset.sum_mul, v₀, mul_assoc]
      exact Finset.sum_comm
    rw [← hu, dotProduct_meetEndProduct h1 hδ, dotProduct_meetEndProduct h1 hδ,
      dotProduct_comm v₀, hrows] at h
    rw [← hu, dotProduct_self_eq_zero.1 h, map_zero]
  have hPW : P (W v) = W (D' (leftInverse D' v)) := by
    rw [show v = D' (leftInverse D' v) + v₀ by rw [hv₀]; abel, map_add, map_add, hrest,
      hfix _ (hW _), add_zero, map_add, leftInverse_apply hinj', show leftInverse D' v₀ = 0 by
        rw [leftInverse, ContinuousLinearMap.comp_apply, pairing_sub_leftInverse hinj', map_zero],
      add_zero]
  have e : scaleCoords (squeezeScale p A)⁻¹ (squeezeLinear p A v) = W v := funext fun r ↦ by
    simp [hSW, hc r]
  funext r
  simp only [ContinuousLinearMap.comp_apply, e, hPW, scaleCoords_apply, Pi.mul_apply]
  show squeezeLinear p A (D' (leftInverse D'
    (Ring.inverse (squeezeLinear p A) (squeezeLinear p A v)))) r = _
  rw [hinv, hSW]

variable {L : SimplexCategoryᵒᵖ} (z : (meetFrameSet p g : SSet.{0}).obj L)
  {kk : Fin (k + (n + 2)) → ℕ}
  (ρ : LabelledSimplex (r := 0) (e := k) (n := n + 2)
    (pathStart (markProj (baseMap 0 k (n + 2)) (Mark k (n + 1)))) kk L.unop.len)

omit [Finite ι] hone in
/-- Diagonal maps which keep the last time carry shears of lines to shears of lines. -/
theorem scaleCoords_snoc_comp_lineShear {b c : Fin (k + (n + 1)) → ℝ} (hb : ∀ r, b r ≠ 0)
    {φ φ₀ : (Fin (k + (n + 1)) → ℝ) →L[ℝ] ℝ}
    {P P' : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hφ : φ₀ = φ.comp (scaleCoords c)) (hP : ∀ y, c * P y = P' (c * y)) (τ : I) :
    (scaleCoords (Fin.snoc b 1)).comp (lineShear (n := n + 1) φ₀ P τ) =
      (lineShear (n := n + 1) φ (P'.comp (scaleCoords fun r ↦ c r / b r)) τ).comp
        (scaleCoords (Fin.snoc b 1 : Fin (k + (n + 1 + 1)) → ℝ)) := by
  subst hφ
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have e : c * (horizontal k (n + 1) v) =
      (fun r ↦ c r / b r) * horizontal k (n + 1) (Fin.snoc b 1 * v) := funext fun r ↦ by
    simp [horizontal, div_mul_eq_mul_div, mul_div_assoc, hb r]
  funext i
  induction i using Fin.lastCases with
  | last => simp [lineShear, lastUnit, hP, e]
  | cast r => simp [lineShear, lastUnit, Fin.castSucc_ne_last]

omit z in
set_option maxRecDepth 1000 in
-- The paths with starts in a meet are subtypes nested deeper than the default.
/-- A waiting turn sheared before the factors left to run spans the homotopy at the share zero. -/
theorem range_scaleCoords_comp_waitingTurn (f : MeetStarts p g)
    (φ : (Fin (k + (n + 1)) → ℝ) →L[ℝ] ℝ)
    {P : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hP : ∀ y, startScale hone f * P y =
      meetStartProjection p hone (startDir f.1) (startScale hone f * y)) (τ : I) :
    LinearMap.range ((scaleCoords (Fin.snoc (fun r ↦ backStep (startScale hone f r) τ) 1 :
        Fin (k + (n + 1 + 1)) → ℝ)).comp
      ((lineShear (n := n + 1) (φ.comp (scaleCoords (startScale hone f))) P τ).comp
        (f.1.1 (onwardTime 1 τ)))).toLinearMap =
      LinearMap.range (endFrame hone f φ 0 τ).toLinearMap := by
  have key := scaleCoords_snoc_comp_lineShear (φ := φ)
    (fun r ↦ (backStep_pos (startScale_pos hone f r) τ).ne') rfl hP τ
  exact (congrArg (fun A ↦ LinearMap.range (ContinuousLinearMap.toLinearMap A))
    (ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun key (f.1.1 (onwardTime 1 τ) v))).trans
      (range_endFrame_zero hone f φ τ).symm

omit z ρ in
/-- The symmetric map before the factors is the moved projection after them. -/
theorem startScale_mul_eq_meetStartProjection (f : MeetStarts p g)
    {P : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} (hidem : ∀ u, P (P u) = P u)
    (hP : ∀ y, P y = y ↔ y ∈ LinearMap.range (startDir f.1).toLinearMap)
    (hsymm : ∀ u v,
      let D := startDir f.1
      let G := meetEndProduct D (meetFraming (p := p) hone D) (meetMapFactor p hone D)
      P u ⬝ᵥ G *ᵥ v = u ⬝ᵥ G *ᵥ P v) (y : Fin (k + (n + 1)) → ℝ) :
    startScale hone f * P y =
      meetStartProjection p hone (startDir f.1) (startScale hone f * y) := by
  have hrange : LinearMap.range P.toLinearMap = LinearMap.range (startDir f.1).toLinearMap :=
    Submodule.ext fun y ↦ ⟨by rintro ⟨u, rfl⟩; exact (hP _).1 (hidem u),
      fun hy ↦ ⟨y, (hP y).2 hy⟩⟩
  rw [meetStartProjection_eq_conj hone f.2
    (injective_of_horizontalIncl (horizontalIncl_comp_startDir f.1 ▸ f.1.2.1 0)) hidem hrange hsymm]
  have e : scaleCoords (startScale hone f)⁻¹ (startScale hone f * y) = y :=
    funext fun r ↦ by simp [(startScale_pos hone f r).ne']
  simp only [ContinuousLinearMap.comp_apply, show squeezeScale p (meetMap p hone
    (startDir f.1)) = startScale hone f from rfl, e]
  exact (scaleCoords_apply _ _).symm

omit ρ in
/-- The factors left to run of the sizes at a parameter. -/
theorem backFactor_meetEndSizes (s : ExtSimplex L.unop.len) (τ : I) :
    backFactor (meetEndSizes hone z) s.1 τ =
      Fin.snoc (fun r ↦ backStep (startScale hone (smoothPoint z s) r) τ) 1 :=
  funext fun i ↦ by
    induction i using Fin.lastCases with
    | last => simp [backFactor, meetEndSizes, stageScale]
    | cast r =>
      rw [backFactor_eq_backStep, Fin.snoc_castSucc, meetEndSizes, Fin.snoc_castSucc,
        meetValue_eq]
      rfl

set_option maxRecDepth 1000 in
-- The paths with starts in a meet are subtypes nested deeper than the default.
/-- **The waiting turns after the zoom**: labels sheared after symmetric maps onto the planes by
the differentials of the height at the coordinates times the factors become, on scaling by the
factors, the waiting turns. -/
theorem hasWaitingTurns_coordinateZoom
    {P : (Fin (L.unop.len + 1) → ℝ) →
      (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    {h : (Fin (k + (n + 1)) → ℝ) × (Fin (L.unop.len + 1) → ℝ) → ℝ}
    (hidem : ∀ (s : ExtSimplex L.unop.len) u, P s.1 (P s.1 u) = P s.1 u)
    (hP : ∀ (s : ExtSimplex L.unop.len) y,
      P s.1 y = y ↔ y ∈ LinearMap.range (startDir (smoothPoint z s).1).toLinearMap)
    (hsymm : ∀ (s : ExtSimplex L.unop.len) u v,
      let D := startDir (smoothPoint z s).1
      let G := meetEndProduct D (meetFraming (p := p) hone D) (meetMapFactor p hone D)
      P s.1 u ⬝ᵥ G *ᵥ v = u ⬝ᵥ G *ᵥ P s.1 v)
    (hh : ∀ (s : ExtSimplex L.unop.len) y, h (y, s.1) = meetStartHeight hone z
      ((fun r ↦ squeezeScale p (meetMap p hone (startDir (smoothPoint z s).1)) r * y r), s.1))
    (hρ : ∀ (q : points ρ.M) (τ : I), ((ρ.label q).1.2 τ).toSubmodule =
      (LinearMap.range ((euclidVectorL (k + (n + 2))).comp
        ((lineShear (fderiv ℝ (fun y ↦ h (y, q.1.2.1))
            (horizontal k (n + 1) fun i ↦ q.1.1 (Sum.inr i))) (P q.1.2.1) τ).comp
          ((smoothPoint z q.1.2).1.1 (onwardTime 1 τ)))).toLinearMap)ᗮ) :
    HasWaitingTurns hone z
      (coordinateZoom (contDiff_meetEndSizes hone z) (meetEndSizes_pos hone z) ρ) := by
  intro q τ
  obtain ⟨q₀, hs, hy, -, hlabel⟩ :=
    exists_label_coordinateZoom (contDiff_meetEndSizes hone z) (meetEndSizes_pos hone z) ρ q
  have h₀ := toSubmodule_path_eq_of_range _ (hlabel τ) (hρ q₀ τ)
  rw [hs] at h₀
  refine h₀.trans ?_
  obtain ⟨f, hf⟩ : ∃ f, smoothPoint z q.1.2 = f := ⟨_, rfl⟩
  rw [hf] at h₀ ⊢
  have hB := backFactor_meetEndSizes hone z q.1.2 τ
  rw [hf] at hB
  have hφ : fderiv ℝ (fun y ↦ h (y, q.1.2.1)) (horizontal k (n + 1) fun i ↦ q₀.1.1 (Sum.inr i)) =
      (startSlope hone z q.1).comp (scaleCoords (startScale hone f)) := by
    have hx : scaleCoords (startScale hone f)
        (horizontal k (n + 1) fun i ↦ q₀.1.1 (Sum.inr i)) =
          horizontal k (n + 1) fun i ↦ q.1.1 (Sum.inr i) := funext fun r ↦ by
      simp [horizontal, hy, meetEndSizes, meetValue_eq, hf, startScale]
      exact mul_div_cancel₀ _ (startScale_pos hone f r).ne'
    rw [show (fun y ↦ h (y, q.1.2.1)) = (fun y ↦ meetStartHeight hone z (y, q.1.2.1)) ∘
      scaleCoords (startScale hone f) from funext fun y ↦ by simp [hh, hf]; rfl]
    refine HasFDerivAt.fderiv (HasFDerivAt.comp (g := fun y ↦ meetStartHeight hone z
      (y, q.1.2.1)) _ ?_ (ContinuousLinearMap.hasFDerivAt _))
    rw [hx]
    exact (((contDiff_meetStartHeight hone z).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _).hasFDerivAt
  have hc := startScale_mul_eq_meetStartProjection hone f (hidem q.1.2) (hf ▸ hP q.1.2)
    (hf ▸ hsymm q.1.2)
  rw [hφ, hB]
  refine congrArg Submodule.orthogonal ((LinearMap.range_comp _ _).trans
    ((congrArg (Submodule.map _) ?_).trans (LinearMap.range_comp _ _).symm))
  exact range_scaleCoords_comp_waitingTurn hone f _ hc τ

end TangleGeneral.Higher

end
