import Canon.TangleGeneral.Higher.Proofs.Birth.ContractData
import Canon.TangleGeneral.Higher.Proofs.Birth.MovedKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.Normalise
import Canon.TangleGeneral.Higher.Proofs.Birth.ZoomHeight

/-!
# Zooms keep births

A zoom by a positive size for each coordinate takes an aligned birth chart of a member to one in
coordinates rescaled by the sizes of the rows, and its data along the axis to positive multiples
with the vectors rescaled.  Where the recorded vectors of the mark only get a positive factor, as
when the sizes of the horizontal coordinates agree or when the weights follow, the classes of
births do not see these factors.

## Main results

* `TangleGeneral.Higher.IsPairClass.of_smul_recorded`: positive factors of the recorded vectors.
* `TangleGeneral.Higher.HasAxisDataAt.of_zoomed`: the data.
* `TangleGeneral.Higher.hasAxisDataAt_zoomed`: the data of a zoomed chart for a zoomed mark.
* `TangleGeneral.Higher.isBirthChart_zoomLabelled`: the chart.
-/

open Set Filter Matrix Canon.Bordism HigherBord CobordismGeneral
open CobordismGeneral.Generation (Coord axisJet axisJet_hessian axisJet_cubic)
open TangleGeneral.Generation (AmbientMove positionCoords)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous
open HigherTangle (basePlane isOpen_setOf_mem_boxFamily)
open scoped ContDiff Matrix

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l j : ℕ} {p : Fin (n + 1)} {ι : Type*}
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}

/-- **The class of births does not see a positive factor of the recorded vectors.** -/
theorem IsPairClass.of_smul_recorded {J J' : CriticalData (n + 1) (FramedLabel (k + n) n)} {c : ℝ}
    (hc : 0 < c) (hH : J'.hessian = J.hessian) (hC : J'.cubic = J.cubic)
    (hl : J'.label.1 = J.label.1) (hF : J'.label.2 = c • J.label.2) (h : IsPairClass g j J) :
    IsPairClass g j J' := by
  refine ⟨CriticalData.IsAllowed.congr (J := slopeData 1 J) (J' := slopeData 1 J') hH hl
    (fun v _ ↦ congrFun hC v) h.1, fun a ↦ ?_⟩
  have hS : ∀ u i, (slopeData (g a) J').slope u i = c * (slopeData (g a) J).slope u i :=
      fun u i ↦ by
    simp only [slopeData, frameMap_apply, hF]
    induction i using Fin.lastCases with
    | last => simp [rowVectors]
    | cast i => simp [rowVectors, Matrix.mulVec_smul, Finset.mul_sum, mul_left_comm]
  have hm : (slopeData (g a) J').hessianMatrix = (slopeData (g a) J).hessianMatrix := by
    simp only [CriticalData.hessianMatrix, slopeData, hH]
  have hpair : ∀ {i : ℕ} (hi : i ≤ n + 1) P u, (slopeData (g a) J').morsePairing hi P u =
      c * (slopeData (g a) J).morsePairing hi P u := fun {i} hi P u ↦ by
    simp only [CriticalData.morsePairing, hS, Finset.mul_sum, mul_assoc,
      show (slopeData (g a) J').label = (slopeData (g a) J).label from hl]
  obtain ⟨h₁, h₂⟩ := h.2 a
  refine ⟨fun hj P hP u hu hneg ↦ ?_, fun i hi hle hn P hP ↦ ?_⟩
  · rw [hpair]
    exact mul_pos hc (h₁ hj P (hm ▸ hP) u hu (hH ▸ hneg))
  · obtain ⟨hb₁, hb₂⟩ := h₂ i hi hle hn P (hm ▸ hP)
    refine ⟨fun u hu hneg ht ↦ ?_, fun v hv hv₁ hker ↦ ?_⟩
    · rw [hpair]
      refine mul_pos hc (hb₁ u hu (hH ▸ hneg) ?_)
      simpa only [CriticalData.IsTimed,
        show (slopeData (g a) J').label = (slopeData (g a) J).label from hl] using ht
    · rw [hS, show (slopeData (g a) J').cubic v = (slopeData (g a) J).cubic v from congrFun hC v,
        mul_assoc]
      exact mul_pos hc (hb₂ v hv hv₁ (hH ▸ hker))

/-- **The data after a zoom**: coordinates rescaled by `ρ`, positions by `D`, the height by a
positive factor, and the recorded vectors of the mark by one. -/
theorem HasAxisDataAt.of_zoomed {μ μ' : Mark k n}
    {V V' : Coord (n + 1) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} {f f' : Coord (n + 1) → ℝ} {X X' c κ : ℝ}
    {ρ : Fin (n + 1) → ℝ} (h : HasAxisDataAt p (IsPairClass g j) μ V f X) (hρ : ∀ i, 0 < ρ i)
    (hc : 0 < c) (hκ : 0 < κ)
    {D : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} (hD : IsUnit D)
    (hcov : μ'.1 = (μ.pushMatrix D).1) (hprod : μ'.2.1 = μ.2.1.pushMatrix D)
    (hrec : ∀ z (i : Fin (k + n)), Real.exp (μ'.2.2 i.castSucc / 2) * (D *ᵥ z) i.castSucc =
      c * (Real.exp (μ.2.2 i.castSucc / 2) * z i.castSucc))
    (hV : ∀ u, V' u = D *ᵥ V (ρ * u))
    (hH : ∀ u v, fderiv ℝ (fderiv ℝ f') (Pi.single p X') u v =
      κ * fderiv ℝ (fderiv ℝ f) (Pi.single p X) (ρ * u) (ρ * v))
    (h₂ : deriv (deriv (axisRestriction f' p)) X' =
      κ * ρ p ^ 2 * deriv (deriv (axisRestriction f p)) X)
    (h₃ : iteratedDeriv 3 (axisRestriction f' p) X' =
      κ * ρ p ^ 3 * iteratedDeriv 3 (axisRestriction f p) X) :
    HasAxisDataAt p (IsPairClass g j) μ' V' f' X' := by
  intro N hN a ha
  set M : Fin (n + 1) → Coord (n + 1) := fun i ↦ ρ * N i
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hD
  have hback : ∀ z, D⁻¹ *ᵥ (D *ᵥ z) = z := fun z ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul D hdet, Matrix.one_mulVec]
  have hcv : ∀ i, coordVector (k := k) (velocityFrame V' N i) =
      D *ᵥ coordVector (k := k) (velocityFrame V M i) := fun i ↦ by
    rw [coordVector_velocityFrame, coordVector_velocityFrame, hV]
  have hort : IsOrthoFrame μ.2.1 (velocityFrame V M) := by
    refine ⟨fun i r hr ↦ by
      rw [velocityFrame, prependTimesEquiv_fst, dif_neg (not_lt.2 hr)]; rfl, fun i r ↦ ?_⟩
    have e := hN.weightedDot_eq i r
    rwa [hcv, hcv, hprod, weightedDot_pushMatrix hD, hback, hback] at e
  have hM : ∀ u, frameMap M u = ρ * frameMap N u := fun u ↦ by
    simp [frameMap_apply, M, Finset.mul_sum]
  have hρp : 0 < κ * ρ p ^ 2 := mul_pos hκ (pow_pos (hρ p) 2)
  have ha' : a / (κ * ρ p ^ 2) ∈ uIcc 0 (deriv (deriv (axisRestriction f p)) X) := by
    rw [h₂] at ha
    rcases mem_uIcc.1 ha with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩
    · exact mem_uIcc.2 (Or.inl ⟨div_nonneg a₁ hρp.le, (div_le_iff₀ hρp).2 (by linarith)⟩)
    · exact mem_uIcc.2
        (Or.inr ⟨(le_div_iff₀ hρp).2 (by linarith), div_nonpos_of_nonpos_of_nonneg a₂ hρp.le⟩)
  set J₀ := ofJet (axisJet f p X (velocityTimes V) M (slopeLabels μ (velocityFrame V M))
    (a / (κ * ρ p ^ 2))) with hJ₀
  set J' := ofJet (axisJet f' p X' (velocityTimes V') N
    (slopeLabels μ' (velocityFrame V' N)) a) with hJ'
  have hl : J'.label.1 = J₀.label.1 := funext fun r ↦ funext fun i ↦ by
    simp only [hJ', hJ₀, ofJet, axisJet, slopeLabels, readLabels, hcov, Mark.pushMatrix, if_pos hD,
      hcv]
    rw [← Matrix.dotProduct_mulVec, hback]
  have hF : J'.label.2 = c • J₀.label.2 := funext fun i ↦ funext fun r ↦ by
    simp only [hJ', hJ₀, ofJet, axisJet, slopeLabels, normalFrame, horizontal,
      ContinuousLinearMap.coe_pi', ContinuousLinearMap.proj_apply, hcv, Pi.smul_apply,
      smul_eq_mul]
    exact hrec _ r
  refine IsPairClass.of_smul (J := { J₀ with label := (J₀.label.1, c • J₀.label.2) })
    hκ (fun u v ↦ ?_) (fun u ↦ ?_) (Prod.ext hl hF)
    (IsPairClass.of_smul_recorded (J := J₀) hc rfl rfl rfl rfl (h M hort _ ha'))
  · simp only [hJ', hJ₀, ofJet, axisJet_hessian, hM, hH, h₂, Pi.mul_apply]
    field_simp [(hρ p).ne', hκ.ne']
  · simp only [hJ', hJ₀, ofJet, axisJet_cubic, hM, h₃, Pi.mul_apply]
    ring

section Member

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K : Fin (k + (n + 1)) → ℕ} {b a : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  (hb : ContDiff ℝ ∞ b) (ha : ContDiff ℝ ∞ a) (hpos : ∀ w i, 0 < a w i)

/-- The zoom on the times at a parameter. -/
theorem timesAt_zoomMove (s : ExtSimplex l) (y : Fin (k + (n + 1)) → ℝ) :
    (zoomMove hb ha hpos).timesAt s y = fun i ↦ b s.1 i + a s.1 i * y i := by
  funext i
  simp [AmbientMove.timesAt, zoomMove, AmbientMove.ofCoordinates, zoomStage, stageScale,
    Real.smoothTransition.one]

/-- Its inverse. -/
theorem invTimesAt_zoomMove (s : ExtSimplex l) (y : Fin (k + (n + 1)) → ℝ) :
    (zoomMove hb ha hpos).invTimesAt s y = fun i ↦ (y i - b s.1 i) / a s.1 i := by
  funext i
  simp [AmbientMove.invTimesAt, zoomMove, AmbientMove.ofCoordinates, unzoomStage, stageScale,
    Real.smoothTransition.one]

/-- The differential of the inverse. -/
theorem fderiv_invTimesAt_zoomMove (s : ExtSimplex l) (y u : Fin (k + (n + 1)) → ℝ) :
    fderiv ℝ ((zoomMove hb ha hpos).invTimesAt s) y u = fun i ↦ u i / a s.1 i := by
  let A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ (a s.1 i)⁻¹ •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) i
  have e : (zoomMove hb ha hpos).invTimesAt s = fun y ↦ A y - A (b s.1) := funext fun y ↦ by
    rw [invTimesAt_zoomMove]
    funext i
    simp [A, div_eq_inv_mul, mul_sub]
  rw [e, (A.hasFDerivAt.sub_const (A (b s.1))).fderiv]
  funext i
  simp [A, div_eq_inv_mul]

variable
  (ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l)
  {s : ExtSimplex l} {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
  {x₀ : ℝ} {ρ' : Fin (n + 1) → ℝ}

/-- Their domain. -/
abbrev zoomDomain (p : Fin (n + 1)) (x₀ : ℝ) (ρ' : Fin (n + 1) → ℝ) (s : ExtSimplex l)
    (dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ)))
    (φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ) :
    Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ)) :=
  zoomCoords p x₀ ρ' ⁻¹' dom ∩
    {q | ((zoomMove hb ha hpos).invTimesAt s (φ (zoomCoords p x₀ ρ' q)), s) ∈
      boxFamily (zoomIntervals hb ha hpos ρ.I)}

/-- The shift of the rows of the zoomed chart. -/
def zoomShift (β : Fin (k + (n + 1)) → ℝ) (p : Fin (n + 1)) (x₀ : ℝ) (ρ' : Fin (n + 1) → ℝ)
    (sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ) (z : ℝ × (Fin 1 → ℝ)) (i : Fin (n + 1)) : ℝ :=
  if h : i ≠ p ∧ i ≤ p ∧ (p : ℕ) + 1 ≤ n + i then
    (sh (x₀ + ρ' p * z.1, z.2) i -
      β ⟨k + n + i - ((p : ℕ) + 1), by have := h.2.2; have := Fin.le_def.1 h.2.1; omega⟩) / ρ' i
  else 0

section Chart

variable (h : IsBirthChart (l := 0) p (memberOverPoint ρ.M s) dom φ F sh)
include h

/-- The domain is open. -/
theorem isOpen_zoomDomain : IsOpen (zoomDomain hb ha hpos ρ p x₀ ρ' s dom φ) :=
  ((((zoomMove hb ha hpos).contDiff_invTimesAt s).continuous.comp_continuousOn
    (h.contDiffOn.continuousOn.comp contDiff_zoomCoords.continuous.continuousOn
      fun _ hq ↦ hq)).isOpen_inter_preimage (h.isOpen.preimage contDiff_zoomCoords.continuous)
    (t := {y | (y, s) ∈ boxFamily (zoomIntervals hb ha hpos ρ.I)})
    ((isOpen_setOf_mem_boxFamily 0 (zoomIntervals hb ha hpos ρ.I) s).preimage
      ((positionCoords 0 (k + (n + 1))).symm.continuous.comp
        ((continuous_const (y := (0 : Fin 0 → ℝ))).prodMk continuous_id))) :)

variable (hr : ∀ i, 0 < ρ' i)
include hr

/-- The zoomed sheets are immersed. -/
theorem injective_fderiv_zoomed (q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ))
    (hq : zoomCoords p x₀ ρ' q ∈ dom) :
    Function.Injective (fderiv ℝ
      (fun x ↦ (zoomMove hb ha hpos).invTimesAt s (φ (zoomCoords p x₀ ρ' (x, q.2)))) q.1) := by
  let R : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      ρ' i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i
  have h₁ : HasFDerivAt (fun x : Fin (n + 1) → ℝ ↦ Pi.single p x₀ + ρ' * x) R q.1 :=
    R.hasFDerivAt.const_add _
  have hΦ := (zoomMove hb ha hpos).injective_fderiv_invTimesAt s
  have hd := ((zoomMove hb ha hpos).contDiff_invTimesAt s).differentiable (n := ∞) (by simp)
  generalize (zoomMove hb ha hpos).invTimesAt s = Ψ at hΦ hd ⊢
  have h₂ := (hd _).hasFDerivAt.comp q.1
    (((h.contDiffAt_slice hq).differentiableAt (by simp)).hasFDerivAt.comp q.1 h₁)
  have h₃ : HasFDerivAt (fun x ↦ Ψ (φ (zoomCoords p x₀ ρ' (x, q.2)))) _ q.1 := h₂
  rw [h₃.fderiv]
  exact (hΦ _).comp ((h.injective_fderiv (zoomCoords p x₀ ρ' q) hq).comp fun u v e ↦
    funext fun i ↦ mul_left_cancel₀ (hr i).ne' (congrFun e i))

/-- They do not meet themselves. -/
theorem injOn_zoomed : InjOn (fun q ↦ ((zoomMove hb ha hpos).invTimesAt s
    (φ (zoomCoords p x₀ ρ' q)), q.2)) (zoomCoords p x₀ ρ' ⁻¹' dom) := fun q hq q' hq' e ↦ by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  have e₃ := congrArg ((zoomMove hb ha hpos).timesAt s) e₁
  rw [AmbientMove.timesAt_invTimesAt, AmbientMove.timesAt_invTimesAt] at e₃
  obtain ⟨e₄, e₅⟩ := Prod.mk.inj (h.injOn hq hq' (Prod.ext e₃ e₂))
  exact Prod.ext (funext fun i ↦ mul_left_cancel₀ (hr i).ne' (congrFun (add_left_cancel e₄) i)) e₅

variable (act : C((EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) × ExtSimplex l) × Mark k n,
  Mark k n))

/-- The points of the zoomed member, whatever values follow. -/
theorem mem_memberOverPoint_zoomLabelled_iff (y : Fin (k + (n + 1)) → ℝ) (t : ExtSimplex 0) :
    ((0 : Fin 0 → ℝ), y, t) ∈ memberOverPoint (zoomValued hb ha hpos act ρ).M s ↔
      ∃ x, (x, t.1) ∈ zoomDomain hb ha hpos ρ p x₀ ρ' s dom φ ∧
        (zoomMove hb ha hpos).invTimesAt s (φ (zoomCoords p x₀ ρ' (x, t.1))) = y := by
  show (zoomMove hb ha hpos).pullback ((0 : Fin 0 → ℝ), y, s) ∈ ρ.M ∧
    (y, s) ∈ boxFamily (zoomIntervals hb ha hpos ρ.I) ↔ _
  rw [AmbientMove.pullback_eq_timesAt]
  constructor
  · rintro ⟨hy, hbx⟩
    obtain ⟨x, hx, hxy⟩ := (h.mem_iff ((zoomMove hb ha hpos).timesAt s y) t).1 hy
    have e : zoomCoords p x₀ ρ' ((x - Pi.single p x₀) / ρ', t.1) = (x, t.1) :=
      Prod.ext (funext fun i ↦ by simp [zoomCoords, mul_div_cancel₀ _ (hr i).ne']) rfl
    have e' : (zoomMove hb ha hpos).invTimesAt s (φ (x, t.1)) = y := by
      rw [hxy, AmbientMove.invTimesAt_timesAt]
    refine ⟨(x - Pi.single p x₀) / ρ', ⟨?_, ?_⟩, by rw [e, e']⟩
    · rw [mem_preimage, e]
      exact hx
    · rw [mem_ofPred_eq, e, e']
      exact hbx
  · rintro ⟨x, ⟨hx, hbx⟩, rfl⟩
    rw [AmbientMove.timesAt_invTimesAt]
    exact ⟨(h.mem_iff _ t).2 ⟨_, hx, rfl⟩, hbx⟩

omit hr in
/-- The shift is smooth. -/
theorem contDiff_zoomShift (β : Fin (k + (n + 1)) → ℝ) :
    ContDiff ℝ ∞ (zoomShift β p x₀ ρ' sh) := by
  refine contDiff_pi.2 fun i ↦ ?_
  simp only [zoomShift]
  split_ifs
  · exact (((contDiff_pi.1 h.contDiff_shift i).comp ((contDiff_const.add
      (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)).sub contDiff_const).div_const _
  · exact contDiff_const

omit hr act
variable (hax : ∀ i : Fin (k + n), (i : ℕ) + 1 = k + n → b s.1 i.castSucc = x₀)
include hax

/-- The rows read the coordinates, moved. -/
theorem row_zoomed (q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ))
    (hq : zoomCoords p x₀ (zoomRatio p (a s.1)) q ∈ dom) (i : Fin (n + 1)) (hi : i ≤ p)
    (hi' : (p : ℕ) + 1 ≤ n + i) :
    (zoomMove hb ha hpos).invTimesAt s (φ (zoomCoords p x₀ (zoomRatio p (a s.1)) q))
        ⟨k + n + i - ((p : ℕ) + 1), by omega⟩ =
      q.1 i + zoomShift (b s.1) p x₀ (zoomRatio p (a s.1)) sh (q.1 p, q.2) i := by
  rw [invTimesAt_zoomMove]
  simp only [h.row_eq _ hq i hi hi']
  have hsz : a s.1 ⟨k + n + i - ((p : ℕ) + 1), by omega⟩ = zoomRatio p (a s.1) i := by
    rw [zoomRatio, dif_pos ⟨hi, hi'⟩]
  have hpos' := (zoomRatio_pos (p := p) (hpos s.1) i).ne'
  have hp : (zoomCoords p x₀ (zoomRatio p (a s.1)) q).1 p =
      x₀ + zoomRatio p (a s.1) p * q.1 p := by simp [zoomCoords]
  rw [hp, hsz]
  rcases eq_or_ne i p with rfl | hip
  · have hlt : k + n + (i : ℕ) - ((i : ℕ) + 1) < k + n := by omega
    rw [hp, show b s.1 ⟨k + n + i - ((i : ℕ) + 1), by omega⟩ = x₀ from
      hax ⟨_, hlt⟩ (by simp only; omega)]
    simp [zoomShift, h.shift_axis, hpos']
  · have hxi : (zoomCoords p x₀ (zoomRatio p (a s.1)) q).1 i = zoomRatio p (a s.1) i * q.1 i := by
      simp [zoomCoords, hip]
    rw [zoomShift, dif_pos ⟨hip, hi, hi'⟩, hxi]
    field_simp
    ring!

variable (act : C((EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) × ExtSimplex l) × Mark k n,
  Mark k n))

/-- **The chart of the zoomed member**, whatever values follow. -/
theorem isBirthChart_zoomLabelled :
    IsBirthChart (l := 0) p
      (memberOverPoint (zoomValued hb ha hpos act ρ).M s)
      (zoomDomain hb ha hpos ρ p x₀ (zoomRatio p (a s.1)) s dom φ)
      (fun q ↦ (zoomMove hb ha hpos).invTimesAt s (φ (zoomCoords p x₀ (zoomRatio p (a s.1)) q)))
      (zoomHeight p x₀ (b s.1 (Fin.last (k + n))) (a s.1 (Fin.last (k + n)))
        (zoomRatio p (a s.1)) F)
      (zoomShift (b s.1) p x₀ (zoomRatio p (a s.1)) sh) where
  isOpen := isOpen_zoomDomain hb ha hpos ρ h
  contDiffOn := (((zoomMove hb ha hpos).contDiff_invTimesAt s).comp_contDiffOn
    (h.contDiffOn.comp contDiff_zoomCoords.contDiffOn fun _ hq ↦ hq)).mono inter_subset_left
  injective_fderiv q hq :=
    injective_fderiv_zoomed hb ha hpos ρ h (zoomRatio_pos (hpos s.1)) q hq.1
  injOn := (injOn_zoomed hb ha hpos ρ h (zoomRatio_pos (hpos s.1))).mono inter_subset_left
  mem_iff := mem_memberOverPoint_zoomLabelled_iff hb ha hpos ρ h (zoomRatio_pos (hpos s.1)) act
  contDiff_height := contDiff_zoomHeight h.contDiff_height
  isAxisFunction w := isAxisFunction_zoomHeight
    ((h.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).of_le
      (WithTop.coe_le_coe.2 le_top)) (h.isAxisFunction w) (zoomRatio_pos (hpos s.1)) (hpos _ _)
  contDiff_shift := contDiff_zoomShift ρ h _
  shift_axis z := by simp [zoomShift]
  last_eq q hq := by
    rw [invTimesAt_zoomMove]
    simp only [zoomHeight]
    exact congrArg (fun u ↦ (u - _) / _) (h.last_eq _ hq.1)
  row_eq q hq := row_zoomed hb ha hpos ρ h hax q hq.1

end Chart

/-- **The data at a point of the axis of a zoomed chart**, for a mark carried by the zoom with a
positive factor of the recorded vectors. -/
theorem hasAxisDataAt_zoomed (h : IsBirthChart (l := 0) p (memberOverPoint ρ.M s) dom φ F sh)
    {Y : ℝ} (hY : zoomCoords p x₀ (zoomRatio p (a s.1))
      (Pi.single p Y, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈ dom) {μ μ' : Mark k n}
    (hdata : let o := (ExtSimplex.vertex 0 : ExtSimplex 0).1
      HasAxisDataAt p (IsPairClass g j) μ
        (sheetVelocity φ (zoomCoords p x₀ (zoomRatio p (a s.1)) (Pi.single p Y, o)))
        (fun x ↦ F (x, o)) (x₀ + zoomRatio p (a s.1) p * Y))
    {D : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} (hD : IsUnit D)
    (hDdiag : ∀ z, D *ᵥ z = fun i ↦ z i / a s.1 i)
    (hcov : μ'.1 = (μ.pushMatrix D).1) (hprod : μ'.2.1 = μ.2.1.pushMatrix D) {c : ℝ} (hc : 0 < c)
    (hrec : ∀ i : Fin (k + n), Real.exp (μ'.2.2 i.castSucc / 2) / a s.1 i.castSucc =
      c * Real.exp (μ.2.2 i.castSucc / 2)) :
    let o := (ExtSimplex.vertex 0 : ExtSimplex 0).1
    HasAxisDataAt p (IsPairClass g j) μ'
      (sheetVelocity (fun q ↦ (zoomMove hb ha hpos).invTimesAt s
        (φ (zoomCoords p x₀ (zoomRatio p (a s.1)) q))) (Pi.single p Y, o))
      (fun x ↦ zoomHeight p x₀ (b s.1 (Fin.last (k + n))) (a s.1 (Fin.last (k + n)))
        (zoomRatio p (a s.1)) F (x, o)) Y := by
  intro o
  set ρ₀ := zoomRatio p (a s.1)
  have hρ₀ : ∀ i, 0 < ρ₀ i := zoomRatio_pos (hpos s.1)
  have hF : ∀ {m : ℕ}, ContDiff ℝ (m : ℕ) fun x ↦ F (x, o) := fun {m} ↦
    (h.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hT : zoomCoords p x₀ ρ₀ (Pi.single p Y, o) = (Pi.single p (x₀ + ρ₀ p * Y), o) :=
    Prod.ext (single_add_mul_single p x₀ ρ₀ Y) rfl
  refine hdata.of_zoomed hρ₀ hc (inv_pos.2 (hpos s.1 (Fin.last (k + n)))) hD hcov hprod
    (fun z i ↦ ?_) (fun u ↦ ?_) (fun u v ↦ ?_) ?_ ?_
  · rw [hDdiag, ← mul_assoc, ← hrec]
    ring
  · rw [hDdiag]
    let R : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
      ContinuousLinearMap.pi fun i ↦
        ρ₀ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i
    have hTd : HasFDerivAt (zoomCoords p x₀ ρ₀)
        ((R.comp (ContinuousLinearMap.fst ℝ (Fin (n + 1) → ℝ) (Fin 1 → ℝ))).prod
          (ContinuousLinearMap.snd ℝ _ _)) (Pi.single p Y, o) :=
      ((R.hasFDerivAt.comp _ hasFDerivAt_fst).const_add _).prodMk hasFDerivAt_snd
    have hφ := ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hY)).differentiableAt
      (by simp)).hasFDerivAt
    have hcomp := (((zoomMove hb ha hpos).contDiff_invTimesAt s).differentiable
      (by simp) _).hasFDerivAt.comp _ (hφ.comp _ hTd)
    rw [sheetVelocity, show (fun q ↦ (zoomMove hb ha hpos).invTimesAt s
        (φ (zoomCoords p x₀ ρ₀ q))) =
      (zoomMove hb ha hpos).invTimesAt s ∘ φ ∘ zoomCoords p x₀ ρ₀ from rfl, hcomp.fderiv]
    show fderiv ℝ ((zoomMove hb ha hpos).invTimesAt s) _ _ = _
    rw [fderiv_invTimesAt_zoomMove]
    rfl
  · rw [(fderiv_zoomHeight hF _ u v).2, single_add_mul_single]
  · have two : ∀ f : ℝ → ℝ, deriv (deriv f) = iteratedDeriv 2 f := fun f ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [two, two, iteratedDeriv_zoomHeight (m := 1) hF]
  · rw [iteratedDeriv_zoomHeight (m := 2) hF]

end Member

end TangleGeneral.Higher
