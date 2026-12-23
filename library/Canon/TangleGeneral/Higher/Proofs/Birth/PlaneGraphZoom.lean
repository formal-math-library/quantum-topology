import Canon.TangleGeneral.Higher.Proofs.Birth.PlaneGraph
import Canon.TangleGeneral.Higher.Proofs.Birth.ZoomKeep

/-!
# Zooms of graphs over planes

A zoom by a shift and a positive size in each coordinate takes graphs over fields of planes to
graphs over fields of planes: the planes are conjugated by the horizontal sizes, the centres and
the heights read in the zoomed coordinates.  So it keeps graphs placed, in the intervals pulled
back.

## Main definitions

* `TangleGeneral.Higher.zoomedPlane`, `zoomedCentre`, `zoomedHeight`: the fields of the zoomed
  graph.

## Main results

* `TangleGeneral.Higher.mem_planeGraphSet_zoomed_iff`: **the zoomed graph.**
* `TangleGeneral.Higher.IsPlaneField.zoomed`: its planes form a field.
* `TangleGeneral.Higher.IsPlanePlaced.zoomed`: **it is placed.**
-/

open Set Function HigherBord HigherTangle
open TangleGeneral.Generation (BoxMove)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {kk : Fin (k + (n + 1)) → ℕ}

/-- The horizontal coordinates multiplied by numbers. -/
def scaleCoords {d : ℕ} (a : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    a i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i

@[simp]
theorem scaleCoords_apply {d : ℕ} (a y : Fin d → ℝ) : scaleCoords a y = a * y := by
  funext i
  simp [scaleCoords]

/-- **The planes of a zoomed graph.** -/
def zoomedPlane (a : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
    (P : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
    (u : Fin (l + 1) → ℝ) : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) :=
  (scaleCoords fun r ↦ (a u r.castSucc)⁻¹).comp
    ((P u).comp (scaleCoords fun r ↦ a u r.castSucc))

/-- **Its centres.** -/
def zoomedCentre (b a : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
    (c : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ) (u : Fin (l + 1) → ℝ) (r : Fin (k + n)) : ℝ :=
  (c u r - b u r.castSucc) / a u r.castSucc

/-- **Its heights.** -/
def zoomedHeight (b a : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
    (h : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
    (z : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ)) : ℝ :=
  (h (fun r ↦ b z.2 r.castSucc + a z.2 r.castSucc * z.1 r, z.2) - b z.2 (Fin.last (k + n))) /
    a z.2 (Fin.last (k + n))

variable {b a : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ} (hb : ContDiff ℝ ∞ b)
  (ha : ContDiff ℝ ∞ a) (hpos : ∀ w i, 0 < a w i)
  {P : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
  {c : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ}
  {h : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}

include hpos in
/-- A vector is in a zoomed plane when its multiple is in the plane. -/
theorem zoomedPlane_eq_self_iff (u : Fin (l + 1) → ℝ) (v : Fin (k + n) → ℝ) :
    zoomedPlane a P u v = v ↔
      P u (fun r ↦ a u r.castSucc * v r) = fun r ↦ a u r.castSucc * v r := by
  simp only [zoomedPlane, ContinuousLinearMap.comp_apply, scaleCoords_apply, funext_iff,
    Pi.mul_apply]
  refine forall_congr' fun r ↦ ?_
  rw [inv_mul_eq_iff_eq_mul₀ (hpos u _).ne']
  rfl

include ha hpos in
/-- **The zoomed planes form a field.** -/
theorem IsPlaneField.zoomed (hP : IsPlaneField P) : IsPlaneField (zoomedPlane a P) where
  contDiff := contDiff_clm_apply_iff.2 fun y ↦ by
    have hmul : ContDiff ℝ ∞ fun u ↦ P u fun r ↦ a u r.castSucc * y r :=
      hP.contDiff.clm_apply (contDiff_pi.2 fun r ↦ (contDiff_pi.1 ha r.castSucc).mul contDiff_const)
    simp only [zoomedPlane, ContinuousLinearMap.comp_apply, scaleCoords_apply]
    exact contDiff_pi.2 fun r ↦
      ((contDiff_pi.1 ha r.castSucc).inv fun u ↦ (hpos u _).ne').mul (contDiff_pi.1 hmul r)
  idem s y := by
    rw [zoomedPlane_eq_self_iff hpos]
    have e : (fun r ↦ a s.1 r.castSucc * zoomedPlane a P s.1 y r) =
        P s.1 fun r ↦ a s.1 r.castSucc * y r := funext fun r ↦ by
      simp only [zoomedPlane, ContinuousLinearMap.comp_apply, scaleCoords_apply, Pi.mul_apply]
      rw [mul_inv_cancel_left₀ (hpos s.1 _).ne']
      rfl
    rw [e]
    exact hP.idem s _
  finrank_range s := by
    let E : (Fin (k + n) → ℝ) ≃ₗ[ℝ] (Fin (k + n) → ℝ) :=
      LinearEquiv.piCongrRight fun r ↦
        LinearEquiv.smulOfNeZero ℝ ℝ (a s.1 r.castSucc) (hpos s.1 _).ne'
    have e : (zoomedPlane a P s.1).toLinearMap =
        E.symm.toLinearMap ∘ₗ (P s.1).toLinearMap ∘ₗ E.toLinearMap := LinearMap.ext fun y ↦ by
      funext r
      simp [zoomedPlane, E, LinearEquiv.smulOfNeZero]
      rfl
    rw [e, LinearMap.range_comp, LinearEquiv.finrank_map_eq,
      LinearMap.range_comp_of_range_eq_top _ E.range, hP.finrank_range s]

include hb ha hpos in
/-- The zoomed centres are smooth. -/
theorem contDiff_zoomedCentre (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (zoomedCentre b a c) :=
  contDiff_pi.2 fun r ↦ ((contDiff_pi.1 hc r).sub (contDiff_pi.1 hb _)).div
    (contDiff_pi.1 ha _) fun u ↦ (hpos u _).ne'

include hb ha hpos in
/-- So are the zoomed heights. -/
theorem contDiff_zoomedHeight (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (zoomedHeight b a h) :=
  ((hh.comp ((contDiff_pi.2 fun r ↦ ((contDiff_pi.1 hb _).comp contDiff_snd).add
    (((contDiff_pi.1 ha _).comp contDiff_snd).mul ((contDiff_apply ℝ ℝ r).comp contDiff_fst)))
      |>.prodMk contDiff_snd)).sub ((contDiff_pi.1 hb _).comp contDiff_snd)).div
    ((contDiff_pi.1 ha _).comp contDiff_snd) fun _ ↦ (hpos _ _).ne'

/-- **The zoomed graph** is the graph pulled back. -/
theorem mem_planeGraphSet_zoomed_iff (J : ∀ i, IntSimplex (kk i) l)
    (x : Total 0 (k + (n + 1)) l) :
    x ∈ planeGraphSet (zoomedCentre b a c) (zoomedPlane a P) (zoomedHeight b a h)
        (zoomIntervals hb ha hpos J) ↔
      (zoomMove hb ha hpos).pullback x ∈ planeGraphSet c P h J := by
  obtain ⟨z₀, y, s⟩ := x
  obtain rfl : z₀ = 0 := Subsingleton.elim _ _
  rw [(zoomMove hb ha hpos).pullback_eq_timesAt, timesAt_zoomMove hb ha hpos]
  have hhor : (horizontal k n fun i ↦ b s.1 i + a s.1 i * y i) =
      fun r ↦ b s.1 r.castSucc + a s.1 r.castSucc * y r.castSucc := rfl
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [mem_boxFamily_zoomIntervals hb ha hpos J ((0 : Fin 0 → ℝ), y, s),
      (zoomMove hb ha hpos).pullback_eq_timesAt, timesAt_zoomMove hb ha hpos]
  · rw [zoomedPlane_eq_self_iff hpos]
    have e : (fun r ↦ a s.1 r.castSucc * (horizontal k n y - zoomedCentre b a c s.1) r) =
        (horizontal k n fun i ↦ b s.1 i + a s.1 i * y i) - c s.1 := by
      funext r
      simp only [Pi.sub_apply, zoomedCentre, horizontal, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.proj_apply]
      field_simp [(hpos s.1 r.castSucc).ne']
      ring
    rw [e]
  · show y (Fin.last (k + n)) = _ / _ ↔ _
    rw [eq_div_iff (hpos s.1 _).ne', eq_sub_iff_add_eq]
    dsimp only
    rw [hhor, mul_comm, add_comm]
    rfl

include hb ha hpos in
/-- **The zoomed graph is placed.** -/
theorem IsPlanePlaced.zoomed {J : ∀ i, IntSimplex (kk i) l} (hh : ContDiff ℝ ∞ h)
    (hJ : IsPlanePlaced c P h J) :
    IsPlanePlaced (zoomedCentre b a c) (zoomedPlane a P) (zoomedHeight b a h)
      (zoomIntervals hb ha hpos J) := by
  rintro ⟨z₀, y, s⟩ hx i j h₁ h₂ w
  obtain rfl : z₀ = 0 := Subsingleton.elim _ _
  have hx' := (mem_planeGraphSet_zoomed_iff hb ha hpos J _).1 hx
  rw [(zoomMove hb ha hpos).pullback_eq_timesAt, timesAt_zoomMove hb ha hpos] at hx'
  dsimp only at h₁ h₂ ⊢
  have hm := (boxZoom hb ha hpos).strictMono i s
  set φ := boxZoom hb ha hpos
  have hφ : φ.toFun i s (y i) = b s.1 i + a s.1 i * y i := by simp [φ, boxZoom, BoxMove.zoom]
  have h₁' : (J i).a j s ≤ b s.1 i + a s.1 i * y i :=
    hφ ▸ (φ.toFun_inv i s _).ge.trans (hm.monotone h₁)
  have h₂' : b s.1 i + a s.1 i * y i ≤ (J i).b j s :=
    hφ ▸ (hm.monotone h₂).trans (φ.toFun_inv i s _).le
  obtain ⟨u, hu, hw⟩ := hJ _ hx' i j h₁' h₂' fun r ↦ a s.1 r.1 * w r
  dsimp only at hu hw
  refine ⟨fun r ↦ u r / a s.1 r.castSucc, (zoomedPlane_eq_self_iff hpos _ _).2 ?_, fun r ↦ ?_⟩
  · have e : (fun r ↦ a s.1 r.castSucc * (u r / a s.1 r.castSucc)) = u :=
      funext fun r ↦ mul_div_cancel₀ _ (hpos s.1 _).ne'
    rw [e]
    exact hu
  set x : Fin (k + n) → ℝ := fun r ↦ b s.1 r.castSucc + a s.1 r.castSucc * y r.castSucc
  have hvec : ∀ v : Fin (k + n) → ℝ, fderiv ℝ (zoomedHeight b a h) (horizontal k n y, s.1) (v, 0) =
      fderiv ℝ h (x, s.1) (fun r ↦ a s.1 r.castSucc * v r, 0) /
        a s.1 (Fin.last (k + n)) := fun v ↦ by
    have e₁ : HasFDerivAt (fun z ↦ zoomedHeight b a h (z, s.1))
        ((fderiv ℝ (zoomedHeight b a h) (horizontal k n y, s.1)).comp
          (ContinuousLinearMap.inl ℝ _ _)) (horizontal k n y) :=
      HasFDerivAt.comp (g := zoomedHeight b a h) (horizontal k n y)
        (((contDiff_zoomedHeight hb ha hpos hh).differentiable (by simp) _).hasFDerivAt)
        (hasFDerivAt_prodMk_left _ _)
    have e₂ : HasFDerivAt (fun z ↦ zoomedHeight b a h (z, s.1))
        ((a s.1 (Fin.last (k + n)))⁻¹ • ((fderiv ℝ h (x, s.1)).comp
          ((ContinuousLinearMap.inl ℝ _ _).comp (scaleCoords fun r ↦ a s.1 r.castSucc))))
        (horizontal k n y) := by
      have hl : HasFDerivAt (fun z : Fin (k + n) → ℝ ↦
          (fun r ↦ b s.1 r.castSucc + a s.1 r.castSucc * z r, s.1))
          ((ContinuousLinearMap.inl ℝ _ _).comp (scaleCoords fun r ↦ a s.1 r.castSucc))
          (horizontal k n y) := by
        have h0 := (((scaleCoords fun r : Fin (k + n) ↦ a s.1 r.castSucc).hasFDerivAt
          (x := horizontal k n y)).const_add fun r ↦ b s.1 r.castSucc).prodMk
            (hasFDerivAt_const s.1 _)
        refine (h0.congr_fderiv ?_).congr_of_eventuallyEq ?_
        · ext v r <;> simp
        · exact Filter.Eventually.of_forall fun z ↦ by simp [Pi.add_def, Pi.mul_def]
      have hd := (HasFDerivAt.comp (g := h) (horizontal k n y)
        ((hh.differentiable (by simp) (x, s.1)).hasFDerivAt) hl).sub_const
          (b s.1 (Fin.last (k + n)))
      exact (hd.const_mul (a s.1 (Fin.last (k + n)))⁻¹).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by simp [zoomedHeight, div_eq_inv_mul])
    have e := DFunLike.congr_fun (e₁.unique e₂) v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      _root_.smul_apply, scaleCoords_apply, smul_eq_mul] at e
    rw [e, div_eq_inv_mul]
    rfl
  rw [← mul_right_inj' (hpos s.1 r.1).ne', ← hw r]
  have e : (fun r ↦ a s.1 r.castSucc * (u r / a s.1 r.castSucc)) = u :=
    funext fun r ↦ mul_div_cancel₀ _ (hpos s.1 _).ne'
  obtain ⟨r', hr'⟩ := r
  dsimp only
  induction r' using Fin.lastCases with
  | last =>
    have hv := hvec fun r ↦ u r / a s.1 r.castSucc
    rw [e] at hv
    simp only [graphVector, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, Pi.add_apply, Pi.smul_apply]
    rw [hv]
    simp [horizontalIncl, lastUnit, x]
    exact mul_div_cancel₀ _ (hpos s.1 _).ne'
  | cast i' =>
    simp [graphVector, horizontal, horizontalIncl, lastUnit, Fin.castSucc_ne_last,
      mul_div_cancel₀ _ (hpos s.1 i'.castSucc).ne']

end TangleGeneral.Higher

end
