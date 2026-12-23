import Canon.CobordismGeneral.Generation.Proofs.Analysis.AxisBlow
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.TangleGeneral.ContractMap
import Canon.TangleGeneral.Higher.Proofs.Birth.Canonical
import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenBoxed
import Canon.TangleGeneral.Higher.Proofs.Birth.Straighten
import Canon.TangleGeneral.Higher.Proofs.Members

/-!
# Contracting a birth chart across its axis

The horizontal part of a birth chart is moved away from the point of the axis below it by the
inverse of a scale, and the height less the profile by the square of this inverse, the coordinate
along the axis staying.  Both quotients are smooth jointly in the scale, the point and the
parameter down to scale `0`.  There the member is the sheet which the differential of the chart
spans over the axis, with the profile plus half the Hessian across the axis as height.  The chart
stays an aligned birth chart with the same profile, shift and Hessians on the axis.

## Main definitions

* `TangleGeneral.Higher.acrossHeight`, `acrossPath`: the height and the points at a scale.
* `TangleGeneral.Higher.acrossDom`: the coordinates at a scale which varies with the parameter.

## Main results

* `TangleGeneral.Higher.contDiffOn_axisBlow`, `contDiff_acrossHeight`: smooth through scale `0`.
* `TangleGeneral.Higher.isAxisFunction_acrossHeight`, `hessian_acrossHeight`: the data.
* `TangleGeneral.Higher.IsBirthChart.acrossPath_zero`, `acrossPath_one`: the ends.
* `TangleGeneral.Higher.IsBirthChart.across`: the contracted chart.
-/

open Set Filter HigherBord
open Canon.Bordism (IsSmoothAlongFibres fibreDeriv)
open CobordismGeneral (IsAxisFunction axisRestriction)
open CobordismGeneral.Generation
open CobordismGeneral.Sites (hasDerivAt_add_smul)
open scoped ContDiff Topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Blow

variable {N : ℕ} {P G : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [CompleteSpace G] {p : Fin N} {f : (Fin N → ℝ) × P → G}
  {dom : Set ((Fin N → ℝ) × P)}

/-- **The difference to the axis over the scale is smooth jointly**, also at scale `0`. -/
theorem contDiffOn_axisBlow (hdom : IsOpen dom) (hf : ContDiffOn ℝ ∞ f dom) :
    ContDiffOn ℝ ∞ (axisBlow p f) (blowDom p dom) := by
  -- the map in the coordinates across the axis, about the axis
  let ι : (Fin N → ℝ) × (ℝ × P) → (Fin N → ℝ) × P := fun z ↦
    (Pi.single p z.2.1 + axisCross p z.1, z.2.2)
  have hι : ContDiff ℝ ∞ ι :=
    (((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin N ↦ ℝ) ∞ p).comp contDiff_snd.fst).add
      ((axisCross p).contDiff.comp contDiff_fst)).prodMk contDiff_snd.snd
  let U := starCore (ι ⁻¹' dom) fun _ : ℝ × P ↦ (0 : Fin N → ℝ)
  have hU : IsOpen U := isOpen_starCore (hdom.preimage hι.continuous) continuous_const
  have hstar : ∀ z ∈ U, ∀ a ∈ Icc (0 : ℝ) 1, (a • z.1, z.2) ∈ U := fun z hz a ha ↦ by
    simpa [shrinkPoint] using shrinkPoint_mem_starCore hz ha
  have hfU : ContDiffOn ℝ ∞ (f ∘ ι) U :=
    hf.comp hι.contDiffOn fun z hz ↦ starCore_subset (U := ι ⁻¹' dom) hz
  have hX : ContDiff ℝ ∞ fun q : (Fin N → ℝ) × P × ℝ ↦ q.1 p :=
    (contDiff_apply ℝ ℝ p).comp contDiff_fst
  have hι_smul : ∀ q : (Fin N → ℝ) × P × ℝ,
      ι (q.2.2 • q.1, (q.1 p, q.2.1)) = (axisScale p q.2.2 q.1, q.2.1) := fun q ↦ by
    simp [ι, axisScale_apply, map_smul]
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases ht : q.2.2 = 0
  · let b : (Fin N → ℝ) × P × ℝ → (Fin N → ℝ) × (ℝ × P) := fun x ↦ (x.1, (x.1 p, x.2.1))
    have hb : ContDiff ℝ ∞ b := contDiff_fst.prodMk (hX.prodMk contDiff_snd.fst)
    let O := {x : (Fin N → ℝ) × P × ℝ | (x.2.2 • (b x).1, (b x).2) ∈ U}
    have hO : IsOpen O := hU.preimage (by fun_prop)
    have hqO : q ∈ O := fun a _ ↦ by
      simpa [ι, b, shrinkPoint, ht] using hq.1
    have hsmooth : ContDiffOn ℝ ∞
        (fun x ↦ contractMap (f ∘ ι) x.2.2 (b x) - (f ∘ ι) (0, (b x).2)) O :=
      (contDiffOn_contractMap hU hstar hfU contDiff_snd.snd.contDiffOn hb.contDiffOn
        fun x hx ↦ hx).sub (hfU.comp (contDiff_const.prodMk hb.snd).contDiffOn fun x hx ↦ by
          simpa using hstar _ hx 0 (left_mem_Icc.2 zero_le_one))
    refine (hsmooth.contDiffAt (hO.mem_nhds hqO)).congr_of_eventuallyEq
      (eventually_of_mem (hO.mem_nhds hqO) fun x hx ↦ ?_)
    have h0 : ((0 : Fin N → ℝ), (b x).2) ∈ U := by
      simpa using hstar _ hx 0 (left_mem_Icc.2 zero_le_one)
    obtain ⟨u, s, t⟩ := x
    rcases eq_or_ne t 0 with rfl | hr
    · beta_reduce
      rw [axisBlow_zero, contractMap_zero hU hfU (q := b (u, s, 0)) h0, add_sub_cancel_left]
      have hm : ι (0, (u p, s)) ∈ dom := starCore_subset (U := ι ⁻¹' dom) h0
      have hd := ((hf.differentiableOn (by simp) _ hm).differentiableAt
        (hdom.mem_nhds hm)).hasFDerivAt
      have hfι : DifferentiableAt ℝ (f ∘ ι) ((0 : Fin N → ℝ), (u p, s)) :=
        hd.differentiableAt.comp _ (hι.differentiable (by simp) _)
      have h₁ : HasFDerivAt (fun v ↦ f (ι (v, (u p, s))))
          ((fderiv ℝ (f ∘ ι) (0, (u p, s))).comp (ContinuousLinearMap.inl ℝ _ _)) 0 :=
        HasFDerivAt.comp (g := f ∘ ι) (f := fun v : Fin N → ℝ ↦ (v, (u p, s))) (0 : Fin N → ℝ)
          hfι.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : Fin N → ℝ) (u p, s))
      have hs : (Pi.single p (u p) + axisCross p (0 : Fin N → ℝ), s) = ι (0, (u p, s)) := rfl
      have h₂ : HasFDerivAt (fun e ↦ f (e, s)) (fderiv ℝ (fun e ↦ f (e, s)) (Pi.single p (u p)))
          (Pi.single p (u p) + axisCross p (0 : Fin N → ℝ)) := by
        simp only [map_zero, add_zero]
        exact (DifferentiableAt.comp (g := f) (f := fun e ↦ (e, s)) (Pi.single p (u p))
          (by simpa [ι] using hd.differentiableAt)
          (differentiableAt_id.prodMk (differentiableAt_const _))).hasFDerivAt
      have h₃ : HasFDerivAt (fun v ↦ f (ι (v, (u p, s))))
          ((fderiv ℝ (fun e ↦ f (e, s)) (Pi.single p (u p))).comp (axisCross p)) 0 :=
        HasFDerivAt.comp (g := fun e ↦ f (e, s))
          (f := fun v : Fin N → ℝ ↦ (Pi.single p (u p) : Fin N → ℝ) + axisCross p v)
          (0 : Fin N → ℝ) h₂
          ((axisCross p).hasFDerivAt.const_add (Pi.single p (u p) : Fin N → ℝ))
      exact (DFunLike.congr_fun (h₁.unique h₃) u).symm
    · beta_reduce
      rw [axisBlow_of_ne p hr, contractMap_eq hU hstar hfU hr (q := b (u, s, t)) hx]
      simp [b, ι, axisScale_apply]
  · let V := blowDom p dom ∩ {x : (Fin N → ℝ) × P × ℝ | x.2.2 ≠ 0}
    have hV : IsOpen V :=
      (isOpen_blowDom p hdom).inter (isOpen_ne_fun (by fun_prop) continuous_const)
    have hscale : ContDiff ℝ ∞ fun x : (Fin N → ℝ) × P × ℝ ↦ (axisScale p x.2.2 x.1, x.2.1) := by
      simp only [← hι_smul]
      exact hι.comp ((contDiff_snd.snd.smul contDiff_fst).prodMk (hX.prodMk contDiff_snd.fst))
    have hax : ContDiff ℝ ∞ fun x : (Fin N → ℝ) × P × ℝ ↦
        ((Pi.single p (x.1 p) : Fin N → ℝ), x.2.1) :=
      ((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin N ↦ ℝ) ∞ p).comp hX).prodMk contDiff_snd.fst
    refine (((contDiff_snd.snd.contDiffOn.inv fun x hx ↦ hx.2).smul
      ((hf.comp hscale.contDiffOn fun x hx ↦ hx.1.2).sub
        (hf.comp hax.contDiffOn fun x hx ↦ hx.1.1))).contDiffAt
          (hV.mem_nhds ⟨hq, ht⟩)).congr_of_eventuallyEq
      (eventually_of_mem (hV.mem_nhds ⟨hq, ht⟩) fun x hx ↦ axisBlow_of_ne p hx.2)

end Blow

section Height

variable {N : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : Fin N}
  {F : (Fin N → ℝ) × P → ℝ}

/-- The height at scale `t`: the profile plus the height beyond it, zoomed across the axis. -/
def acrossHeight (p : Fin N) (F : (Fin N → ℝ) × P → ℝ) (t : ℝ) (q : (Fin N → ℝ) × P) : ℝ :=
  F (Pi.single p (q.1 p), q.2) + axisZoom p F (q.1, q.2, t)

variable (hF : ContDiff ℝ ∞ F)
include hF

/-- A smooth height is smooth along the fibres. -/
theorem isSmoothAlongFibres_height : IsSmoothAlongFibres F univ :=
  IsSmoothAlongFibres.of_contDiffOn_prod isOpen_univ hF.contDiffOn

/-- **It is smooth jointly in the scale, the point and the parameter.** -/
theorem contDiff_acrossHeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : E → ℝ}
    {r : E → (Fin N → ℝ) × P} (ht : ContDiff ℝ ∞ t) (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ fun x ↦ acrossHeight p F (t x) (r x) := by
  have h₁ : ContDiff ℝ ∞ fun z : P × (Fin N → ℝ) ↦ fderiv ℝ (fun e ↦ F (e, z.1)) z.2 :=
    ContDiff.fderiv (f := fun (z : P × (Fin N → ℝ)) e ↦ F (e, z.1))
      (hF.comp (contDiff_snd.prodMk contDiff_fst.fst)) contDiff_snd le_rfl
  have h₂ : ContDiff ℝ ∞ fun z : P × (Fin N → ℝ) ↦
      fderiv ℝ (fderiv ℝ fun e ↦ F (e, z.1)) z.2 :=
    ContDiff.fderiv (f := fun (z : P × (Fin N → ℝ)) e ↦ fderiv ℝ (fun x ↦ F (x, z.1)) e)
      (h₁.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd le_rfl
  have hzoom : ContDiff ℝ ∞ fun x ↦ axisZoom p F ((r x).1, (r x).2, t x) := by
    rw [show (fun x ↦ axisZoom p F ((r x).1, (r x).2, t x)) = _ from funext fun x ↦
      axisZoom_eq_integral p (isSmoothAlongFibres_height hF) (r x).1 (r x).2 (t x)]
    refine contDiff_intervalIntegral_of_contDiff (ψ := fun x a ↦ (1 - a) *
      fderiv ℝ (fderiv ℝ fun e ↦ F (e, (r x).2)) (axisScale p (t x * a) (r x).1)
        (axisCross p (r x).1) (axisCross p (r x).1)) ?_
    have hu : ContDiff ℝ ∞ fun z : E × ℝ ↦ (r z.1).1 := hr.fst.comp contDiff_fst
    have hc : ContDiff ℝ ∞ fun z : E × ℝ ↦ axisCross p (r z.1).1 :=
      (axisCross p).contDiff.comp hu
    have hs : ContDiff ℝ ∞ fun z : E × ℝ ↦ axisScale p (t z.1 * z.2) (r z.1).1 := by
      simp only [axisScale_apply]
      exact ((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin N ↦ ℝ) ∞ p).comp
        ((contDiff_apply ℝ ℝ p).comp hu)).add (((ht.comp contDiff_fst).mul contDiff_snd).smul hc)
    exact (contDiff_const.sub contDiff_snd).mul
      (((h₂.comp ((hr.snd.comp contDiff_fst).prodMk hs)).clm_apply hc).clm_apply hc)
  exact ((contDiff_comp_axisPoint hF p).comp hr).add hzoom

/-- On the axis it is the profile. -/
theorem axisRestriction_acrossHeight (t : ℝ) (s : P) :
    axisRestriction (fun y ↦ acrossHeight p F t (y, s)) p =
      axisRestriction (fun y ↦ F (y, s)) p :=
  funext fun X ↦ by
    simp [axisRestriction, acrossHeight, axisZoom_single p (isSmoothAlongFibres_height hF)]

variable (hA : ∀ s, IsAxisFunction (fun x ↦ F (x, s)) p)
include hA

/-- **Scaling back recovers the height.** -/
theorem height_axisScale (t : ℝ) (q : (Fin N → ℝ) × P) :
    F (axisScale p t q.1, q.2) = F (Pi.single p (q.1 p), q.2) +
      t ^ 2 * (acrossHeight p F t q - F (Pi.single p (q.1 p), q.2)) := by
  rw [acrossHeight, add_sub_cancel_left, sq_mul_axisZoom p (isSmoothAlongFibres_height hF) hA]
  ring

/-- At scale `1` it is the height. -/
theorem acrossHeight_one (q : (Fin N → ℝ) × P) : acrossHeight p F 1 q = F q := by
  simpa using (height_axisScale hF hA 1 q).symm

omit hA in
/-- At scale `0` it is the profile plus half the Hessian across the axis. -/
theorem acrossHeight_zero (q : (Fin N → ℝ) × P) :
    acrossHeight p F 0 q = axisQuadratic p F q := by
  rw [acrossHeight, axisQuadratic, axisZoom, CobordismLow.DimensionTwo.zoom_zero,
    fibreDeriv_fibreDeriv_axisSlice p (isSmoothAlongFibres_height hF)]
  simp [axisForm, fibreDeriv]

omit hA in
/-- Its derivative across the axis. -/
theorem fderiv_acrossHeight_cross (t : ℝ) (s : P) (x : Fin N → ℝ) {v : Fin N → ℝ} (hv : v p = 0) :
    fderiv ℝ (fun y ↦ acrossHeight p F t (y, s)) x v =
      fibreDeriv (axisZoom p F) (x, s, t) v := by
  have hS := isSmoothAlongFibres_height hF
  have hd : ContDiff ℝ ∞ fun y ↦ acrossHeight p F t (y, s) :=
    contDiff_acrossHeight hF contDiff_const (contDiff_id.prodMk contDiff_const)
  have hl : HasDerivAt (fun r : ℝ ↦ x + r • v) v 0 := hasDerivAt_add_smul _ _ _
  refine (hasDerivAt_line (hd.differentiable (by simp)) x v).unique ?_
  refine (((isSmoothAlongFibres_axisZoom p hS).hasFDerivAt (q := (x, s, t))
    (mem_univ _)).comp_hasDerivAt_of_eq 0 hl (by simp)).const_add
      (F (Pi.single p (x p), s)) |>.congr_of_eventuallyEq (.of_forall fun r ↦ ?_)
  simp [acrossHeight, hv]

/-- **Its second derivatives across the axis** are those of the height at the scaled point. -/
theorem fderiv_fderiv_acrossHeight_cross (t : ℝ) (s : P) (x : Fin N → ℝ) {v w : Fin N → ℝ}
    (hv : v p = 0) (hw : w p = 0) :
    fderiv ℝ (fderiv ℝ fun y ↦ acrossHeight p F t (y, s)) x v w =
      fderiv ℝ (fderiv ℝ fun y ↦ F (y, s)) (axisScale p t x) v w := by
  have hS := isSmoothAlongFibres_height hF
  have hd : ContDiff ℝ 2 fun y ↦ acrossHeight p F t (y, s) :=
    (contDiff_acrossHeight hF contDiff_const (contDiff_id.prodMk contDiff_const)).of_le
      (WithTop.coe_le_coe.2 le_top)
  let z := fun e ↦ CobordismLow.DimensionTwo.zoom (axisSlice p F) (e, (x p, s), t)
  have hz : ContDiff ℝ 2 z := contDiff_zoom_axisSlice p hS (x p) s t
  have e₁ : ∀ r : ℝ, fderiv ℝ (fun y ↦ acrossHeight p F t (y, s)) (x + r • v) w =
      fderiv ℝ z (x + r • v) w := fun r ↦ by
    rw [fderiv_acrossHeight_cross hF t s _ hw, fibreDeriv_axisZoom_cross p hS _ _ _ hw]
    simp [z, hv, fibreDeriv]
  have e₂ : fderiv ℝ (fderiv ℝ z) x v w =
      fderiv ℝ (fderiv ℝ fun y ↦ F (y, s)) (axisScale p t x) v w := by
    show fibreDeriv (fibreDeriv (CobordismLow.DimensionTwo.zoom (axisSlice p F)))
      (x, (x p, s), t) v w = _
    rw [fibreDeriv_fibreDeriv_zoom_of_mem isOpen_univ (fun _ _ _ _ ↦ trivial)
      (isSmoothAlongFibres_axisSlice p hS) (fibreDeriv_axisSlice_zero p hS hA (x p) s)
      (mem_univ _), fibreDeriv_fibreDeriv_axisSlice p hS, axisCross_eq_self p hv,
      axisCross_eq_self p hw, map_smul, axisScale_apply]
    rfl
  rw [← e₂]
  exact ((hasDerivAt_fderiv_line hd x v w).congr_of_eventuallyEq
    (.of_forall fun r ↦ (e₁ r).symm)).unique (hasDerivAt_fderiv_line hz x v w)

/-- **The axis is a fold at every scale.** -/
theorem isAxisFunction_acrossHeight (t : ℝ) (s : P) :
    IsAxisFunction (fun y ↦ acrossHeight p F t (y, s)) p where
  neg x v hv hz := by
    rw [fderiv_fderiv_acrossHeight_cross hF hA t s x (hz p le_rfl) (hz p le_rfl)]
    exact (hA s).neg _ v hv hz
  pos x v hv hz := by
    rw [fderiv_fderiv_acrossHeight_cross hF hA t s x (hz p le_rfl) (hz p le_rfl)]
    exact (hA s).pos _ v hv hz
  axis X v hv := by
    rw [fderiv_acrossHeight_cross hF t s _ hv,
      fibreDeriv_axisZoom_single p (isSmoothAlongFibres_height hF) hA]
    rfl
  third X := by
    rw [axisRestriction_acrossHeight hF]
    exact (hA s).third X

/-- **The Hessians on the axis do not change.** -/
theorem hessian_acrossHeight (t : ℝ) (s : P) (X : ℝ) (v w : Fin N → ℝ) :
    fderiv ℝ (fderiv ℝ fun y ↦ acrossHeight p F t (y, s)) (Pi.single p X) v w =
      fderiv ℝ (fderiv ℝ fun y ↦ F (y, s)) (Pi.single p X) v w := by
  rw [(isAxisFunction_acrossHeight hF hA t s).hessian_eq
      ((contDiff_acrossHeight hF contDiff_const (contDiff_id.prodMk contDiff_const)).of_le
        (WithTop.coe_le_coe.2 le_top)),
    (hA s).hessian_eq ((contDiff_height_slice hF s).of_le (WithTop.coe_le_coe.2 le_top)),
    fderiv_fderiv_acrossHeight_cross hF hA t s _ (by simp) (by simp),
    axisRestriction_acrossHeight hF, axisScale_single]

/-- At a scale other than `0` the derivatives across the axis are stretched. -/
theorem mul_fderiv_acrossHeight_cross {t : ℝ} (ht : t ≠ 0) (s : P) (x : Fin N → ℝ)
    {v : Fin N → ℝ} (hv : v p = 0) :
    t * fderiv ℝ (fun y ↦ acrossHeight p F t (y, s)) x v =
      fderiv ℝ (fun y ↦ F (y, s)) (axisScale p t x) v := by
  have e : axisScale p t v = t • v := by simp [axisScale_apply, hv, axisCross_eq_self p hv]
  rw [fderiv_acrossHeight_cross hF t s x hv,
    fibreDeriv_axisZoom_of_ne p (isSmoothAlongFibres_height hF) hA x s ht, e, hv, Pi.single_zero,
    map_smul, map_zero, sub_zero, smul_eq_mul]
  simp only [fibreDeriv]
  field_simp

end Height

variable {k n l : ℕ} {p : Fin (n + 1)}

/-- The points at scale `t`. -/
def acrossPath (p : Fin (n + 1))
    (φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
    (F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ) (t : ℝ)
    (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) : Fin (k + (n + 1)) → ℝ :=
  Fin.snoc (horizontal k n (φ (Pi.single p (q.1 p), q.2)) +
    axisBlow p (fun r ↦ horizontal k n (φ r)) (q.1, q.2, t)) (acrossHeight p F t q)

/-- The coordinates at the scale `T`: over the axis and over the scaled point in the domain. -/
def acrossDom (p : Fin (n + 1)) (dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)))
    (T : (Fin (l + 1) → ℝ) → ℝ) : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) :=
  (fun q ↦ (q.1, q.2, T q.2)) ⁻¹' blowDom p dom

namespace IsBirthChart

variable {M M' : Set (Total 0 (k + (n + 1)) l)}
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (h : IsBirthChart p M dom φ F sh)
  {T : (Fin (l + 1) → ℝ) → ℝ}
include h

/-- The horizontal part is smooth. -/
theorem contDiffOn_horizontal : ContDiffOn ℝ ∞ (fun r ↦ horizontal k n (φ r)) dom :=
  (horizontal k n).contDiff.comp_contDiffOn h.contDiffOn

/-- A point is its horizontal part and its height. -/
theorem eq_snoc {q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)} (hq : q ∈ dom) :
    φ q = Fin.snoc (horizontal k n (φ q)) (F q) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [h.last_eq q hq]
  | cast i => simp [horizontal]

/-- The points are smooth jointly in the scale, the coordinates and the parameter. -/
theorem contDiffOn_acrossPath :
    ContDiffOn ℝ ∞ (fun z : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) × ℝ ↦
      acrossPath p φ F z.2.2 (z.1, z.2.1)) (blowDom p dom) := by
  have hb := contDiffOn_axisBlow (p := p) h.isOpen h.contDiffOn_horizontal
  have hh : ContDiffOn ℝ ∞ (fun z : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) × ℝ ↦
      horizontal k n (φ (Pi.single p (z.1 p), z.2.1))) (blowDom p dom) :=
    h.contDiffOn_horizontal.comp (((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin (n + 1) ↦ ℝ)
      ∞ p).comp ((contDiff_apply ℝ ℝ p).comp contDiff_fst)).prodMk
        contDiff_snd.fst).contDiffOn fun z hz ↦ hz.1
  refine contDiffOn_pi.2 fun j ↦ ?_
  induction j using Fin.lastCases with
  | last =>
    simpa [acrossPath] using (contDiff_acrossHeight h.contDiff_height
      (t := fun z : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) × ℝ ↦ z.2.2) contDiff_snd.snd
      (contDiff_fst.prodMk contDiff_snd.fst)).contDiffOn
  | cast j =>
    simpa [acrossPath] using contDiffOn_pi.1 (hh.add hb) j

omit h in
/-- The horizontal part at a scale. -/
theorem horizontal_acrossPath (t : ℝ) (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) :
    horizontal k n (acrossPath p φ F t q) = horizontal k n (φ (Pi.single p (q.1 p), q.2)) +
      axisBlow p (fun r ↦ horizontal k n (φ r)) (q.1, q.2, t) :=
  funext fun i ↦ by simp [horizontal, acrossPath]

omit h in
/-- **The scaled point is between the axis and the point at the scale.** -/
theorem horizontal_axisScale (t : ℝ) (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) :
    horizontal k n (φ (axisScale p t q.1, q.2)) = horizontal k n (φ (Pi.single p (q.1 p), q.2)) +
      t • (horizontal k n (acrossPath p φ F t q) -
        horizontal k n (φ (Pi.single p (q.1 p), q.2))) := by
  rw [horizontal_acrossPath, add_sub_cancel_left]
  exact (smul_axisBlow p (φ := fun r ↦ horizontal k n (φ r))).symm.trans (add_comm _ _)

/-- At scale `1` it is the chart. -/
theorem acrossPath_one {q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)} (hq : q ∈ dom) :
    acrossPath p φ F 1 q = φ q := by
  rw [acrossPath, axisBlow_one, add_sub_cancel, acrossHeight_one h.contDiff_height h.isAxisFunction]
  exact (h.eq_snoc hq).symm

/-- **At scale `0` it is the sheet of the axis**: the differential across the axis, and the
profile plus half the Hessian across it. -/
theorem acrossPath_zero (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) :
    acrossPath p φ F 0 q = Fin.snoc (horizontal k n (φ (Pi.single p (q.1 p), q.2)) +
      fderiv ℝ (fun y ↦ horizontal k n (φ (y, q.2))) (Pi.single p (q.1 p)) (axisCross p q.1))
        (axisQuadratic p F q) := by
  rw [acrossPath, axisBlow_zero, acrossHeight_zero h.contDiff_height]
  rfl

/-- **The rows stay the coordinates moved along the axis.** -/
theorem acrossPath_row {t : ℝ} {q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)}
    (hq : (q.1, q.2, t) ∈ blowDom p dom) (i : Fin (n + 1)) (hi : i ≤ p)
    (hi' : (p : ℕ) + 1 ≤ n + i) :
    acrossPath p φ F t q ⟨k + n + i - ((p : ℕ) + 1), by omega⟩ = q.1 i + sh (q.1 p, q.2) i := by
  have hr : k + n + i - ((p : ℕ) + 1) < k + n := by
    have := Fin.le_def.1 hi
    omega
  set r : Fin (k + n) := ⟨k + n + i - ((p : ℕ) + 1), hr⟩
  have hrow : ∀ y, y ∈ dom → horizontal k n (φ y) r = y.1 i + sh (y.1 p, y.2) i :=
    fun y hy ↦ h.row_eq y hy i hi hi'
  have hb : axisBlow p (fun y ↦ horizontal k n (φ y)) (q.1, q.2, t) r = axisCross p q.1 i := by
    rcases eq_or_ne t 0 with rfl | ht
    · rw [axisBlow_zero]
      have hax := hq.1
      have hd : DifferentiableAt ℝ (fun y ↦ horizontal k n (φ (y, q.2))) (Pi.single p (q.1 p)) :=
        (horizontal k n).differentiableAt.comp _ ((h.contDiffAt_slice hax).differentiableAt
          (by simp))
      have hl : HasDerivAt (fun a : ℝ ↦ Pi.single p (q.1 p) + a • axisCross p q.1)
          (axisCross p q.1) 0 := hasDerivAt_add_smul _ _ _
      have h₁ := (hasFDerivAt_pi'.1 hd.hasFDerivAt r).comp_hasDerivAt_of_eq 0 hl (by simp)
      have h₂ : HasDerivAt
          (fun a : ℝ ↦ (Pi.single p (q.1 p) + a • axisCross p q.1 : Fin (n + 1) → ℝ) i +
            sh (q.1 p, q.2) i) (axisCross p q.1 i) 0 :=
        (hasDerivAt_pi.1 hl i).add_const _
      refine h₁.unique (h₂.congr_of_eventuallyEq ?_)
      filter_upwards [hl.continuousAt.eventually (show ∀ᶠ y in
        𝓝 (Pi.single p (q.1 p) + (0 : ℝ) • axisCross p q.1), (y, q.2) ∈ dom by
          simpa using h.eventually_mem hax)] with a ha
      simpa using hrow _ ha
    · rw [axisBlow_of_ne p ht, Pi.smul_apply, Pi.sub_apply, hrow _ hq.2, hrow _ hq.1]
      simp only [axisScale_self, axisScale_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_same]
      field_simp
      ring
  show Fin.snoc (α := fun _ ↦ ℝ) _ _ r.castSucc = _
  rw [Fin.snoc_castSucc, Pi.add_apply, hrow _ hq.1, hb]
  dsimp only
  rw [Pi.single_eq_same]
  have e := congrFun (single_add_axisCross p q.1) i
  simp only [Pi.add_apply] at e
  linarith

/-- A vector across the axis killed by the horizontal differential where the differential of
the height kills it vanishes. -/
theorem eq_zero_of_horizontal {x : Fin (n + 1) → ℝ} {w : Fin (l + 1) → ℝ} (hx : (x, w) ∈ dom)
    {v : Fin (n + 1) → ℝ} (hv : fderiv ℝ (fun y ↦ horizontal k n (φ (y, w))) x v = 0)
    (hF : fderiv ℝ (fun y ↦ F (y, w)) x v = 0) : v = 0 := by
  have hd := ((h.contDiffAt_slice hx).differentiableAt (by simp)).hasFDerivAt
  have e : fderiv ℝ (fun y ↦ horizontal k n (φ (y, w))) x v =
      horizontal k n (fderiv ℝ (fun y ↦ φ (y, w)) x v) :=
    DFunLike.congr_fun ((horizontal k n).hasFDerivAt.comp x hd).fderiv v
  refine (injective_iff_map_eq_zero _).1 (h.injective_fderiv _ hx) v (funext fun i ↦ ?_)
  induction i using Fin.lastCases with
  | last => exact (h.fderiv_coord hx _ (fun y hy ↦ h.last_eq _ hy) v).trans hF
  | cast i =>
    have := congrFun (e.symm.trans hv) i
    simpa [horizontal] using this

variable (hn : 1 ≤ n)
include hn

/-- The last horizontal coordinate still reads the axis. -/
theorem acrossPath_axis {t : ℝ} {q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)}
    (hq : (q.1, q.2, t) ∈ blowDom p dom) :
    acrossPath p φ F t q ⟨k + n + p - ((p : ℕ) + 1), by omega⟩ = q.1 p := by
  rw [h.acrossPath_row hq p le_rfl (by omega), h.shift_axis, add_zero]

/-- **The points at every scale are an immersion.** -/
theorem injective_fderiv_acrossPath {t : ℝ} {q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)}
    (hq : (q.1, q.2, t) ∈ blowDom p dom) :
    Function.Injective (fderiv ℝ (fun x ↦ acrossPath p φ F t (x, q.2)) q.1) := by
  obtain ⟨x, w⟩ := q
  have hO := isOpen_blowDom p h.isOpen
  have hP : DifferentiableAt ℝ (fun y ↦ acrossPath p φ F t (y, w)) x :=
    ((h.contDiffOn_acrossPath.contDiffAt (hO.mem_nhds hq)).comp x
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hS : IsSmoothAlongFibres (fun r ↦ horizontal k n (φ r)) dom :=
    IsSmoothAlongFibres.of_contDiffOn_prod h.isOpen h.contDiffOn_horizontal
  have hF := h.contDiff_height
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have hvp : v p = 0 := by
    let r : Fin (k + (n + 1)) := ⟨k + n + p - ((p : ℕ) + 1), by omega⟩
    refine ((hasFDerivAt_pi'.1 hP.hasFDerivAt r).unique
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) p).hasFDerivAt
        |>.congr_of_eventuallyEq ?_) |> fun e ↦ DFunLike.congr_fun e v).symm.trans
          (congrFun hv r)
    exact (Continuous.prodMk_left _ |>.continuousAt.eventually (hO.mem_nhds hq)).mono
      fun y hy ↦ h.acrossPath_axis hn (q := (y, w)) hy
  have hblow : fibreDeriv (axisBlow p fun r ↦ horizontal k n (φ r)) (x, w, t) v = 0 := by
    have hl : HasDerivAt (fun a : ℝ ↦ x + a • v) v 0 := hasDerivAt_add_smul _ _ _
    have h₁ : HasDerivAt (fun a : ℝ ↦ horizontal k n (acrossPath p φ F t (x + a • v, w))) 0 0 := by
      have := (horizontal k n).hasFDerivAt.comp_hasDerivAt 0
        (hP.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp))
      rw [hv, map_zero] at this
      exact this
    have h₂ := (((isSmoothAlongFibres_axisBlow p h.isOpen hS).hasFDerivAt
      hq).comp_hasDerivAt_of_eq 0 hl (by simp)).const_add
        (horizontal k n (φ (Pi.single p (x p), w)))
    refine (h₂.congr_of_eventuallyEq (.of_forall fun a ↦ ?_)).unique h₁
    simp [horizontal_acrossPath, hvp]
  have hlast : fderiv ℝ (fun y ↦ acrossHeight p F t (y, w)) x v = 0 := by
    have e : HasFDerivAt (fun y ↦ acrossHeight p F t (y, w))
        ((ContinuousLinearMap.proj (Fin.last (k + n))).comp
          (fderiv ℝ (fun y ↦ acrossPath p φ F t (y, w)) x)) x :=
      (hasFDerivAt_pi'.1 hP.hasFDerivAt (Fin.last (k + n))).congr_of_eventuallyEq
        (.of_forall fun y ↦ by simp [acrossPath])
    rw [e.fderiv]
    simp [hv]
  rcases eq_or_ne t 0 with rfl | ht
  · rw [fibreDeriv_axisBlow_zero p h.isOpen hS hq hvp] at hblow
    exact h.eq_zero_of_horizontal hq.1 hblow ((h.isAxisFunction w).axis _ _ hvp)
  · refine h.eq_zero_of_horizontal hq.2 ?_ (by
      rw [← mul_fderiv_acrossHeight_cross hF h.isAxisFunction ht w x hvp, hlast, mul_zero])
    rw [fibreDeriv_axisBlow_of_ne p h.isOpen hS hq ht, hvp, Pi.single_zero, map_zero, sub_zero,
      show axisScale p t v = t • v by simp [axisScale_apply, hvp, axisCross_eq_self p hvp],
      map_smul, smul_smul, inv_mul_cancel₀ ht, one_smul] at hblow
    exact hblow

/-- **The points at every scale are injective.** -/
theorem eq_of_acrossPath_eq {t : ℝ} {x x' : Fin (n + 1) → ℝ} {w : Fin (l + 1) → ℝ}
    (hx : (x, w, t) ∈ blowDom p dom) (hx' : (x', w, t) ∈ blowDom p dom)
    (he : acrossPath p φ F t (x, w) = acrossPath p φ F t (x', w)) : x = x' := by
  have hp : x p = x' p := by
    exact (h.acrossPath_axis hn (q := (x, w)) hx).symm.trans
      ((congrFun he _).trans (h.acrossPath_axis hn (q := (x', w)) hx'))
  have hheight : acrossHeight p F t (x, w) = acrossHeight p F t (x', w) := by
    simpa [acrossPath] using congrFun he (Fin.last (k + n))
  rcases eq_or_ne t 0 with rfl | ht
  · have hh := congrArg (horizontal k n) he
    rw [horizontal_acrossPath, horizontal_acrossPath] at hh
    dsimp only at hh
    rw [hp, add_right_inj, axisBlow_zero,
      axisBlow_zero, hp, ← sub_eq_zero, ← map_sub] at hh
    have := h.eq_zero_of_horizontal hx'.1 hh ((h.isAxisFunction w).axis _ _ (by simp))
    rw [← single_add_axisCross p x, ← single_add_axisCross p x', hp, sub_eq_zero.1 this]
  · have hs : φ (axisScale p t x, w) = φ (axisScale p t x', w) := by
      rw [h.eq_snoc hx.2, h.eq_snoc hx'.2, horizontal_axisScale (p := p) (φ := φ) (F := F) t (x, w),
        horizontal_axisScale (p := p) (φ := φ) (F := F) t (x', w),
        height_axisScale h.contDiff_height h.isAxisFunction t (x, w),
        height_axisScale h.contDiff_height h.isAxisFunction t (x', w), he, hheight]
      dsimp only
      rw [hp]
    have := congrArg (axisScale p t⁻¹)
      (Prod.mk.inj (h.injOn hx.2 hx'.2 (Prod.ext hs rfl))).1
    simpa [axisScale_axisScale, inv_mul_cancel₀ ht] using this

/-- **The contracted chart.** -/
theorem across (hT : ContDiff ℝ ∞ T)
    (hM : ∀ (y : Fin (k + (n + 1)) → ℝ) (s : ExtSimplex l), ((0 : Fin 0 → ℝ), y, s) ∈ M' ↔
      ∃ x, (x, s.1) ∈ acrossDom p dom T ∧ acrossPath p φ F (T s.1) (x, s.1) = y) :
    IsBirthChart p M' (acrossDom p dom T) (fun q ↦ acrossPath p φ F (T q.2) q)
      (fun q ↦ acrossHeight p F (T q.2) q) sh where
  isOpen := (isOpen_blowDom p h.isOpen).preimage
    (continuous_fst.prodMk (continuous_snd.prodMk (hT.continuous.comp continuous_snd)))
  contDiffOn := ContDiffOn.comp
    (g := fun z : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) × ℝ ↦ acrossPath p φ F z.2.2 (z.1, z.2.1))
    (f := fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦ (q.1, q.2, T q.2))
    h.contDiffOn_acrossPath
    (contDiff_fst.prodMk (contDiff_snd.prodMk (hT.comp contDiff_snd))).contDiffOn fun _ hq ↦ hq
  injective_fderiv := fun q hq ↦ by
    dsimp only
    exact h.injective_fderiv_acrossPath hn (t := T q.2) (q := q) hq
  injOn := fun ⟨x, w⟩ hq ⟨x', w'⟩ hq' he ↦ by
    obtain ⟨hφ, rfl : w = w'⟩ := Prod.mk.inj he
    exact Prod.ext (h.eq_of_acrossPath_eq hn hq hq' hφ) rfl
  mem_iff := hM
  contDiff_height := contDiff_acrossHeight h.contDiff_height (hT.comp contDiff_snd) contDiff_id
  isAxisFunction := fun w ↦
    isAxisFunction_acrossHeight h.contDiff_height h.isAxisFunction (T w) w
  contDiff_shift := h.contDiff_shift
  shift_axis := h.shift_axis
  last_eq := fun _ _ ↦ Fin.snoc_last _ _
  row_eq := fun _ hq ↦ h.acrossPath_row hq

end IsBirthChart

end TangleGeneral.Higher
