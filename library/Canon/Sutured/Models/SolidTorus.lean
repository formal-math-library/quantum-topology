/-
The solid torus with two longitudinal sutures and its fields.
-/
import Canon.Lemmas.InstantonFloer.MeridianFrame
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Manifold.Models.ClosedBallFrame
import Canon.Manifold3.Models.SolidTorus
import Canon.Sutured.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The solid torus with two longitudinal sutures

The solid torus `S¹ × D²` is immersed in `ℝ³` by `(z, w) ↦ ((2 + w₀) z, w₁)`, which trivialises
its tangent bundle.  The two sutures are the longitudes over `w = (±1, 0)`, `R₊` lies above and
`R₋` below.  A map from the disc into `ℝ³` gives a field with the same coordinates in the
turning frame along the circle.

## Main definitions

* `Sutured.SolidTorusExample.sutured`: the sutured solid torus.
* `Sutured.SolidTorusExample.fieldOf C`: the field with coordinates `C`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Module Set Filter Manifold Manifold3

noncomputable section

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- At a boundary point where a function is largest and has non-zero differential, the outward
vectors are those along which it increases. -/
theorem isOutwardPointing_iff_mvfderiv_pos {g : M → ℝ} {x : M}
    (hx : (𝓡∂ 3).IsBoundaryPoint x) (hg : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) g x)
    (hmax : ∀ y, g y ≤ g x) (hne : mvfderiv (𝓡∂ 3) g x ≠ 0) (v : TangentSpace (𝓡∂ 3) x) :
    IsOutwardPointing (𝓡∂ 3) x v ↔ 0 < mvfderiv (𝓡∂ 3) g x v := by
  refine (isOutwardPointing_iff_apply_zero_neg x v).trans ((and_iff_right hx).trans ?_)
  set z := extChartAt (𝓡∂ 3) x x with hz
  have hd : HasFDerivWithinAt (writtenInExtChartAt (𝓡∂ 3) 𝓘(ℝ, ℝ) x g)
      (mvfderiv (𝓡∂ 3) g x : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (range (𝓡∂ 3)) z :=
    hg.hasMFDerivAt.2
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mvfderiv (𝓡∂ 3) g x with hL
  have hz0 : z 0 = 0 := by
    have h := hx
    rw [ModelWithCorners.IsBoundaryPoint, frontier_range_modelWithCornersEuclideanHalfSpace] at h
    exact Eq.symm h
  have hle : ∀ w : EuclideanSpace ℝ (Fin 3), 0 ≤ w 0 → L w ≤ 0 := by
    intro w hw
    refine IsLocalMaxOn.hasFDerivWithinAt_nonpos ?_ hd
      (mem_posTangentConeAt_of_segment_subset ((𝓡∂ 3).convex_range.segment_subset ?_ ?_))
    · refine Eventually.of_forall fun y => ?_
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
        PartialEquiv.refl_coe, id_eq, hz, extChartAt_to_inv]
      exact hmax _
    · exact extChartAt_target_subset_range x (mem_extChartAt_target x)
    · rw [range_modelWithCornersEuclideanHalfSpace]
      show 0 ≤ (z + w) 0
      simp [hz0, hw]
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hdec : ∀ w : EuclideanSpace ℝ (Fin 3), L w = w 0 * L e := by
    intro w
    have h1 : L (w - w 0 • e) = 0 := by
      refine le_antisymm (hle _ (by simp [e])) ?_
      have := hle (-(w - w 0 • e)) (by simp [e])
      rw [map_neg] at this
      linarith
    rw [map_sub, map_smul, sub_eq_zero, smul_eq_mul] at h1
    exact h1
  have hneg : L e < 0 := by
    refine lt_of_le_of_ne (hle e (by simp [e])) fun h0 => hne ?_
    ext w
    exact (hdec w).trans (by rw [h0, mul_zero]; rfl)
  show _ ↔ 0 < L v
  rw [hdec v]
  constructor <;> intro h <;> nlinarith

end Manifold

namespace Sutured.SolidTorusExample

attribute [local instance] finrank_real_complex_fact'

/-- Euclidean space of dimension three. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean space of dimension two. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The map of `ℂ × ℝ²` to `ℝ³` that restricts to the immersion. -/
def ambientMap (q : ℂ × E2) : E3 := !₂[(2 + q.2 0) * q.1.re, (2 + q.2 0) * q.1.im, q.2 1]

/-- The immersion of the solid torus in `ℝ³`. -/
def immersion (p : SolidTorus) : E3 :=
  ambientMap ((SolidTorus.angle p : ℂ), (SolidTorus.disc p).val)

/-- The circle coordinate as a complex number is smooth. -/
theorem contMDiff_angleCoe :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun p : SolidTorus => (SolidTorus.angle p : ℂ) :=
  contMDiff_coe_sphere.comp SolidTorus.contMDiff_angle

/-- The disc coordinate as a vector is smooth. -/
theorem contMDiff_discVal :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, E2) ∞ fun p : SolidTorus => (SolidTorus.disc p).val :=
  ClosedBall.contMDiff_val.comp SolidTorus.contMDiff_disc

/-- The immersion is smooth. -/
theorem contMDiff_immersion : ContMDiff (𝓡∂ 3) 𝓘(ℝ, E3) ∞ immersion := by
  have h : ContDiff ℝ ∞ ambientMap := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact (contDiff_const.add ((EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff.comp
        contDiff_snd)).mul (Complex.reCLM.contDiff.comp contDiff_fst)
    · exact (contDiff_const.add ((EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff.comp
        contDiff_snd)).mul (Complex.imCLM.contDiff.comp contDiff_fst)
    · exact (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  exact h.comp_contMDiff (contMDiff_angleCoe.prodMk_space contMDiff_discVal)

/-- A squared norm on the circle. -/
theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  rw [← Complex.sq_norm_sub_sq_re, Circle.norm_coe]; ring

/-- The disc coordinate is at least `-1`. -/
theorem two_add_pos (p : SolidTorus) : 0 < 2 + (SolidTorus.disc p).val 0 := by
  have := (PiLp.norm_apply_le (SolidTorus.disc p).val 0).trans (SolidTorus.disc p).norm_val_le
  rw [Real.norm_eq_abs, abs_le] at this
  linarith

/-- The horizontal length in `ℝ³`. -/
def radius (u : E3) : ℝ := Real.sqrt (u 0 ^ 2 + u 1 ^ 2)

/-- The circle coordinate recovered in `ℝ³`. -/
def angleBack (u : E3) : ℂ := Complex.equivRealProdCLM.symm (u 0 * (radius u)⁻¹, u 1 * (radius u)⁻¹)

/-- The disc coordinate recovered in `ℝ³`. -/
def discBack (u : E3) : E2 := !₂[radius u - 2, u 2]

/-- The horizontal length on the image. -/
theorem radius_immersion (p : SolidTorus) :
    radius (immersion p) = 2 + (SolidTorus.disc p).val 0 := by
  have h := re_sq_add_im_sq (SolidTorus.angle p)
  have e : immersion p 0 ^ 2 + immersion p 1 ^ 2 = (2 + (SolidTorus.disc p).val 0) ^ 2 := by
    simp [immersion, ambientMap]
    linear_combination (2 + (SolidTorus.disc p).val 0) ^ 2 * h
  rw [radius, e, Real.sqrt_sq (two_add_pos p).le]

/-- The circle coordinate is recovered. -/
theorem angleBack_immersion (p : SolidTorus) :
    angleBack (immersion p) = (SolidTorus.angle p : ℂ) := by
  have h := (two_add_pos p).ne'
  rw [angleBack, radius_immersion]
  apply Complex.ext <;> simp [immersion, ambientMap] <;> field_simp

/-- The disc coordinate is recovered. -/
theorem discBack_immersion (p : SolidTorus) :
    discBack (immersion p) = (SolidTorus.disc p).val := by
  ext i
  fin_cases i <;> simp [discBack, radius_immersion]
  simp [immersion, ambientMap]

/-- The recovering maps are differentiable on the image. -/
theorem differentiableAt_back (p : SolidTorus) :
    DifferentiableAt ℝ angleBack (immersion p) ∧ DifferentiableAt ℝ discBack (immersion p) := by
  have hpos : immersion p 0 ^ 2 + immersion p 1 ^ 2 ≠ 0 := fun h => by
    have := radius_immersion p
    rw [radius, h, Real.sqrt_zero] at this
    linarith [two_add_pos p]
  have hne : radius (immersion p) ≠ 0 := by
    rw [radius_immersion]; exact (two_add_pos p).ne'
  have hc : ∀ i, DifferentiableAt ℝ (fun u : E3 => u i) (immersion p) := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).differentiableAt
  have hr : DifferentiableAt ℝ radius (immersion p) :=
    (((hc 0).pow 2).add ((hc 1).pow 2)).sqrt hpos
  refine ⟨Complex.equivRealProdCLM.symm.differentiableAt.comp _
    (((hc 0).mul (hr.inv hne)).prodMk ((hc 1).mul (hr.inv hne))), ?_⟩
  refine differentiableAt_piLp 2 |>.2 fun i => ?_
  fin_cases i
  · simpa [discBack] using hr.sub_const 2
  · simpa [discBack] using hc 2

/-- The differential of the immersion is injective. -/
theorem injective_mvfderiv_immersion (p : SolidTorus) :
    Function.Injective (mvfderiv (𝓡∂ 3) immersion p) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hf := (contMDiff_immersion p).mdifferentiableAt (by simp)
  have hzero : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E3 → F),
      DifferentiableAt ℝ G (immersion p) →
      mfderiv (𝓡∂ 3) 𝓘(ℝ, F) (G ∘ immersion) p v = 0 := by
    intro F _ _ G hG
    rw [mfderiv_comp p hG.mdifferentiableAt hf, ContinuousLinearMap.comp_apply]
    rw [show mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) immersion p v = 0 from hv, map_zero]
  have h1 := hzero angleBack (differentiableAt_back p).1
  have h2 := hzero discBack (differentiableAt_back p).2
  have hc : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (SolidTorus.angle p) :=
    ((contMDiff_coe_sphere (n := 1) (E := ℂ) (m := ∞)) _).mdifferentiableAt (by simp)
  rw [show angleBack ∘ immersion = (fun z : Circle => (z : ℂ)) ∘ SolidTorus.angle from
      funext angleBack_immersion,
    mfderiv_comp p hc ((SolidTorus.contMDiff_angle p).mdifferentiableAt (by simp))] at h1
  rw [show discBack ∘ immersion = ClosedBall.val ∘ SolidTorus.disc from
      funext discBack_immersion, mfderiv_comp p
        ((ClosedBall.contMDiff_val _).mdifferentiableAt (by simp))
        ((SolidTorus.contMDiff_disc p).mdifferentiableAt (by simp))] at h2
  have hi : Function.Injective
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (SolidTorus.angle p)) :=
    injective_mvfderiv_subtypeVal_sphere (n := 1) (E := ℂ) _
  have ha : mfderiv (𝓡∂ 3) (𝓡 1) SolidTorus.angle p v = 0 :=
    hi (h1.trans (ContinuousLinearMap.map_zero _).symm)
  have hd : mfderiv (𝓡∂ 3) (𝓡∂ 2) SolidTorus.disc p v = 0 :=
    (ClosedBall.bijective_mfderiv_val _).1 (h2.trans (map_zero _).symm)
  have hs : MDifferentiableAt (𝓡∂ 3) ((𝓡 1).prod (𝓡∂ 2)) SolidTorus.ofProd.symm p :=
    SolidTorus.ofProd.symm.contMDiff.mdifferentiableAt (by simp)
  refine (SolidTorus.ofProd.symm.mfderivToContinuousLinearEquiv (by simp) p).map_eq_zero_iff.1 ?_
  show mfderiv (𝓡∂ 3) ((𝓡 1).prod (𝓡∂ 2)) SolidTorus.ofProd.symm p v = 0
  refine Prod.ext ?_ ?_
  · rw [show SolidTorus.angle = Prod.fst ∘ SolidTorus.ofProd.symm from rfl,
      mfderiv_comp p mdifferentiableAt_fst hs, mfderiv_fst] at ha
    exact ha
  · rw [show SolidTorus.disc = Prod.snd ∘ SolidTorus.ofProd.symm from rfl,
      mfderiv_comp p mdifferentiableAt_snd hs, mfderiv_snd] at hd
    exact hd

/-- The differential of the immersion is bijective. -/
theorem bijective_mvfderiv_immersion (p : SolidTorus) :
    Function.Bijective (mvfderiv (𝓡∂ 3) immersion p) :=
  ⟨injective_mvfderiv_immersion p,
    (LinearMap.injective_iff_surjective
      (f := (show E3 →ₗ[ℝ] E3 from (mvfderiv (𝓡∂ 3) immersion p).toLinearMap))).1
      (injective_mvfderiv_immersion p)⟩

/-- The differential of the immersion at a point. -/
def derivEquiv (p : SolidTorus) : E3 ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofBijective
    (show E3 →ₗ[ℝ] E3 from (mvfderiv (𝓡∂ 3) immersion p).toLinearMap)
    (bijective_mvfderiv_immersion p))

/-- The equivalence is the differential of the immersion. -/
theorem derivEquiv_apply (p : SolidTorus) (v : E3) :
    derivEquiv p v = mvfderiv (𝓡∂ 3) immersion p v :=
  rfl

/-- The orientation pulled back by the immersion. -/
def orientation : Manifold.Orientation (𝓡∂ 3) SolidTorus :=
  (Manifold.Orientation.euclidean 3).comap immersion (contMDiff_immersion.of_le (by simp))
    bijective_mvfderiv_immersion

/-- The differential of the immersion on the velocity of a curve. -/
theorem derivEquiv_velocity {c : ℝ → SolidTorus} {s₀ : ℝ} {w : E3}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c s₀) (hw : HasDerivAt (immersion ∘ c) w s₀) :
    derivEquiv (c s₀) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c s₀ (1 : ℝ)) = w := by
  have h := congrArg (fun L => L (1 : ℝ))
    (mfderiv_comp s₀ ((contMDiff_immersion (c s₀)).mdifferentiableAt (by simp)) hc)
  refine Eq.trans h.symm ?_
  rw [mfderiv_eq_fderiv]
  exact congrArg (fun L : ℝ →L[ℝ] _ => L 1) hw.hasFDerivAt.fderiv |>.trans (by simp)

/-- A frame of positive determinant in the immersion is positive. -/
theorem isPositiveFrame_of_det_pos {p : SolidTorus} {v : Fin 3 → TangentSpace (𝓡∂ 3) p}
    (h : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i => derivEquiv p (v i)) :
    IsPositiveFrame orientation p v := by
  obtain ⟨hli, -⟩ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det.2
    (isUnit_iff_ne_zero.2 h.ne')
  have hvli : LinearIndependent ℝ v := LinearIndependent.of_comp
    ((derivEquiv p).toLinearEquiv.toLinearMap :
      TangentSpace (𝓡∂ 3) p →ₗ[ℝ] E3) hli
  have : Nonempty (Fin (finrank ℝ E3)) := ⟨Fin.cast finrank_euclideanSpace_fin.symm 0⟩
  let b : Basis (Fin (finrank ℝ E3)) ℝ (TangentSpace (𝓡∂ 3) p) :=
    basisOfLinearIndependentOfCardEqFinrank
      (hvli.comp (Fin.cast finrank_euclideanSpace_fin) (Fin.cast_injective _))
      (Fintype.card_fin _)
  have hb : ∀ i, b i = v (Fin.cast finrank_euclideanSpace_fin i) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
  refine ⟨b, hb, ?_⟩
  let L : TangentSpace (𝓡∂ 3) p ≃ₗ[ℝ] E3 :=
    LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) immersion p).toLinearMap
      (bijective_mvfderiv_immersion p)
  refine (_root_.Orientation.map _ L).injective ?_
  rw [show _root_.Orientation.map _ L (orientation.toFun p) =
      (Manifold.Orientation.euclidean 3).toFun (immersion p) from
    (_root_.Orientation.reindex_finCongr_rfl L.finrank_eq _).symm.trans
      ((_root_.Orientation.congr L).apply_symm_apply
        ((Manifold.Orientation.euclidean 3).toFun (immersion p))), ← Basis.orientation_map]
  exact (SingularInstanton.orientation_eq_euclidean_iff_det_pos (b.map L) _
    (fun i => derivEquiv p (v i)) fun j => by rw [Basis.map_apply, hb]; rfl).2 h

/-! ### The sutured structure -/

/-- The sign of the side of an annulus. -/
def side (i : Fin 2) : ℝ := if i = 0 then 1 else -1

/-- The side sign squares to one. -/
theorem side_sq (i : Fin 2) : side i ^ 2 = 1 := by fin_cases i <;> simp [side]

/-- The circle parameter of an annulus, reversed on the second. -/
def turn (i : Fin 2) (z : Circle) : Circle := if i = 0 then z else z⁻¹

/-- The reciprocal of `√(1 + t²)`. -/
def scale (t : ℝ) : ℝ := (Real.sqrt (1 + t ^ 2))⁻¹

/-- The factor is positive. -/
theorem scale_pos (t : ℝ) : 0 < scale t := by unfold scale; positivity

/-- The factor squared. -/
theorem scale_sq (t : ℝ) : scale t ^ 2 * (1 + t ^ 2) = 1 := by
  rw [scale, inv_pow, Real.sq_sqrt (by positivity)]; field_simp

/-- The derivative of the factor. -/
theorem hasDerivAt_scale (t : ℝ) : HasDerivAt scale (-(t * scale t ^ 3)) t := by
  have h : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_id t).pow 2).const_add 1
  refine ((h.sqrt (by positivity)).inv (by positivity)).congr_deriv ?_
  rw [scale]
  field_simp

/-- The point of the circle at the height `t` on a side. -/
def sidePoint (i : Fin 2) (t : ℝ) : E2 := !₂[side i * scale t, t * scale t]

/-- The point lies on the circle. -/
theorem norm_sidePoint (i : Fin 2) (t : ℝ) : ‖sidePoint i t‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [sidePoint, Fin.sum_univ_two, mul_pow, side_sq]
  linear_combination scale_sq t

/-- The point of the circle is smooth in the height. -/
theorem contDiff_sidePoint (i : Fin 2) : ContDiff ℝ ∞ (sidePoint i) := by
  have h : ContDiff ℝ ∞ scale :=
    ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun t => by simp only [id]; positivity).inv
      fun t => by simp only [id]; positivity
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact contDiff_const.mul h
  · exact contDiff_id.mul h

/-- The parametrisation of an annulus. -/
def band (i : Fin 2) (q : Circle × ℝ) : SolidTorus :=
  SolidTorus.mk (turn i q.1) (ClosedBall.mk (sidePoint i q.2) (norm_sidePoint i q.2).le)

/-- The parametrisation is smooth. -/
theorem contMDiff_band (i : Fin 2) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (band i) := by
  refine SolidTorus.contMDiff_mk ?_ ?_
  · by_cases h : i = 0
    · simpa [turn, h] using contMDiff_fst
    · simp [turn, h]
      exact (contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst
  · exact ClosedBall.contMDiff_mk ((contDiff_sidePoint i).comp_contMDiff contMDiff_snd)
      fun q => (norm_sidePoint i q.2).le

/-- The height at the parameter `t` grows with `t`. -/
theorem strictMono_height : StrictMono fun t : ℝ => t * scale t := by
  refine strictMono_of_deriv_pos fun t => ?_
  rw [show (fun t : ℝ => t * scale t) = id * scale from rfl,
    ((hasDerivAt_id t).mul (hasDerivAt_scale t)).deriv]
  simp only [id_eq, one_mul]
  have h := scale_sq t
  have h3 := pow_pos (scale_pos t) 3
  nlinarith [scale_pos t]

/-- The disc coordinate of the parametrisation. -/
theorem disc_band (i : Fin 2) (q : Circle × ℝ) :
    (SolidTorus.disc (band i q)).val = sidePoint i q.2 := rfl

/-- A continuous left inverse of the parametrisations. -/
theorem isEmbedding_band (i : Fin 2) : Topology.IsEmbedding (band i) := by
  let D : Set SolidTorus := {p | (SolidTorus.disc p).val 0 ≠ 0}
  have hmem : ∀ q, band i q ∈ D := fun q => by
    show sidePoint i q.2 0 ≠ 0
    have : side i ≠ 0 := fun h => by simpa [h] using side_sq i
    simp [sidePoint, this, (scale_pos q.2).ne']
  let g : D → Circle × ℝ := fun p =>
    (turn i (SolidTorus.angle p.1),
      side i * ((SolidTorus.disc p.1).val 1 / (SolidTorus.disc p.1).val 0))
  have hg : Continuous g := by
    have hc : ∀ j, Continuous fun p : D => (SolidTorus.disc p.1).val j := fun j =>
      (EuclideanSpace.proj j : E2 →L[ℝ] ℝ).continuous.comp
        (contMDiff_discVal.continuous.comp continuous_subtype_val)
    refine Continuous.prodMk ?_ (continuous_const.mul ((hc 1).div (hc 0) fun p => p.2))
    have hA := SolidTorus.contMDiff_angle.continuous.comp (continuous_subtype_val (p := (· ∈ D)))
    by_cases h : i = 0
    · simp [turn, h]; exact hA
    · simp [turn, h]; exact hA.inv
  have hcr : Continuous (Set.codRestrict (band i) D hmem) :=
    (contMDiff_band i).continuous.subtype_mk _
  refine Topology.IsEmbedding.subtypeVal.comp (Topology.IsEmbedding.of_comp hcr hg ?_)
  convert Topology.IsEmbedding.id (X := Circle × ℝ) using 1
  funext q
  have hs : side i ≠ 0 := fun h => by simpa [h] using side_sq i
  refine Prod.ext ?_ ?_
  · show turn i (turn i q.1) = q.1
    by_cases h : i = 0 <;> simp [turn, h]
  · show side i * (sidePoint i q.2 1 / sidePoint i q.2 0) = q.2
    have := (scale_pos q.2).ne'
    simp [sidePoint]
    field_simp

/-- The part of the boundary above (`σ = 1`) or below (`σ = -1`). -/
def strip (σ : ℝ) : Set SolidTorus :=
  {p | ‖(SolidTorus.disc p).val‖ = 1 ∧ (Real.sqrt 2)⁻¹ ≤ σ * (SolidTorus.disc p).val 1}

/-- The height at the end of an annulus. -/
theorem height_one : (1 : ℝ) * scale 1 = (Real.sqrt 2)⁻¹ := by norm_num [scale]

/-- The height at the lower end of an annulus. -/
theorem height_neg_one : (-1 : ℝ) * scale (-1) = -(Real.sqrt 2)⁻¹ := by norm_num [scale]

/-- The strips are closed. -/
theorem isClosed_strip (σ : ℝ) : IsClosed (strip σ) :=
  (isClosed_eq contMDiff_discVal.continuous.norm continuous_const).inter
    (isClosed_le continuous_const (continuous_const.mul
      ((EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).continuous.comp
        contMDiff_discVal.continuous)))

/-- Where the annuli meet the upper strip. -/
theorem band_mem_strip_one (i : Fin 2) (q : Circle × ℝ) : band i q ∈ strip 1 ↔ 1 ≤ q.2 := by
  have : band i q ∈ strip 1 ↔ (Real.sqrt 2)⁻¹ ≤ q.2 * scale q.2 := by
    simp [strip, disc_band, norm_sidePoint]; simp [sidePoint]
  rw [this, ← height_one]
  exact strictMono_height.le_iff_le

/-- Where the annuli meet the lower strip. -/
theorem band_mem_strip_neg (i : Fin 2) (q : Circle × ℝ) :
    band i q ∈ strip (-1) ↔ q.2 ≤ -1 := by
  have : band i q ∈ strip (-1) ↔ q.2 * scale q.2 ≤ -(Real.sqrt 2)⁻¹ := by
    simp [strip, disc_band, norm_sidePoint]; simp [sidePoint, le_neg]
  rw [this, ← height_neg_one]
  exact strictMono_height.le_iff_le

/-- A boundary point between the strips lies on an annulus. -/
theorem exists_band_eq {p : SolidTorus} (hp : ‖(SolidTorus.disc p).val‖ = 1)
    (h : |(SolidTorus.disc p).val 1| ≤ (Real.sqrt 2)⁻¹) :
    ∃ i q, q.2 ∈ Icc (-1 : ℝ) 1 ∧ band i q = p := by
  set w := (SolidTorus.disc p).val
  have hs : w 0 ^ 2 + w 1 ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hp
    simpa [Fin.sum_univ_two] using hp
  have h2 : w 1 ^ 2 ≤ 1 / 2 := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq ?_
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h0 : w 0 ≠ 0 := fun e => by rw [e] at hs; nlinarith
  let i : Fin 2 := if 0 < w 0 then 0 else 1
  have hi : side i = w 0 / |w 0| := by
    rcases lt_or_gt_of_ne h0 with hn | hn
    · simp [side, i, not_lt.2 hn.le, abs_of_neg hn]; field_simp
    · simp [side, i, hn, abs_of_pos hn, h0]
  set t := w 1 / |w 0| with ht
  have hsc : scale t = |w 0| := by
    have e : 1 + t ^ 2 = 1 / |w 0| ^ 2 := by
      rw [ht, div_pow, sq_abs]; field_simp; linarith
    rw [scale, e, Real.sqrt_div' _ (by positivity), Real.sqrt_one, Real.sqrt_sq (abs_nonneg _)]
    simp
  refine ⟨i, (turn i (SolidTorus.angle p), t), ?_, ?_⟩
  · rw [mem_Icc, ← abs_le, ht, abs_div, abs_abs, div_le_one (abs_pos.2 h0), ← sq_le_sq]
    linarith
  · refine SolidTorus.ext ?_ (ClosedBall.ext ?_)
    · show turn i (turn i (SolidTorus.angle p)) = _
      by_cases h : i = 0 <;> simp [turn, h]
    · show sidePoint i t = w
      have ha : |w 0| ≠ 0 := abs_ne_zero.2 h0
      ext j
      simp only [sidePoint, hsc]
      fin_cases j <;> simp [hi, ht] <;> field_simp

/-- The point of an annulus in `ℝ³`. -/
theorem immersion_band (i : Fin 2) (q : Circle × ℝ) :
    immersion (band i q) = !₂[(2 + side i * scale q.2) * (q.1 : ℂ).re,
      (2 + side i * scale q.2) * (side i * (q.1 : ℂ).im), q.2 * scale q.2] := by
  have e : ((turn i q.1 : Circle) : ℂ).re = (q.1 : ℂ).re ∧
      ((turn i q.1 : Circle) : ℂ).im = side i * (q.1 : ℂ).im := by
    fin_cases i <;> simp [turn, side]
  show ambientMap (((turn i q.1 : Circle) : ℂ), sidePoint i q.2) = _
  simp [ambientMap, sidePoint, e.1, e.2]

/-- A derivative in `ℝ³` is taken by coordinates. -/
theorem hasDerivAt_coords {f : ℝ → E3} {w : E3} {s₀ : ℝ}
    (h : ∀ i, HasDerivAt (fun s => f s i) (w i) s₀) : HasDerivAt f w s₀ := by
  have h1 : HasDerivAt (fun s i => f s i) (fun i => w i) s₀ := hasDerivAt_pi.2 h
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt s₀ h1

/-- The velocity of an annulus across it, in `ℝ³`. -/
theorem derivEquiv_band_vertical (i : Fin 2) (z : Circle) (t : ℝ) :
    derivEquiv (band i (z, t))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band i (z, s)) t (1 : ℝ)) =
      scale t ^ 3 • !₂[-(side i * t) * (z : ℂ).re, -t * (z : ℂ).im, 1] := by
  refine derivEquiv_velocity (c := fun s => band i (z, s))
    (((contMDiff_band i).comp (contMDiff_const.prodMk contMDiff_id)) t |>.mdifferentiableAt
      (by simp)) (hasDerivAt_coords fun j => ?_)
  have h := hasDerivAt_scale t
  simp only [Function.comp_apply, immersion_band]
  fin_cases j
  · simp
    refine (((h.const_mul (side i)).const_add 2).mul_const (z : ℂ).re).congr_deriv ?_
    ring
  · simp
    refine (((h.const_mul (side i)).const_add 2).mul_const (side i * (z : ℂ).im)).congr_deriv ?_
    linear_combination (-(t * scale t ^ 3 * (z : ℂ).im)) * side_sq i
  · simp
    refine ((hasDerivAt_id t).mul h).congr_deriv ?_
    simp only [id_eq, one_mul]
    linear_combination (-(scale t)) * scale_sq t

/-- The velocity of an annulus along it, in `ℝ³`. -/
theorem derivEquiv_band_horizontal (i : Fin 2) (z : Circle) (t : ℝ) :
    derivEquiv (band i (z, t))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band i (z * Circle.exp s, t)) 0 (1 : ℝ)) =
      (2 + side i * scale t) • !₂[-(z : ℂ).im, side i * (z : ℂ).re, 0] := by
  have key := derivEquiv_velocity (c := fun s => band i (z * Circle.exp s, t)) (s₀ := 0)
    (w := (2 + side i * scale t) • !₂[-(z : ℂ).im, side i * (z : ℂ).re, 0])
    ((((contMDiff_band i).comp ((contMDiff_const.mul contMDiff_circleExp).prodMk
        contMDiff_const)) 0).mdifferentiableAt (by simp)) (hasDerivAt_coords fun j => ?_)
  · simp only [Circle.exp_zero, mul_one] at key
    exact key
  have hc : HasDerivAt (fun s : ℝ => Real.cos s) 0 0 := by simpa using Real.hasDerivAt_cos 0
  have hs : HasDerivAt (fun s : ℝ => Real.sin s) 1 0 := by simpa using Real.hasDerivAt_sin 0
  simp only [Function.comp_apply, immersion_band]
  fin_cases j <;> simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.mul_re, Complex.mul_im]
  · refine (((hc.const_mul (z : ℂ).re).sub (hs.const_mul (z : ℂ).im)).const_mul _).congr_deriv ?_
    ring
  · refine ((((hs.const_mul (z : ℂ).re).add (hc.const_mul (z : ℂ).im)).const_mul
      (side i)).const_mul _).congr_deriv ?_
    ring
  · exact hasDerivAt_const _ _

/-- The squared norm of the disc coordinate. -/
def discNormSq (p : SolidTorus) : ℝ :=
  (SolidTorus.disc p).val 0 ^ 2 + (SolidTorus.disc p).val 1 ^ 2

/-- The differential of the squared norm of the disc coordinate. -/
theorem mvfderiv_discNormSq (p : SolidTorus) (v : TangentSpace (𝓡∂ 3) p) :
    mvfderiv (𝓡∂ 3) discNormSq p v =
      2 * (SolidTorus.disc p).val 0 *
          ((SolidTorus.angle p : ℂ).re * derivEquiv p v 0 +
            (SolidTorus.angle p : ℂ).im * derivEquiv p v 1) +
        2 * (SolidTorus.disc p).val 1 * derivEquiv p v 2 := by
  set k : E3 → ℝ := fun u => (radius u - 2) ^ 2 + u 2 ^ 2
  have hk : discNormSq = k ∘ immersion := by
    funext q
    simp [k, discNormSq, radius_immersion]
    simp [immersion, ambientMap]
  have hc : ∀ i, HasFDerivAt (fun u : E3 => u i) (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)
      (immersion p) := fun i => (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
  have hpos : immersion p 0 ^ 2 + immersion p 1 ^ 2 ≠ 0 := fun h => by
    have := radius_immersion p
    rw [radius, h, Real.sqrt_zero] at this
    linarith [two_add_pos p]
  have hd := (((((hc 0).pow 2).add ((hc 1).pow 2)).sqrt hpos).sub_const 2 |>.pow 2).add
    ((hc 2).pow 2)
  have hk' : DifferentiableAt ℝ k (immersion p) := hd.differentiableAt
  have hf' : fderiv ℝ k (immersion p) = _ := hd.fderiv
  rw [hk, mvfderiv, mfderiv_comp p hk'.mdifferentiableAt
    ((contMDiff_immersion p).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  refine Eq.trans (show _ = fderiv ℝ k (immersion p) (derivEquiv p v) from rfl) ?_
  rw [hf']
  have hr := radius_immersion p
  rw [radius] at hr
  have hne := (two_add_pos p).ne'
  simp [hr]
  simp [immersion, ambientMap]
  field_simp

/-- The outward vectors at a boundary point. -/
theorem isOutwardPointing_iff {p : SolidTorus} (hp : ‖(SolidTorus.disc p).val‖ = 1)
    (v : TangentSpace (𝓡∂ 3) p) :
    IsOutwardPointing (𝓡∂ 3) p v ↔
      0 < (SolidTorus.disc p).val 0 *
          ((SolidTorus.angle p : ℂ).re * derivEquiv p v 0 +
            (SolidTorus.angle p : ℂ).im * derivEquiv p v 1) +
        (SolidTorus.disc p).val 1 * derivEquiv p v 2 := by
  have hsq : ∀ q, discNormSq q = ‖(SolidTorus.disc q).val‖ ^ 2 := fun q => by
    rw [EuclideanSpace.norm_sq_eq]
    simp [discNormSq, Fin.sum_univ_two]
  have hb : p ∈ (𝓡∂ 3).boundary SolidTorus := by rw [SolidTorus.boundary_eq]; exact hp
  have hg : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) discNormSq p := by
    have h : ContDiff ℝ ∞ fun w : E2 => w 0 ^ 2 + w 1 ^ 2 :=
      ((contDiff_piLp_apply 2).pow 2).add ((contDiff_piLp_apply 2).pow 2)
    exact (h.comp_contMDiff contMDiff_discVal p).mdifferentiableAt (by simp)
  rw [isOutwardPointing_iff_mvfderiv_pos hb hg (fun y => ?_) (fun h0 => ?_), mvfderiv_discNormSq]
  · constructor <;> intro h <;> linarith
  · rw [hsq, hsq, hp, one_pow]
    exact pow_le_one₀ (norm_nonneg _) (SolidTorus.disc y).norm_val_le
  · set w := (SolidTorus.disc p).val
    have h1 : w 0 ^ 2 + w 1 ^ 2 = 1 := by
      have := hsq p
      rw [hp, one_pow] at this
      exact this
    have h2 := re_sq_add_im_sq (SolidTorus.angle p)
    have := mvfderiv_discNormSq p ((derivEquiv p).symm
      !₂[w 0 * (SolidTorus.angle p : ℂ).re, w 0 * (SolidTorus.angle p : ℂ).im, w 1])
    rw [ContinuousLinearEquiv.apply_symm_apply] at this
    have h0' : ∀ a, mvfderiv (𝓡∂ 3) discNormSq p a = 0 := fun a => by rw [h0]; rfl
    replace this := (h0' _).symm.trans this
    simp [w] at this
    have : 2 * (w 0 ^ 2 + w 1 ^ 2) = 0 := by
      linear_combination -this - 2 * w 0 ^ 2 * h2
    linarith

/-- The frame of an annulus is positive. -/
theorem positive_band (i : Fin 2) (z : Circle) (t : ℝ)
    (ν : TangentSpace (𝓡∂ 3) (band i (z, t)))
    (hν : IsOutwardPointing (𝓡∂ 3) (band i (z, t)) ν) :
    IsPositiveFrame orientation (band i (z, t))
      ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band i (z * Circle.exp s, t)) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band i (z, s)) t (1 : ℝ)] := by
  refine isPositiveFrame_of_det_pos ?_
  have hN := (isOutwardPointing_iff (by rw [disc_band]; exact norm_sidePoint i t) ν).1 hν
  have e : ((SolidTorus.angle (band i (z, t)) : Circle) : ℂ).re = (z : ℂ).re ∧
      ((SolidTorus.angle (band i (z, t)) : Circle) : ℂ).im = side i * (z : ℂ).im := by
    fin_cases i <;> simp [band, turn, side]
  rw [disc_band, e.1, e.2] at hN
  set u := derivEquiv (band i (z, t)) ν with hu
  have hvw : (fun j => derivEquiv (band i (z, t))
      (![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band i (z * Circle.exp s, t)) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band i (z, s)) t (1 : ℝ)] j)) =
      ![u, (2 + side i * scale t) • !₂[-(z : ℂ).im, side i * (z : ℂ).re, 0],
        scale t ^ 3 • !₂[-(side i * t) * (z : ℂ).re, -t * (z : ℂ).im, 1]] := by
    funext j
    fin_cases j
    exacts [hu.symm, derivEquiv_band_horizontal i z t, derivEquiv_band_vertical i z t]
  rw [hvw, SingularInstanton.det_basisFun_three]
  simp [sidePoint] at hN
  simp
  have hpos : 0 < (2 + side i * scale t) * scale t ^ 2 := by
    have h1 : scale t ≤ 1 := by
      rw [scale]; exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith))
    refine mul_pos ?_ (pow_pos (scale_pos t) 2)
    have := side_sq i
    nlinarith [scale_pos t, sq_nonneg (side i + 1)]
  refine lt_of_lt_of_eq (mul_pos hpos hN) ?_
  linear_combination
    (-((2 + side i * scale t) * scale t ^ 3 * t * u 2)) * re_sq_add_im_sq z -
      ((2 + side i * scale t) * scale t ^ 3 * (t * u 2 * (z : ℂ).re ^ 2 - (z : ℂ).im * u 1)) *
        side_sq i

/-- The solid torus with the longitudes over `(±1, 0)` as sutures. -/
def sutured : SuturedManifold orientation where
  numAnnuli := 2
  collar i := ⟨band i, contMDiff_band i⟩
  collar_isEmbedding := isEmbedding_band
  collar_subset i := by
    rintro _ ⟨q, rfl⟩
    rw [SolidTorus.boundary_eq]
    exact norm_sidePoint i q.2
  collar_disjoint i j hij := by
    show Disjoint (range (band i)) (range (band j))
    rw [disjoint_left]
    rintro _ ⟨q, rfl⟩ ⟨q', he⟩
    have := congrArg (fun p => (SolidTorus.disc p).val 0) he
    simp [disc_band, sidePoint] at this
    have h1 := scale_pos q.2
    have h2 := scale_pos q'.2
    fin_cases i <;> fin_cases j <;> simp_all [side] <;> linarith
  tori := ∅
  rPlus := strip 1
  rMinus := strip (-1)
  isClosed_tori := isClosed_empty
  isClosed_rPlus := isClosed_strip _
  isClosed_rMinus := isClosed_strip _
  disjoint_rPlus_rMinus := by
    rw [disjoint_left]
    rintro x ⟨-, h1⟩ ⟨-, h2⟩
    have : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
    linarith
  disjoint_tori := empty_disjoint _
  disjoint_tori_collar _ := empty_disjoint _
  tori_torus _ h := h.elim
  boundary_eq := by
    rw [SolidTorus.boundary_eq]
    ext x
    constructor
    · intro hx
      by_cases h : |(SolidTorus.disc x).val 1| < (Real.sqrt 2)⁻¹
      · obtain ⟨i, q, hq, rfl⟩ := exists_band_eq hx h.le
        refine Or.inr (mem_iUnion.2 ⟨i, q, ⟨hq.1.lt_of_ne fun e => ?_, hq.2.lt_of_ne fun e => ?_⟩, rfl⟩)
        · rw [disc_band, ← e, show sidePoint i (-1) 1 = -1 * scale (-1) from rfl, height_neg_one,
            abs_neg, abs_of_pos (by positivity)] at h
          exact lt_irrefl _ h
        · rw [disc_band, e, show sidePoint i 1 1 = 1 * scale 1 from rfl, height_one,
            abs_of_pos (by positivity)] at h
          exact lt_irrefl _ h
      · refine Or.inl (Or.inl ?_)
        rcases le_abs.1 (not_lt.1 h) with h' | h'
        exacts [Or.inl ⟨hx, by simpa using h'⟩, Or.inr ⟨hx, by simpa using h'⟩]
    · rintro (((h | h) | h) | h)
      exacts [h.1, h.1, h.elim, by
        obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 h
        exact norm_sidePoint i q.2]
  mem_rPlus_iff := band_mem_strip_one
  mem_rMinus_iff := band_mem_strip_neg
  positive := positive_band

/-! ### Fields -/

/-- Coordinates in the frame turned by `z`. -/
def turned (z : ℂ) (c : E3) : E3 :=
  !₂[z.re * c 0 - z.im * c 1, z.im * c 0 + z.re * c 1, c 2]

/-- The field whose image in the turned frame over `(z, w)` is `C w`. -/
def fieldOf (C : E2 → E3) (p : SolidTorus) : TangentSpace (𝓡∂ 3) p :=
  (derivEquiv p).symm (turned (SolidTorus.angle p : ℂ) (C (SolidTorus.disc p).val))

/-- The field is continuous when its coordinates are. -/
theorem continuous_fieldOf {C : E2 → E3} (hC : ContinuousOn C (Metric.closedBall 0 1)) :
    Continuous fun p => (⟨p, fieldOf C p⟩ : TangentBundle (𝓡∂ 3) SolidTorus) := by
  have h1 : Continuous fun p : SolidTorus => C (SolidTorus.disc p).val :=
    hC.comp_continuous contMDiff_discVal.continuous fun p => by
      simpa using (SolidTorus.disc p).norm_val_le
  have h2 : Continuous fun q : ℂ × E3 => turned q.1 q.2 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  exact (continuous_totalSpaceMk_symm_mvfderiv (contMDiff_immersion.of_le (by simp)) derivEquiv
    fun _ _ => rfl).comp (continuous_id.prodMk
      (h2.comp (contMDiff_angleCoe.continuous.prodMk h1)))

/-- The weight of the radial correction: one for `2 w₁² ≤ 1`, less beyond. -/
def weight (w : E2) : ℝ := 1 - expNegInvGlue (w 1 ^ 2 - 1 / 2)

/-- The weight is at most one. -/
theorem weight_le_one (w : E2) : weight w ≤ 1 :=
  sub_le_self _ (expNegInvGlue.nonneg _)

/-- The weight is non-negative. -/
theorem weight_nonneg (w : E2) : 0 ≤ weight w := by
  rw [weight, sub_nonneg]
  rcases le_or_gt (w 1 ^ 2 - 1 / 2) 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h]; norm_num
  · rw [expNegInvGlue, if_neg (not_le.2 h)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 h.le))

/-- The coordinates of the standard field: upwards, less a multiple of the position. -/
def upward (w : E2) : E3 := !₂[-(weight w * w 1 * w 0), 0, 1 - weight w * w 1 ^ 2]

/-- On the disc the standard coordinates point strictly upwards. -/
theorem upward_apply_two_pos {w : E2} (hw : ‖w‖ ≤ 1) : 0 < upward w 2 := by
  show 0 < 1 - weight w * w 1 ^ 2
  have h1 : w 1 ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (by simpa using (PiLp.norm_apply_le w 1).trans hw)
  rcases le_or_gt (w 1 ^ 2) (1 / 2) with h | h
  · nlinarith [weight_le_one w, weight_nonneg w]
  · have h2 : weight w < 1 := sub_lt_self _ (expNegInvGlue.pos_of_pos (sub_pos.2 h))
    nlinarith [weight_nonneg w]

/-- The field has no zero when its coordinates have none. -/
theorem fieldOf_ne_zero {C : E2 → E3} (hne : ∀ w, ‖w‖ ≤ 1 → C w ≠ 0) (p : SolidTorus) :
    fieldOf C p ≠ 0 := by
  intro h0
  refine hne _ (SolidTorus.disc p).norm_val_le ?_
  have h : turned (SolidTorus.angle p : ℂ) (C (SolidTorus.disc p).val) = 0 :=
    (derivEquiv p).symm.map_eq_zero_iff.1 h0
  have h' : ∀ i, turned (SolidTorus.angle p : ℂ) (C (SolidTorus.disc p).val) i = 0 := by
    intro i; rw [h]; rfl
  have hz := re_sq_add_im_sq (SolidTorus.angle p)
  have e0 := h' 0; have e1 := h' 1; have e2 := h' 2
  simp [turned] at e0 e1 e2
  ext i
  fin_cases i
  · simp; linear_combination (SolidTorus.angle p : ℂ).re * e0 +
      (SolidTorus.angle p : ℂ).im * e1 - C (SolidTorus.disc p).val 0 * hz
  · simp; linear_combination (SolidTorus.angle p : ℂ).re * e1 -
      (SolidTorus.angle p : ℂ).im * e0 - C (SolidTorus.disc p).val 1 * hz
  · simpa using e2

/-- With the standard coordinates on the boundary the field leaves through the upper strip, enters
through the lower one and runs up along the bands. -/
theorem fieldOf_boundary_values {C : E2 → E3} (hbd : ∀ w, ‖w‖ = 1 → C w = upward w)
    (p : SolidTorus) :
    (p ∈ sutured.rPlus \ sutured.annuli → IsOutwardPointing (𝓡∂ 3) p (fieldOf C p)) ∧
      (p ∈ sutured.rMinus \ sutured.annuli → IsOutwardPointing (𝓡∂ 3) p (-fieldOf C p)) ∧
      ∀ (i : Fin sutured.numAnnuli) (z : Circle) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 →
        sutured.collar i (z, t) = p → ∃ c : ℝ, 0 < c ∧ (show E3 from fieldOf C p) = c •
          (show E3 from
            mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => sutured.collar i (z, s)) t (1 : ℝ)) := by
  set w := (SolidTorus.disc p).val with hw
  set z := (SolidTorus.angle p : ℂ) with hz
  have hz1 : z.re ^ 2 + z.im ^ 2 = 1 := re_sq_add_im_sq (SolidTorus.angle p)
  have hout : ‖w‖ = 1 → (Real.sqrt 2)⁻¹ < |w 1| → 0 < w 0 * (z.re * turned z (C w) 0 +
      z.im * turned z (C w) 1) * w 1 + w 1 ^ 2 * turned z (C w) 2 := by
    intro hn hlt
    rw [hbd w hn]
    have hs : w 0 ^ 2 + w 1 ^ 2 = 1 := by
      have := hn
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
      simpa [Fin.sum_univ_two] using this
    have h2 : 1 / 2 < w 1 ^ 2 := by
      rw [← sq_abs]
      refine lt_of_eq_of_lt ?_ (pow_lt_pow_left₀ hlt (by positivity) two_ne_zero)
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hlt1 : weight w < 1 := sub_lt_self _ (expNegInvGlue.pos_of_pos (sub_pos.2 h2))
    simp [turned, upward]
    refine lt_of_lt_of_eq (mul_pos (show 0 < w 1 ^ 2 by linarith) (sub_pos.2 hlt1)) ?_
    linear_combination (weight w * w 1 ^ 2 * w 0 ^ 2) * hz1 + (weight w * w 1 ^ 2) * hs
  have happ : derivEquiv p (fieldOf C p) = turned z (C w) := (derivEquiv p).apply_symm_apply _
  have hA : ∀ i q, q.2 ∈ Icc (-1 : ℝ) 1 → band i q = p → p ∈ sutured.annuli :=
    fun i q hq e => mem_iUnion.2 ⟨i, q, hq, e⟩
  refine ⟨fun hp => ?_, fun hp => ?_, fun (i : Fin 2) ζ t ht (he : band i (ζ, t) = p) => ?_⟩
  · have hlt : (Real.sqrt 2)⁻¹ < w 1 := by
      rcases (show (Real.sqrt 2)⁻¹ ≤ w 1 by simpa using hp.1.2).lt_or_eq with h | h
      · exact h
      · obtain ⟨i, q, hq, e⟩ := exists_band_eq hp.1.1
          (by rw [← hw, ← h, abs_of_pos (by positivity)])
        exact absurd (hA i q hq e) hp.2
    rw [isOutwardPointing_iff hp.1.1, happ, ← hw, ← hz]
    have h0 : 0 < w 1 := lt_trans (by positivity) hlt
    have := hout hp.1.1 (hlt.trans_le (le_abs_self _))
    nlinarith
  · have hlt : w 1 < -(Real.sqrt 2)⁻¹ := by
      rcases (show (Real.sqrt 2)⁻¹ ≤ -w 1 by simpa using hp.1.2).lt_or_eq with h | h
      · linarith
      · obtain ⟨i, q, hq, e⟩ := exists_band_eq hp.1.1
          (by rw [← hw, show w 1 = -(Real.sqrt 2)⁻¹ by linarith, abs_neg,
            abs_of_pos (by positivity)])
        exact absurd (hA i q hq e) hp.2
    rw [isOutwardPointing_iff hp.1.1, show derivEquiv p (-fieldOf C p) = -turned z (C w) from
      (map_neg (derivEquiv p) _).trans (congrArg Neg.neg happ), ← hw, ← hz]
    have h0 : w 1 < 0 := by
      have : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
      linarith
    have := hout hp.1.1 (by rw [abs_of_neg h0]; linarith)
    simp only [PiLp.neg_apply]
    nlinarith
  · subst he
    refine ⟨(scale t)⁻¹, inv_pos.2 (scale_pos t), ?_⟩
    show fieldOf C (band i (ζ, t)) = (scale t)⁻¹ •
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band i (ζ, s)) t (1 : ℝ)
    refine (derivEquiv (band i (ζ, t))).injective (happ.trans
      (Eq.trans ?_ ((derivEquiv (band i (ζ, t))).map_smul _ _).symm))
    rw [derivEquiv_band_vertical]
    rw [hbd w (norm_sidePoint i t)]
    have hw' : w = sidePoint i t := rfl
    have hz' : z.re = (ζ : ℂ).re ∧ z.im = side i * (ζ : ℂ).im := by
      fin_cases i <;> simp [hz, band, turn, side]
    have hwt : weight w = 1 := by
      rw [weight, expNegInvGlue.zero_of_nonpos, sub_zero]
      rw [hw']
      simp [sidePoint, mul_pow]
      have := scale_sq t
      have : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      nlinarith [pow_pos (scale_pos t) 2]
    have hne' := (scale_pos t).ne'
    simp only [hw', sidePoint] at hwt
    ext j
    fin_cases j <;> simp [turned, upward, hwt, hz'.1, hz'.2, hw', sidePoint] <;> field_simp
    · rw [side_sq, one_mul]
    · linear_combination (-1 : ℝ) * scale_sq t


/-! ### Two fields that differ near the core -/

/-- The upward unit vector. -/
def upUnit : E3 := !₂[0, 0, 1]

/-- The map of the disc that wraps once round the sphere, the boundary going to the top. -/
def wrap (q : E2) : E3 :=
  !₂[2 * Real.sqrt (1 - ‖q‖ ^ 2) * q 0, 2 * Real.sqrt (1 - ‖q‖ ^ 2) * q 1, 2 * ‖q‖ ^ 2 - 1]

/-- The coordinates that are `φ` near the core and the standard ones on the boundary. -/
def withCore (φ : E2 → E3) (w : E2) : E3 :=
  if ‖w‖ ≤ 1 / 2 then φ ((2 : ℝ) • w) else (2 - 2 * ‖w‖) • upUnit + (2 * ‖w‖ - 1) • upward w

/-- The standard coordinates are continuous. -/
theorem continuous_upward : Continuous upward := by
  have h : ∀ i, Continuous fun w : E2 => w i := fun i =>
    (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).continuous
  have hw : Continuous weight :=
    continuous_const.sub (expNegInvGlue.contDiff (n := 0) |>.continuous.comp
      (((h 1).pow 2).sub continuous_const))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact ((hw.mul (h 1)).mul (h 0)).neg
  · exact continuous_const
  · exact continuous_const.sub (hw.mul ((h 1).pow 2))

/-- The wrapping map is continuous. -/
theorem continuous_wrap : Continuous wrap := by
  have h : ∀ i, Continuous fun w : E2 => w i := fun i =>
    (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).continuous
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (continuous_const.mul (continuous_const.sub (continuous_norm.pow 2)).sqrt).mul (h 0)
  · exact (continuous_const.mul (continuous_const.sub (continuous_norm.pow 2)).sqrt).mul (h 1)
  · exact (continuous_const.mul (continuous_norm.pow 2)).sub continuous_const

/-- On the circle the wrapping map is at the top. -/
theorem wrap_of_norm_eq_one {q : E2} (h : ‖q‖ = 1) : wrap q = upUnit := by
  ext i
  fin_cases i <;> simp [wrap, upUnit, h]
  norm_num

/-- The wrapping map has no zero on the disc. -/
theorem wrap_ne_zero (q : E2) : wrap q ≠ 0 := by
  intro h0
  have e : ∀ i, wrap q i = 0 := fun i => by rw [h0]; rfl
  have e0 := e 0; have e1 := e 1; have e2 := e 2
  simp [wrap] at e0 e1 e2
  have hs : 0 < Real.sqrt (1 - ‖q‖ ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hn : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have q0 : q 0 = 0 := e0.resolve_left hs.ne'
  have q1 : q 1 = 0 := e1.resolve_left hs.ne'
  rw [q0, q1] at hn
  linarith

/-- Coordinates with a core are continuous on the disc. -/
theorem continuousOn_withCore {φ : E2 → E3} (hφ : Continuous φ)
    (hb : ∀ q, ‖q‖ = 1 → φ q = upUnit) : ContinuousOn (withCore φ) (Metric.closedBall 0 1) := by
  refine Continuous.continuousOn (Continuous.if_le (hφ.comp (continuous_const_smul (2 : ℝ)))
    ?_ continuous_norm continuous_const fun w hw => ?_)
  · exact ((continuous_const.sub (continuous_const.mul continuous_norm)).smul continuous_const).add
      (((continuous_const.mul continuous_norm).sub continuous_const).smul continuous_upward)
  · rw [hb _ (by simp [norm_smul, hw]), hw]
    norm_num

/-- Coordinates with a core without zeros have none. -/
theorem withCore_ne_zero {φ : E2 → E3} (hφ : ∀ q, ‖q‖ ≤ 1 → φ q ≠ 0) (w : E2) (hw : ‖w‖ ≤ 1) :
    withCore φ w ≠ 0 := by
  by_cases h : ‖w‖ ≤ 1 / 2
  · rw [withCore, if_pos h]
    exact hφ _ (by rw [norm_smul, Real.norm_of_nonneg zero_le_two]; linarith)
  · rw [withCore, if_neg h]
    intro h0
    have := congrArg (fun a : E3 => a 2) h0
    simp [upUnit] at this
    have hp := upward_apply_two_pos hw
    nlinarith

/-- Coordinates with a core are the standard ones on the boundary. -/
theorem withCore_of_norm_eq_one {φ : E2 → E3} (w : E2) (hw : ‖w‖ = 1) :
    withCore φ w = upward w := by
  rw [withCore, if_neg (by rw [hw]; norm_num), hw]
  norm_num

/-- The field that points upwards near the core. -/
def plainField : ∀ p : SolidTorus, TangentSpace (𝓡∂ 3) p := fieldOf (withCore fun _ => upUnit)

/-- The field that wraps round the sphere of directions near the core. -/
def wrappedField : ∀ p : SolidTorus, TangentSpace (𝓡∂ 3) p := fieldOf (withCore wrap)

/-- The upward vector is not zero. -/
theorem upUnit_ne_zero : upUnit ≠ 0 := fun h => by
  simpa [upUnit] using congrArg (fun a : E3 => a 2) h

end Sutured.SolidTorusExample
