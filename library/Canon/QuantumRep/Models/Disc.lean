/-
The closed unit disc as a surface with boundary: a collar of its boundary circle, the band over
a collar circle, and an embedding of the thickened disc into `ℝ³`.
-/
import Canon.Lemmas.QuantumRep.Plane
import Canon.Lemmas.QuantumRep.Thickened
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.OuterCylinder
import Canon.QuantumRep.Colour
import Canon.QuantumRep.OperatorSpace
import Canon.Manifold.Models.ClosedBallRoundCircle
import Canon.Manifold.Models.ClosedBallOrientation

/-!
# The closed unit disc and its boundary circle

The closed unit disc `Manifold.ClosedBall 2` is a compact surface whose boundary is one circle.
This file provides what is needed to compute with framed links in its thickening near the
boundary.

## Main definitions

* `QuantumRep.discCollar`: the collar `(z, t) ↦ (1 - t / 2) z` of the boundary circle, for
  `t ∈ [0, 1]`; it is extended to all `t` by clamping `t` to `[0, 1]`.
* `QuantumRep.discHalfCurve`: the circle of radius `1 / 2`, parametrised with period `1`.

## Main results

* `QuantumRep.continuous_discCollar`, `QuantumRep.injOn_discCollar`: the collar is continuous,
  and injective on `Circle × [0, 1]`.
* `QuantumRep.image_discCollar_zero`, `QuantumRep.image_discCollar_one`: its circle at level `0`
  is the boundary of the disc, its circle at level `1` the circle of radius `1 / 2`.
* `QuantumRep.val_image_mk_preimage_boundary_disc`: the boundary of the disc is connected, so
  each of its connected components is the whole boundary.
* `QuantumRep.exists_framedLink_disc_halfCircle`: the thickened disc contains the framed link
  over the circle of radius `1 / 2` with its vertical framing.
* `QuantumRep.exists_embedding_thickened_disc`: the thickened disc, with any orientation of the
  disc, has a smooth injective orientation-preserving map into `ℝ³`;
  `QuantumRep.exists_embedding_thickened_disc_eq_comp`: the map can be taken to be the restriction
  of a continuous injective map of the thickened plane.
* `QuantumRep.peripheralValue_ne_zero_of_pow_four_of_odd`: when `A ^ 4 = -1`, the peripheral
  value of an odd colour is not zero.
* `QuantumRep.exists_embedding_thickened_disc_solidCylinder`: with such a map, the band over the
  inner circle of every collar of the boundary circle is the side of a solid cylinder of `ℝ³`
  that misses any given framed link with no point above the collar.
-/

open Set Function Module
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

open Manifold (ClosedBall)

/-! ### The collar of the boundary circle -/

/-- The radius of the circle at level `t` of the collar: `1 - t / 2` for `t ∈ [0, 1]`, with `t`
clamped to this interval otherwise. -/
def discCollarRadius (t : ℝ) : ℝ :=
  1 - max 0 (min t 1) / 2

/-- For `t ∈ [0, 1]` the radius of the circle at level `t` of the collar is `1 - t / 2`. -/
theorem discCollarRadius_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    discCollarRadius t = 1 - t / 2 := by
  unfold discCollarRadius
  rw [min_eq_left ht.2, max_eq_right ht.1]

/-- The radii of the circles of the collar lie in `[1 / 2, 1]`. -/
theorem discCollarRadius_mem (t : ℝ) : discCollarRadius t ∈ Icc (1 / 2 : ℝ) 1 := by
  unfold discCollarRadius
  have h0 : (0 : ℝ) ≤ max 0 (min t 1) := le_max_left _ _
  have h1 : max 0 (min t 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
  constructor <;> linarith

/-- The circles of the collar lie in the closed unit disc. -/
theorem abs_discCollarRadius_le (t : ℝ) : |discCollarRadius t| ≤ 1 := by
  have h := discCollarRadius_mem t
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- The radius of the circle at level `t` of the collar is continuous in `t`. -/
theorem continuous_discCollarRadius : Continuous discCollarRadius :=
  continuous_const.sub ((continuous_const.max (continuous_id.min continuous_const)).div_const 2)

/-- The collar of the boundary circle of the closed unit disc: the point `(z, t)` of the
cylinder `Circle × [0, 1]` goes to the point `(1 - t / 2) z` of the disc. -/
def discCollar (p : Circle × ℝ) : ClosedBall 2 :=
  ClosedBall.roundCircle (discCollarRadius p.2) (abs_discCollarRadius_le p.2) p.1

/-- The point of the collar over `(z, t)` is the point `z` of the unit circle scaled by the
radius of the level `t`. -/
theorem val_discCollar (p : Circle × ℝ) :
    (discCollar p).val = discCollarRadius p.2 • ClosedBall.planeEquiv (p.1 : ℂ) :=
  rfl

/-- The point of the collar over `(z, t)` lies on the circle whose radius is that of the level
`t`. -/
theorem norm_val_discCollar (p : Circle × ℝ) : ‖(discCollar p).val‖ = discCollarRadius p.2 := by
  rw [discCollar, ClosedBall.norm_val_roundCircle, abs_of_nonneg]
  linarith [(discCollarRadius_mem p.2).1]

/-- The collar is continuous. -/
theorem continuous_discCollar : Continuous discCollar := by
  have h : Continuous fun p : Circle × ℝ =>
      discCollarRadius p.2 • ClosedBall.planeEquiv (p.1 : ℂ) :=
    (continuous_discCollarRadius.comp continuous_snd).smul
      (ClosedBall.planeEquiv.continuous.comp (continuous_subtype_val.comp continuous_fst))
  exact ClosedBall.isEmbedding_val.continuous_iff.2 h

/-- The collar is injective on the cylinder `Circle × [0, 1]`. -/
theorem injOn_discCollar : InjOn discCollar (univ ×ˢ Icc (0 : ℝ) 1) := by
  rintro ⟨z, t⟩ ⟨-, ht⟩ ⟨z', t'⟩ ⟨-, ht'⟩ h
  have hn : discCollarRadius t = discCollarRadius t' := by
    rw [← norm_val_discCollar (z, t), ← norm_val_discCollar (z', t'), h]
  have htt : t = t' := by
    rw [discCollarRadius_of_mem ht, discCollarRadius_of_mem ht'] at hn
    linarith
  subst htt
  have hv := congrArg ClosedBall.val h
  rw [val_discCollar, val_discCollar] at hv
  have hr : discCollarRadius t ≠ 0 := by
    linarith [(discCollarRadius_mem t).1]
  have hz : (z : ℂ) = (z' : ℂ) := ClosedBall.planeEquiv.injective (smul_right_injective _ hr hv)
  rw [Subtype.ext hz]

/-- The circle at level `0` of the collar is the boundary of the disc. -/
theorem image_discCollar_zero :
    discCollar '' (univ ×ˢ {(0 : ℝ)}) = (𝓡∂ 2).boundary (ClosedBall 2) := by
  rw [ClosedBall.boundary_eq]
  ext x
  constructor
  · rintro ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    have ht0 : t = 0 := ht
    subst ht0
    change ‖(discCollar (z, 0)).val‖ = 1
    rw [norm_val_discCollar, discCollarRadius_of_mem ⟨le_rfl, zero_le_one⟩]
    norm_num
  · intro hx
    obtain ⟨z, rfl⟩ := ClosedBall.exists_roundCircle_one_eq x hx
    refine ⟨(z, 0), ⟨mem_univ _, rfl⟩, ClosedBall.ext ?_⟩
    rw [val_discCollar, ClosedBall.val_roundCircle,
      discCollarRadius_of_mem ⟨le_rfl, zero_le_one⟩]
    norm_num

/-- The circle at level `1` of the collar is the circle of radius `1 / 2`. -/
theorem image_discCollar_one :
    discCollar '' (univ ×ˢ {(1 : ℝ)}) = {x : ClosedBall 2 | ‖x.val‖ = 1 / 2} := by
  ext x
  constructor
  · rintro ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    have ht1 : t = 1 := ht
    subst ht1
    change ‖(discCollar (z, 1)).val‖ = 1 / 2
    rw [norm_val_discCollar, discCollarRadius_of_mem ⟨zero_le_one, le_rfl⟩]
    norm_num
  · intro hx
    have hx' : ‖x.val‖ = 1 / 2 := hx
    have hz : ‖ClosedBall.planeEquiv.symm ((2 : ℝ) • x.val)‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, norm_smul, hx']
      norm_num
    refine ⟨(⟨_, mem_sphere_zero_iff_norm.2 hz⟩, 1), ⟨mem_univ _, rfl⟩, ClosedBall.ext ?_⟩
    rw [val_discCollar, discCollarRadius_of_mem ⟨zero_le_one, le_rfl⟩]
    change (1 - 1 / 2 : ℝ) •
      ClosedBall.planeEquiv (ClosedBall.planeEquiv.symm ((2 : ℝ) • x.val)) = _
    rw [LinearIsometryEquiv.apply_symm_apply, smul_smul]
    norm_num

/-- The boundary of the closed unit disc is connected: each of its connected components is the
whole boundary. -/
theorem val_image_mk_preimage_boundary_disc
    (b : ConnectedComponents ((𝓡∂ 2).boundary (ClosedBall 2))) :
    Subtype.val '' (ConnectedComponents.mk ⁻¹' {b}) = (𝓡∂ 2).boundary (ClosedBall 2) := by
  have hpre : IsPreconnected ((𝓡∂ 2).boundary (ClosedBall 2)) := by
    rw [← image_discCollar_zero]
    exact ((isPreconnected_univ (α := Circle)).prod isPreconnected_singleton).image _
      continuous_discCollar.continuousOn
  have : PreconnectedSpace ((𝓡∂ 2).boundary (ClosedBall 2)) :=
    isPreconnected_iff_preconnectedSpace.1 hpre
  have huniv : ConnectedComponents.mk ⁻¹' {b} =
      (univ : Set ((𝓡∂ 2).boundary (ClosedBall 2))) := by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_univ, iff_true]
    rw [ConnectedComponents.coe_eq_coe, PreconnectedSpace.connectedComponent_eq_univ,
      PreconnectedSpace.connectedComponent_eq_univ]
  rw [huniv, image_univ, Subtype.range_coe]

/-! ### The band over the circle of radius one half -/

/-- The unit circle scaled by `1 / 2` is a curve on the circle of radius `1 / 2`. -/
theorem norm_scaleMap_half_curve (t : ℝ) :
    ‖ClosedBall.scaleMap (1 / 2) (Skein.CircleBand.curve t)‖ = 1 / 2 := by
  rw [ClosedBall.scaleMap_apply, norm_smul, LinearIsometryEquiv.norm_map,
    Skein.CircleBand.norm_curve]
  norm_num

/-- The circle of radius `1 / 2` in the closed unit disc, as a curve of period `1`. -/
def discHalfCurve (t : ℝ) : ClosedBall 2 :=
  ClosedBall.mk (ClosedBall.scaleMap (1 / 2) (Skein.CircleBand.curve t))
    ((norm_scaleMap_half_curve t).le.trans (by norm_num))

/-- The circle of radius `1 / 2` of the closed disc is the unit circle scaled by `1 / 2`. -/
theorem val_discHalfCurve (t : ℝ) :
    (discHalfCurve t).val = ClosedBall.scaleMap (1 / 2) (Skein.CircleBand.curve t) :=
  rfl

/-- The unit circle scaled by `1 / 2` is a smooth curve of the plane. -/
theorem contMDiff_scaleMap_half_curve :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun t : ℝ => ClosedBall.scaleMap (1 / 2) (Skein.CircleBand.curve t)) :=
  (ClosedBall.scaleMap (1 / 2)).contDiff.contMDiff.comp
    (contMDiff_iff_contDiff.2 Skein.CircleBand.contDiff_curve)

/-- The circle of radius `1 / 2` is a smooth curve of the disc. -/
theorem contMDiff_discHalfCurve : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ discHalfCurve :=
  ClosedBall.contMDiff_mk (m := ⊤) contMDiff_scaleMap_half_curve
    fun t => (norm_scaleMap_half_curve t).le.trans (by norm_num)

/-- The circle of radius `1 / 2` is an immersed curve. -/
theorem mfderiv_discHalfCurve_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) discHalfCurve t ≠ 0 := by
  intro h0
  have hval : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ClosedBall.val : ClosedBall 2 → EuclideanSpace ℝ (Fin 2)) (discHalfCurve t) :=
    (ClosedBall.contMDiff_val _).mdifferentiableAt (by simp)
  have hx : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) discHalfCurve t :=
    (contMDiff_discHalfCurve t).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) Skein.CircleBand.curve t :=
    ((contMDiff_iff_contDiff.2 Skein.CircleBand.contDiff_curve) t).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ClosedBall.scaleMap (1 / 2)) (Skein.CircleBand.curve t) :=
    (ClosedBall.scaleMap (1 / 2)).mdifferentiableAt
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ClosedBall.val ∘ discHalfCurve) t =
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ClosedBall.val (discHalfCurve t)).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) discHalfCurve t) :=
    mfderiv_comp t hval hx
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ClosedBall.scaleMap (1 / 2) ∘ Skein.CircleBand.curve) t =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ClosedBall.scaleMap (1 / 2))
        (Skein.CircleBand.curve t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) Skein.CircleBand.curve t) :=
    mfderiv_comp t hL hc
  have h3 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ClosedBall.scaleMap (1 / 2))
      (Skein.CircleBand.curve t) = ClosedBall.scaleMap (1 / 2) :=
    (ClosedBall.scaleMap (1 / 2)).mfderiv_eq
  have h4 : (ClosedBall.val ∘ discHalfCurve) =
      (ClosedBall.scaleMap (1 / 2) ∘ Skein.CircleBand.curve) := rfl
  apply Skein.CircleBand.mfderiv_curve_ne_zero t
  refine ContinuousLinearMap.ext fun v => ?_
  have h5 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ClosedBall.val ∘ discHalfCurve) t) v =
      0 := by
    rw [h1, h0, ContinuousLinearMap.comp_zero]
    rfl
  rw [h4, h2, h3] at h5
  exact ClosedBall.injective_scaleMap (by norm_num) (h5.trans (map_zero _).symm)

/-- The points of the circle of radius `1 / 2` are the values of its parametrisation. -/
theorem range_discHalfCurve : range discHalfCurve = {x : ClosedBall 2 | ‖x.val‖ = 1 / 2} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact norm_scaleMap_half_curve t
  · intro hx
    have hx' : ‖x.val‖ = 1 / 2 := hx
    have hz : ClosedBall.planeEquiv.symm ((2 : ℝ) • x.val) ∈ {z : ℂ | ‖z‖ = 1} := by
      change ‖ClosedBall.planeEquiv.symm ((2 : ℝ) • x.val)‖ = 1
      rw [LinearIsometryEquiv.norm_map, norm_smul, hx']
      norm_num
    rw [← Skein.CircleBand.range_curve] at hz
    obtain ⟨t, ht⟩ := hz
    refine ⟨t, ClosedBall.ext ?_⟩
    rw [val_discHalfCurve, ClosedBall.scaleMap_apply, ht, LinearIsometryEquiv.apply_symm_apply,
      smul_smul]
    norm_num

/-- The thickening of the closed unit disc carries the framed link over the circle of radius
`1 / 2` at height `0` with its vertical framing: the cylinder of heights `[-1, 1]` over this
circle. -/
theorem exists_framedLink_disc_halfCircle :
    ∃ K : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set (ClosedBall 2)) × ℝ),
      Prod.map Subtype.val id '' (K : Set (punctured (∅ : Set (ClosedBall 2)) × ℝ)) =
        {x : ClosedBall 2 | ‖x.val‖ = 1 / 2} ×ˢ Icc (-1 : ℝ) 1 := by
  have hmem : ∀ t : ℝ, discHalfCurve t ∈ punctured (∅ : Set (ClosedBall 2)) := fun t => by
    simp [mem_punctured]
  let γ : ℝ → punctured (∅ : Set (ClosedBall 2)) := fun t => ⟨discHalfCurve t, hmem t⟩
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ :=
    (ContMDiff.subtypeVal_comp_iff (punctured (∅ : Set (ClosedBall 2))) γ).1
      contMDiff_discHalfCurve
  have hb : Skein.IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => Skein.verticalBand γ (fun _ => 0) 1 := by
    refine Skein.isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => γ) (m := fun _ => 0)
      (r := fun _ => 1) (fun _ => one_pos) (fun _ => hγ)
      (fun _ t => Subtype.ext (ClosedBall.ext ?_)) (fun _ t h0 => ?_) (fun _ t t' h => ?_)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ t => ?_)
    · change (discHalfCurve (t + 1)).val = (discHalfCurve t).val
      rw [val_discHalfCurve, val_discHalfCurve, Skein.CircleBand.periodic_curve t]
    · apply mfderiv_discHalfCurve_ne_zero t
      have h1 : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2)
          (Subtype.val : punctured (∅ : Set (ClosedBall 2)) → ClosedBall 2) (γ t) :=
        (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
      have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t := hγ.mdifferentiableAt (by simp)
      have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) discHalfCurve t =
          (mfderiv (𝓡∂ 2) (𝓡∂ 2)
            (Subtype.val : punctured (∅ : Set (ClosedBall 2)) → ClosedBall 2) (γ t)).comp
            (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t) := mfderiv_comp t h1 h2
      rw [h3, h0]
      exact ContinuousLinearMap.comp_zero _
    · have hv : (discHalfCurve t).val = (discHalfCurve t').val :=
        congrArg (fun x : punctured (∅ : Set (ClosedBall 2)) => (x : ClosedBall 2).val) h
      rw [val_discHalfCurve, val_discHalfCurve] at hv
      exact Skein.CircleBand.curve_eq_imp (ClosedBall.injective_scaleMap (by norm_num) hv)
    · refine (Skein.isInteriorPoint_opens_iff (γ t)).2
        ((ClosedBall.isInteriorPoint_iff _).2 ?_)
      change ‖(discHalfCurve t).val‖ < 1
      rw [val_discHalfCurve, norm_scaleMap_half_curve]
      norm_num
  refine ⟨⟨Skein.bandSet fun _ : Fin 1 => Skein.verticalBand γ (fun _ => 0) 1, 1, _, hb, rfl⟩, ?_⟩
  change Prod.map Subtype.val id ''
    Skein.bandSet (fun _ : Fin 1 => Skein.verticalBand γ (fun _ => 0) 1) = _
  rw [Skein.bandSet_verticalBand_const_const (fun _ : Fin 1 => γ) 0 one_pos, iUnion_const,
    prodMap_image_prod, image_id]
  have hr : Subtype.val '' range γ = {x : ClosedBall 2 | ‖x.val‖ = 1 / 2} := by
    rw [← range_comp]
    exact range_discHalfCurve
  rw [hr]
  norm_num

/-! ### The thickened disc in `ℝ³` -/

/-- The thickening of the closed unit disc, with any orientation of the disc and the standard
orientation of the line, has a smooth injective orientation-preserving map into `ℝ³` which is
the restriction of a continuous injective map `g` of the thickened plane. -/
theorem exists_embedding_thickened_disc_eq_comp
    (o : Manifold.Orientation (𝓡∂ 2) (ClosedBall 2)) :
    ∃ g : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3), Continuous g ∧ Injective g ∧
      ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (g ∘ Prod.map (ClosedBall.val : ClosedBall 2 → EuclideanSpace ℝ (Fin 2)) (id : ℝ → ℝ)) ∧
      (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3)
        (g ∘ Prod.map (ClosedBall.val : ClosedBall 2 → EuclideanSpace ℝ (Fin 2)) (id : ℝ → ℝ)) := by
  obtain ⟨j, hj, hinj, ho⟩ := exists_embedding_thickened_plane
    (V := EuclideanSpace ℝ (Fin 2)) (by simp) (Manifold.Orientation.euclidean 2)
  have hι : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (ClosedBall.val : ClosedBall 2 → EuclideanSpace ℝ (Fin 2)) (id : ℝ → ℝ)) :=
    ClosedBall.contMDiff_val.prodMap contMDiff_id
  have hιo : ((ClosedBall.orientation 2).prod Manifold3.realLine).Preserves
      ((Manifold.Orientation.euclidean 2).prod Manifold3.realLine)
      (Prod.map (ClosedBall.val : ClosedBall 2 → EuclideanSpace ℝ (Fin 2)) (id : ℝ → ℝ)) :=
    Manifold.Orientation.Preserves.prodMap ClosedBall.preserves_val
      (Manifold.Orientation.Preserves.id Manifold3.realLine)
      ((ClosedBall.contMDiff_val (n := 2)).mdifferentiable (by simp)) mdifferentiable_id
  have hJ := hj.comp hι
  have hJo : ((ClosedBall.orientation 2).prod Manifold3.realLine).Preserves
      (Manifold.Orientation.euclidean 3)
      (j ∘ Prod.map (ClosedBall.val : ClosedBall 2 → EuclideanSpace ℝ (Fin 2)) (id : ℝ → ℝ)) :=
    fun q => (ho _).comp (hιo q) ((hj _).mdifferentiableAt (by simp))
      ((hι q).mdifferentiableAt (by simp))
  have hbij : ∀ q : ClosedBall 2 × ℝ, Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      (j ∘ Prod.map (ClosedBall.val : ClosedBall 2 → EuclideanSpace ℝ (Fin 2)) (id : ℝ → ℝ))
      q) := fun q => by
    obtain ⟨T, hT, -⟩ := hJo q
    have hfun : ⇑(mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        (j ∘ Prod.map (ClosedBall.val : ClosedBall 2 → EuclideanSpace ℝ (Fin 2)) (id : ℝ → ℝ))
        q) = ⇑T := funext fun v => (hT v).symm
    rw [hfun]
    exact T.bijective
  rcases preserves_or_preserves_neg (o.prod Manifold3.realLine) hJ hbij with h | h
  · exact ⟨j, hj.continuous, hinj, hJ, h⟩
  · have hneg : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun v : EuclideanSpace ℝ (Fin 3) => -v) :=
      contDiff_neg.contMDiff
    have hpres : (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3)
        ((fun v : EuclideanSpace ℝ (Fin 3) => -v) ∘
          (j ∘ Prod.map (ClosedBall.val : ClosedBall 2 → EuclideanSpace ℝ (Fin 2)) (id : ℝ → ℝ))) :=
      fun x => Manifold.Orientation.PreservesAt.comp (preserves_neg_euclidean_three _) (h x)
        (hneg.mdifferentiableAt (by simp)) (hJ.mdifferentiableAt (by simp))
    exact ⟨(fun v : EuclideanSpace ℝ (Fin 3) => -v) ∘ j, continuous_neg.comp hj.continuous,
      neg_injective.comp hinj, hneg.comp hJ, hpres⟩

/-- The thickening of the closed unit disc, with any orientation of the disc and the standard
orientation of the line, has a smooth injective orientation-preserving map into `ℝ³`. -/
theorem exists_embedding_thickened_disc (o : Manifold.Orientation (𝓡∂ 2) (ClosedBall 2)) :
    ∃ j : ClosedBall 2 × ℝ → EuclideanSpace ℝ (Fin 3),
      ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j ∧ Injective j ∧
        (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3) j := by
  obtain ⟨g, -, hg, hj, ho⟩ := exists_embedding_thickened_disc_eq_comp o
  exact ⟨_, hj, hg.comp (ClosedBall.isEmbedding_val.injective.prodMap injective_id), ho⟩

/-! ### Odd colours at the level two -/

/-- At a parameter with `A ^ 4 = -1` the peripheral value of an odd colour is not zero: it is
`2` or `-2`. -/
theorem peripheralValue_ne_zero_of_pow_four_of_odd {A : ℂ} (hA : A ^ 4 = -1) {k : ℕ}
    (hk : Odd k) : peripheralValue A k ≠ 0 := by
  obtain ⟨m, rfl⟩ := hk
  have hAinv : A⁻¹ ^ 4 = -1 := by
    rw [inv_pow, hA]
    norm_num
  rw [peripheralValue, show 2 * (2 * m + 1) + 2 = 4 * (m + 1) by ring, pow_mul, pow_mul, hA,
    hAinv, ← two_mul, neg_ne_zero]
  exact mul_ne_zero two_ne_zero (pow_ne_zero _ (by norm_num))

/-! ### Solid cylinders around the bands along the boundary -/

/-- **The thickened disc in `ℝ³`, with solid cylinders around the bands along its boundary.**
For every orientation of the closed unit disc and every set `P` of marked points, the
thickening of the disc has a smooth injective orientation-preserving map `j` into `ℝ³` with the
following property.  Let `e` be a closed collar of the boundary circle and `L` a framed link of
the thickened punctured disc with no point above the collar.  Then there is a solid cylinder in
`ℝ³`, the image of `D × [-1, 1]` under a continuous injective map `Ψ`, which misses the image of
`L` and whose side is the image of the band of height `[-1, 1]` over the inner circle
`e (·, 1)` of the collar.  Its discs leave the thickened disc through the collar, pass around
it and close above the link (`Skein.outerCylinder`).  This is the hypothesis of
`QuantumRep.OperatorSpace.mk_empty_ne_zero_of_pow_twelve_of_solidCylinder`. -/
theorem exists_embedding_thickened_disc_solidCylinder
    (o : Manifold.Orientation (𝓡∂ 2) (ClosedBall 2)) (P : Set (ClosedBall 2)) :
    ∃ j : ClosedBall 2 × ℝ → EuclideanSpace ℝ (Fin 3),
      ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j ∧ Injective j ∧
        (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3) j ∧
        ∀ (L : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (punctured P × ℝ))
          (e : Circle × ℝ → ClosedBall 2)
          (b : ConnectedComponents ((𝓡∂ 2).boundary (ClosedBall 2))),
          ContinuousOn e (univ ×ˢ Icc 0 1) → InjOn e (univ ×ˢ Icc 0 1) →
          e '' (univ ×ˢ {0}) = Subtype.val '' (ConnectedComponents.mk ⁻¹' {b}) →
          Disjoint (shadow L) ((e '' (univ ×ˢ Icc 0 1)) ×ˢ univ) →
          ∃ Ψ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn Ψ Skein.solidCylinder ∧
            InjOn Ψ Skein.solidCylinder ∧ Disjoint (Ψ '' Skein.solidCylinder) (j '' shadow L) ∧
            Ψ '' (Metric.sphere 0 1 ×ˢ Icc (-1) 1) =
              j '' ((e '' (univ ×ˢ {1})) ×ˢ Icc (-1) 1) := by
  obtain ⟨g, hg, hginj, hj, ho⟩ := exists_embedding_thickened_disc_eq_comp o
  refine ⟨_, hj, hginj.comp (ClosedBall.isEmbedding_val.injective.prodMap injective_id), ho,
    fun L e b hec hei he0 hL => ?_⟩
  -- a height above the link
  obtain ⟨H, hH, hHL⟩ : ∃ H : ℝ, 1 < H ∧ ∀ p ∈ shadow L, p.2 < H := by
    have hcomp : IsCompact (Prod.snd '' shadow L) :=
      ((L.isCompact_coe.image (continuous_subtype_val.prodMap continuous_id)).image
        continuous_snd)
    obtain ⟨M, hM⟩ := hcomp.bddAbove
    refine ⟨max M 1 + 1, by linarith [le_max_right M 1], fun p hp => ?_⟩
    have := hM ⟨p, hp, rfl⟩
    linarith [le_max_left M 1]
  -- the collar, seen in the plane
  set ε : Circle × ℝ → EuclideanSpace ℝ (Fin 2) := fun q => (e q).val with hε
  have hεc : ContinuousOn ε (univ ×ˢ Icc (0 : ℝ) 1) :=
    ClosedBall.continuous_val.comp_continuousOn hec
  have hεi : InjOn ε (univ ×ˢ Icc (0 : ℝ) 1) := fun q hq q' hq' h =>
    hei hq hq' (ClosedBall.ext h)
  have hεn : ∀ u s, s ∈ Icc (0 : ℝ) 1 → ‖ε (u, s)‖ ≤ 1 := fun u s _ =>
    ClosedBall.norm_val_le _
  have hεb : ∀ u, ‖ε (u, 0)‖ = 1 := by
    intro u
    have hmem : e (u, 0) ∈ (𝓡∂ 2).boundary (ClosedBall 2) := by
      rw [← val_image_mk_preimage_boundary_disc b, ← he0]
      exact ⟨(u, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    rw [ClosedBall.boundary_eq] at hmem
    exact hmem
  refine ⟨g ∘ Skein.outerCylinder ε H,
    hg.comp_continuousOn (Skein.continuousOn_outerCylinder hεc hεn H),
    hginj.comp_injOn (Skein.injOn_outerCylinder hεi hεn hεb hH), ?_, ?_⟩
  · rw [image_comp, image_comp g]
    refine (disjoint_image_iff hginj).2 (disjoint_left.2 ?_)
    rintro _ ⟨p, hp, rfl⟩ ⟨⟨y, τ⟩, hy, hyp⟩
    have h1 : y.val = (Skein.outerCylinder ε H p).1 := congrArg Prod.fst hyp
    have h2 : τ = (Skein.outerCylinder ε H p).2 := congrArg Prod.snd hyp
    rcases Skein.outerCylinder_mem_or ε hεb H hp with ⟨u, s, hs, h3⟩ | h3 | h3
    · have hye : y = e (u, s) := ClosedBall.ext (h1.trans h3)
      exact disjoint_left.1 hL hy ⟨⟨(u, s), ⟨mem_univ _, hs⟩, hye.symm⟩, mem_univ _⟩
    · rw [← h1] at h3
      linarith [ClosedBall.norm_val_le y]
    · rw [← h2] at h3
      linarith [hHL _ hy]
  · rw [image_comp, image_comp g]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      refine ⟨(e (Jordan.dir z, 1), t), ⟨⟨(Jordan.dir z, 1), ⟨mem_univ _, rfl⟩, rfl⟩, ht⟩, ?_⟩
      rw [Skein.outerCylinder_of_norm_eq_one ε H (mem_sphere_zero_iff_norm.1 hz)]
      rfl
    · rintro ⟨⟨y, t⟩, ⟨⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩, ht⟩, rfl⟩
      have hs1 : s = 1 := hs
      subst hs1
      have hu : Jordan.dir (u : ℂ) = u := by
        apply Circle.ext
        rw [Jordan.coe_dir (Circle.coe_ne_zero u), Circle.norm_coe]
        simp
      refine ⟨((u : ℂ), t), ⟨mem_sphere_zero_iff_norm.2 (Circle.norm_coe u), ht⟩, ?_⟩
      rw [Skein.outerCylinder_of_norm_eq_one ε H (Circle.norm_coe u), hu]
      rfl

end QuantumRep
