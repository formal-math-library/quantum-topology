import Canon.Other.Proofs.Lemmas.Skein.Torus.SpaceEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Disc
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Surface
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HolePair

/-!
# The bounding pair and the sides of the model

On the model surface, oriented as the boundary of the handlebody, the bands round the discs across
a hole are positive, so they are a bounding pair for either side of the hole. The two ends of the
rim are spots on the two sides off all these bands.

## Main results

* `Canon.JohnsonModel.isBoundingPair_discBand`, `Canon.JohnsonModel.isPairSide_discBand`
* `Canon.JohnsonModel.sideSpot_mem_iff`
-/

noncomputable section

open Real Set Filter Function Topology Module
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

open HandlebodyProfile RegularFunction SphereThree
open StandardSurface (Space sideBand holeSide rimPoint sign)

variable {g k : ℕ}

/-- The point of the wall of a chart over a parameter of the band. -/
def wallPoint (q : ℝ × ℝ) : Space :=
  !₂[1 / 2 * cos (2 * π * q.1), 1 / 2 * sin (2 * π * q.1), 2 * q.2]

lemma discBand_eq_turnedBand (s : Bool) : discBand g k s = StandardSurface.turnedBand g k s := by
  funext q
  simp [discBand, StandardSurface.turnedBand, sideBand]

/-- The velocity of the wall of a copy at the start of the band. -/
lemma fderiv_wallPoint (v : ℝ × ℝ) :
    fderiv ℝ wallPoint 0 v = !₂[0, π * v.1, 2 * v.2] := by
  have hd : HasFDerivAt wallPoint
      ((π • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
        ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) 0 := by
    rw [← hasFDerivWithinAt_univ]
    refine hasFDerivWithinAt_euclidean.2 fun i => ?_
    rw [hasFDerivWithinAt_univ]
    have hl : HasFDerivAt (fun q : ℝ × ℝ => 2 * π * q.1)
        ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := hasFDerivAt_fst.const_mul _
    fin_cases i
    · exact (hl.cos.const_mul (1 / 2)).congr_fderiv (by ext <;> simp)
    · exact (hl.sin.const_mul (1 / 2)).congr_fderiv (by ext <;> simp)
    · exact ((hasFDerivAt_snd (p := (0 : ℝ × ℝ))).const_mul (2 : ℝ)).congr_fderiv
        (by ext <;> simp)
  rw [hd.fderiv]
  ext i
  fin_cases i <;> simp

lemma contDiff_wallPoint : ContDiff ℝ ∞ wallPoint := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> simp [wallPoint] <;> fun_prop

/-- The bands round the discs across a hole are positive on the boundary of the handlebody. -/
theorem isOrientationPreserving_discBand (hk : k < g) (s : Bool) :
    IsOrientationPreserving Skein.Torus.planeManifoldOrientation (surface g).orientation
      (discBand g k s) := by
  set e := discBand g k s
  have he : IsAnnularBand (𝓡 2) e := by
    show IsAnnularBand (𝓡 2) (discBand g k s)
    rw [discBand_eq_turnedBand]
    exact StandardSurface.isAnnularBand_turnedBand hk s
  set D : Space → SphereThree := fun p => toSphereThree (discChart g k s p) with hD
  have h1 : ∀ y, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 e y := fun y =>
    (he.contMDiff.of_le (by simp)) y
  have hb : ∀ y, Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e y) := he.bijective_mfderiv
  refine fun y => PreservesOrientationAt.of_isPreconnected (x := 0) isPreconnected_univ
    (fun z _ => h1 z) (fun z _ => hb z) (mem_univ _) ?_ (mem_univ y)
  set w₀ := wallPoint 0
  have heq : param g ∘ e = D ∘ wallPoint :=
    funext fun q => congrArg toSphereThree (turn_incl_discBand hk s q.1 q.2)
  have hchart : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ D w₀ :=
    (isLocalDiffeomorphAt_discChart hk s w₀).comp _ _
      (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)
  set T : Space →L[ℝ] Space := differential (𝓡 3) (𝓡 3) D w₀
  set de : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e 0
  set dp := differential (𝓡 2) (𝓡 3) (param g) (e 0)
  have hpt : param g (e 0) = D w₀ := congrFun heq 0
  have hw : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) wallPoint (0 : ℝ × ℝ) :=
    contDiff_wallPoint.contMDiff.mdifferentiableAt (by simp)
  have hc : differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (D ∘ wallPoint) (0 : ℝ × ℝ) =
      T.comp (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) wallPoint (0 : ℝ × ℝ)) :=
    mfderiv_comp (x := (0 : ℝ × ℝ)) (hchart.contMDiffAt.mdifferentiableAt (by simp)) hw
  have hdiff : ∀ v, dp (de v) = T !₂[0, π * v.1, 2 * v.2] := fun v => by
    rw [← fderiv_wallPoint]
    have h := congrArg (fun f => differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f 0 v) heq
    rw [differential_comp ((contMDiff_param g).mdifferentiableAt (by simp))
        (he.contMDiff.mdifferentiableAt (by simp)),
      hc] at h
    simp only [ContinuousLinearMap.comp_apply] at h
    exact h.trans (by simp only [differential, mfderiv_eq_fderiv])
  -- the radial velocity points out of the handlebody
  have hv : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (level g) (param g (e 0))
      (T (EuclideanSpace.single 0 1)) := by
    rw [hpt]
    set L := differential (𝓡 3) 𝓘(ℝ, ℝ) (level g) (D w₀)
    have hF : HasFDerivAt (level g ∘ D) (L.comp T) w₀ := by
      have h := ((contMDiff_level g).mdifferentiableAt (x := D w₀)
        (by simp)).hasMFDerivAt.comp w₀
          (hchart.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
      exact hasMFDerivAt_iff_hasFDerivAt.1 h
    have htan : ∀ v : ℝ × ℝ, L (T !₂[0, π * v.1, 2 * v.2]) = 0 := fun v => by
      rw [← hdiff]
      have h : level g ∘ param g = fun _ => 0 := funext fun a =>
        (range_param g).subset (mem_range_self a)
      have h2 := congrArg (fun f => differential (𝓡 2) 𝓘(ℝ, ℝ) f (e 0) (de v)) h
      rw [differential_comp ((contMDiff_level g).mdifferentiableAt (by simp))
        ((contMDiff_param g).mdifferentiableAt (by simp))] at h2
      show differential (𝓡 3) 𝓘(ℝ, ℝ) (level g) (D w₀) (dp (de v)) = 0
      rw [← hpt]
      refine h2.trans ?_
      simp only [differential, mfderiv_const]
      rfl
    refine lt_of_le_of_ne ?_ fun h0 => ?_
    · have hz : level g (D w₀) = 0 :=
        (level_toSphereThree_eq_zero_iff g).2
          ((spaceLevel_discChart_eq_zero_iff hk s w₀).2 (by simp [w₀, wallPoint]))
      have hline := hF.comp_hasDerivAt_of_eq (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add
          w₀) (by simp)
      refine ge_of_tendsto
        ((hasDerivAt_iff_tendsto_slope.1 hline).mono_left (nhdsGT_le_nhdsNE 0)) ?_ |>.trans
          (le_of_eq (by simp))
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hpos : 0 < level g (D (w₀ + t • EuclideanSpace.single 0 1)) :=
        (level_toSphereThree_pos_iff g).2 <| not_le.1 fun h => by
          have := (spaceLevel_discChart_nonpos_iff hk s _).1 h
          simp [w₀, wallPoint] at this
          nlinarith
      simp only [slope_def_field, comp_apply, id_eq, sub_zero, zero_smul, add_zero, hz]
      positivity
    · refine differential_level_ne_zero g (e 0) (hpt ▸ ContinuousLinearMap.ext fun w => ?_)
      obtain ⟨u, rfl⟩ := (bijective_differential hchart (by simp)).2 w
      show L (T u) = 0
      rw [show u = u 0 • EuclideanSpace.single 0 1 + !₂[0, π * (u 1 / π), 2 * (u 2 / 2)] by
        ext i
        fin_cases i <;> simp [mul_div_cancel₀ _ pi_ne_zero, mul_div_cancel₀],
        map_add, map_add, map_smul, map_smul, ← h0, htan (u 1 / π, u 2 / 2)]
      simp
  -- the frame of the band followed by it is positive
  let J : (ℝ × ℝ) × ℝ →ₗ[ℝ] Space :=
    (LinearMap.snd ℝ (ℝ × ℝ) ℝ).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
      (π • (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ (ℝ × ℝ) ℝ)).smulRight
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
      ((2 : ℝ) • (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ (ℝ × ℝ) ℝ)).smulRight
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have hJ : PreservesOrientation J (prodOrientation Skein.Torus.planeOrientation realOrientation)
      (euclideanOrientation 3) :=
    Skein.Torus.preservesOrientation_of_det J (lt_of_lt_of_eq
      (mul_pos two_pos pi_pos) (by rw [Matrix.det_fin_three]; simp [J]; ring))
  have hL1 := outward g (e 0) (T (EuclideanSpace.single 0 1)) hv
  have hcomp : (dp.coprod (ContinuousLinearMap.toSpanSingleton ℝ
      (T (EuclideanSpace.single 0 1)))).toLinearMap ∘ₗ
      (de.toLinearMap.prodMap LinearMap.id) = T.toLinearMap ∘ₗ J := by
    refine LinearMap.ext fun p => ?_
    show dp (de p.1) + p.2 • T (EuclideanSpace.single 0 1) = T (J p)
    rw [hdiff, ← map_smul, ← map_add]
    refine congrArg T ?_
    ext i
    fin_cases i <;> simp [J]
  have hTo : PreservesOrientation T.toLinearMap (euclideanOrientation 3)
      ((ManifoldOrientation.sphere 3).orient (D w₀)) := by
    rw [show T = (differential (𝓡 3) (𝓡 3) toSphereThree (discChart g k s w₀)).comp
      (differential (𝓡 3) (𝓡 3) (discChart g k s) w₀) from
        differential_comp (contMDiff_toSphereThree.mdifferentiableAt (by simp))
          ((isLocalDiffeomorphAt_discChart hk s w₀).contMDiffAt.mdifferentiableAt (by simp))]
    exact (isOrientationPreserving_discChart hk s w₀).comp (preservesOrientationAt_toSphereThree _)
  have hprod : PreservesOrientation (de.toLinearMap.prodMap LinearMap.id)
      (prodOrientation Skein.Torus.planeOrientation realOrientation)
      (prodOrientation ((surface g).orientation.orient (e 0)) realOrientation) := by
    refine hL1.of_comp_left ?_
    rw [hcomp]
    exact hJ.comp (hpt ▸ hTo)
  refine (preservesOrientation_or_neg (hb 0) _ _).resolve_right fun hn => ?_
  have h := hn.prodMap (preservesOrientation_id realOrientation)
  rw [prodOrientation_neg_left] at h
  exact hprod.not_neg h

/-- The bands round the discs across a hole are a bounding pair of the model for either side. -/
theorem isBoundingPair_discBand (hk : k < g) (τ : Bool) :
    IsBoundingPair (surface g).orientation (∅ : Set (Surface g)) (if τ then g - 1 - k else k)
      (discBand g k (!τ)) (discBand g k τ) := by
  rw [discBand_eq_turnedBand, discBand_eq_turnedBand]
  exact StandardSurface.isBoundingPair_holeSide hk τ fun s =>
    discBand_eq_turnedBand (g := g) (k := k) s ▸ isOrientationPreserving_discBand hk s

/-- A side of a hole is a side of the pair. -/
theorem isPairSide_discBand (hk : k < g) (τ : Bool) :
    IsPairSide (if τ then g - 1 - k else k) (discBand g k (!τ)) (discBand g k τ)
      (holeSide g k τ) := by
  rw [discBand_eq_turnedBand, discBand_eq_turnedBand]
  exact StandardSurface.isPairSide_holeSide hk τ

/-- The end of the rim beyond the highest hole, for `true`, or below the lowest. -/
def sideSpot (g : ℕ) (τ : Bool) : Surface g := rimPoint g true (sign τ * (3 * (g : ℝ) + 2))

lemma incl_sideSpot (τ : Bool) :
    incl (sideSpot g τ) = !₂[sign τ * (3 * (g : ℝ) + 2), 0, 0] := by
  have h := StandardSurface.sq_end_le (g := g) τ
  rw [sideSpot, rimPoint, StandardSurface.incl_lift true (StandardSurface.inRegion_rim h)]
  have hr : StandardSurface.rim g (sign τ * (3 * (g : ℝ) + 2)) = 0 := by
    simp [StandardSurface.rim, mul_pow]
  have hp : factor g none !₂[sign τ * (3 * (g : ℝ) + 2), 0, 0] = 0 := by simp [factor, mul_pow]
  simp [hr, StandardSurface.profile_eq_zero hp]

/-- An end of the rim is on its own side of every hole. -/
theorem sideSpot_mem_iff (hk : k < g) (τ σ : Bool) : sideSpot g σ ∈ holeSide g k τ ↔ σ = τ := by
  obtain ⟨h1, h2⟩ := StandardSurface.holeAbscissa_lt (g := g) hk
  show 0 ≤ sign τ * (incl (sideSpot g σ) 0 - _) ↔ _
  rw [incl_sideSpot]
  cases τ <;> cases σ <;> simp [StandardSurface.sign] <;> linarith

/-- An end of the rim is on no band across a hole. -/
theorem sideSpot_notMem_range (hk : k < g) (σ s : Bool) :
    sideSpot g σ ∉ range (discBand g k s) := by
  rintro ⟨q, hq⟩
  have h := (StandardSurface.arcBand_coord hk s (-q.1, -sign s * q.2)).2
  rw [show StandardSurface.arcBand g k s (-q.1, -sign s * q.2) = sideSpot g σ from hq,
    incl_sideSpot] at h
  simp at h

end Canon.JohnsonModel

end
