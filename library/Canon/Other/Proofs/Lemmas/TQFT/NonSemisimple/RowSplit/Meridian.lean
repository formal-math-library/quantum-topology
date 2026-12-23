import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Transfer
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.IdentityCylinder
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PointMeridianNear
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RowSplit.Slab
import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension

/-!
# Meridians round the lines of a straight slab

In the middle level of a straight slab the meridian of a point of the second row is homotopic, off
the graph, to a meridian of the strand of the graph on the line over the point, run forwards if the
end there points up and backwards if it points down. So the class gives it the degree of the colour
with that sign.

## Main results

* `Canon.RowSplit.IsSlab.weightDegree_meridian`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.RowSplit

open Skein.RibbonLevel (lineFraming)
open SegmentMeridian (planeLine planeLine_apply circleVector circleVector_ne_zero)
open SphereCurves (sphere₂)
open SpherePlane (axisPoint)

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane of space with its second coordinate times a sign. -/
private def signedPlane (c : ℝ) : E3 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[z 0, c * z 1]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun a p => by ext i; fin_cases i <;> simp [mul_left_comm] }

private lemma signedPlane_apply (c : ℝ) (z : E3) : signedPlane c z = !₂[z 0, c * z 1] := rfl

private lemma det_signed (c : ℝ) :
    LinearMap.det (planeLine.toLinearMap ∘ₗ
      ((signedPlane c).prod (c • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ))).toLinearMap) =
      c * c := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, signedPlane_apply, planeLine_apply]

/-- The derivative of the values is injective on tangent vectors of the interval. -/
lemma injective_differential_val (p : Icc (0 : ℝ) 1) :
    Injective (differential (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) p) :=
  (isOrientationPreserving_intervalVal p).bijective.1

variable {r : ℕ} [r.AtLeastTwo]

/-- The velocity of a vertical arc points along the interval with speed one. -/
lemma exists_velocity_verticalGraph (S : DecoratedSurface r) (i : Fin S.numPoints) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ w : E1, (S.verticalGraph.velocity (Sum.inr i) u : E2 × E1) = (0, w) ∧
      (differential (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (segmentHeight (S.sign i) u) w
        : ℝ) = if S.sign i then -1 else 1 := by
  have hU : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) u :=
    (uniqueDiffOn_Icc one_pos u hu).uniqueMDiffWithinAt
  have hh := (DecoratedSurface.contMDiffOn_segmentHeight (S.sign i) u hu).mdifferentiableWithinAt
    (by simp)
  refine ⟨mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (segmentHeight (S.sign i)) (Icc 0 1) u (1 : ℝ), ?_, ?_⟩
  · show mfderivWithin 𝓘(ℝ) (collarModel 2)
      (fun t ↦ ((S.point i).proj, segmentHeight (S.sign i) t)) (Icc 0 1) u (1 : ℝ) = _
    rw [mfderivWithin_prodMk (f := fun _ : ℝ ↦ (S.point i).proj) mdifferentiableWithinAt_const
      hh hU, mfderivWithin_const]
    rfl
  · have hc := mfderiv_comp_mfderivWithin u
      (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero) hh hU
    rw [mfderivWithin_congr (f₁ := Subtype.val ∘ segmentHeight (S.sign i))
      (f := fun t : ℝ ↦ if S.sign i then 1 - t else t)
      (fun t ht ↦ coe_segmentHeight _ ht) (coe_segmentHeight _ hu)] at hc
    refine (DFunLike.congr_fun hc (1 : ℝ)).symm.trans ?_
    rw [mfderivWithin_eq_fderivWithin]
    show fderivWithin ℝ (fun t : ℝ ↦ if S.sign i then 1 - t else t) (Icc 0 1) u (1 : ℝ) = _
    cases S.sign i <;> simp only [if_true, Bool.false_eq_true, if_false] <;>
      rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc one_pos u hu) (by fun_prop)] <;>
      simp [fderiv_eq_smul_deriv]

namespace IsSlab

variable {R R' : SphereRow r} {s t : List (TangleEnd (UnrolledWeightModule r))}
  {M : DecoratedCobordism R.sphere R.sphere}
  {ψ : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ R.sphere.identityCylinder.Carrier}
  {χ : EuclideanSpace ℝ (Fin 3) → UnitSphere 2 × Icc (0 : ℝ) 1}
  {d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t}
  {c δ μ : ℝ} {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ} {y : Fin R'.ends.length → ℝ}
  {P : Skein.SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}

variable (h : IsSlab R R' M ψ χ d c δ μ x x' y P)
include h

omit h in
lemma point_proj_injective : Injective fun i => (R'.point i).proj :=
  SpherePlane.axisPoint_injective.comp R'.strictMono_place.injective

/-- Upwards the chart of the variation moves a point of a line only in time. -/
lemma differential_chart_up (j : Fin R'.ends.length) {u : ℝ} (hu : u ∈ Icc (-μ) μ) (q : ℝ) :
    differential (𝓡 3) (collarModel 2) (chart ψ χ) !₂[y j, u, 0] (q • EuclideanSpace.single 1 1) =
      q • differential (collarModel 2) (collarModel 2) (back ψ) (χ !₂[y j, u, 0])
        (show E2 × E1 from
          (0, differential 𝓘(ℝ) (𝓡∂ 1) (clock (lineTime c (y j))) u (1 : ℝ))) := by
  rw [chart, differential_comp (contMDiff_back.mdifferentiableAt (by simp))
    ((h.smooth _).mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    map_smul, map_smul, h.differential_up j hu]

/-- A vertical arc over a point of the row runs, where it passes the slab, along a strand of the
colour of the point in the same direction. -/
lemma exists_strand_over_arc (i : Fin R'.ends.length) {u a : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (-μ) μ)
    (hseg : χ !₂[y i, a, 0] = ((R'.point i).proj, segmentHeight (!(R'.ends.get i).2) u)) :
    ∃ (e' : M.graph.Strand) (u' : ℝ), u' ∈ M.graph.domain e' ∧
      M.graph.curve e' u' = back ψ ((R'.point i).proj, segmentHeight (!(R'.ends.get i).2) u) ∧
      M.graph.strandColour e' = (R'.ends.get i).1 ∧
      ∃ q : ℝ, 0 < q ∧
        (differential (collarModel 2) (collarModel 2) (back ψ)
          ((R'.point i).proj, segmentHeight (!(R'.ends.get i).2) u)
          (R'.sphere.verticalGraph.velocity (Sum.inr i) u) : E2 × E1) =
          q • M.graph.velocity e' u' := by
  obtain ⟨e', u', hu', he'⟩ := h.exists_strand i ha
  obtain ⟨m, q, hq, hm, hcol, -, hvel⟩ := h.strand_data hu'
    (by simpa using (h.abs_lt i).le) (by simp) (by simpa using ha) he'
  obtain rfl : i = m := R'.strictMono_place.injective <| by
    rw [h.place_eq, h.place_eq, show y i = y m by simpa using congrArg (fun w : E3 => w 0) hm]
  refine ⟨e', u', hu', he'.trans (congrArg (back ψ) hseg), hcol, ?_⟩
  obtain ⟨w, hw, hwv⟩ := exists_velocity_verticalGraph R'.sphere i hu
  have hd : 0 < deriv (lineTime c (y i)) a :=
    deriv_lineTime_pos c (y i) (by linarith [ha.2, h.mu_lt])
  refine ⟨(deriv (lineTime c (y i)) a * q)⁻¹, inv_pos.2 (mul_pos hd hq), ?_⟩
  have hsnd : segmentHeight (!(R'.ends.get i).2) u = clock (lineTime c (y i)) a :=
    (congrArg Prod.snd hseg).symm.trans (h.snd_line (h.abs_lt i).le (h.abs_le_of_mem ha).le)
  rw [hvel, h.differential_chart_up i ha, hseg, ← map_smul, ← map_smul, hw]
  refine congrArg _ (Prod.ext ?_ ?_)
  · show (0 : E2) = _ • _ • (0 : E2)
    rw [smul_zero, smul_zero]
  · refine injective_differential_val _ (hwv.trans ?_)
    show _ = differential (𝓡∂ 1) 𝓘(ℝ) Subtype.val (segmentHeight (!(R'.ends.get i).2) u)
      ((deriv (lineTime c (y i)) a * q)⁻¹ • (bif (R'.ends.get i).2 then q else -q) •
        differential 𝓘(ℝ) (𝓡∂ 1) (clock (lineTime c (y i))) a (1 : ℝ))
    rw [map_smul, map_smul, hsnd,
      val_differential_clock (lineTime_mem c _) (contDiff_lineTime c _)]
    show (if (!(R'.ends.get i).2) = true then (-1 : ℝ) else 1) = _
    cases (R'.ends.get i).2 <;> simp <;> field_simp

/-- Round the middle of a line all times near the level are in the slab. -/
lemma exists_nhds_slab (i : Fin R'.ends.length) :
    ∃ U ∈ 𝓝 (R'.point i).proj, ∃ ε > 0,
      (∀ Y ∈ U, |(levelHeight Y : ℝ) - levelHeight (R'.point i).proj| < ε) ∧
      (∀ τ : ℝ, |τ - levelHeight (R'.point i).proj| < ε → τ ∈ Ioo (0 : ℝ) 1) ∧
      ∀ Y ∈ U, ∀ p : Icc (0 : ℝ) 1, |(p : ℝ) - levelHeight (R'.point i).proj| < ε →
        ∃ z : E3, |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Ioo (-μ) μ ∧ χ z = (Y, p) := by
  set S : Set E3 := {z | |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Ioo (-μ) μ}
  have hp : ∀ k : Fin 3, Continuous fun z : E3 => z k := fun k =>
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).continuous
  have hS : IsOpen S := (isOpen_lt (hp 0).abs continuous_const).inter
    ((isOpen_lt (hp 2).abs continuous_const).inter (isOpen_Ioo.preimage (hp 1)))
  have h0 : χ '' S ∈ 𝓝 ((R'.point i).proj, levelHeight (R'.point i).proj) :=
    (h.isOpenEmbedding.isOpenMap S hS).mem_nhds ⟨!₂[y i, 0, 0],
      ⟨by simpa using h.abs_lt i, by simp, by simpa using h.mu_pos⟩, by
        rw [h.chart_middle (h.abs_lt i).le, ← h.place_eq i]; rfl⟩
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 h0
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨ht0, ht1⟩ := coe_levelHeight_mem (R'.point i).proj
  set t₀ := (levelHeight (R'.point i).proj : ℝ)
  set η := min ε (min t₀ (1 - t₀)) with hη
  have hη0 : 0 < η := lt_min hε (lt_min ht0 (by linarith))
  have hηε : η ≤ ε := min_le_left _ _
  have hηt : η ≤ t₀ ∧ η ≤ 1 - t₀ :=
    ⟨(min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨U ∩ {Y | |(levelHeight Y : ℝ) - t₀| < η}, Filter.inter_mem hU ?_, η, hη0,
    fun Y hY => hY.2, fun τ hτ => ?_, fun Y hY p hp => ?_⟩
  · refine (isOpen_lt ((continuous_subtype_val.comp contMDiff_levelHeight.continuous).sub
      continuous_const).abs continuous_const).mem_nhds ?_
    show |t₀ - t₀| < η
    simpa using hη0
  · obtain ⟨h1, h2⟩ := _root_.abs_lt.1 hτ
    constructor <;> linarith [hηt.1, hηt.2]
  · obtain ⟨z, hz, hze⟩ := hUV (mk_mem_prod hY.1 (hεV (show p ∈ Metric.ball _ ε by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]; exact hp.trans_le hηε)))
    exact ⟨z, hz.1, hz.2.1, hz.2.2, hze⟩

/-- The value of the class on a meridian of a point of the row in the middle level has the degree
of the colour, with the sign of the end. -/
theorem weightDegree_meridian (i : Fin R'.ends.length)
    (j : C(↥R'.pointSetᶜ, M.Complement))
    (hj : ∀ p, (j p : M.Carrier) = back ψ ((p : UnitSphere 2), levelHeight p))
    (γ : C(Circle, ↥R'.pointSetᶜ))
    (hγ : IsPointMeridian sphere₂ R'.pointSet (R'.point i).proj γ) :
    UnrolledWeightModule.weightDegree
      (if (R'.ends.get i).2 then
        RelativeCohomologyOne.toHomologyHom M.omega (loopHomologyClass (j.comp γ))
      else -RelativeCohomologyOne.toHomologyHom M.omega (loopHomologyClass (j.comp γ)))
      (R'.ends.get i).1 := by
  obtain ⟨U, hU, ε, hε, hUε, hεI, hbox⟩ := h.exists_nhds_slab i
  obtain ⟨φ, hφ, hφi, hφo, hφP, hφ0, hφU, γ', hγ', hcl⟩ := hγ.exists_near hU
  rw [show loopHomologyClass (j.comp γ) = loopHomologyClass (j.comp γ') by
    rw [← singularHomologyMap_loopHomologyClass, ← singularHomologyMap_loopHomologyClass, hcl]]
  -- the sign and the time
  set t₀ := (levelHeight (R'.point i).proj : ℝ) with ht₀
  set σ : ℝ := if (R'.ends.get i).2 then 1 else -1 with hσ
  have hσσ : σ * σ = 1 := by rw [hσ]; split_ifs <;> norm_num
  let κ : ℝ → ℝ := fun v => t₀ + ε / 2 * Real.arctan v
  have hκ : ∀ v, |κ v - t₀| < ε := fun v => by
    have h1 := Real.neg_pi_div_two_lt_arctan v
    have h2 := Real.arctan_lt_pi_div_two v
    have h3 := Real.pi_le_four
    rw [_root_.abs_lt]
    constructor <;> simp only [κ] <;> nlinarith
  have hκs : ContDiff ℝ ∞ κ := contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)
  have hκI : ∀ v, κ v ∈ Ioo (0 : ℝ) 1 := fun v => hεI _ (hκ v)
  have hκI' : ∀ v, κ v ∈ Icc (0 : ℝ) 1 := fun v => Ioo_subset_Icc_self (hκI v)
  have hκd : ∀ v, 0 < deriv κ v := fun v => by
    rw [(((Real.hasDerivAt_arctan v).const_mul (ε / 2)).const_add t₀).deriv]
    positivity
  have hκm : StrictMono κ := strictMono_of_deriv_pos hκd
  -- the chart about the strand
  set L := signedPlane σ
  set l : E3 →L[ℝ] ℝ := σ • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)
  have hl : ∀ z : E3, l z = σ * z 2 := fun z => rfl
  have hφs : ContMDiff (𝓡 2) (𝓡 2) ∞ φ := IsLocalDiffeomorph.contMDiff hφ
  have hdet : 0 < LinearMap.det (planeLine.toLinearMap ∘ₗ (L.prod l).toLinearMap) := by
    rw [det_signed, hσσ]
    exact one_pos
  set χ₀ : E3 → UnitSphere 2 × Icc (0 : ℝ) 1 := boxMap φ (clock κ) L l
  have hχl : IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ χ₀ :=
    isLocalDiffeomorph_boxMap (X := sphere₂) hφs hφo (contMDiff_clock hκI' hκs)
      (fun v => preservesOrientationAt_clock hκI' hκs (hκd v)) (isInteriorPoint_clock hκI) hdet
  have hχo : IsOrientationPreserving (standardOrientation 3) sphere₂.cylinderOrientation χ₀ :=
    preservesOrientationAt_boxMap (X := sphere₂) hφs hφo (contMDiff_clock hκI' hκs)
      (fun v => preservesOrientationAt_clock hκI' hκs (hκd v)) hdet
  have hχi : Injective χ₀ := fun a b e => by
    have h1 := hφi (congrArg Prod.fst e)
    have h2 := congrArg (fun q : UnitSphere 2 × Icc (0 : ℝ) 1 => (q.2 : ℝ)) e
    simp only [χ₀, boxMap, coe_clock hκI'] at h2
    have h3 := hκm.injective h2
    have hσ0 : σ ≠ 0 := fun e0 => by simp [e0] at hσσ
    rw [signedPlane_apply, signedPlane_apply] at h1
    ext m
    fin_cases m
    · simpa using congrArg (fun v : E2 => v 0) h1
    · exact mul_left_cancel₀ hσ0 (by simpa using congrArg (fun v : E2 => v 1) h1)
    · exact mul_left_cancel₀ hσ0 h3
  have hmem : ∀ Y ∈ U, ∀ p : Icc (0 : ℝ) 1, |(p : ℝ) - t₀| < ε →
      (back ψ (Y, p) ∈ M.graph.image ↔ Y ∈ R'.pointSet) := fun Y hY p hp => by
    obtain ⟨z, h0, h2, h1, hz⟩ := hbox Y hY p hp
    have := h.chart_mem_image_iff h0.le h2.le (Ioo_subset_Icc_self h1)
    rwa [chart, comp_apply, hz] at this
  have himg : ∀ z, (back ψ ∘ χ₀) z ∈ M.graph.image ↔ z 0 = 0 ∧ z 1 = 0 := fun z => by
    refine (hmem _ (hφU ⟨L z, rfl⟩) (clock κ (l z)) (by rw [coe_clock hκI']; exact hκ _)).trans ?_
    rw [hφP, signedPlane_apply]
    refine ⟨fun e => ⟨by simpa using congrArg (fun v : E2 => v 0) e, ?_⟩, fun ⟨e0, e1⟩ => by
      ext m; fin_cases m <;> simp [e0, e1]⟩
    have e1 : σ * z 1 = 0 := by simpa using congrArg (fun v : E2 => v 1) e
    exact (mul_eq_zero.1 e1).resolve_left fun e0 => by simp [e0] at hσσ
  -- the vertical arc over the point
  let fb : R'.sphere.Tube → M.Carrier := back ψ
  let G := R'.sphere.verticalGraph.map (J := collarModel 2) (f := fb)
    (contMDiff_back (ψ := ψ)) (back_injective (ψ := ψ))
    (fun p => (bijective_differential_back (ψ := ψ) p).1)
  let e₀ : G.Strand := Sum.inr (show Fin G.numEdges from i)
  let a : ℝ → ℝ := fun z => if (R'.ends.get i).2 then κ (σ * z) else 1 - κ (σ * z)
  have haI : ∀ z, a z ∈ Icc (0 : ℝ) 1 := fun z => by
    have := hκI (σ * z)
    simp only [a]
    split_ifs <;> constructor <;> linarith [this.1, this.2]
  have ham : StrictMono a := fun p q hpq => by
    simp only [a, hσ]
    cases (R'.ends.get i).2
    · have := hκm (show -1 * q < -1 * p by linarith)
      simpa using this
    · simpa using hκm hpq
  have hac : Continuous a := by
    have hcont := hκs.continuous.comp
      (continuous_const.mul continuous_id (M := ℝ) (f := fun _ => σ))
    simp only [a]
    split_ifs
    · exact hcont
    · exact continuous_const.sub hcont
  have hseg : ∀ z, segmentHeight (!(R'.ends.get i).2) (a z) = clock κ (σ * z) := fun z => by
    simp only [a]; cases (R'.ends.get i).2 <;> simp [segmentHeight, clock]
  -- the loop at the height of the point
  let low : ∀ β : C(Circle, ↥R'.pointSetᶜ), (∀ w, (β w : UnitSphere 2) ∈ U) →
      C(Circle, M.Complement) := fun β hβ => ⟨fun w => ⟨back ψ ((β w : UnitSphere 2),
        levelHeight (R'.point i).proj), fun hm => (β w).2 ((hmem _ (hβ w) _ (by
          simpa [ht₀] using hε)).1 hm)⟩,
    (contMDiff_back.continuous.comp ((continuous_subtype_val.comp β.continuous).prodMk
      continuous_const)).subtype_mk _⟩
  have hlow : ∀ β hβ, loopHomologyClass (low β hβ) = loopHomologyClass (j.comp β) :=
    fun β hβ => by
    have hsI : ∀ q : unitInterval × Circle,
        |((1 - (q.1 : ℝ)) * t₀ + q.1 * levelHeight (β q.2 : UnitSphere 2)) - t₀| < ε := fun q => by
      rw [show (1 - (q.1 : ℝ)) * t₀ + q.1 * levelHeight (β q.2 : UnitSphere 2) - t₀ =
        q.1 * ((levelHeight (β q.2 : UnitSphere 2) : ℝ) - t₀) by ring, abs_mul,
        abs_of_nonneg q.1.2.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) q.1.2.2).trans_lt (hUε _ (hβ q.2))
    refine loopHomologyClass_eq_of_homotopic
      ⟨⟨⟨fun q => ⟨back ψ ((β q.2 : UnitSphere 2),
        ⟨_, Ioo_subset_Icc_self (hεI _ (hsI q))⟩), fun hm =>
          (β q.2).2 ((hmem _ (hβ q.2) _ (hsI q)).1 hm)⟩, ?_⟩, fun w => ?_, fun w => ?_⟩⟩
    · have hb : Continuous fun q : unitInterval × Circle => (β q.2 : UnitSphere 2) :=
        continuous_subtype_val.comp (β.continuous.comp continuous_snd)
      refine (contMDiff_back.continuous.comp (hb.prodMk (Continuous.subtype_mk ?_ _))).subtype_mk _
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        continuous_const).add ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (contMDiff_levelHeight.continuous.comp hb)))
    · exact Subtype.ext (congrArg (back ψ) (Prod.ext rfl (Subtype.ext (by simp [ht₀]))))
    · refine Subtype.ext (Eq.trans ?_ (hj (β w)).symm)
      exact congrArg (back ψ) (Prod.ext rfl (Subtype.ext (by simp)))
  have hmer : ∀ β : C(Circle, ↥R'.pointSetᶜ), ∀ hβU, (∀ w, (β w : UnitSphere 2) =
        φ (L !₂[(w : ℂ).re, (w : ℂ).im, 0])) →
      IsMeridianLoop M.bordism.orientation M.graph.image (G.curve e₀) (range a) (low β hβU) := by
    intro β hβU hβ
    refine ⟨back ψ ∘ χ₀, fun z => (hχl z).comp (K := collarModel 2) (P := M.Carrier)
        (isLocalDiffeomorph_back _), back_injective.comp hχi,
      h.isOrientationPreserving_back.comp hχo
        (contMDiff_back.mdifferentiable (by simp)) (hχl.contMDiff.mdifferentiable (by simp)),
      himg, ⟨a, ham, hac, fun z => ⟨mem_range_self z, ?_⟩⟩, fun w => ?_⟩
    · show back ψ (χ₀ !₂[0, 0, z]) =
        back ψ ((R'.point i).proj, segmentHeight (!(R'.ends.get i).2) (a z))
      refine congrArg (back ψ) (Prod.ext ?_ ?_)
      · show φ (L !₂[0, 0, z]) = (R'.point i).proj
        rw [← hφ0, signedPlane_apply]
        congr 1
        ext m
        fin_cases m <;> simp
      · show clock κ (l !₂[0, 0, z]) = segmentHeight (!(R'.ends.get i).2) (a z)
        rw [hseg, hl]
        simp
    · show back ψ _ = back ψ _
      rw [hβ]
      refine congrArg (back ψ) (Prod.ext rfl (Subtype.ext ?_))
      show t₀ = (clock κ (l _) : ℝ)
      rw [coe_clock hκI', hl]
      simp [κ]
  have hcover : ∀ u ∈ range a, ∃ (e' : M.graph.Strand) (u' : ℝ), u' ∈ M.graph.domain e' ∧
      M.graph.curve e' u' = G.curve e₀ u ∧ M.graph.strandColour e' = G.strandColour e₀ ∧
      ∃ q : ℝ, 0 < q ∧ (G.velocity e₀ u : E2 × E1) = q • M.graph.velocity e' u' := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨v, h0, h2, h1, hv⟩ := hbox _ (mem_of_mem_nhds hU) (clock κ (σ * z))
      (by rw [coe_clock hκI']; exact hκ _)
    obtain ⟨m, hm⟩ := h.mem_lines h0.le h2.le (Ioo_subset_Icc_self h1)
      ((h.chart_mem_image_iff h0.le h2.le (Ioo_subset_Icc_self h1)).2 (by
        rw [hv]; exact ⟨i, rfl⟩))
    obtain rfl : i = m := point_proj_injective <|
      (congrArg Prod.fst hv).symm.trans
        ((congrArg (fun p => (χ p).1) hm).trans (h.fst_chart_line m (Ioo_subset_Icc_self h1)))
    rw [hm, ← hseg] at hv
    obtain ⟨e', u', hu', hcur, hcol, q, hq, hvel⟩ :=
      h.exists_strand_over_arc i (haI z) (Ioo_subset_Icc_self h1) hv
    refine ⟨e', u', hu', hcur, hcol, q, hq, Eq.trans ?_ hvel⟩
    exact EmbeddedRibbonGraph.velocity_map _ _ _ _ (Sum.inr _) (haI z)
  have key : ∀ β : C(Circle, ↥R'.pointSetᶜ), (∀ w, (β w : UnitSphere 2) =
        φ (L !₂[(w : ℂ).re, (w : ℂ).im, 0])) →
      UnrolledWeightModule.weightDegree
        (RelativeCohomologyOne.toHomologyHom M.omega (loopHomologyClass (j.comp β)))
        (R'.ends.get i).1 := fun β hβ => by
    have hβU : ∀ w, (β w : UnitSphere 2) ∈ U := fun w => by rw [hβ]; exact hφU ⟨_, rfl⟩
    obtain ⟨e', hcol, hm⟩ := (hmer β hβU hβ).exists_strand_covering (T := M.graph)
      (show range a ⊆ G.domain e₀ from range_subset_iff.2 haI) hcover
    have := M.omega_meridian e' _ hm
    rwa [hcol, hlow β hβU] at this
  by_cases hb : (R'.ends.get i).2
  · rw [if_pos hb]
    refine key γ' fun w => ?_
    rw [hγ', signedPlane_apply, hσ, if_pos hb]
    congr 1
    ext m
    fin_cases m <;> simp [circleVector]
  · rw [if_neg hb]
    have := key (γ'.comp ⟨fun w => w⁻¹, continuous_inv⟩) fun w => by
      rw [ContinuousMap.comp_apply, hγ', signedPlane_apply, hσ, if_neg hb]
      congr 1
      ext m
      fin_cases m <;> simp [circleVector]
    rwa [← ContinuousMap.comp_assoc, loopHomologyClass_inv, map_neg] at this

end IsSlab

end Canon.RowSplit

end
