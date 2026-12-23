import Canon.Other.Proofs.Lemmas.Manifold.Surface.OpenPart
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandImage
import Canon.Other.Proofs.Lemmas.Skein.Torus.BraidTwist
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.BandSign
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandlePush
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandleTorus
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.PushBand
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.RangeCurve
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Puncture

/-!
# The band of the loop round the first hole

The twist round the first hole followed by the inverse twist across it on the positive side
carries the band through the base point across the hole to a band through it along the conjugate
of the loop round the hole by the loop across it. Off the base point one of its push-offs has the
skein class of the circle round the hole, and the other that of the image of this circle under the
pair of twists across: the curves across and round the hole cross once, so two twists along them
exchange their classes.

Its image under the inverse pair of twists across goes along the loop round the hole.

## Main definitions

* `Canon.StandardSurface.upperBand`: the band;
* `Canon.StandardSurface.roundBand`: its image under the inverse pair.

## Main results

* `Canon.StandardSurface.isAnnularBand_upperBand`, `Canon.StandardSurface.upperBand_zero`,
  `Canon.StandardSurface.isOrientationPreserving_upperBand`;
* `Canon.StandardSurface.loopClass_upperBand`: the class of its core;
* `Canon.StandardSurface.mk_flatLift_upperBand_one`,
  `Canon.StandardSurface.mk_flatLift_upperBand_neg_one`: the classes of its push-offs;
* `Canon.StandardSurface.loopClass_roundBand`, `Canon.StandardSurface.mk_flatLift_roundBand_one`,
  `Canon.StandardSurface.mk_flatLift_roundBand_neg_one`: the same for the image.
-/

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff
open Path.Homotopic.Quotient (mk)

namespace Canon

namespace StandardSurface

open HandlebodyProfile RegularFunction QuantumRep
open Skein.Torus (planeOrientation planeManifoldOrientation)

variable {g : ℕ}

/-- The twist round the first hole followed by the inverse twist across it on the positive
side. -/
def bandCarrier (hg : 0 < g) : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g :=
  (twist g zero_lt_one hg 1).trans (arcTwist g true hg (-1))

/-- The carrier fixes the base point. -/
theorem bandCarrier_base (hg : 0 < g) : bandCarrier hg (base g) = base g := by
  simp [bandCarrier, twist_base, arcTwist_base]

/-- The carrier is the identity near the base point. -/
theorem bandCarrier_eventuallyEq_id (hg : 0 < g) : ⇑(bandCarrier hg) =ᶠ[𝓝 (base g)] id := by
  filter_upwards [twist_eventuallyEq_id zero_lt_one hg 1,
    arcTwist_eventuallyEq_id (s := true) hg (-1)] with p h₁ h₂
  simp only [bandCarrier, Diffeomorph.coe_trans, comp_apply, h₁, id_eq] at h₂ ⊢
  exact h₂

/-- The band of the loop round the first hole: the band across it, turned and carried. -/
def upperBand (hg : 0 < g) (q : ℝ × ℝ) : Surface g := bandCarrier hg (pushBand g (-q))

/-- The band is an annular band. -/
theorem isAnnularBand_upperBand (hg : 0 < g) : IsAnnularBand (𝓡 2) (upperBand hg) :=
  (isAnnularBand_pushBand hg).comp_neg.comp_diffeomorphism
    (φ := (bandCarrier hg).toHomeomorph)
    ⟨(bandCarrier hg).contMDiff, (bandCarrier hg).symm.contMDiff⟩

/-- The band goes through the base point. -/
theorem upperBand_zero (hg : 0 < g) : upperBand hg (0, 0) = base g := by
  simp [upperBand, pushBand_zero hg, bandCarrier_base]

/-- The band is positively oriented. -/
theorem isOrientationPreserving_upperBand (hg : 0 < g) :
    IsOrientationPreserving planeManifoldOrientation (StandardCollar.orientation g)
      (upperBand hg) := by
  have hd := contDiff_neg (𝕜 := ℝ) (F := ℝ × ℝ) (n := ∞)
  refine (isOrientationPreserving_of_eventuallyEq_id _ _ (bandCarrier_eventuallyEq_id hg)).comp
    ((isOrientationPreserving_pushBand hg).comp isOrientationPreserving_neg
      ((contMDiff_pushBand hg).mdifferentiable (by simp)) (hd.contMDiff.mdifferentiable (by simp)))
    ((bandCarrier hg).mdifferentiable (by simp))
    (((contMDiff_pushBand hg).comp hd.contMDiff).mdifferentiable (by simp))

/-- The core of the band represents the conjugate of the loop round the first hole by the loop
across it. -/
theorem loopClass_upperBand (hg : 0 < g) :
    BandDipole.loopClass (isAnnularBand_upperBand hg) (upperBand_zero hg) =
      (loops g).s 0 * (loops g).x 0 * ((loops g).s 0)⁻¹ := by
  let ℓ : Path (base g) (base g) :=
    ⟨⟨fun t => pushBand g (t, 0), (contMDiff_pushBand hg).continuous.comp
      (continuous_subtype_val.prodMk continuous_const)⟩, by simpa using pushBand_zero hg,
      by simpa using ((isAnnularBand_pushBand hg).periodic 0 0).trans (pushBand_zero hg)⟩
  have hℓ := fromPath_pushBand hg ℓ fun _ => rfl
  have hrev : FundamentalGroup.fromPath (mk ℓ.symm) = (loops g).s 0 := by
    rw [← inv_inv ((loops g).s 0), ← hℓ, FundamentalGroup.inv_def]
    rfl
  have e : loopAction (bandCarrier hg) (bandCarrier_base hg) ((loops g).s 0) =
      (loops g).s 0 * (loops g).x 0 * ((loops g).s 0)⁻¹ := by
    show loopAction ((twist g zero_lt_one hg 1).trans (arcTwist g true hg (-1))) _ _ = _
    rw [loopAction_trans _ _ (twist_base zero_lt_one hg 1) (arcTwist_base hg (-1)),
      loopAction_twist_handle hg, map_mul, (loopAction_arcTwist_front hg (-1) hg).1,
      (loopAction_arcTwist_front hg (-1) hg).2]
    simp only [lt_irrefl, le_refl, if_true, if_false]
    group
  rw [← e, ← hrev, loopAction, FundamentalGroup.mapOfEq_apply, BandDipole.loopClass]
  refine congrArg _ (congrArg mk (Path.ext (funext fun t => ?_)))
  show bandCarrier hg (pushBand g (-((t : ℝ), (0 : ℝ)))) =
    bandCarrier hg (pushBand g (((unitInterval.symm t : unitInterval) : ℝ), 0))
  rw [unitInterval.coe_symm_eq, sub_eq_neg_add, (isAnnularBand_pushBand hg).periodic, Prod.neg_mk,
    neg_zero]

/-- The push-offs of the band are the carried curves across the hole. -/
theorem range_upperBand (hg : 0 < g) :
    range (fun x => upperBand hg (x, 1)) = bandCarrier hg '' (arcCurve g true hg).range ∧
      range (fun x => upperBand hg (x, -1)) = bandCarrier hg '' (arcCurve g false hg).range := by
  have key : ∀ t : ℝ, range (fun x => upperBand hg (x, t)) =
      bandCarrier hg '' range (fun x => pushBand g (x, -t)) := fun t => by
    rw [← range_comp]
    exact (Equiv.neg ℝ).surjective.range_comp fun x => bandCarrier hg (pushBand g (x, -t))
  rw [key, key, neg_neg, range_pushBand_neg_one hg, range_pushBand_one hg]
  exact ⟨rfl, rfl⟩

/-- The ring round the first hole turns clockwise: it is negatively oriented. -/
theorem isOrientationPreserving_holeRing_zero (hg : 0 < g) :
    IsOrientationPreserving planeManifoldOrientation (-StandardCollar.orientation g)
      (holeRing g 0) := by
  have hb := isAnnularBand_holeRing (k := 0) hg
  have hp : ringPlane 0 (0, 0) = (3 / 2, 0) := by
    simp [ringPlane, ringRadius, holeAbscissa]; norm_num
  have hz : 0 < incl (holeRing g 0 (0, 0)) 2 := by
    simp [incl_holeRing hg, profile_ringPlane_pos hg]
  have hflat : profile g =ᶠ[𝓝 (incl (holeRing g 0 (0, 0)))] fun _ => edge := by
    have hF : ∀ j, 1 / 2 < factor g j (incl (holeRing g 0 (0, 0))) := fun j => by
      have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
      rw [incl_holeRing hg, hp]
      rcases j with _ | i
      · simp [factor]; nlinarith
      · simp [factor]; nlinarith [(i : ℕ).cast_nonneg (α := ℝ)]
    filter_upwards [eventually_all.2 fun j => ((contDiff_factor g j).continuous.continuousAt
      ).eventually (eventually_gt_nhds (hF j))] with a ha
    exact profile_eq_edge fun j => (ha j).le
  have h : PreservesOrientationAt planeManifoldOrientation (-StandardCollar.orientation g)
      (holeRing g 0) (0, 0) := by
    refine (preservesOrientationAt_neg_neg_iff.2 (preservesOrientationAt_plane hz hflat)
      ).of_comp_left ?_
      (contMDiff_plane.mdifferentiableAt (by simp)) (hb.contMDiff.mdifferentiableAt (by simp))
    show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) _ _).toLinearMap
      planeOrientation (-planeOrientation)
    rw [differential, mfderiv_eq_fderiv,
      show plane ∘ holeRing g 0 = ringPlane 0 from funext (plane_holeRing hg)]
    exact preservesOrientation_neg_of_det_neg (det_fderiv_ringPlane 0 _)
  exact fun q => PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => (hb.contMDiff.of_le (by simp)) y) (fun y _ => hb.bijective_mfderiv y)
    (mem_univ _) h (mem_univ q)

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- Where the inverse twist along a positive band off the base point about the curve across the
first hole on a side is the given twist across, this twist after the one round the hole carries
the class of that curve off the base point to that of the circle round the hole. -/
private theorem mk_flatLift_twisted (hg : 0 < g) (s : Bool) (m : ℤ) {b : ℝ × ℝ → Surface g}
    (hb : IsAnnularBand (𝓡 2) b)
    (hbp : IsOrientationPreserving planeManifoldOrientation (StandardCollar.orientation g) b)
    (hbc : range (fun x => b (x, 0)) = (arcCurve g s hg).range)
    (hbs : ∀ q, 0 < sign s * incl (b q) 1)
    (htw : ∀ x, Band.twist b (-1) x = arcTwist g s hg m x)
    {c p : SimpleClosedCurve (𝓡 2) (puncturedOpens ({base g} : Finset (Surface g)))}
    (hc : Subtype.val '' c.range = (rangeCurve g zero_lt_one hg).range)
    (hp : Subtype.val '' p.range =
      arcTwist g s hg m '' (twist g zero_lt_one hg 1 '' (arcCurve g s hg).range)) :
    SkeinAlgebra.mk ((StandardCollar.orientation g).restrict _) R A p.flatLift =
      SkeinAlgebra.mk ((StandardCollar.orientation g).restrict _) R A c.flatLift := by
  set o := StandardCollar.orientation g
  let U := puncturedOpens ({base g} : Finset (Surface g))
  have hmem : ∀ x : Surface g, x ∈ U ↔ x ≠ base g := fun x => by simp [U, puncturedOpens]
  have hsub : ∀ {e : ℝ × ℝ → Surface g}, IsOrientationPreserving planeManifoldOrientation o e →
      ∀ {e' : ℝ × ℝ → U}, IsAnnularBand (𝓡 2) e' → (∀ q, (e' q : Surface g) = e q) →
      IsOrientationPreserving planeManifoldOrientation (o.restrict U) e' :=
      fun {e} he {e'} he' h q => by
    refine PreservesOrientationAt.of_comp_left (g := Subtype.val)
      (o.isOrientationPreserving_restrict U (e' q)) ?_
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (he'.contMDiff.mdifferentiableAt (by simp))
    rw [show Subtype.val ∘ e' = e from funext h]
    exact he q
  -- the band across the hole
  have hbU : ∀ q, b q ∈ U := fun q => (hmem _).2 fun h => by
    have := hbs q
    simp [h] at this
  set eA : ℝ × ℝ → U := fun q => ⟨b q, hbU q⟩
  have heA : IsAnnularBand (𝓡 2) eA := hb.codRestrict fun _ => rfl
  -- the ring round the hole, and read with the height reversed
  have hr := isAnnularBand_holeRing (k := 0) hg
  have hrU : ∀ q, holeRing g 0 q ∈ U := fun q => (hmem _).2 fun h => by
    have h2 := congrArg (fun x => incl x 2) h
    simp [incl_holeRing hg] at h2
    exact (Real.sqrt_pos.2 (profile_ringPlane_pos (k := 0) hg q)).ne' h2
  set eR : ℝ × ℝ → U := fun q => ⟨holeRing g 0 q, hrU q⟩
  have heR : IsAnnularBand (𝓡 2) eR := hr.codRestrict fun _ => rfl
  have hr' := Band.isAnnularBand_exchange_sides hr
  set eR' : ℝ × ℝ → U := fun q => ⟨holeRing g 0 (q.1, -q.2), hrU _⟩
  have heR' : IsAnnularBand (𝓡 2) eR' := hr'.codRestrict fun _ => rfl
  have hR'p := hsub
    (hr.isOrientationPreserving_exchange_sides (isOrientationPreserving_holeRing_zero hg)) heR' fun _ => rfl
  have hRR : Band.twist eR 1 = Band.twist eR' (-1) := funext fun x => Subtype.ext <| by
    rw [Band.val_twist hr heR (fun _ => rfl), Band.val_twist hr' heR' (fun _ => rfl),
      Band.twist_exchange_sides hr,
      neg_neg]
  -- the twist round the hole off the base point
  have hT₀ := twist_base (g := g) zero_lt_one hg 1
  let fT : markedDiffeomorphismGroup o (({base g} : Finset (Surface g)) : Set (Surface g)) :=
    ⟨(twist g zero_lt_one hg 1).toHomeomorph,
      ⟨(twist g zero_lt_one hg 1).contMDiff, (twist g zero_lt_one hg 1).symm.contMDiff⟩,
      isOrientationPreserving_of_eventuallyEq_id o _ (twist_eventuallyEq_id zero_lt_one hg 1), by
        rw [Finset.coe_singleton, image_singleton]
        exact congrArg _ hT₀⟩
  have e₁ : ∀ x, SkeinAlgebra.inducedMap R A (contMDiff_puncturedMap fT)
      (injective_puncturedMap fT) (isOrientationPreserving_puncturedMap fT) x =
      SkeinAlgebra.inducedMap R A (Band.contMDiff_twist heR' (-1))
        (Band.twistHomeomorph heR' (-1)).injective
        (Band.isOrientationPreserving_twist (o.restrict U) heR' (-1)) x := fun x => by
    have hρ : ContDiff ℝ ∞ (ringDefect 1) :=
      (contDiff_const.mul (Real.smoothTransition.contDiff.comp
        (((contDiff_ringRadius.pow 2).sub contDiff_const).div_const _))).sub
          (contDiff_const.mul Band.contDiff_step)
    refine (inducedMap_slide_comp A heR hρ (fun _ hs => ringDefect_eq_zero 1 hs) _ _ _
      (Band.contMDiff_twist heR 1) (Band.twistHomeomorph heR 1).injective
      (Band.twistHomeomorph heR 1).surjective
      (Band.isOrientationPreserving_twist (o.restrict U) heR 1) (fun z => Subtype.ext ?_) x).trans
      ?_
    · rw [Band.val_slide hr heR (fun _ => rfl), Band.val_twist hr heR (fun _ => rfl)]
      exact twist_eq_slide_holeRing hg 1 _
    · congr 2
  -- the curves off the base point
  obtain ⟨a, ha⟩ := (arcCurve g s hg).exists_of_forall_mem (U := U) fun t => (hmem _).2 fun h => by
    have := (arcBand_coord hg s (t, 0)).2
    rw [show arcBand g 0 s (t, 0) = arcCurve g s hg t from rfl, h] at this
    simp at this
  have hcore : ∀ t, rangeCurve g zero_lt_one hg t = holeRing g 0 (t, 0) := fun t =>
    isEmbedding_incl.injective (by
      rw [incl_rangeCurve, incl_holeRing hg]
      have : rangePlane 0 1 t = ringPlane 0 (t, 0) := by
        norm_num [rangePlane, ringPlane, middleRadius, ringRadius, innerRadius, outerRadius,
          centreBetween, holeAbscissa]
      rw [rangePoint, this])
  obtain ⟨c₀, hc₀⟩ := (rangeCurve g zero_lt_one hg).exists_of_forall_mem (U := U) fun t =>
    hcore t ▸ hrU _
  have hc₀c : c₀.range = c.range := Subtype.val_injective.image_injective <| by
    rw [hc, SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext hc₀)
  obtain ⟨u₀, t₀, hmeet, huniq⟩ :=
    exists_rangeCurve_eq_arcCurve zero_lt_one hg s le_rfl zero_lt_one
  have htr : a.IsTransverse c₀ := SimpleClosedCurve.IsTransverse.of_val finrank_euclideanSpace_fin
    (isTransverse_rangeCurve_arcCurve zero_lt_one hg s hg).symm ha hc₀
  have h1 : (a.range ∩ c₀.range).ncard = 1 := by
    refine ncard_eq_one.2 ⟨a t₀, subset_antisymm ?_ ?_⟩
    · rintro _ ⟨⟨t, rfl⟩, u, hu⟩
      obtain ⟨-, k, rfl⟩ := huniq u t (by rw [← hc₀, ← ha]; exact congrArg Subtype.val hu)
      rw [mem_singleton_iff]
      simpa using a.periodic.int_mul k t₀
    · exact singleton_subset_iff.2 ⟨⟨_, rfl⟩, u₀, Subtype.ext (by rw [hc₀, ha, hmeet])⟩
  -- the image of the curve across
  have him : (Band.twist eA (-1) ∘ puncturedMap fT) '' a.range = p.range := by
    refine Subtype.val_injective.image_injective ?_
    rw [hp, SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp, ← range_comp,
      ← range_comp, ← range_comp]
    refine congrArg range (funext fun t => ?_)
    show ((Band.twist eA (-1) (puncturedMap fT (a t)) : U) : Surface g) = _
    rw [Band.val_twist hb heA (fun _ => rfl), htw]
    show arcTwist g s hg m (twist g zero_lt_one hg 1 (a t : Surface g)) = _
    rw [ha]
    rfl
  have hAT := (Band.isOrientationPreserving_twist (o.restrict U) heA (-1)).comp
    (isOrientationPreserving_puncturedMap fT)
    ((Band.contMDiff_twist heA (-1)).mdifferentiable (by simp))
    ((contMDiff_puncturedMap fT).mdifferentiable (by simp))
  rw [← SkeinAlgebra.map_mk_flatLift_of_range_eq A
      ((Band.contMDiff_twist heA (-1)).comp (contMDiff_puncturedMap fT))
      ((Band.twistHomeomorph heA (-1)).injective.comp (injective_puncturedMap fT)) hAT a p him,
    SkeinAlgebra.map_comp_apply (Band.contMDiff_twist heA (-1))
      (Band.twistHomeomorph heA (-1)).injective
      (Band.isOrientationPreserving_twist (o.restrict U) heA (-1)) (contMDiff_puncturedMap fT)
      (injective_puncturedMap fT) (isOrientationPreserving_puncturedMap fT), e₁]
  refine (Skein.Torus.inducedMap_twist_twist (o.restrict U) A htr h1 heA
    (hsub hbp heA fun _ => rfl) ?_ heR' hR'p ?_ (Or.inr rfl)).trans
      (SkeinAlgebra.mk_eq_of_isIsotopic _ R A
        (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq hc₀c))
  · refine Subtype.val_injective.image_injective ?_
    rw [SimpleClosedCurve.range, ← range_comp, ← range_comp, show Subtype.val ∘ a.toFun = _ from
      funext ha]
    exact hbc
  · refine congrArg range (funext fun t => Subtype.ext ?_)
    show holeRing g 0 (t, -0) = _
    rw [neg_zero, hc₀, hcore]

variable {c p : SimpleClosedCurve (𝓡 2) (puncturedOpens ({base g} : Finset (Surface g)))}

/-- The push-off of the band at the height `1` has the class of the circle round the hole. -/
theorem mk_flatLift_upperBand_one (hg : 0 < g)
    (hc : Subtype.val '' c.range = (rangeCurve g zero_lt_one hg).range)
    (hp : Subtype.val '' p.range = range fun x => upperBand hg (x, 1)) :
    SkeinAlgebra.mk ((StandardCollar.orientation g).restrict _) R A p.flatLift =
      SkeinAlgebra.mk ((StandardCollar.orientation g).restrict _) R A c.flatLift :=
  mk_flatLift_twisted A hg true (-1) (isAnnularBand_arcBand hg true)
    (isOrientationPreserving_arcBand_true hg) rfl (fun q => (arcBand_coord hg true q).2)
    (fun _ => rfl) hc <| by
      rw [hp, (range_upperBand hg).1, image_image]
      rfl

/-- The push-off of the band at the height `-1` has the class of the image of that circle under
the pair of twists across the hole. -/
theorem mk_flatLift_upperBand_neg_one (hg : 0 < g)
    (τ : markedDiffeomorphismGroup (StandardCollar.orientation g)
      (({base g} : Finset (Surface g)) : Set (Surface g)))
    (hτ : ∀ x, (τ : Surface g ≃ₜ Surface g) x = arcPair hg x)
    (hc : Subtype.val '' c.range = (rangeCurve g zero_lt_one hg).range)
    (hp : Subtype.val '' p.range = range fun x => upperBand hg (x, -1)) :
    SkeinAlgebra.mk ((StandardCollar.orientation g).restrict _) R A p.flatLift =
      SkeinAlgebra.inducedMap R A (contMDiff_puncturedMap τ) (injective_puncturedMap τ)
        (isOrientationPreserving_puncturedMap τ)
        (SkeinAlgebra.mk ((StandardCollar.orientation g).restrict _) R A c.flatLift) := by
  set q := mapCurve τ⁻¹ p
  have hq : puncturedMap τ '' q.range = p.range := by
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    refine congrArg range (funext fun t => ?_)
    show puncturedMap τ (puncturedMap τ⁻¹ (p t)) = p t
    rw [← comp_apply (f := puncturedMap τ), ← puncturedMap_mul, mul_inv_cancel, puncturedMap_one,
      id_eq]
  rw [← SkeinAlgebra.map_mk_flatLift_of_range_eq A (contMDiff_puncturedMap τ)
    (injective_puncturedMap τ) (isOrientationPreserving_puncturedMap τ) q p hq]
  have hb := isAnnularBand_arcBand (g := g) (k := 0) hg false
  refine congrArg _ (mk_flatLift_twisted A hg false 1 (Band.isAnnularBand_exchange_sides hb)
    (hb.isOrientationPreserving_exchange_sides (isOrientationPreserving_arcBand_false hg))
    (congrArg range (funext fun x => by simp only [neg_zero]; rfl))
    (fun u => (arcBand_coord hg false _).2)
    (fun x => by rw [Band.twist_exchange_sides hb, neg_neg]; rfl) hc ?_)
  refine (image_eq_image (τ : Surface g ≃ₜ Surface g).injective).1 ?_
  have hval : ∀ z : puncturedOpens ({base g} : Finset (Surface g)),
      (τ : Surface g ≃ₜ Surface g) z = (puncturedMap τ z : Surface g) := fun _ => rfl
  rw [image_image, funext hval, ← image_image Subtype.val, hq, hp, (range_upperBand hg).2,
    image_image, image_image]
  refine image_congr fun x _ => ?_
  rw [hτ]
  show arcTwist g true hg (-1) (twist g zero_lt_one hg 1 x) =
    arcTwist g true hg (-1) ((arcTwist g false hg (-1)) ((arcTwist g false hg 1) _))
  rw [show arcTwist g false hg (-1) (arcTwist g false hg 1 (twist g zero_lt_one hg 1 x)) =
    twist g zero_lt_one hg 1 x from (arcTwist g false hg 1).symm_apply_apply _]

/-- The image of the band under the inverse pair of twists across the hole. -/
def roundBand (hg : 0 < g) (q : ℝ × ℝ) : Surface g := (arcPair hg).symm (upperBand hg q)

/-- The inverse pair fixes the base point. -/
theorem arcPair_symm_base (hg : 0 < g) : (arcPair hg).symm (base g) = base g := by
  conv_lhs => rw [show base g = arcPair hg (base g) by simp [arcPair, arcTwist_base]]
  exact (arcPair hg).symm_apply_apply _

/-- The image is an annular band. -/
theorem isAnnularBand_roundBand (hg : 0 < g) : IsAnnularBand (𝓡 2) (roundBand hg) :=
  (isAnnularBand_upperBand hg).comp_diffeomorphism (φ := (arcPair hg).symm.toHomeomorph)
    ⟨(arcPair hg).symm.contMDiff, (arcPair hg).contMDiff⟩

/-- The image goes through the base point. -/
theorem roundBand_zero (hg : 0 < g) : roundBand hg (0, 0) = base g := by
  simp [roundBand, upperBand_zero hg, arcPair_symm_base]

/-- The image is positively oriented. -/
theorem isOrientationPreserving_roundBand (hg : 0 < g) :
    IsOrientationPreserving planeManifoldOrientation (StandardCollar.orientation g)
      (roundBand hg) := by
  have h : ⇑(arcPair hg).symm =ᶠ[𝓝 (base g)] id := by
    filter_upwards [arcTwist_eventuallyEq_id (s := false) hg (-1),
      arcTwist_eventuallyEq_id (s := true) hg (-1)] with p h₁ h₂
    show (arcPair hg).symm p = p
    conv_lhs => rw [show p = arcPair hg p by simp_all [arcPair]]
    exact (arcPair hg).symm_apply_apply p
  exact (isOrientationPreserving_of_eventuallyEq_id _ _ h).comp
    (isOrientationPreserving_upperBand hg) ((arcPair hg).symm.mdifferentiable (by simp))
    ((isAnnularBand_upperBand hg).contMDiff.mdifferentiable (by simp))

/-- The core of the image represents the loop round the first hole. -/
theorem loopClass_roundBand (hg : 0 < g) :
    BandDipole.loopClass (isAnnularBand_roundBand hg) (roundBand_zero hg) = (loops g).x 0 := by
  have hb : arcPair hg (base g) = base g := by simp [arcPair, arcTwist_base]
  have hinv : ∀ γ, loopAction (arcPair hg).symm (arcPair_symm_base hg)
      (loopAction (arcPair hg) hb γ) = γ := fun γ => by
    rw [← loopAction_trans]
    refine Eq.trans ?_ (loopAction_refl γ)
    simp only [loopAction]
    congr 2
    exact ContinuousMap.ext fun p => (arcPair hg).symm_apply_apply p
  conv_rhs => rw [← hinv ((loops g).x 0), loopAction_arcPair, ← loopClass_upperBand hg]
  rw [loopAction, BandDipole.loopClass, BandDipole.loopClass, FundamentalGroup.mapOfEq_apply]
  rfl

/-- The push-off of the image at the height `1` has the class of the image of the circle round
the hole under the inverse pair. -/
theorem mk_flatLift_roundBand_one (hg : 0 < g)
    (τ : markedDiffeomorphismGroup (StandardCollar.orientation g)
      (({base g} : Finset (Surface g)) : Set (Surface g)))
    (hτ : ∀ x, (τ : Surface g ≃ₜ Surface g) x = arcPair hg x)
    (hc : Subtype.val '' c.range = (rangeCurve g zero_lt_one hg).range)
    (hp : Subtype.val '' p.range = range fun x => roundBand hg (x, 1)) :
    SkeinAlgebra.mk ((StandardCollar.orientation g).restrict _) R A p.flatLift =
      SkeinAlgebra.inducedMap R A (contMDiff_puncturedMap τ⁻¹) (injective_puncturedMap τ⁻¹)
        (isOrientationPreserving_puncturedMap τ⁻¹)
        (SkeinAlgebra.mk ((StandardCollar.orientation g).restrict _) R A c.flatLift) := by
  have hq : Subtype.val '' (mapCurve τ p).range = range fun x => upperBand hg (x, 1) := by
    rw [SimpleClosedCurve.range, ← range_comp, show Subtype.val ∘ (mapCurve τ p).toFun =
      arcPair hg ∘ (Subtype.val ∘ p.toFun) from funext fun t => hτ _, range_comp (arcPair hg),
      range_comp Subtype.val, ← SimpleClosedCurve.range, hp, ← range_comp]
    exact congrArg range (funext fun x => (arcPair hg).apply_symm_apply _)
  rw [← mk_flatLift_upperBand_one A hg hc hq]
  refine (SkeinAlgebra.map_mk_flatLift_of_range_eq A _ _ _ _ p ?_).symm
  rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
  refine congrArg range (funext fun t => ?_)
  show puncturedMap τ⁻¹ (puncturedMap τ (p t)) = p t
  rw [← comp_apply (f := puncturedMap τ⁻¹), ← puncturedMap_mul, inv_mul_cancel, puncturedMap_one,
    id_eq]

/-- The push-off of the image at the height `-1` has the class of the circle round the hole. -/
theorem mk_flatLift_roundBand_neg_one (hg : 0 < g)
    (τ : markedDiffeomorphismGroup (StandardCollar.orientation g)
      (({base g} : Finset (Surface g)) : Set (Surface g)))
    (hτ : ∀ x, (τ : Surface g ≃ₜ Surface g) x = arcPair hg x)
    (hc : Subtype.val '' c.range = (rangeCurve g zero_lt_one hg).range)
    (hp : Subtype.val '' p.range = range fun x => roundBand hg (x, -1)) :
    SkeinAlgebra.mk ((StandardCollar.orientation g).restrict _) R A p.flatLift =
      SkeinAlgebra.mk ((StandardCollar.orientation g).restrict _) R A c.flatLift := by
  have hq : Subtype.val '' (mapCurve τ p).range = range fun x => upperBand hg (x, -1) := by
    rw [SimpleClosedCurve.range, ← range_comp, show Subtype.val ∘ (mapCurve τ p).toFun =
      arcPair hg ∘ (Subtype.val ∘ p.toFun) from funext fun t => hτ _, range_comp (arcPair hg),
      range_comp Subtype.val, ← SimpleClosedCurve.range, hp, ← range_comp]
    exact congrArg range (funext fun x => (arcPair hg).apply_symm_apply _)
  have h := mk_flatLift_upperBand_neg_one A hg τ hτ hc hq
  rw [← SkeinAlgebra.map_mk_flatLift_of_range_eq A (contMDiff_puncturedMap τ)
    (injective_puncturedMap τ) (isOrientationPreserving_puncturedMap τ) p (mapCurve τ p)
    (by rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]; rfl)] at h
  refine Function.LeftInverse.injective (g := SkeinAlgebra.inducedMap R A
    (contMDiff_puncturedMap τ⁻¹) (injective_puncturedMap τ⁻¹)
    (isOrientationPreserving_puncturedMap τ⁻¹)) (fun x => ?_) h
  refine (SkeinAlgebra.map_comp_apply _ _ _ _ _ _ x).symm.trans
    (Eq.trans ?_ (SkeinAlgebra.map_id_apply x))
  congr 2
  rw [← puncturedMap_mul, inv_mul_cancel, puncturedMap_one]


end StandardSurface

end Canon

end
