import Canon.Kirby.Surgery.Sanity
import Canon.Lemmas.Checks.Sutured.DecomposingSurface
import Canon.Lemmas.Checks.SuturedTori
import Canon.Lemmas.FurtherTheory.SuturedOuter.NormalIndependence
import Canon.Lemmas.FurtherNotions.MirrorDecomposition
import Canon.Lemmas.FurtherNotions.ParallelCircles
import Canon.Lemmas.Sutured.Decomposition.PositiveNormal
import Canon.Models.FurtherNotions.ClosedComponent
import Canon.Sutured.DecomposingSurface
import Canon.Sutured.Models.BallCornerBand
import Canon.Sutured.Models.BallLevels
import Canon.Sutured.Models.BallMeridian
import Canon.Sutured.Models.BallProductDisc
import Canon.Sutured.Models.BallSlice
import Canon.Sutured.Models.BallTwoHalves
import Canon.Sutured.Models.CapField
import Canon.Sutured.Spinc.Sanity

/-!
# Tests for decomposing surfaces

In the ball with one suture the equatorial disc, cooriented upwards, is a decomposing surface and
the class of the standard field is outer for it; with the opposite coorientation its boundary is not
homologous to the suture. A horizontal disc through the upper cap is nice when cooriented towards
the pole; cooriented away from it the disc is not nice and has no outer class. A disc with rim in
`R₋` is nice when cooriented away from the piece of `R₋` it cuts off, and two discs with rims in one
annulus are nice only when cooriented in parallel, as two circles of a surface on one torus always
are. The equatorial disc with a sphere inside the ball added is not nice, as the sphere is a closed
component; the meridian disc, which meets `R₊` and `R₋` in one arc each, is nice. The decomposition
along the equatorial disc is two balls with one suture each, not the ball; along a disc with rim in
`R₊` the new suture runs in a band about the rim; along the meridian disc, a product disc, it is
again two balls, the band ending on the old annulus; along the empty surface it is the ball itself,
and a lens space decomposes so into itself, not into its mirror image, and the solid torus with toral
boundary into itself. Annuli that the surface misses are not joined by the bands about the new
sutures.
Positive normals exist, form a convex family and are unit normals for inner products; the choice of
one does not matter for outer classes of a surface whose boundary misses the annuli.
-/

namespace Sutured.Test

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold

noncomputable section

theorem sliceMap_mem_boundary_iff (σ c : ℝ) (p : ClosedBall 2 × ℝ) :
    sliceMap σ c p ∈ (𝓡∂ 3).boundary (ClosedBall 3) ↔ p.1 ∈ (𝓡∂ 2).boundary (ClosedBall 2) := by
  rw [ClosedBall.boundary_eq, ClosedBall.boundary_eq]
  exact norm_slice_eq_one_iff _

theorem preconnectedSpace_circle : PreconnectedSpace Circle :=
  Circle.exp_surjective.denseRange.preconnectedSpace Circle.exp.continuous

theorem isPreconnected_band_image {s : Set ℝ} (hs : IsPreconnected s) :
    IsPreconnected (band '' (univ ×ˢ s)) :=
  have := preconnectedSpace_circle
  (isPreconnected_univ.prod hs).image _ band_isEmbedding.continuous.continuousOn

/-- The upper side of a height. -/
theorem val_band_two_lt {z z' : Circle} {s t : ℝ} :
    (band (z, s)).val 2 < (band (z', t)).val 2 ↔ s < t := by
  show bandPoint (z, s) 2 < bandPoint (z', t) 2 ↔ _
  rw [bandPoint_apply_two, bandPoint_apply_two]
  exact strictMono_heightFun.lt_iff_lt

theorem continuous_height : Continuous fun q : ClosedBall 3 => q.val 2 :=
  (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
    ClosedBall.continuous_val

/-- A connected set that avoids a height lies on one side of it. -/
theorem forall_lt_of_isPreconnected {T : Set (ClosedBall 3)} (hT : IsPreconnected T) {h : ℝ}
    (hne : ∀ q ∈ T, q.val 2 ≠ h) {q : ClosedBall 3} (hq : q ∈ T) (hlt : h < q.val 2) :
    ∀ q' ∈ T, h < q'.val 2 := fun q' hq' => by
  by_contra hle
  obtain ⟨r, hr, he⟩ := hT.intermediate_value hq' hq continuous_height.continuousOn
    ⟨not_lt.1 hle, hlt.le⟩
  exact hne r hr he

/-! ### The equatorial disc -/

theorem equatorCircle_subset :
    band '' (univ ×ˢ {(0 : ℝ)}) ⊆
      ballSutured.collar ⟨0, Nat.one_pos⟩ '' {p | p.2 ∈ Icc (-1) 1} := by
  rintro - ⟨⟨z, t⟩, ⟨-, ht : t = 0⟩, rfl⟩
  exact ⟨(z, t), by simp [ht], rfl⟩

theorem equator_inter_annulus (i : Fin ballSutured.numAnnuli) :
    sliceMap 2⁻¹ 0 '' {p | p.2 = 0} ∩ ballSutured.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} =
      band '' (univ ×ˢ {(0 : ℝ)}) := by
  ext q
  constructor
  · rintro ⟨⟨⟨x, t⟩, (rfl : t = 0), rfl⟩, ⟨⟨z, s⟩, -, he⟩⟩
    have he : band (z, s) = sliceMap 2⁻¹ 0 (x, 0) := he
    obtain ⟨z', hz'⟩ := slice_mem_sphere (x := x) (c := 0) (by
      rw [show slice (x, 0) = band (z, s) by rw [he]; simp [sliceMap]]
      exact norm_bandPoint _)
    refine ⟨(z', 0), ⟨trivial, rfl⟩, ?_⟩
    simp [sliceMap, hz']
  · rintro ⟨⟨z, t⟩, ⟨-, (rfl : t = 0)⟩, rfl⟩
    exact ⟨⟨(rimPoint z, 0), rfl, by simp [sliceMap, slice_rimPoint]⟩, (z, 0), by simp, rfl⟩

theorem isSutureLikeCircle_equator (i : Fin ballSutured.numAnnuli) :
    IsSutureLikeCircle ballSutured (S := ClosedBall 2) (sliceMap 2⁻¹ 0) i
      (band '' (univ ×ˢ {(0 : ℝ)})) := by
  set A := ballSutured.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}
  set C := band '' ((univ : Set Circle) ×ˢ {(0 : ℝ)})
  have hrange : C = range fun z : Circle => band (z, 0) := by
    ext q; simp [C]
  have hne : ∀ q ∈ A \ C, q.val 2 ≠ 0 := by
    rintro - ⟨⟨⟨z, t⟩, -, rfl⟩, hC⟩ h0
    have h0 : bandPoint (z, t) 2 = 0 := h0
    have : (band (z, t)).val 2 = (band (z, 0)).val 2 := by
      show bandPoint (z, t) 2 = bandPoint (z, 0) 2
      rw [h0, bandPoint_apply_two]; simp
    rcases lt_trichotomy t 0 with h | h | h
    · exact (val_band_two_lt (z := z) (z' := z)).2 h |>.ne this
    · exact hC ⟨(z, 0), ⟨trivial, rfl⟩, by subst h; rfl⟩
    · exact (val_band_two_lt (z := z) (z' := z)).2 h |>.ne' this
  have hpos : band '' (univ ×ˢ Ioc (0 : ℝ) 1) ⊆ A \ C := by
    rintro - ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    refine ⟨⟨(z, t), ⟨by linarith [ht.1], ht.2⟩, rfl⟩, ?_⟩
    rintro ⟨⟨z', t'⟩, ⟨-, (rfl : t' = 0)⟩, he⟩
    exact ht.1.ne (congrArg Prod.snd (band_injective he))
  refine ⟨?_, fun z z' h => ?_, fun x z hx => ?_⟩
  · rw [hrange]
    exact ⟨((band_isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph).symm⟩
  · have htop : band (z, 1) ∈ A \ C := hpos ⟨(z, 1), ⟨trivial, by simp⟩, rfl⟩
    have hlt : (0 : ℝ) < (band (z, 1)).val 2 := by
      show 0 < bandPoint (z, 1) 2
      rw [bandPoint_apply_two]; positivity
    have := forall_lt_of_isPreconnected isPreconnected_connectedComponentIn
      (fun q hq => hne q (connectedComponentIn_subset _ _ hq)) (mem_connectedComponentIn htop) hlt
      _ h
    change 0 < bandPoint (z', -1) 2 at this
    rw [bandPoint_apply_two, neg_div] at this
    have h1 : (0 : ℝ) < 1 / Real.sqrt (1 + (-1) ^ 2) := by positivity
    linarith
  · refine ⟨1, one_pos, fun t ht => ?_⟩
    obtain ⟨z', hz'⟩ := slice_mem_sphere (x := x) (c := 0) (by
      obtain ⟨p, -, hp⟩ := hx
      rw [show slice (x, 0) = band p by rw [hp]; simp [sliceMap]]
      exact norm_bandPoint _)
    have hx' : x = rimPoint z' := by
      have := (isOpenEmbedding_slice.injective ((slice_rimPoint z' 0).trans hz'.symm)).symm
      exact congrArg Prod.fst this
    subst hx'
    refine (isPreconnected_band_image isPreconnected_Ioc).subset_connectedComponentIn
      ⟨(z, 1), ⟨trivial, by simp⟩, rfl⟩ hpos
      ⟨(z', 2⁻¹ * t), ⟨trivial, by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    simp [sliceMap, slice_rimPoint]

theorem band_mem_annuli_iff (z : Circle) (s : ℝ) :
    band (z, s) ∈ ballSutured.annuli ↔ s ∈ Icc (-1 : ℝ) 1 := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨⟨0, Nat.one_pos⟩, (z, s), h, rfl⟩⟩
  obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h
  have := congrArg Prod.snd (band_injective he)
  exact (show p.2 = s from this) ▸ hp

/-- Over the rim, the neighbourhood of width one of the equatorial disc stays in the annulus. -/
theorem sliceMap_strata_equator {x : ClosedBall 2} (hx : x ∈ (𝓡∂ 2).boundary (ClosedBall 2))
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (sliceMap 2⁻¹ 0 (x, t) ∈ ballSutured.rPlus ↔
        sliceMap 2⁻¹ 0 (x, 0) ∈ ballSutured.rPlus) ∧
      (sliceMap 2⁻¹ 0 (x, t) ∈ ballSutured.rMinus ↔
        sliceMap 2⁻¹ 0 (x, 0) ∈ ballSutured.rMinus) ∧
      (sliceMap 2⁻¹ 0 (x, t) ∈ ballSutured.annuli ↔
        sliceMap 2⁻¹ 0 (x, 0) ∈ ballSutured.annuli) := by
  rw [ClosedBall.boundary_eq] at hx
  obtain ⟨z, hz⟩ := exists_circle_eq hx
  obtain rfl : x = rimPoint z := ClosedBall.ext hz
  simp only [sliceMap, slice_rimPoint, band_mem_annuli_iff, band_mem_cap_one, band_mem_cap_neg,
    show ballSutured.rPlus = cap 1 from rfl, show ballSutured.rMinus = cap (-1) from rfl,
    mem_Icc]
  obtain ⟨h1, h2⟩ := ht
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;>
    first | (constructor <;> linarith) | linarith

/-- Example: the equatorial disc, cooriented upwards. -/
def equatorSurface : DecomposingSurface ballSutured where
  Surface := ClosedBall 2
  tube := sliceMap 2⁻¹ 0
  isDecomposingTube := by
    refine ⟨contMDiff_sliceMap 2⁻¹ 0, isOpenEmbedding_sliceMap (by norm_num) 0,
      bijective_mfderiv_sliceMap (by norm_num) 0, sliceMap_mem_boundary_iff 2⁻¹ 0,
      fun y hy => (show y ∈ (∅ : Set (ClosedBall 3)) from hy.2).elim,
      fun x hx t ht => sliceMap_strata_equator hx ht, fun i y hy => ?_⟩
    right
    rw [equator_inter_annulus] at hy ⊢
    have hC : IsPreconnected (band '' ((univ : Set Circle) ×ˢ {(0 : ℝ)})) :=
      isPreconnected_band_image isPreconnected_singleton
    rw [hC.connectedComponentIn hy]
    exact isSutureLikeCircle_equator i

/-- The opposite coorientation gives a circle that is not homologous to the suture. -/
theorem not_isSutureLikeCircle_reversed (i : Fin ballSutured.numAnnuli) :
    ¬ IsSutureLikeCircle ballSutured (S := ClosedBall 2) (sliceMap (-1) 0) i
      (band '' (univ ×ˢ {(0 : ℝ)})) := by
  rintro ⟨-, hsep, hside⟩
  obtain ⟨ε, hε, h⟩ := hside (rimPoint 1) 1 ⟨(1, 0), ⟨trivial, rfl⟩, by
    simp [sliceMap, slice_rimPoint]⟩
  set t := min ε 1 / 2
  have ht : t ∈ Ioo (0 : ℝ) ε :=
    ⟨by positivity, by have := min_le_left ε 1; simp only [t]; linarith⟩
  have ht1 : t < 1 := by have := min_le_right ε 1; simp only [t]; linarith
  have hmem := h t ht
  rw [show sliceMap (-1) 0 (rimPoint 1, t) = band (1, -t) by simp [sliceMap, slice_rimPoint]]
    at hmem
  refine hsep 1 1 ?_
  rw [connectedComponentIn_eq hmem]
  refine (isPreconnected_band_image (isPreconnected_Ico (a := (-1 : ℝ)) (b := 0)))
    |>.subset_connectedComponentIn ⟨(1, -t), ⟨trivial, by linarith, by linarith [ht.1]⟩, rfl⟩ ?_
      ⟨(1, -1), ⟨trivial, le_rfl, by norm_num⟩, rfl⟩
  rintro - ⟨⟨z, s⟩, ⟨-, hs⟩, rfl⟩
  refine ⟨⟨(z, s), ⟨hs.1, by linarith [hs.2]⟩, rfl⟩, ?_⟩
  rintro ⟨⟨z', t'⟩, ⟨-, (rfl : t' = 0)⟩, he⟩
  exact hs.2.ne' (congrArg Prod.snd (band_injective he))

/-- The equatorial disc is nice: it misses `R`. -/
theorem isNice_equatorSurface : equatorSurface.IsNice := by
  refine ⟨fun (x : ClosedBall 2) => ⟨rimPoint 1, ?_, ?_⟩, ?_⟩
  · have : PreconnectedSpace (ClosedBall 2) := inferInstance
    exact this.connectedComponent_eq_univ x ▸ mem_univ _
  · show rimPoint 1 ∈ (𝓡∂ 2).boundary (ClosedBall 2)
    rw [ClosedBall.boundary_eq]
    simp [rimPoint, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · rintro v - y ⟨⟨⟨x, t⟩, (rfl : t = 0), rfl⟩, hy⟩
    have := connectedComponentIn_subset _ _ hy
    have h0 : (sliceMap 2⁻¹ 0 (x, 0)).val 2 = 0 := by
      simp [sliceMap, val_slice, slicePoint_apply_two]
    rw [surfaceR_ballSutured] at this
    rcases this with h | h
    · exact absurd (cap_one_subset_upper h) (by simp [equatorSurface, h0])
    · exact absurd (cap_neg_subset_lower h) (by simp [equatorSurface, h0])

/-- The vertical unit vectors along the equatorial disc. -/
def upNormal (x : equatorSurface.Surface) :
    TangentSpace (𝓡∂ 3) (equatorSurface.tube (x, 0)) :=
  ballFlow (equatorSurface.tube (x, 0))

theorem ambientFlow_equator (x : ClosedBall 2) :
    ambientFlow (sliceMap 2⁻¹ 0 (x, 0)).val = !₂[0, 0, 1] := by
  simp [ambientFlow, sliceMap, val_slice, slicePoint_apply_two]

theorem mvfderiv_sliceMap_vertical (x : ClosedBall 2) :
    mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → _) (sliceMap 2⁻¹ 0 (x, 0))
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (sliceMap 2⁻¹ 0) (x, 0)
          ((0 : EuclideanSpace ℝ (Fin 2)), (2 : ℝ))) = !₂[0, 0, 1] := by
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun s : ℝ => (x, s)) 0 :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hs : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (sliceMap 2⁻¹ 0) (x, (0 : ℝ)) :=
    (contMDiff_sliceMap 2⁻¹ 0 _).mdifferentiableAt (by simp)
  have hv := (ClosedBall.contMDiff_val (sliceMap 2⁻¹ 0 (x, 0))).mdifferentiableAt
    (n := ∞) (by simp)
  have h1 := mfderiv_comp (I' := 𝓡∂ 3) (0 : ℝ) hv (hs.comp (0 : ℝ) hc)
  rw [mfderiv_comp (0 : ℝ) hs hc, mfderiv_prod_right, mfderiv_eq_fderiv] at h1
  have h2 : HasDerivAt (fun s : ℝ => slicePoint (x.val, s)) !₂[0, 0, 1] 0 := by
    have hv : HasDerivAt (fun s : ℝ => (!₂[x.val 0, x.val 1, s] : EuclideanSpace ℝ (Fin 3)))
        !₂[0, 0, 1] 0 := by
      refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) (hasDerivAt_pi.2 fun i => ?_)
      fin_cases i
      exacts [hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_id _]
    have hd : HasDerivAt (fun s : ℝ => (Real.sqrt (1 + s ^ 2))⁻¹) 0 0 :=
      (((((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1).sqrt (by simp)).inv (by simp)).congr_deriv
        (by simp)
    exact (hd.smul hv).congr_deriv (by simp)
  have h3 : (ClosedBall.val ∘ sliceMap 2⁻¹ 0 ∘ fun s : ℝ => (x, s)) =
      fun s : ℝ => slicePoint (x.val, s / 2) := by
    funext s; simp [sliceMap, val_slice]; ring_nf
  have h4 : HasDerivAt (fun s : ℝ => slicePoint (x.val, s / 2))
      ((2⁻¹ : ℝ) • !₂[0, 0, 1]) 0 :=
    (HasDerivAt.scomp (g₁ := fun s : ℝ => slicePoint (x.val, s)) (g₁' := !₂[0, 0, 1]) (0 : ℝ)
      (by simpa using h2) ((hasDerivAt_id (0 : ℝ)).div_const 2)).congr_deriv (by norm_num)
  rw [h3, h4.hasFDerivAt.fderiv] at h1
  refine (congrArg (fun L => L (2 : ℝ)) h1).symm.trans ?_
  exact (ContinuousLinearMap.toSpanSingleton_apply (R₁ := ℝ) (2⁻¹ • !₂[(0 : ℝ), 0, 1] :
    EuclideanSpace ℝ (Fin 3)) 2).trans ((smul_smul _ _ _).trans (by norm_num))

/-- The class of the standard field is outer for the equatorial disc. -/
theorem isOuter_ballSpinc : equatorSurface.IsOuter ballSpinc := by
  refine ⟨ballFlow, isBoundaryCompatible_ballFlow, rfl, upNormal, ⟨?_, fun x => ?_, fun x hx => ?_⟩,
    fun x => ?_⟩
  · exact contMDiff_ballFlow.continuous.comp
      ((contMDiff_sliceMap 2⁻¹ 0).continuous.comp (continuous_id.prodMk continuous_const))
  · refine ⟨((0 : EuclideanSpace ℝ (Fin 2)), (2 : ℝ)), (two_pos : (0 : ℝ) < 2),
      (ClosedBall.bijective_mvfderiv_val _).1 ?_⟩
    exact (mvfderiv_sliceMap_vertical x).trans
      ((mvfderiv_val_ballFlow _).trans (ambientFlow_equator x)).symm
  · have hn : ‖(sliceMap 2⁻¹ 0 (x, 0)).val‖ = 1 := by
      have := (sliceMap_mem_boundary_iff 2⁻¹ 0 (x, 0)).2 hx
      rwa [ClosedBall.boundary_eq] at this
    have h0 : ⟪ambientFlow (sliceMap 2⁻¹ 0 (x, 0)).val, (sliceMap 2⁻¹ 0 (x, 0)).val⟫ = 0 := by
      rw [inner_ambientFlow]
      simp [sliceMap, val_slice, slicePoint_apply_two]
    refine ⟨fun h => ?_, fun _ h => ?_, fun i z t ht he => ?_⟩
    rotate_left 2
    · -- the circle stays away from the edges
      have h2 : (band (z, t)).val 2 = 0 := by
        rw [show band (z, t) = sliceMap 2⁻¹ 0 (x, 0) from he]
        simp [sliceMap, val_slice, slicePoint_apply_two]
      have e : t = 0 := strictMono_heightFun.injective (by
        rw [show t / Real.sqrt (1 + t ^ 2) = (band (z, t)).val 2 from
          (bandPoint_apply_two (z, t)).symm, h2]
        simp)
      rcases ht with rfl | rfl <;> norm_num at e
    all_goals have h := (ClosedBall.isOutwardPointing_iff_inner_pos hn _).1 h
    · change 0 < ⟪mvfderiv (𝓡∂ 3) _ _ (ballFlow _), _⟫ at h
      rw [mvfderiv_val_ballFlow] at h
      exact h.ne' h0
    · change 0 < ⟪mvfderiv (𝓡∂ 3) _ _ (-ballFlow _), _⟫ at h
      rw [map_neg, inner_neg_left, mvfderiv_val_ballFlow] at h
      simp [h0] at h
  · rintro ⟨c, hc, h⟩
    have h1 : (1 + c) • ballFlow (equatorSurface.tube (x, 0)) = 0 := by
      rw [add_smul, one_smul]
      nth_rewrite 1 [h]
      simp [upNormal]
    exact ballFlow_ne_zero _ ((smul_eq_zero.1 h1).resolve_left (by linarith))

/-- Non-example: the ball is not its own decomposition along the equatorial disc, whose
complement is disconnected. -/
theorem not_isDecomposition_equatorSurface : ¬ equatorSurface.IsDecomposition ballSutured := by
  rintro ⟨h, he, hrange, -⟩
  have hc : IsPreconnected equatorSurface.cut :=
    hrange ▸ isPreconnected_range he.continuous
  have hout : ∀ q : ClosedBall 3, ∀ σ : ℝ, σ ^ 2 = 1 → q.val 2 = σ → q ∈ equatorSurface.cut := by
    rintro q σ hσ hq ⟨⟨x, t⟩, -, he⟩
    have : (sliceMap 2⁻¹ 0 (x, t)).val 2 ^ 2 < 1 := sq_slicePoint_two_lt _
    rw [show sliceMap 2⁻¹ 0 (x, t) = q from he, hq, hσ] at this
    exact lt_irrefl _ this
  let N : ClosedBall 3 := ClosedBall.mk !₂[0, 0, 1]
    (by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three])
  let S : ClosedBall 3 := ClosedBall.mk !₂[0, 0, -1]
    (by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three])
  obtain ⟨q, hq, hq0⟩ := hc.intermediate_value
    (hout S (-1) (by norm_num) (by simp [S])) (hout N 1 (by norm_num) (by simp [N]))
    continuous_height.continuousOn (show (0 : ℝ) ∈ Icc (S.val 2) (N.val 2) by simp [S, N])
  have h0 : q.val 2 ^ 2 < 1 := by simp [show q.val 2 = 0 from hq0]
  refine hq ⟨(ClosedBall.mk (sliceBack q.val).1 (norm_sliceBack_le h0 q.norm_val_le), 0),
    by simp, ClosedBall.ext ?_⟩
  have : (sliceBack q.val).2 = 0 := by simp [sliceBack, show q.val 2 = 0 from hq0]
  simp [equatorSurface, sliceMap, val_slice]
  rw [← this]
  exact slicePoint_sliceBack h0

/-- Non-example: a neighbourhood of the equatorial disc whose sides reach `R₊` and `R₋` is not a
product neighbourhood of a decomposing surface. -/
theorem not_isDecomposingTube_wide : ¬ IsDecomposingTube ballSutured (sliceMap 2 0) := fun h => by
  have hb : rimPoint 1 ∈ (𝓡∂ 2).boundary (ClosedBall 2) := by
    rw [ClosedBall.boundary_eq]
    simp [rimPoint, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have := ((h.2.2.2.2.2.1 (rimPoint 1) hb 1 ⟨by norm_num, le_rfl⟩).1).1 (by
    rw [show ballSutured.rPlus = cap 1 from rfl, sliceMap, slice_rimPoint, band_mem_cap_one]
    norm_num)
  rw [show ballSutured.rPlus = cap 1 from rfl, sliceMap, slice_rimPoint, band_mem_cap_one] at this
  norm_num at this

/-- The sides of the neighbourhood of width one of the equatorial disc meet the boundary in the
open annulus only. -/
theorem side_equatorSurface_inter_surfaceR (σ : ℤˣ) :
    equatorSurface.side σ ∩ ballSutured.surfaceR = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro - ⟨⟨⟨x, t⟩, (ht : t = -((σ : ℤ) : ℝ)), rfl⟩, hR⟩
  change sliceMap 2⁻¹ 0 (x, t) ∈ cap 1 ∪ cap (-1) at hR
  obtain ⟨z, hz⟩ := slice_mem_sphere (x := x) (c := 0 + 2⁻¹ * t) (by
    rcases hR with h | h <;> exact h.1)
  rw [sliceMap, hz, mem_union, band_mem_cap_one, band_mem_cap_neg, ht] at hR
  rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num at hR

/-- The points of the tube of the equatorial disc over a set of parameters, by their heights. -/
theorem equatorSurface_tube_image (T : Set ℝ) :
    equatorSurface.tube '' {p | p.2 ∈ T} =
      {q | ∃ t ∈ T, q.val 2 = bandHeight (2⁻¹ * t)} := by
  ext q
  constructor
  · rintro ⟨⟨x, t⟩, ht, rfl⟩
    refine ⟨t, ht, ?_⟩
    show (slice (x, 0 + 2⁻¹ * t)).val 2 = _
    rw [val_slice, slicePoint_apply_two, zero_add, bandHeight]
  · rintro ⟨t, ht, hq⟩
    have hlt : q.val 2 ^ 2 < 1 := by
      have := abs_lt.1 (abs_bandHeight_lt_one (2⁻¹ * t))
      rw [hq]; nlinarith
    let x : ClosedBall 2 := ClosedBall.mk (sliceBack q.val).1 (norm_sliceBack_le hlt q.norm_val_le)
    have e : (sliceBack q.val).2 = 2⁻¹ * t := by
      have h2 := slicePoint_apply_two (sliceBack q.val)
      rw [slicePoint_sliceBack hlt, hq, bandHeight] at h2
      exact (strictMono_heightFun.injective h2).symm
    refine ⟨(x, t), ht, ClosedBall.ext ?_⟩
    show slicePoint (x.val, 0 + 2⁻¹ * t) = q.val
    rw [zero_add, ← e]
    exact slicePoint_sliceBack hlt

theorem side_equatorSurface_eq (σ : ℤˣ) :
    equatorSurface.side σ = {q | q.val 2 = -signVal σ * cutHeight} := by
  rw [DecomposingSurface.side]
  refine (equatorSurface_tube_image {-((σ : ℤ) : ℝ)}).trans ?_
  ext q
  simp only [mem_singleton_iff, exists_eq_left, mem_ofPred_eq]
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp [cutHeight, bandHeight_neg, signVal]

theorem cut_equatorSurface_eq : equatorSurface.cut = {q | cutHeight ≤ |q.val 2|} := by
  rw [DecomposingSurface.cut, equatorSurface_tube_image]
  ext q
  simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_and]
  constructor
  · intro h
    by_contra hlt
    obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 hlt)
    have hlt1 : q.val 2 ^ 2 < 1 := by nlinarith [sq_cutHeight, cutHeight_pos]
    have hc : cutHeight = bandHeight 2⁻¹ := rfl
    have hs := slicePoint_apply_two (sliceBack q.val)
    rw [slicePoint_sliceBack hlt1] at hs
    rw [hc, ← bandHeight_neg] at h1
    rw [hc] at h2
    rw [hs] at h1 h2
    replace h1 := bandHeight_lt_iff.1 h1
    replace h2 := bandHeight_lt_iff.1 h2
    refine h (2 * (sliceBack q.val).2) ⟨by linarith, by linarith⟩ ?_
    rw [← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul, hs]
    rfl
  · intro h t ht he
    rw [he, le_abs, cutHeight, ← bandHeight_neg, bandHeight_le_iff, bandHeight_le_iff] at h
    rcases h with h | h <;> linarith [ht.1, ht.2]

theorem closure_diff_annuli (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    closure (cap σ \ ballSutured.annuli) = cap σ := by
  refine subset_antisymm (closure_minimal sdiff_subset (isClosed_cap σ)) fun q hq => ?_
  by_cases h : q ∈ ballSutured.annuli
  · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 h
    have htσ : t = σ := by
      rcases hσ with rfl | rfl
      · exact le_antisymm ht.2 ((band_mem_cap_one _).1 hq)
      · exact le_antisymm ((band_mem_cap_neg _).1 hq) ht.1
    subst htσ
    refine mem_closure_of_tendsto (f := fun s : ℝ => band (z, t * s)) (b := 𝓝[>] 1) ?_ ?_
    · have hc : Continuous fun s : ℝ => band (z, t * s) :=
        band_isEmbedding.continuous.comp
          (continuous_const.prodMk (continuous_const.mul continuous_id))
      have h1 := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
      rw [mul_one] at h1
      exact h1
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      refine ⟨?_, fun hA => ?_⟩
      · rcases hσ with rfl | rfl
        · exact (band_mem_cap_one _).2 (by linarith)
        · exact (band_mem_cap_neg _).2 (by linarith)
      · obtain ⟨j, p, hp, he⟩ := mem_iUnion.1 hA
        have := congrArg Prod.snd (band_injective he)
        have hp' : p.2 ∈ Icc (-1 : ℝ) 1 := hp
        rw [show p.2 = _ from this] at hp'
        rcases hσ with rfl | rfl <;> linarith [hp'.1, hp'.2]
  · exact subset_closure ⟨hq, h⟩

/-- The cap and the face of one side are the closure of what lies off the annuli. -/
theorem closure_sdiff_equator (σ : ℤˣ) :
    closure ((cap (signVal σ) ∩ equatorSurface.cut ∪ equatorSurface.side σ) \
        (ballSutured.annuli ∩ equatorSurface.cut)) =
      cap (signVal σ) ∪ equatorSurface.side σ := by
  have hσ := signVal_cases σ
  have hsub : cap (signVal σ) ⊆ equatorSurface.cut := fun q hq => by
    rw [cut_equatorSurface_eq]
    have : cutHeight ≤ (Real.sqrt 2)⁻¹ := le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      (by rw [sq_cutHeight, sq_inv_sqrt_two]; norm_num)
    rcases hσ with h | h <;> rw [cap, h] at hq <;> simp only [mem_ofPred_eq, le_abs]
    exacts [Or.inl (by linarith [hq.2]), Or.inr (by linarith [hq.2])]
  rw [inter_eq_left.2 hsub]
  refine subset_antisymm (closure_minimal sdiff_subset ((isClosed_cap _).union ?_)) ?_
  · rw [side_equatorSurface_eq]
    exact isClosed_eq continuous_height continuous_const
  rw [union_sdiff_distrib, closure_union]
  refine union_subset_union ?_ fun q hq => ?_
  · refine (closure_diff_annuli _ hσ).ge.trans (closure_mono ?_)
    exact sdiff_subset_sdiff_right inter_subset_left
  · rw [side_equatorSurface_eq] at hq ⊢
    refine mem_closure_of_tendsto (b := 𝓝[<] (1 : ℝ))
      (f := fun l : ℝ => if hl : |l| ≤ 1 then ClosedBall.mk
        !₂[l * q.val 0, l * q.val 1, q.val 2] (by
          have h1 := norm_sq_eq (!₂[l * q.val 0, l * q.val 1, q.val 2] : EuclideanSpace ℝ (Fin 3))
          have h2 := axisSq_add_sq_le q.norm_val_le
          have h3 : l ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one l).2 hl
          simp [mul_pow] at h1
          rw [axisSq] at h2
          have h4 := mul_le_of_le_one_left (sq_nonneg (q.val 0)) h3
          have h5 := mul_le_of_le_one_left (sq_nonneg (q.val 1)) h3
          nlinarith [norm_nonneg
            (!₂[l * q.val 0, l * q.val 1, q.val 2] : EuclideanSpace ℝ (Fin 3))])
        else q) ?_ ?_
    · refine (ClosedBall.isEmbedding_val.tendsto_nhds_iff).2 ?_
      have hc : Continuous fun l : ℝ =>
          (!₂[l * q.val 0, l * q.val 1, q.val 2] : EuclideanSpace ℝ (Fin 3)) := by
        refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.continuous.comp
          (continuous_pi fun i => ?_)
        fin_cases i
        exacts [continuous_id.mul continuous_const, continuous_id.mul continuous_const,
          continuous_const]
      have ht := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
      rw [show (!₂[(1 : ℝ) * q.val 0, 1 * q.val 1, q.val 2] : EuclideanSpace ℝ (Fin 3)) = q.val by
        ext i; fin_cases i <;> simp] at ht
      refine ht.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with l hl
      rw [Function.comp_apply, dif_pos (abs_le.2 ⟨by linarith [hl.1], hl.2.le⟩), ClosedBall.val_mk]
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with l hl
      rw [dif_pos (abs_le.2 ⟨by linarith [hl.1], hl.2.le⟩)]
      refine ⟨by simpa using hq, fun hA => ?_⟩
      have hn := hA.1
      rw [annuli_ballSutured] at hn
      have h1 := sum_sq_of_norm_eq_one hn.1
      simp [mul_pow] at h1
      have h2 := axisSq_add_sq_le q.norm_val_le
      rw [axisSq] at h2
      have hq2 : q.val 2 ^ 2 = 1 / 5 := by
        rw [show q.val 2 = _ from hq, mul_pow, neg_sq, sq (signVal σ), signVal_mul_self, one_mul,
          sq_cutHeight]
      have hl2 : l ^ 2 < 1 := by nlinarith [hl.1, hl.2]
      rcases (add_nonneg (sq_nonneg (q.val 0)) (sq_nonneg (q.val 1))).eq_or_lt with h0 | h0
      · nlinarith [mul_eq_zero_of_right (l ^ 2) h0.symm]
      · nlinarith [mul_lt_of_lt_one_left h0 hl2]

/-- Example: the decomposition along the equatorial disc is two balls with one suture each. -/
theorem isDecomposition_equatorSurface : equatorSurface.IsDecomposition twoBalls := by
  have hdom : IsEmpty (↥((equatorSurface.side 1 ∩ ballSutured.rMinus) ∪
      (equatorSurface.side (-1) ∩ ballSutured.rPlus)) × Icc (-1 : ℝ) 1) :=
    ⟨fun z => by
      obtain ⟨⟨q, hq⟩, -⟩ := z
      rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (side_equatorSurface_inter_surfaceR 1).subset ⟨h1, Or.inr h2⟩
      · exact (side_equatorSurface_inter_surfaceR (-1)).subset ⟨h1, Or.inl h2⟩⟩
  have hcut : range twoBallsMap = equatorSurface.cut :=
    range_twoBallsMap.trans cut_equatorSurface_eq.symm
  have hA : twoBallsMap '' twoBalls.annuli = ballSutured.annuli ∩ equatorSurface.cut := by
    rw [twoBallsMap_image_annuli, annuli_ballSutured, cut_equatorSurface_eq]
    ext q
    have h : q.val 2 ^ 2 ≤ 1 / 2 ↔ |q.val 2| ≤ (Real.sqrt 2)⁻¹ := by
      rw [← sq_inv_sqrt_two]
      exact ⟨fun h => abs_le_of_sq_le_sq h (by positivity),
        fun h => sq_abs (q.val 2) ▸ pow_le_pow_left₀ (abs_nonneg _) h 2⟩
    simp only [mem_inter_iff, mem_ofPred_eq, h]
    tauto
  refine ⟨twoBallsMap, isEmbedding_twoBallsMap, hcut, contMDiffOn_twoBallsMap,
    fun p hp v hv => isPositiveFrame_twoBallsMap hp hv, isEmptyElim,
    ⟨⟨Subsingleton.elim _ _⟩, fun z => isEmptyElim z⟩, fun z => ?_, fun a => isEmptyElim a,
    ?_, ?_, ?_, ?_⟩
  · exact isEmptyElim (z, (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1))
  · simp [range_eq_empty]
  · simp only [show ballSutured.tori = ∅ from rfl, show twoBalls.tori = ∅ from rfl, union_empty]
    rw [hA, range_eq_empty, union_empty]
  · simp only [show ballSutured.tori = ∅ from rfl, union_empty]
    rw [range_eq_empty, union_empty, twoBallsMap_image_rPlus]
    have h := closure_sdiff_equator 1
    rw [side_equatorSurface_eq] at h ⊢
    rw [signVal_one] at h ⊢
    simp only [neg_mul, one_mul] at h ⊢
    exact h.symm
  · simp only [show ballSutured.tori = ∅ from rfl, union_empty]
    rw [range_eq_empty, union_empty, twoBallsMap_image_rMinus, union_comm]
    have h := closure_sdiff_equator (-1)
    rw [side_equatorSurface_eq] at h ⊢
    rw [signVal_neg_one] at h ⊢
    simp only [neg_neg, one_mul] at h ⊢
    exact h.symm

/-! ### The meridian disc -/

theorem collar_image_ballSutured (i : Fin ballSutured.numAnnuli) :
    ballSutured.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} = band '' {p | p.2 ∈ Icc (-1 : ℝ) 1} :=
  rfl

theorem isCrossingArc_meridianArc (i : Fin ballSutured.numAnnuli) (w : Circle) :
    IsCrossingArc ballSutured i (meridianArc w) := by
  refine ⟨⟨(isEmbedding_meridianArc w).toHomeomorph, w, w, ?_, ?_⟩, w, ?_, fun z hz => ?_⟩
  · show band (w, 2 * ((0 : unitInterval) : ℝ) - 1) = band (w, -1)
    simp
  · show band (w, 2 * ((1 : unitInterval) : ℝ) - 1) = band (w, 1)
    norm_num
  · exact band_mem_meridianArc_iff.2 ⟨rfl, by norm_num⟩
  · exact (band_mem_meridianArc_iff.1 hz).1

/-- Example: the vertical disc through the axis, whose boundary crosses the annulus in two arcs,
each meeting the suture once: a product disc. -/
def meridianDisc : DecomposingSurface ballSutured where
  Surface := ClosedBall 2
  tube := meridianMap
  isDecomposingTube := by
    refine ⟨contMDiff_meridianMap, isOpenEmbedding_meridianMap, bijective_mfderiv_meridianMap,
      meridianMap_mem_boundary_iff, fun y hy => (show y ∈ (∅ : Set (ClosedBall 3)) from hy.2).elim,
      fun x hx t _ => ?_, fun i y hy => Or.inl ?_⟩
    · rw [ClosedBall.boundary_eq] at hx
      obtain ⟨a, b, c⟩ := meridianMap_height_iff hx t
      obtain ⟨a', b', c'⟩ := meridianMap_height_iff hx 0
      have hn : ∀ t, ‖(meridianMap (x, t)).val‖ = 1 := fun t =>
        (norm_meridianMap_eq_one_iff (x, t)).2 hx
      rw [show ballSutured.rPlus = cap 1 from rfl, show ballSutured.rMinus = cap (-1) from rfl,
        annuli_ballSutured]
      simp only [cap, mem_ofPred_eq, one_mul, neg_one_mul, le_neg, hn, true_and]
      exact ⟨a.trans a'.symm, b.trans b'.symm, c.trans c'.symm⟩
    · rw [meridianMap_image_zero, collar_image_ballSutured] at hy ⊢
      obtain ⟨w, hw, e⟩ := connectedComponentIn_meridian hy
      rw [e]
      exact isCrossingArc_meridianArc i w

theorem carrier_meridianDisc : meridianDisc.carrier = {q | q.val 0 = 0} := meridianMap_image_zero

/-- The meridian disc crosses the suture in two points. -/
theorem meridianDisc_inter_suture (z : Circle) :
    ballSutured.suture ⟨0, Nat.one_pos⟩ z ∈ meridianDisc.carrier ↔ (z : ℂ).re = 0 := by
  rw [carrier_meridianDisc]
  show (band (z, 0)).val 0 = 0 ↔ _
  simp [band, bandPoint]

/-- A vertical disc of the ball with one suture is a decomposing surface. -/
theorem exists_surface_meridian :
    ∃ S : DecomposingSurface ballSutured, S.carrier = {q | q.val 0 = 0} :=
  ⟨meridianDisc, carrier_meridianDisc⟩

theorem side_meridianDisc (σ : ℤˣ) :
    meridianDisc.side σ = {q | q.val 0 = -signVal σ * meridianCut} := by
  rw [DecomposingSurface.side]
  refine (meridianMap_image {-((σ : ℤ) : ℝ)}).trans ?_
  ext q
  simp only [mem_singleton_iff, exists_eq_left, mem_ofPred_eq]
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp [meridianCut, meridianWidth, bandHeight_neg, neg_div, signVal]

theorem cut_meridianDisc : meridianDisc.cut = {q | meridianCut ≤ |q.val 0|} := by
  rw [DecomposingSurface.cut]
  show (meridianMap '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ = _
  rw [meridianMap_image]
  have hmono : StrictMono fun t => bandHeight (meridianWidth t) := fun a b h =>
    bandHeight_lt_iff.2 (strictMono_meridianWidth h)
  have h1 : meridianCut = bandHeight (meridianWidth 1) := rfl
  have hn : -meridianCut = bandHeight (meridianWidth (-1)) := by
    simp [meridianCut, meridianWidth, bandHeight_neg, neg_div]
  ext q
  simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_and]
  refine ⟨fun h => ?_, fun h t ht he => ?_⟩
  · by_contra hlt
    obtain ⟨a, b⟩ := abs_lt.1 (not_le.1 hlt)
    have hc : Continuous fun t => bandHeight (meridianWidth t) := by
      have e : (fun t => bandHeight (meridianWidth t)) =
          fun t => meridianWidth t / Real.sqrt (1 + meridianWidth t ^ 2) := rfl
      rw [e]
      exact contDiff_meridianWidth.continuous.div
        (continuous_const.add (contDiff_meridianWidth.continuous.pow 2)).sqrt
          fun t => (Real.sqrt_pos.2 (by positivity)).ne'
    rw [hn] at a
    rw [h1] at b
    obtain ⟨t, ht, he⟩ := intermediate_value_Ioo (show (-1 : ℝ) ≤ 1 by norm_num) hc.continuousOn
      ⟨a, b⟩
    exact h t ht he.symm
  · rw [he, le_abs, le_neg, h1] at h
    rcases h with h | h
    · exact (hmono ht.2).not_ge h
    · rw [← h1, hn] at h
      exact (hmono ht.1).not_ge h

/-- Example: the decomposition along the meridian disc, a product disc, is two balls with one
suture each; the band about the two arcs of the sides in `R₋` and `R₊` ends on the old annulus. -/
theorem isDecomposition_meridianDisc : meridianDisc.IsDecomposition productPair := by
  obtain ⟨hA, hP, hM⟩ := productMap_images
  have hdom : (meridianDisc.side 1 ∩ ballSutured.rMinus) ∪
      (meridianDisc.side (-1) ∩ ballSutured.rPlus) = rimArcs := by
    rw [side_meridianDisc, side_meridianDisc, show ballSutured.rPlus = cap 1 from rfl,
      show ballSutured.rMinus = cap (-1) from rfl, signVal_one, signVal_neg_one]
    ext q
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, cap, rimArcs, neg_mul, one_mul, neg_neg,
      le_neg]
    tauto
  set e := (Homeomorph.setCongr hdom).prodCongr (Homeomorph.refl (Icc (-1 : ℝ) 1))
  refine ⟨productMap, isClosedEmbedding_productMap.isEmbedding,
    range_productMap.trans cut_meridianDisc.symm, contMDiffOn_productMap,
    fun p hp v hv => isPositiveFrame_productMap hp hv, discBand ∘ e,
    isEmbedding_discBand.comp e.isEmbedding, fun z => discBand_zero (Homeomorph.setCongr hdom z),
    fun a h => mem_annuli_of_discBand (e a) h, ?_, ?_, ?_, ?_⟩
  all_goals rw [e.surjective.range_comp]
  · exact range_discBand_subset_image_boundary
  all_goals
    simp only [show ballSutured.tori = ∅ from rfl, show productPair.tori = ∅ from rfl, union_empty,
      cut_meridianDisc, side_meridianDisc, show ballSutured.rPlus = cap 1 from rfl,
      show ballSutured.rMinus = cap (-1) from rfl, signVal_one, signVal_neg_one, neg_mul, one_mul,
      neg_neg]
  exacts [hA, hP, hM]

/-- Cut along a product disc, the ball with one suture falls into two such balls. -/
theorem exists_isDecomposition_meridian :
    ∃ S : DecomposingSurface ballSutured,
      S.carrier = {q | q.val 0 = 0} ∧ S.IsDecomposition productPair :=
  ⟨meridianDisc, carrier_meridianDisc, isDecomposition_meridianDisc⟩

/-- In a decomposition the curves along which the band runs can end on the old annuli, as they do
for a product disc. -/
theorem exists_isDecomposition_band_meets_annuli :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (S : DecomposingSurface γ)
      (X' : Type) (_ : TopologicalSpace X') (_ : ChartedSpace (EuclideanHalfSpace 3) X')
      (_ : IsManifold (𝓡∂ 3) ∞ X') (_ : CompactSpace X') (_ : T2Space X')
      (o' : Manifold.Orientation (𝓡∂ 3) X') (γ' : SuturedManifold o'),
        S.IsDecomposition γ' ∧
          (((S.side 1 ∩ γ.rMinus) ∪ (S.side (-1) ∩ γ.rPlus)) ∩ γ.annuli).Nonempty := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c ^ 2 = 31 / 66 := ⟨_, Real.sq_sqrt (by norm_num)⟩
  let v : EuclideanSpace ℝ (Fin 3) := !₂[meridianCut, c, (Real.sqrt 2)⁻¹]
  have hv : ‖v‖ = 1 := norm_eq_one_of_sum_sq (by
    simp [v, sq_meridianCut, hc]
    norm_num)
  refine ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, ballSutured, meridianDisc, ClosedBall 3 ⊕ ClosedBall 3, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, _, productPair, isDecomposition_meridianDisc,
    ClosedBall.mk v hv.le, Or.inr ⟨?_, hv, ?_⟩, ?_⟩
  · rw [side_meridianDisc, signVal_neg_one]
    simp [v]
  · simp [v]
  · rw [annuli_ballSutured_eq]
    exact ⟨hv, by simp [v], by simp [v]⟩

/-- **Annuli that the surface misses survive.**  If the neighbourhood of the surface misses the
annuli, the decomposition has at least as many annuli, unless it has tori: no band about a new
suture joins two old annuli. -/
theorem numAnnuli_le_of_isDecomposition {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o} (S : DecomposingSurface γ)
    {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
    [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
    {o' : Manifold.Orientation (𝓡∂ 3) M'} (γ' : SuturedManifold o') (hS : S.IsDecomposition γ')
    (hγ : Disjoint (S.tube '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) γ.annuli) (hT : γ'.tori = ∅) :
    γ.numAnnuli ≤ γ'.numAnnuli := by
  obtain ⟨h, he, -, -, -, d, hd, hd0, hdA, -, hA, -, -⟩ := hS
  let A : Fin γ.numAnnuli → Set M := fun i => γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}
  have hcl : ∀ i, IsClosed (A i) := fun i => by
    have e : {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1 : ℝ) 1 := by ext; simp
    exact ((e ▸ isCompact_univ.prod isCompact_Icc).image (γ.collar i).contMDiff.continuous).isClosed
  have hside : ∀ σ : ℤˣ, S.side σ ⊆ S.tube '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := fun σ =>
    image_mono fun p (hp : p.2 = _) => by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [hp]
  have hsc : ∀ σ : ℤˣ, IsClosed (S.side σ) := fun σ => by
    rw [DecomposingSurface.side, show {p : S.Surface × ℝ | p.2 = -((σ : ℤ) : ℝ)} =
      univ ×ˢ {-((σ : ℤ) : ℝ)} by ext; simp]
    exact ((isCompact_univ.prod isCompact_singleton).image
      S.isDecomposingTube.1.continuous).isClosed
  have hC : CompactSpace ↥((S.side 1 ∩ γ.rMinus) ∪ (S.side (-1) ∩ γ.rPlus)) :=
    isCompact_iff_compactSpace.1 (((hsc 1).inter γ.isClosed_rMinus).union
      ((hsc (-1)).inter γ.isClosed_rPlus)).isCompact
  have hdn : Disjoint (range d) γ.annuli := disjoint_left.2 fun q ⟨a, ha⟩ hq => by
    have h1 := hdA a (ha ▸ hq)
    exact disjoint_left.1 hγ (a.1.2.elim (fun h => hside 1 h.1) fun h => hside (-1) h.1) h1
  have hAi : ∀ i, A i ⊆ γ.annuli := fun i => subset_iUnion A i
  have hmem : ∀ i, ∃ j, γ.collar i (1, 0) ∈ h '' (γ'.collar j '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) :=
    fun i => by
    have h0 : γ.collar i (1, 0) ∈ γ.annuli := hAi i ⟨(1, 0), by simp, rfl⟩
    have h1 : γ.collar i (1, 0) ∈ S.cut := fun ⟨p, hp, e⟩ =>
      disjoint_left.1 hγ ⟨p, Ioo_subset_Icc_self hp, e⟩ h0
    obtain ⟨p, hp, e⟩ := hA.ge (Or.inl ⟨Or.inl h0, h1⟩)
    rw [hT, union_empty] at hp
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    exact ⟨j, p, hj, e⟩
  choose f hf using hmem
  have hinj : Function.Injective f := by
    intro i i' hii
    by_contra hne
    have hI : IsPreconnected (h '' (γ'.collar (f i) '' {p | p.2 ∈ Icc (-1 : ℝ) 1})) := by
      have := preconnectedSpace_circle
      have e : {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1 : ℝ) 1 := by ext; simp
      exact ((e ▸ isPreconnected_univ.prod isPreconnected_Icc).image _
        (γ'.collar (f i)).contMDiff.continuous.continuousOn).image _ he.continuous.continuousOn
    let V : Set M := (⋃ k : {k // k ≠ i}, A k) ∪ γ.tori ∪ range d
    have hV : IsClosed V := ((isClosed_iUnion_of_finite fun k : {k // k ≠ i} => hcl k).union
      γ.isClosed_tori).union (isCompact_range hd.continuous).isClosed
    have hsub : h '' (γ'.collar (f i) '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) ⊆ A i ∪ V := by
      refine (image_mono ((subset_iUnion (fun j => γ'.collar j '' {p | p.2 ∈ Icc (-1 : ℝ) 1})
        (f i)).trans subset_union_left)).trans (hA.subset.trans ?_)
      rintro q (⟨hq | hq, -⟩ | hq)
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hq
        by_cases hki : k = i
        · exact Or.inl (hki ▸ hk)
        · exact Or.inr (Or.inl (Or.inl (mem_iUnion.2 ⟨⟨k, hki⟩, hk⟩)))
      · exact Or.inr (Or.inl (Or.inr hq))
      · exact Or.inr (Or.inr hq)
    obtain ⟨q, -, hq, hqV⟩ := isPreconnected_closed_iff.1 hI _ _ (hcl i) hV hsub
      ⟨_, hf i, (1, 0), by simp, rfl⟩ ⟨_, hii ▸ hf i', Or.inl (Or.inl (mem_iUnion.2
        ⟨⟨i', Ne.symm hne⟩, (1, 0), by simp, rfl⟩))⟩
    rcases hqV with (hqV | hqV) | hqV
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hqV
      exact disjoint_left.1 (γ.collar_disjoint k.2) (image_subset_range _ _ hk)
        (image_subset_range _ _ hq)
    · exact disjoint_left.1 (γ.disjoint_tori_collar i) hqV (image_subset_range _ _ hq)
    · exact disjoint_left.1 hdn hqV (hAi i hq)
  simpa using Fintype.card_le_of_injective f hinj

/-- An arc in the annulus from edge to edge that crosses the suture three times. -/
def snake : Set (ClosedBall 3) :=
  (fun θ : ℝ => band (Circle.exp θ, (θ ^ 3 - θ) / 6)) '' Icc (-2) 2

theorem exp_ne_exp_pi {θ : ℝ} (hθ : θ ∈ Icc (-2 : ℝ) 2) : Circle.exp θ ≠ Circle.exp Real.pi := by
  intro h
  have e := congrArg (fun w : Circle => Complex.arg (w : ℂ)) h
  have h3 := Real.two_le_pi
  rcases eq_or_ne θ (-Real.pi) with h' | h'
  · linarith [hθ.1, Real.pi_gt_three]
  · simp only [Circle.arg_exp (lt_of_le_of_ne (by linarith [hθ.1]) (Ne.symm h'))
      (by linarith [hθ.2]), Circle.arg_exp (by linarith) le_rfl] at e
    linarith [hθ.2, Real.pi_gt_three]

/-- Non-example: an arc from edge to edge that meets the suture three times is not where a
decomposing surface meets the annulus. -/
theorem not_exists_surface_snake :
    ¬ ∃ S : DecomposingSurface ballSutured,
      S.carrier ∩ band '' {p | p.2 ∈ Icc (-1 : ℝ) 1} = snake := by
  rintro ⟨S, hS⟩
  have hs : IsPreconnected snake := isPreconnected_Icc.image _
    (band_isEmbedding.continuous.comp (Circle.exp.continuous.prodMk
      (((continuous_id.pow 3).sub continuous_id).div_const 6))).continuousOn
  have h0 : band (Circle.exp 0, 0) ∈ snake := ⟨0, by norm_num, by norm_num⟩
  have h1 : band (Circle.exp 1, 0) ∈ snake := ⟨1, by norm_num, by norm_num⟩
  have h := S.isDecomposingTube.2.2.2.2.2.2 ⟨0, Nat.one_pos⟩ (band (Circle.exp 0, 0))
    (by rw [collar_image_ballSutured]; exact hS ▸ h0)
  rw [collar_image_ballSutured, show S.tube '' {p | p.2 = 0} ∩
    band '' {p | p.2 ∈ Icc (-1 : ℝ) 1} = snake from hS, hs.connectedComponentIn h0] at h
  rcases h with ⟨-, z, -, hz⟩ | ⟨-, hsep, -⟩
  · have e : Circle.exp 0 = Circle.exp 1 := (hz _ h0).trans (hz _ h1).symm
    have e' := congrArg (fun w : Circle => Complex.arg (w : ℂ)) e
    simp only [Circle.arg_exp (by linarith [Real.pi_pos]) Real.pi_pos.le,
      Circle.arg_exp (show -Real.pi < 1 by linarith [Real.pi_pos])
        (by linarith [Real.pi_gt_three])] at e'
    exact zero_ne_one e'
  · refine hsep (Circle.exp Real.pi) (Circle.exp Real.pi) ?_
    rw [collar_image_ballSutured]
    refine bottom_mem_connectedComponentIn fun u _ hu => ?_
    obtain ⟨θ, hθ, he⟩ := hu
    exact exp_ne_exp_pi hθ (congrArg Prod.fst (band_injective he))

/-- Non-example: an arc in the annulus with both ends on one edge is not where a decomposing surface
meets it, even if the arc meets the suture in exactly one point. -/
theorem exists_not_trace_of_one_edge (σ : ℤˣ) :
    ∃ C : Set (ClosedBall 3), (∃ (h : unitInterval ≃ₜ ↥C) (z z' : Circle),
        (h 0 : ClosedBall 3) = band (z, ((σ : ℤ) : ℝ)) ∧
          (h 1 : ClosedBall 3) = band (z', ((σ : ℤ) : ℝ))) ∧
      (∃! z : Circle, band (z, 0) ∈ C) ∧
        ¬ ∃ S : DecomposingSurface ballSutured,
          S.carrier ∩ band '' {p | p.2 ∈ Icc (-1 : ℝ) 1} = C := by
  obtain ⟨C, ⟨e, he⟩, hu, hC⟩ :=
    Checks.DecomposingSurface.exists_touching_arc ballSutured ⟨0, Nat.one_pos⟩ σ
  refine ⟨C, ⟨e, he⟩, hu, fun ⟨S, hS⟩ => ?_⟩
  have hc : IsPreconnected C := by
    have := isPreconnected_range (continuous_subtype_val.comp e.continuous)
    rwa [range_comp, e.range_coe, image_univ, Subtype.range_coe] at this
  have h := S.isDecomposingTube.2.2.2.2.2.2 ⟨0, Nat.one_pos⟩ (e 0)
    (by rw [collar_image_ballSutured]; exact hS ▸ (e 0).2)
  rw [collar_image_ballSutured, show S.tube '' {p | p.2 = 0} ∩ _ = C from hS,
    hc.connectedComponentIn (e 0).2] at h
  exact h.elim hC fun h => not_nonempty_homeomorph_circle_unitInterval ⟨h.1.some.symm.trans e.symm⟩

/-- A decomposing surface that is the equatorial disc as a set has its positive side upwards: its
boundary runs with the suture. -/
theorem positiveSide_equator :
    ∀ S : DecomposingSurface ballSutured, S.carrier = {q | q.val 2 = 0} →
      ∀ x ∈ (𝓡∂ 2).boundary S.Surface,
        ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, 0 < (S.tube (x, t)).val 2 := by
  intro S hS x hx
  have hC : IsPreconnected (band '' ((univ : Set Circle) ×ˢ {(0 : ℝ)})) :=
    isPreconnected_band_image isPreconnected_singleton
  have hset : S.tube '' {p | p.2 = 0} ∩ band '' {p | p.2 ∈ Icc (-1 : ℝ) 1} =
      band '' (univ ×ˢ {(0 : ℝ)}) := by
    rw [show S.tube '' {p | p.2 = 0} = _ from hS]
    ext q
    constructor
    · rintro ⟨hq, ⟨z, t⟩, -, rfl⟩
      refine ⟨(z, 0), ⟨trivial, rfl⟩, ?_⟩
      have e : t = 0 := strictMono_heightFun.injective (by
        rw [show t / Real.sqrt (1 + t ^ 2) = (band (z, t)).val 2 from
          (bandPoint_apply_two (z, t)).symm, hq]
        simp)
      rw [e]
    · rintro ⟨⟨z, t⟩, ⟨-, (rfl : t = 0)⟩, rfl⟩
      exact ⟨(bandPoint_apply_two (z, 0)).trans (by simp), (z, 0), by simp, rfl⟩
  have hy : S.tube (x, 0) ∈ band '' (univ ×ˢ {(0 : ℝ)}) := by
    have hn : (S.tube (x, 0)) ∈ (𝓡∂ 3).boundary (ClosedBall 3) :=
      (S.isDecomposingTube.2.2.2.1 (x, 0)).2 hx
    rw [ClosedBall.boundary_eq] at hn
    have h2 : (S.tube (x, 0)).val 2 = 0 := hS.subset ⟨(x, 0), rfl, rfl⟩
    obtain ⟨⟨z, t⟩, he⟩ := exists_band_eq_of_sq_lt hn (by rw [h2]; norm_num)
    have e : t = 0 := strictMono_heightFun.injective (by
      rw [show t / Real.sqrt (1 + t ^ 2) = (band (z, t)).val 2 from
        (bandPoint_apply_two (z, t)).symm, he, h2]
      simp)
    exact ⟨(z, 0), ⟨trivial, rfl⟩, e ▸ he⟩
  have h := S.isDecomposingTube.2.2.2.2.2.2 ⟨0, Nat.one_pos⟩ (S.tube (x, 0))
    ⟨⟨(x, 0), rfl, rfl⟩, by
      rw [collar_image_ballSutured]; exact hset.ge hy |>.2⟩
  rw [collar_image_ballSutured, hset, hC.connectedComponentIn hy] at h
  rcases h with ⟨⟨g, z, -, hg, -⟩, -⟩ | ⟨-, -, hside⟩
  · obtain ⟨⟨w, t⟩, ⟨-, (rfl : t = 0)⟩, he⟩ := (g 0).2
    have e : ((0 : ℝ), ()) = ((-1 : ℝ), ()) :=
      Prod.ext (congrArg Prod.snd (band_injective (he.trans hg))) rfl
    norm_num at e
  · obtain ⟨ε, hε, h⟩ := hside x 1 hy
    refine ⟨ε, hε, fun t ht => ?_⟩
    have hm := h t ht
    rw [collar_image_ballSutured] at hm
    set D := band '' {p | p.2 ∈ Icc (-1 : ℝ) 1} \ band '' ((univ : Set Circle) ×ˢ {(0 : ℝ)})
    have htop : band (1, 1) ∈ D := ⟨⟨(1, 1), by simp, rfl⟩, by
      rintro ⟨⟨w, u⟩, ⟨-, (rfl : u = 0)⟩, he⟩
      exact zero_ne_one (congrArg Prod.snd (band_injective he))⟩
    refine forall_lt_of_isPreconnected isPreconnected_connectedComponentIn (fun q hq => ?_)
      (mem_connectedComponentIn htop) ?_ _ hm
    · obtain ⟨⟨⟨w, u⟩, -, rfl⟩, hnot⟩ := connectedComponentIn_subset D _ hq
      intro h0
      refine hnot ⟨(w, 0), ⟨trivial, rfl⟩, ?_⟩
      have e : u = 0 := strictMono_heightFun.injective (by
        rw [show u / Real.sqrt (1 + u ^ 2) = (band (w, u)).val 2 from
          (bandPoint_apply_two (w, u)).symm, h0]
        simp)
      rw [e]
    · show 0 < bandPoint (1, 1) 2
      rw [bandPoint_apply_two]; positivity

/-! ### The disc through `R₊` of the ball with a low annulus -/

/-- Over the rim, the neighbourhood of width one of the equatorial disc stays in `R₊` of the ball
with the low annulus. -/
theorem sliceMap_strata_low {x : ClosedBall 2} (hx : x ∈ (𝓡∂ 2).boundary (ClosedBall 2))
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    sliceMap 2⁻¹ 0 (x, t) ∈ lowBall.rPlus ∧ sliceMap 2⁻¹ 0 (x, t) ∉ lowBall.rMinus ∧
      sliceMap 2⁻¹ 0 (x, t) ∉ lowBall.annuli := by
  rw [ClosedBall.boundary_eq] at hx
  obtain ⟨z, hz⟩ := exists_circle_eq hx
  obtain rfl : x = rimPoint z := ClosedBall.ext hz
  have e : sliceMap 2⁻¹ 0 (rimPoint z, t) = band (z, 2⁻¹ * t) := by
    simp [sliceMap, slice_rimPoint]
  obtain ⟨h1, h2⟩ := ht
  rw [e, lowBall, annuli_bandBall]
  refine ⟨⟨norm_bandPoint _, ?_⟩, fun h => ?_, fun h => ?_⟩
  · rw [val_band_two, bandHeight_le_iff]; show (-1 : ℝ) ≤ 2⁻¹ * t; linarith
  · have h3 := h.2
    rw [val_band_two, bandHeight_le_iff] at h3
    change 2⁻¹ * t ≤ -2 at h3; linarith
  · have h3 := h.2.2
    rw [val_band_two, bandHeight_le_iff] at h3
    change 2⁻¹ * t ≤ -1 at h3; linarith

/-- Example: the equatorial disc of the ball with the low annulus, cooriented upwards; its
boundary is a circle in `R₊`. -/
def lowDisc : DecomposingSurface lowBall where
  Surface := ClosedBall 2
  tube := sliceMap 2⁻¹ 0
  isDecomposingTube := by
    refine ⟨contMDiff_sliceMap 2⁻¹ 0, isOpenEmbedding_sliceMap (by norm_num) 0,
      bijective_mfderiv_sliceMap (by norm_num) 0, sliceMap_mem_boundary_iff 2⁻¹ 0,
      fun y hy => (show y ∈ (∅ : Set (ClosedBall 3)) from hy.2).elim, fun x hx t ht => ?_,
      fun i y hy => ?_⟩
    · obtain ⟨a, b, c⟩ := sliceMap_strata_low hx ht
      obtain ⟨a', b', c'⟩ := sliceMap_strata_low hx (t := 0) (by norm_num)
      exact ⟨iff_of_true a a', iff_of_false b b', iff_of_false c c'⟩
    · obtain ⟨⟨⟨x, t⟩, (rfl : t = 0), rfl⟩, hA⟩ := hy
      have h : sliceMap 2⁻¹ 0 (x, 0) ∈ lowBall.annuli := mem_iUnion.2 ⟨i, hA⟩
      have hx : x ∈ (𝓡∂ 2).boundary (ClosedBall 2) := (sliceMap_mem_boundary_iff 2⁻¹ 0 (x, 0)).1 (by
        obtain ⟨p, -, hp⟩ := hA
        exact hp ▸ lowBall.collar_subset i (mem_range_self p))
      exact absurd h (sliceMap_strata_low hx (by norm_num)).2.2

theorem cut_lowDisc : lowDisc.cut = {q | cutHeight ≤ |q.val 2|} := cut_equatorSurface_eq

theorem side_lowDisc (σ : ℤˣ) : lowDisc.side σ = {q | q.val 2 = -signVal σ * cutHeight} :=
  side_equatorSurface_eq σ

/-- Only the upper copy meets the opposite side, in the circle about which the band lies. -/
theorem lowDisc_band_domain :
    (lowDisc.side 1 ∩ lowBall.rMinus) ∪ (lowDisc.side (-1) ∩ lowBall.rPlus) =
      {q | ‖q.val‖ = 1 ∧ q.val 2 = cutHeight} := by
  rw [side_lowDisc, side_lowDisc, signVal_one, signVal_neg_one]
  have hc := cutHeight_pos
  have h2 := cutHeight_lt_bandHeight_two
  ext q
  constructor
  · rintro (⟨h, -, h'⟩ | ⟨h, h'⟩)
    · change q.val 2 = -1 * cutHeight at h
      rw [bandHeight_neg] at h'; linarith
    · change q.val 2 = -(-1) * cutHeight at h
      exact ⟨h'.1, by linarith⟩
  · rintro ⟨hn, h⟩
    refine Or.inr ⟨show q.val 2 = -(-1) * cutHeight by linarith, hn, ?_⟩
    rw [bandHeight_neg, h]
    linarith [bandHeight_nonneg zero_le_one]

/-- Example: the decomposition along that disc is two balls with one suture each; the suture of
the upper one runs in a band about the circle in which the upper copy of the disc meets `R₊`. -/
theorem isDecomposition_lowDisc : lowDisc.IsDecomposition cornerPair := by
  have hcut : lowDisc.cut = range twoBallsMap := cut_lowDisc.trans range_twoBallsMap.symm
  let d := cornerBand ∘ Prod.map (Homeomorph.setCongr lowDisc_band_domain) (id : Icc (-1 : ℝ) 1 → _)
  have hrange : range d = range cornerBand :=
    ((Homeomorph.setCongr lowDisc_band_domain).surjective.prodMap
      Function.surjective_id).range_comp _
  have hupper : ∀ q ∈ range cornerBand, cutHeight ≤ q.val 2 := by
    rintro - ⟨a, rfl⟩
    have h := (signVal_mul_halfPoint_mem (σ := 1)
      (bandBetween (-sideWidth) sideWidth (rimLongitude a.1, (a.2 : ℝ))).norm_val_le).1
    rw [signVal_one, one_mul] at h
    exact h
  have hA : twoBallsMap '' (cornerPair.annuli ∪ cornerPair.tori) =
      ((lowBall.annuli ∪ lowBall.tori) ∩ lowDisc.cut) ∪ range d := by
    rw [show cornerPair.tori = ∅ from rfl, show lowBall.tori = ∅ from rfl, union_empty,
      union_empty, hrange, range_cornerBand, cornerPair, annuli_bandPair, image_union, image_image,
      image_image]
    simp only [twoBallsMap, Sum.elim_inl, Sum.elim_inr, halfMap_image_lowAnnulus]
    rw [union_comm]
    congr 1
    refine (inter_eq_left.2 ?_).symm
    intro q hq
    rw [cut_lowDisc]
    rw [lowBall, annuli_bandBall] at hq
    show cutHeight ≤ |q.val 2|
    have := hq.2.2
    rw [bandHeight_neg] at this
    exact le_abs.2 (Or.inr (by linarith [cutHeight_lt_bandHeight_one]))
  have hA' : twoBallsMap '' cornerPair.annuli =
      ((lowBall.annuli ∪ lowBall.tori) ∩ lowDisc.cut) ∪ range d := by
    rw [← hA, show cornerPair.tori = ∅ from rfl, union_empty]
  refine ⟨twoBallsMap, isEmbedding_twoBallsMap, hcut.symm, contMDiffOn_twoBallsMap,
    fun p hp v hv => isPositiveFrame_twoBallsMap hp hv, d,
    isEmbedding_cornerBand.comp ((Homeomorph.setCongr lowDisc_band_domain).isEmbedding.prodMap
      Topology.IsEmbedding.id), fun z => cornerBand_zero _, fun a ha => ?_, ?_, hA, ?_, ?_⟩
  · have h1 : cutHeight ≤ (d a).val 2 := hupper _ (hrange ▸ mem_range_self a)
    rw [lowBall, annuli_bandBall] at ha
    have h2 := ha.2.2
    rw [bandHeight_neg] at h2
    linarith [cutHeight_pos, bandHeight_nonneg zero_le_one]
  · refine (subset_union_right.trans hA.ge).trans (image_mono ?_)
    rw [show cornerPair.tori = ∅ from rfl, union_empty]
    refine iUnion_subset fun i => ?_
    rintro - ⟨p, -, rfl⟩
    exact cornerPair.collar_subset i (mem_range_self p)
  · rw [← hA', side_lowDisc, cut_lowDisc, ← cornerPair_rPlus_eq]
    congr 2
    ext q
    simp [signVal_one]
  · rw [← hA', side_lowDisc, cut_lowDisc, ← cornerPair_rMinus_eq]
    congr 2
    ext q
    simp [signVal_neg_one]

/-! ### Horizontal discs through the upper cap -/

theorem slice_two_notMem_annuli (x : ClosedBall 2) : slice (x, 2) ∉ ballSutured.annuli := by
  intro h
  rw [annuli_ballSutured] at h
  obtain ⟨z, hz⟩ := slice_mem_sphere h.1
  have h1 : bandPoint (z, 1) 2 < (slice (x, 2)).val 2 := by
    rw [hz]; exact (val_band_two_lt (z := z) (z' := z)).2 one_lt_two
  rw [bandPoint_apply_two, heightFun_one] at h1
  exact lt_irrefl _ (h1.trans_le ((le_abs_self _).trans h.2))

/-- Over the rim, the neighbourhood of width one of a disc at height two stays in the cap. -/
theorem sliceMap_strata_cap (σ : ℤˣ) {x : ClosedBall 2}
    (hx : x ∈ (𝓡∂ 2).boundary (ClosedBall 2)) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    let c := sliceMap (((σ : ℤ) : ℝ) / 2) 2
    (c (x, t) ∈ ballSutured.rPlus ↔ c (x, 0) ∈ ballSutured.rPlus) ∧
      (c (x, t) ∈ ballSutured.rMinus ↔ c (x, 0) ∈ ballSutured.rMinus) ∧
      (c (x, t) ∈ ballSutured.annuli ↔ c (x, 0) ∈ ballSutured.annuli) := by
  rw [ClosedBall.boundary_eq] at hx
  obtain ⟨z, hz⟩ := exists_circle_eq hx
  obtain rfl : x = rimPoint z := ClosedBall.ext hz
  simp only [sliceMap, slice_rimPoint, band_mem_annuli_iff, band_mem_cap_one, band_mem_cap_neg,
    show ballSutured.rPlus = cap 1 from rfl, show ballSutured.rMinus = cap (-1) from rfl,
    mem_Icc]
  obtain ⟨h1, h2⟩ := ht
  rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast <;>
    refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;>
    first | (constructor <;> linarith [h.1, h.2]) | linarith

/-- Examples: the discs at height two, cooriented up for `σ = 1` and down for `σ = -1`. -/
def capSurface (σ : ℤˣ) : DecomposingSurface ballSutured where
  Surface := ClosedBall 2
  tube := sliceMap (((σ : ℤ) : ℝ) / 2) 2
  isDecomposingTube := by
    have hσ : ((σ : ℤ) : ℝ) / 2 ≠ 0 := by simp
    refine ⟨contMDiff_sliceMap _ 2, isOpenEmbedding_sliceMap hσ 2,
      bijective_mfderiv_sliceMap hσ 2, sliceMap_mem_boundary_iff _ 2,
      fun y hy => (show y ∈ (∅ : Set (ClosedBall 3)) from hy.2).elim,
      fun x hx t ht => sliceMap_strata_cap σ hx ht, fun i y hy => ?_⟩
    obtain ⟨⟨⟨x, t⟩, (rfl : t = 0), rfl⟩, hA⟩ := hy
    have h : sliceMap (((σ : ℤ) : ℝ) / 2) 2 (x, 0) ∈ ballSutured.annuli := mem_iUnion.2 ⟨i, hA⟩
    exact absurd (by simpa [sliceMap] using h) (slice_two_notMem_annuli x)

theorem connectedComponentIn_surfaceR_of_mem_cap {v : ClosedBall 3} (hv : v ∈ cap 1) :
    connectedComponentIn ballSutured.surfaceR v = cap 1 := by
  obtain ⟨σ, hσ, he⟩ := connectedComponentIn_surfaceR (cap_subset_surfaceR (one_pow 2) hv)
  rcases sq_eq_one_iff.1 hσ with rfl | rfl
  · exact he
  · exact absurd (he ▸ mem_connectedComponentIn (cap_subset_surfaceR (one_pow 2) hv))
      (notMem_cap_neg hv)

theorem capSurface_trace (σ : ℤˣ) :
    (capSurface σ).carrier ∩ cap 1 = band '' (univ ×ˢ {(2 : ℝ)}) := by
  ext q
  constructor
  · rintro ⟨⟨⟨x, t⟩, (rfl : t = 0), rfl⟩, hn, -⟩
    obtain ⟨z, hz⟩ := slice_mem_sphere (x := x) (c := 2) (by simpa [capSurface, sliceMap] using hn)
    exact ⟨(z, 2), ⟨trivial, rfl⟩, by simp [capSurface, sliceMap, hz]⟩
  · rintro ⟨⟨z, t⟩, ⟨-, (rfl : t = 2)⟩, rfl⟩
    exact ⟨⟨(rimPoint z, 0), rfl, by simp [capSurface, sliceMap, slice_rimPoint]⟩,
      (band_mem_cap_one _).2 one_le_two⟩

/-- The part of the cap above height two. -/
def upperSide : Set (ClosedBall 3) :=
  {q | q ∈ cap 1 ∧ bandPoint (1, 2) 2 < q.val 2}

/-- The pole. -/
def northPole : ClosedBall 3 :=
  ClosedBall.mk !₂[0, 0, 1] (by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three])

theorem northPole_mem_upperSide : northPole ∈ upperSide := by
  refine ⟨⟨by simp [northPole, EuclideanSpace.norm_eq, Fin.sum_univ_three], ?_⟩, ?_⟩
  · simp [northPole]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
  · have := sq_slicePoint_two_lt ((rimPoint 1).val, 2)
    rw [show slicePoint ((rimPoint 1).val, 2) = bandPoint (1, 2) from
      congrArg ClosedBall.val (slice_rimPoint 1 2)] at this
    simp only [northPole, ClosedBall.val_mk, Matrix.cons_val]
    nlinarith

theorem isPreconnected_upperSide : IsPreconnected upperSide := by
  have hp := isPreconnected_band_image (isPreconnected_Ioi (a := (2 : ℝ)))
  refine hp.subset_closure ?_ fun q hq => ?_
  · rintro - ⟨⟨z, t⟩, ⟨-, ht : 2 < t⟩, rfl⟩
    exact ⟨(band_mem_cap_one _).2 (by linarith), (val_band_two_lt (z := 1) (z' := z)).2 ht⟩
  · obtain ⟨hn, hz⟩ := hq.1
    by_cases h : q.val 2 ^ 2 < 1
    · obtain ⟨⟨z, t⟩, rfl⟩ := exists_band_eq_of_sq_lt hn h
      exact subset_closure ⟨(z, t), ⟨trivial, (val_band_two_lt (z := 1) (z' := z)).1 hq.2⟩, rfl⟩
    · have hs := sum_sq_of_norm_eq_one hn
      have h01 : q.val 0 = 0 ∧ q.val 1 = 0 := by
        constructor <;> nlinarith [sq_nonneg (q.val 0), sq_nonneg (q.val 1)]
      have hpos : 0 < q.val 2 := lt_of_lt_of_le (show (0 : ℝ) < (Real.sqrt 2)⁻¹ by positivity)
        (by simpa using hz)
      have hq1 : q.val 2 = 1 := by
        nlinarith [sum_sq_of_norm_eq_one hn, h01.1, h01.2]
      refine mem_closure_of_tendsto (f := fun s : ℝ => band (1, s)) (b := Filter.atTop) ?_
        ((Filter.eventually_gt_atTop 2).mono fun s hs => ⟨(1, s), ⟨trivial, hs⟩, rfl⟩)
      refine (ClosedBall.isEmbedding_val.tendsto_nhds_iff).2 ?_
      have hinv : Filter.Tendsto (fun s : ℝ => (Real.sqrt (1 + s ^ 2))⁻¹) Filter.atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
          (Filter.tendsto_atTop_add_const_left _ 1 (Filter.tendsto_pow_atTop two_ne_zero)))
      have hone : Filter.Tendsto (fun s : ℝ => (Real.sqrt (1 + s ^ 2))⁻¹ * s) Filter.atTop
          (𝓝 1) := by
        have h1 := (((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).add_const (1 : ℝ)).sqrt.inv₀ (by simp)
        refine Filter.Tendsto.congr' ?_ (by simpa using h1)
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
        rw [show (s ^ 2)⁻¹ + 1 = (1 + s ^ 2) / s ^ 2 by field_simp,
          Real.sqrt_div' _ (by positivity), Real.sqrt_sq hs.le, inv_div, div_eq_inv_mul]
      have hlim := (hinv.smul_const (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))).add
        (hone.smul_const (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)))
      refine (?_ : q.val = _) ▸ hlim.congr fun s => ?_
      · ext i; fin_cases i <;> simp [h01.1, h01.2, hq1]
      · show _ = bandPoint (1, s)
        ext i; fin_cases i <;> simp [bandPoint]

theorem upperSide_subset : upperSide ⊆ cap 1 \ band '' (univ ×ˢ {(2 : ℝ)}) := by
  rintro q ⟨hq, hh⟩
  refine ⟨hq, ?_⟩
  rintro ⟨⟨z, t⟩, ⟨-, (rfl : t = 2)⟩, rfl⟩
  exact lt_irrefl _ ((val_band_two_lt (z := 1) (z' := z)).1 hh)

/-- Cooriented towards the pole, the disc through the upper cap is nice. -/
theorem isNice_capSurface : (capSurface 1).IsNice := by
  refine ⟨fun (x : ClosedBall 2) => ⟨rimPoint 1, ?_, ?_⟩, ?_⟩
  · have : PreconnectedSpace (ClosedBall 2) := inferInstance
    exact this.connectedComponent_eq_univ x ▸ mem_univ _
  · show rimPoint 1 ∈ (𝓡∂ 2).boundary (ClosedBall 2)
    rw [ClosedBall.boundary_eq]
    simp [rimPoint, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  intro v hv y hy _
  have hcar : ∀ q ∈ (capSurface 1).carrier, 0 < q.val 2 := by
    rintro - ⟨⟨x, t⟩, (rfl : t = 0), rfl⟩
    simp [capSurface, sliceMap, val_slice, slicePoint_apply_two]
    positivity
  have hv1 : v ∈ cap 1 := by
    have hy' := connectedComponentIn_subset _ _ hy.2
    rcases hv with h | h
    · exact h
    · obtain ⟨σ, hσ, hsub⟩ := exists_subset_cap_of_isPreconnected
        (isPreconnected_connectedComponentIn (F := ballSutured.surfaceR) (x := v))
        ⟨v, mem_connectedComponentIn (Or.inr h)⟩ (connectedComponentIn_subset _ _)
      rcases sq_eq_one_iff.1 hσ with rfl | rfl
      · exact hsub (mem_connectedComponentIn (Or.inr h))
      · exact absurd (cap_neg_subset_lower (hsub hy.2)) (not_lt.2 (hcar y hy.1).le)
  rw [connectedComponentIn_surfaceR_of_mem_cap hv1, capSurface_trace] at hy ⊢
  have hC : IsPreconnected (band '' ((univ : Set Circle) ×ˢ {(2 : ℝ)})) :=
    isPreconnected_band_image isPreconnected_singleton
  rw [hC.connectedComponentIn hy]
  refine ⟨fun _ w hw hdisj => ?_, fun y' hy' _ hne => absurd (hC.connectedComponentIn hy').symm hne⟩
  rw [if_pos (show w ∈ ballSutured.rPlus from hw.1)]
  have hup : w ∈ upperSide := by
    refine ⟨hw.1, lt_of_not_ge fun hle => ?_⟩
    obtain ⟨⟨z, t⟩, rfl⟩ := exists_band_eq_of_sq_lt hw.1.1 (by
      have := sq_slicePoint_two_lt ((rimPoint 1).val, 2)
      rw [show slicePoint ((rimPoint 1).val, 2) = bandPoint (1, 2) from
        congrArg ClosedBall.val (slice_rimPoint 1 2)] at this
      have := cap_one_subset_upper hw.1
      nlinarith [show (0 : ℝ) < w.val 2 from cap_one_subset_upper hw.1])
    have ht1 : 1 ≤ t := (band_mem_cap_one _).1 hw.1
    have ht2 : t < 2 := lt_of_le_of_ne (not_lt.1 fun h =>
      absurd ((val_band_two_lt (z := 1) (z' := z)).2 h) (not_lt.2 hle))
      fun h => hw.2 ⟨(z, t), ⟨trivial, h⟩, rfl⟩
    refine disjoint_left.1 hdisj ((isPreconnected_band_image
      (isPreconnected_Ico (a := (1 : ℝ)) (b := 2))).subset_connectedComponentIn
        ⟨(z, t), ⟨trivial, ht1, ht2⟩, rfl⟩ ?_ ⟨(z, 1), ⟨trivial, le_rfl, one_lt_two⟩, rfl⟩)
      (mem_iUnion.2 ⟨⟨0, Nat.one_pos⟩, (z, 1), by simp, rfl⟩)
    rintro - ⟨⟨z', s⟩, ⟨-, hs⟩, rfl⟩
    refine ⟨(band_mem_cap_one _).2 hs.1, ?_⟩
    rintro ⟨⟨z'', t'⟩, ⟨-, (rfl : t' = 2)⟩, he⟩
    exact hs.2.ne' (congrArg Prod.snd (band_injective he))
  intro x hx
  refine ⟨1, one_pos, fun t ht => isPreconnected_upperSide.subset_connectedComponentIn hup
    upperSide_subset ?_⟩
  obtain ⟨⟨z, s⟩, ⟨-, (rfl : s = 2)⟩, he⟩ := hx
  have hx' : x = rimPoint z := by
    have e : slice (x, 2) = slice (rimPoint z, 2) := by
      rw [slice_rimPoint, he]; simp [capSurface, sliceMap]
    exact congrArg Prod.fst (isOpenEmbedding_slice.injective e)
  subst hx'
  rw [show (capSurface 1).tube (rimPoint z, ((1 : ℤˣ) : ℤ) * t) = band (z, 2 + t / 2) by
    simp [capSurface, sliceMap, slice_rimPoint]; ring_nf]
  exact ⟨(band_mem_cap_one _).2 (by linarith [ht.1]),
    (val_band_two_lt (z := 1) (z' := z)).2 (by linarith [ht.1])⟩

/-- Non-example: cooriented away from the pole it is not nice. -/
theorem not_isNice_capSurface : ¬ (capSurface (-1)).IsNice := by
  rintro ⟨-, h⟩
  have hv : band (1, 2) ∈ cap 1 := (band_mem_cap_one _).2 one_le_two
  have hR := connectedComponentIn_surfaceR_of_mem_cap hv
  have hC : IsPreconnected (band '' ((univ : Set Circle) ×ˢ {(2 : ℝ)})) :=
    isPreconnected_band_image isPreconnected_singleton
  have hy : band (1, 2) ∈ band '' ((univ : Set Circle) ×ˢ {(2 : ℝ)}) :=
    ⟨(1, 2), ⟨trivial, rfl⟩, rfl⟩
  have hmem := h (band (1, 2)) (Or.inl hv) (band (1, 2)) (by
    rw [hR, capSurface_trace]; exact hy)
  rw [hR, capSurface_trace, hC.connectedComponentIn hy] at hmem
  have hcirc : Nonempty (band '' ((univ : Set Circle) ×ˢ {(2 : ℝ)}) ≃ₜ Circle) := by
    rw [show band '' ((univ : Set Circle) ×ˢ {(2 : ℝ)}) = range fun z : Circle => band (z, 2) by
      ext q; simp]
    exact ⟨((band_isEmbedding.comp (isEmbedding_prodMkLeft (2 : ℝ))).toHomeomorph).symm⟩
  have hU : ∀ q ∈ connectedComponentIn (cap 1 \ band '' ((univ : Set Circle) ×ˢ {(2 : ℝ)}))
      northPole, bandPoint (1, 2) 2 < q.val 2 :=
    forall_lt_of_isPreconnected isPreconnected_connectedComponentIn (fun q hq e => by
      obtain ⟨⟨hn, -⟩, hq'⟩ := connectedComponentIn_subset _ _ hq
      obtain ⟨⟨z, t⟩, rfl⟩ := exists_band_eq_of_sq_lt hn (by
        rw [e, ← show slicePoint ((rimPoint 1).val, 2) = bandPoint (1, 2) from
          congrArg ClosedBall.val (slice_rimPoint 1 2)]
        exact sq_slicePoint_two_lt _)
      refine hq' ⟨(z, 2), ⟨trivial, rfl⟩, ?_⟩
      rw [show t = 2 from strictMono_heightFun.injective (by
        simpa [band, bandPoint_apply_two] using e)])
      (mem_connectedComponentIn (upperSide_subset northPole_mem_upperSide))
      northPole_mem_upperSide.2
  have hdisj : Disjoint (connectedComponentIn
      (cap 1 \ band '' ((univ : Set Circle) ×ˢ {(2 : ℝ)})) northPole) ballSutured.annuli :=
    disjoint_left.2 fun q hq hA => by
      obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hA
      have : 2 < t := (val_band_two_lt (z := 1) (z' := z)).1 (hU _ hq)
      linarith [ht.2]
  obtain ⟨ε, hε, hp⟩ := (hmem hcirc).1 ⟨band (1, 1), (band_mem_cap_one _).2 le_rfl,
    (band_mem_annuli_iff _ _).2 ⟨by norm_num, le_rfl⟩⟩ northPole
    (upperSide_subset northPole_mem_upperSide) hdisj (rimPoint 1)
    ⟨(1, 2), ⟨trivial, rfl⟩, by simp [capSurface, sliceMap, slice_rimPoint]⟩
  have ht : ε / 2 ∈ Ioo (0 : ℝ) ε := ⟨by linarith, by linarith⟩
  have h1 := hp _ ht
  rw [if_pos (show northPole ∈ ballSutured.rPlus from northPole_mem_upperSide.1),
    show (capSurface (-1)).tube (rimPoint 1, ((1 : ℤˣ) : ℤ) * (ε / 2)) = band (1, 2 - ε / 4) by
      simp [capSurface, sliceMap, slice_rimPoint]; ring_nf] at h1
  have := (val_band_two_lt (z := 1) (z' := 1)).1 (hU _ h1)
  linarith

/-- Non-example: no class is outer for the disc cooriented away from the pole.  A field of such a
class points out of the cap above it and would have to avoid, on the disc, the upward normal. -/
theorem not_isOuter_capSurface (s : ballSutured.Spinc) : ¬ (capSurface (-1)).IsOuter s := by
  rintro ⟨v, ⟨hvc, hv0, hv, -⟩, -, ν, ⟨hνc, hν1, hν2⟩, hne⟩
  let U : ClosedBall 3 → EuclideanSpace ℝ (Fin 3) := fun p =>
    mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → _) p (v p)
  let A : ClosedBall 2 → EuclideanSpace ℝ (Fin 3) := fun x =>
    mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → _) ((capSurface (-1)).tube (x, 0)) (-ν x)
  have hd := continuous_mvfderiv_apply (I := 𝓡∂ 3)
    ((ClosedBall.contMDiff_val (n := 3)).of_le (m := 1) (by simp))
  have hUc : Continuous U := hd.comp hvc
  have hAc : Continuous A := by
    have h := hd.comp hνc
    exact h.neg.congr fun x => (map_neg _ _).symm
  have htube : ∀ x : ClosedBall 2, (capSurface (-1)).tube (x, (0 : ℝ)) = slice (x, 2) := fun x => by
    show sliceMap _ 2 (x, 0) = _
    simp [sliceMap]
  have hup : ∀ x, 0 < A x 2 := fun x => by
    obtain ⟨a, ha, he⟩ := hν1 x
    have hz := mvfderiv_sliceMap_height ((((-1 : ℤˣ) : ℤ) : ℝ) / 2) 2 x a
    change 0 < (mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → _) _ (-ν x)) 2
    rw [map_neg, ← he]
    change 0 < -((mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → _)
      (sliceMap ((((-1 : ℤˣ) : ℤ) : ℝ) / 2) 2 (x, 0))
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (sliceMap ((((-1 : ℤˣ) : ℤ) : ℝ) / 2) 2) (x, 0) a)) 2)
    rw [hz]
    have hd : 0 < (Real.sqrt (1 + (2 : ℝ) ^ 2))⁻¹ / (1 + (2 : ℝ) ^ 2) := by positivity
    have ha' : 0 < (show EuclideanSpace ℝ (Fin 2) × ℝ from a).2 := ha
    push_cast
    linarith [mul_pos hd ha']
  have hrim : ∀ x : ClosedBall 2, ‖x.val‖ = 1 → ⟪A x, (slice (x, 2)).val⟫ = 0 := fun x hx => by
    have hn : ‖((capSurface (-1)).tube (x, 0)).val‖ = 1 := by
      rw [htube]; exact (norm_slice_eq_one_iff (x, 2)).2 hx
    have hb : x ∈ (𝓡∂ 2).boundary (ClosedBall 2) := by rw [ClosedBall.boundary_eq]; exact hx
    have hR : (capSurface (-1)).tube (x, 0) ∈ ballSutured.surfaceR \ ballSutured.annuli := by
      rw [htube]
      obtain ⟨z, hz⟩ := exists_circle_eq hx
      obtain rfl : x = rimPoint z := ClosedBall.ext hz
      exact ⟨Or.inl (by rw [slice_rimPoint]; exact (band_mem_cap_one _).2 one_le_two),
        slice_two_notMem_annuli _⟩
    obtain ⟨h1, h2, -⟩ := hν2 x hb
    have h2 := h2 hR
    rw [ClosedBall.isOutwardPointing_iff_inner_pos hn] at h1 h2
    rw [← htube]
    change ¬ 0 < ⟪A x, _⟫ at h2
    rw [show mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → _) _ (ν x) = -A x by simp [A],
      inner_neg_left] at h1
    linarith
  have hout : ∀ p : ClosedBall 3, ‖p.val‖ = 1 → 4 / 5 ≤ p.val 2 ^ 2 → 0 ≤ p.val 2 →
      0 < ⟪U p, p.val⟫ := fun p hp h4 h0 => by
    have hlt : (Real.sqrt 2)⁻¹ < p.val 2 := lt_of_pow_lt_pow_left₀ 2 h0
      (by rw [sq_inv_sqrt_two]; linarith)
    refine (ClosedBall.isOutwardPointing_iff_inner_pos hp _).1 ((hv p).1
      ⟨(mem_rPlus_ballSutured p).2 ⟨hp, hlt.le⟩, fun h => ?_⟩)
    rw [annuli_ballSutured] at h
    exact hlt.not_ge ((le_abs_self _).trans h.2)
  have hU0 : ∀ p, U p ≠ 0 := fun p h => hv0 p ((ClosedBall.bijective_mvfderiv_val p).1
    (h.trans (map_zero _).symm))
  obtain ⟨y, c, hc, h⟩ := exists_isPositiveMultiple_capDisc hUc hU0 hout hAc hup hrim
  rw [← htube] at h
  refine hne y ⟨c, hc, (ClosedBall.bijective_mvfderiv_val _).1 ?_⟩
  rw [map_smul]
  exact h

/-! ### Discs with boundary in `R₋` -/

theorem carrier_sliceMap (σ : ℤˣ) :
    sliceMap (((σ : ℤ) : ℝ) / 2) 0 '' {p | p.2 = 0} = {q | q.val 2 = 0} := by
  ext q
  constructor
  · rintro ⟨⟨x, t⟩, (rfl : t = 0), rfl⟩
    simp [sliceMap, val_slice_height, bandHeight_zero]
  · intro h
    obtain ⟨x, rfl⟩ := exists_slice_eq_of_height (c := 0)
      (show q.val 2 = bandHeight 0 by rw [bandHeight_zero]; exact h)
    exact ⟨(x, 0), rfl, by simp [sliceMap]⟩

theorem sliceMap_strata_high (σ : ℤˣ) {x : ClosedBall 2}
    (hx : x ∈ (𝓡∂ 2).boundary (ClosedBall 2)) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    let c := sliceMap (((σ : ℤ) : ℝ) / 2) 0
    c (x, t) ∈ highBall.rMinus ∧ c (x, t) ∉ highBall.rPlus ∧ c (x, t) ∉ highBall.annuli := by
  rw [ClosedBall.boundary_eq] at hx
  obtain ⟨z, hz⟩ := exists_circle_eq hx
  obtain rfl : x = rimPoint z := ClosedBall.ext hz
  intro c
  have hs : ((σ : ℤ) : ℝ) / 2 * t < 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast <;> linarith [ht.1, ht.2]
  have e : c (rimPoint z, t) = band (z, ((σ : ℤ) : ℝ) / 2 * t) := by
    simp [c, sliceMap, slice_rimPoint]
  rw [e, highBall, annuli_bandBall]
  refine ⟨(band_mem_rMinus_high_iff _ _).2 hs.le, fun h => ?_, fun h => ?_⟩
  · have h' := h.2
    rw [val_band_two, bandHeight_le_iff] at h'
    change (2 : ℝ) ≤ _ at h'
    linarith
  · have h' := h.2.1
    rw [val_band_two, bandHeight_le_iff] at h'
    change (1 : ℝ) ≤ _ at h'
    linarith

/-- Examples: the equatorial discs of the ball with the high annulus, cooriented up for `σ = 1`
and down for `σ = -1`; their boundary is a circle in `R₋`. -/
def highDisc (σ : ℤˣ) : DecomposingSurface highBall where
  Surface := ClosedBall 2
  tube := sliceMap (((σ : ℤ) : ℝ) / 2) 0
  isDecomposingTube := by
    have hσ : ((σ : ℤ) : ℝ) / 2 ≠ 0 := by simp
    refine ⟨contMDiff_sliceMap _ 0, isOpenEmbedding_sliceMap hσ 0,
      bijective_mfderiv_sliceMap hσ 0, sliceMap_mem_boundary_iff _ 0,
      fun y hy => (show y ∈ (∅ : Set (ClosedBall 3)) from hy.2).elim, fun x hx t ht => ?_,
      fun i y hy => ?_⟩
    · obtain ⟨a, b, c⟩ := sliceMap_strata_high σ hx ht
      obtain ⟨a', b', c'⟩ := sliceMap_strata_high σ hx (t := 0) (by norm_num)
      exact ⟨iff_of_false b b', iff_of_true a a', iff_of_false c c'⟩
    · obtain ⟨⟨⟨x, t⟩, (rfl : t = 0), rfl⟩, hA⟩ := hy
      refine absurd (mem_iUnion.2 ⟨i, hA⟩) (sliceMap_strata_high σ (x := x) (t := 0) ?_
        (by norm_num)).2.2
      exact (sliceMap_mem_boundary_iff _ 0 (x, 0)).1 (by
        obtain ⟨p, -, hp⟩ := hA
        exact hp ▸ highBall.collar_subset i (mem_range_self p))

theorem carrier_highDisc (σ : ℤˣ) : (highDisc σ).carrier = {q | q.val 2 = 0} :=
  carrier_sliceMap σ

theorem highDisc_component {v y : ClosedBall 3}
    (hy : y ∈ connectedComponentIn highBall.surfaceR v) (h0 : y.val 2 = 0) :
    connectedComponentIn highBall.surfaceR v =
      connectedComponentIn highBall.surfaceR (band (1, 0)) := by
  have hyR := connectedComponentIn_subset _ _ hy
  have hn : ‖y.val‖ = 1 := hyR.elim And.left And.left
  rw [connectedComponentIn_eq hy]
  exact (connectedComponentIn_eq (lowerSphere_subset_component ⟨hn, h0.le⟩)).symm

/-- Cooriented away from the disc of `R₋` below it, the disc is nice. -/
theorem isNice_highDisc : (highDisc 1).IsNice := by
  refine ⟨fun (x : ClosedBall 2) => ⟨rimPoint 1, ?_, ?_⟩, ?_⟩
  · have : PreconnectedSpace (ClosedBall 2) := inferInstance
    exact this.connectedComponent_eq_univ x ▸ mem_univ _
  · show rimPoint 1 ∈ (𝓡∂ 2).boundary (ClosedBall 2)
    rw [ClosedBall.boundary_eq]
    simp [rimPoint, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  intro v _ y hy _
  rw [highDisc_component hy.2 ((carrier_highDisc 1).subset hy.1), carrier_highDisc, high_trace] at *
  have hC := isPreconnected_levelCircle 0
  rw [hC.connectedComponentIn hy]
  refine ⟨fun _ w hw hd => ?_, fun y' hy' _ hne => absurd (hC.connectedComponentIn hy').symm hne⟩
  have hneg := neg_of_disjoint_annuli hw hd
  rw [if_neg fun h => disjoint_left.1 highBall.disjoint_rPlus_rMinus h
    (connectedComponentIn_high_subset hw.1)]
  intro x hx
  refine ⟨1, one_pos, fun t ht => ?_⟩
  obtain ⟨⟨z, s⟩, ⟨-, (rfl : s = 0)⟩, he⟩ := hx
  obtain rfl : x = rimPoint z := eq_rimPoint_of_slice_eq_band (c := 0) (t := 0) (by
    rw [he]; simp [highDisc, sliceMap])
  refine isPreconnected_lowerSphere.1.subset_connectedComponentIn
    (s := {q : ClosedBall 3 | ‖q.val‖ = 1 ∧ q.val 2 < 0})
    ⟨(connectedComponentIn_high_subset hw.1).1, hneg⟩ (fun q hq => ?_) ?_
  · refine ⟨lowerSphere_subset_component ⟨hq.1, hq.2.le⟩, ?_⟩
    rw [levelCircle_eq, bandHeight_zero]
    exact fun h => hq.2.ne h.2
  · have e : (highDisc 1).tube (rimPoint z, ((-1 : ℤˣ) : ℤ) * t) = band (z, -(t / 2)) := by
      simp [highDisc, sliceMap, slice_rimPoint]; ring_nf
    rw [e]
    refine ⟨norm_bandPoint _, ?_⟩
    rw [val_band_two, ← bandHeight_zero, bandHeight_lt_iff]
    linarith [ht.1]

/-- Non-example: cooriented into that disc it is not nice. -/
theorem not_isNice_highDisc : ¬ (highDisc (-1)).IsNice := by
  rintro ⟨-, h⟩
  have h0 : (band ((1 : Circle), (0 : ℝ))).val 2 = 0 := by rw [val_band_two, bandHeight_zero]
  have hV : band (1, 0) ∈ connectedComponentIn highBall.surfaceR (band (1, 0)) :=
    lowerSphere_subset_component ⟨norm_bandPoint _, h0.le⟩
  have hy : band (1, 0) ∈ levelCircle 0 := ⟨(1, 0), ⟨trivial, rfl⟩, rfl⟩
  have hm := h (band (1, 0)) (connectedComponentIn_subset _ _ hV) (band (1, 0))
    ⟨(carrier_highDisc (-1)).ge h0, hV⟩
  rw [carrier_highDisc, high_trace, (isPreconnected_levelCircle 0).connectedComponentIn hy] at hm
  obtain ⟨ε, hε, hp⟩ := (hm (nonempty_levelCircle_homeomorph 0)).1 high_component_inter_annuli _
    band_neg_one_mem disjoint_lower_annuli (rimPoint 1)
    ⟨(1, 0), ⟨trivial, rfl⟩, by simp [highDisc, sliceMap, slice_rimPoint]⟩
  rw [if_neg fun h' => disjoint_left.1 highBall.disjoint_rPlus_rMinus h'
    (connectedComponentIn_high_subset band_neg_one_mem.1)] at hp
  have h1 := neg_of_mem_lower (hp (ε / 2) ⟨by linarith, by linarith⟩)
  rw [show (highDisc (-1)).tube (rimPoint 1, ((-1 : ℤˣ) : ℤ) * (ε / 2)) = band (1, ε / 4) by
    simp [highDisc, sliceMap, slice_rimPoint]; ring_nf, val_band_two, ← bandHeight_zero,
    bandHeight_lt_iff] at h1
  linarith

/-- A disc with rim in `R₋` and positive side away from the piece below it is nice. -/
theorem exists_isNice_rMinus :
    ∃ S : DecomposingSurface highBall, S.carrier = {q | q.val 2 = 0} ∧
      (∀ x ∈ (𝓡∂ 2).boundary S.Surface,
        ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, 0 < (S.tube (x, t)).val 2) ∧ S.IsNice := by
  refine ⟨highDisc 1, carrier_highDisc 1, fun (x : ClosedBall 2) _ => ⟨1, one_pos, fun t ht => ?_⟩,
    isNice_highDisc⟩
  show 0 < (slice (x, 0 + ((((1 : ℤˣ) : ℤ) : ℝ) / 2) * t)).val 2
  rw [val_slice_height, zero_add, ← bandHeight_zero, bandHeight_lt_iff]
  push_cast
  linarith [ht.1]

theorem notMem_annuli_twoSutures {q : ClosedBall 3} (h : |q.val 2| < bandHeight (1 / 2)) :
    q ∉ twoSutures.annuli := fun hA => by
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hA
  change |(sideCollar (sideOf i) p).val 2| < _ at h
  rw [abs_val_sideCollar_two, bandHeight_lt_iff, ← collarParam_neg_one,
    strictMono_collarParam.lt_iff_lt] at h
  exact h.not_ge hp.1

/-- Over the rims, the neighbourhoods of the two discs stay in the middle annulus. -/
theorem levelsMap_strata (σ σ' : ℤˣ) {x : ClosedBall 2 ⊕ ClosedBall 2}
    (hx : x ∈ (𝓡∂ 2).boundary (ClosedBall 2 ⊕ ClosedBall 2)) (t : ℝ) :
    levelsMap σ σ' (x, t) ∈ twoSutures.rMinus ∧ levelsMap σ σ' (x, t) ∉ twoSutures.rPlus ∧
      levelsMap σ σ' (x, t) ∉ twoSutures.annuli := by
  have hn : ‖(levelsMap σ σ' (x, t)).val‖ = 1 := by
    have := (levelsMap_mem_boundary_iff σ σ' (x, t)).2 hx
    rwa [ClosedBall.boundary_eq] at this
  have hlt : |(levelsMap σ σ' (x, t)).val 2| < bandHeight (1 / 2) := by
    rcases x with x | x <;>
    · simp only [levelsMap_inl, levelsMap_inr, narrowMap, val_slice_height]
      rw [abs_lt, ← bandHeight_neg, bandHeight_lt_iff, bandHeight_lt_iff]
      have := abs_lt.1 (abs_meridianWidth_lt t)
      rcases signVal_cases σ with h | h <;> rcases signVal_cases σ' with h' | h' <;>
        (try rw [h]) <;> (try rw [h']) <;> constructor <;> linarith [this.1, this.2]
  refine ⟨⟨hn, hlt.le⟩, fun h => ?_, notMem_annuli_twoSutures hlt⟩
  linarith [h.2, bandHeight_lt_iff.2 (show (1 / 2 : ℝ) < 1 by norm_num)]

/-- Examples: two discs with rims in the middle annulus of the ball with two sutures, each
cooriented up or down. -/
def twoLevelDiscs (σ σ' : ℤˣ) : DecomposingSurface twoSutures where
  Surface := ClosedBall 2 ⊕ ClosedBall 2
  tube := levelsMap σ σ'
  isDecomposingTube := by
    refine ⟨contMDiff_levelsMap σ σ', isOpenEmbedding_levelsMap σ σ',
      bijective_mfderiv_levelsMap σ σ', levelsMap_mem_boundary_iff σ σ',
      fun y hy => (show y ∈ (∅ : Set (ClosedBall 3)) from hy.2).elim, fun x hx t _ => ?_,
      fun i y hy => ?_⟩
    · obtain ⟨a, b, c⟩ := levelsMap_strata σ σ' hx t
      obtain ⟨a', b', c'⟩ := levelsMap_strata σ σ' hx 0
      exact ⟨iff_of_false b b', iff_of_true a a', iff_of_false c c'⟩
    · obtain ⟨⟨⟨x, t⟩, (rfl : t = 0), rfl⟩, hA⟩ := hy
      refine absurd (mem_iUnion.2 ⟨i, hA⟩) (levelsMap_strata σ σ' (x := x) ?_ 0).2.2
      exact (levelsMap_mem_boundary_iff σ σ' (x, 0)).1 (by
        obtain ⟨p, -, hp⟩ := hA
        exact hp ▸ twoSutures.collar_subset i (mem_range_self p))

theorem carrier_twoLevelDiscs (σ σ' : ℤˣ) :
    (twoLevelDiscs σ σ').carrier = {q | |q.val 2| = bandHeight (1 / 4)} :=
  levelsMap_image_zero σ σ'

theorem levels_inter_rMinus :
    {q : ClosedBall 3 | |q.val 2| = bandHeight (1 / 4)} ∩ twoSutures.rMinus =
      levelCircle (1 / 4) ∪ levelCircle (-(1 / 4)) := by
  refine subset_antisymm (fun q hq => levels_inter_surfaceR.subset ⟨hq.1, Or.inr hq.2⟩)
    fun q hq => ?_
  obtain ⟨h, hR⟩ := levels_inter_surfaceR.ge hq
  exact ⟨h, hR.elim And.left And.left, h.trans_le (bandHeight_le_iff.2 (by norm_num))⟩

/-- The component of `R` at a point of either disc is the middle annulus. -/
theorem twoLevelDiscs_component {v y : ClosedBall 3}
    (hy : y ∈ connectedComponentIn twoSutures.surfaceR v)
    (h : |y.val 2| = bandHeight (1 / 4)) :
    connectedComponentIn twoSutures.surfaceR v = twoSutures.rMinus := by
  rw [connectedComponentIn_eq hy, connectedComponentIn_middle]
  exact ⟨(connectedComponentIn_subset _ _ hy).elim And.left And.left,
    h.trans_le (bandHeight_le_iff.2 (by norm_num))⟩

/-- The side `ε` of the upper disc over its rim, in the parameters of the band. -/
theorem tube_upper (σ σ' : ℤˣ) (z : Circle) (ε : ℤˣ) (t : ℝ) :
    (twoLevelDiscs σ σ').tube (Sum.inl (rimPoint z), ((ε : ℤ) : ℝ) * t) =
      band (z, 1 / 4 + signVal σ * meridianWidth (((ε : ℤ) : ℝ) * t)) :=
  (levelsMap_inl σ σ' _ _).trans (narrowMap_rimPoint σ _ z _)

/-- The side `ε` of the lower disc over its rim, in the parameters of the band. -/
theorem tube_lower (σ σ' : ℤˣ) (z : Circle) (ε : ℤˣ) (t : ℝ) :
    (twoLevelDiscs σ σ').tube (Sum.inr (rimPoint z), ((ε : ℤ) : ℝ) * t) =
      band (z, -(1 / 4) + signVal σ' * meridianWidth (((ε : ℤ) : ℝ) * t)) :=
  (levelsMap_inr σ σ' _ _).trans (narrowMap_rimPoint σ' _ z _)

/-- Cooriented up, both discs have one side in the annulus between their rims and one outside. -/
theorem pointsInto_between {s s' : ℝ}
    (hs : (s = 1 / 4 ∧ s' = -(1 / 4)) ∨ (s = -(1 / 4) ∧ s' = 1 / 4)) :
    PointsInto (twoLevelDiscs 1 1).tube (levelCircle (1 / 4)) (range (levelAnnulus s s')) (-1) ∧
      PointsInto (twoLevelDiscs 1 1).tube (levelCircle (-(1 / 4)))
        (range (levelAnnulus s s')) 1 := by
  have hmem : ∀ (z : Circle) (u : ℝ), u ∈ Icc (-(1 / 4) : ℝ) (1 / 4) →
      band (z, u) ∈ range (levelAnnulus s s') := fun z u hu => by
    have hne : s' - s ≠ 0 := by rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    have hv : (u - s) / (s' - s) ∈ Icc (0 : ℝ) 1 := by
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;>
        norm_num <;> linarith [hu.1, hu.2]
    refine ⟨(z, ⟨_, hv⟩), ?_⟩
    show band (z, s + (s' - s) * ((u - s) / (s' - s))) = _
    rw [mul_div_cancel₀ _ hne]
    ring_nf
  refine ⟨fun x hx => ⟨1, one_pos, fun t ht => ?_⟩, fun x hx => ⟨1, one_pos, fun t ht => ?_⟩⟩
  · obtain ⟨z, rfl⟩ := eq_inl_of_mem_levelCircle hx
    rw [tube_upper]
    refine hmem z _ ?_
    rw [signVal_one, one_mul, show (((-1 : ℤˣ) : ℤ) : ℝ) * t = -t by push_cast; ring,
      meridianWidth_neg]
    have := meridianWidth_pos ht.1
    have := abs_lt.1 (abs_meridianWidth_lt t)
    constructor <;> linarith
  · obtain ⟨z, rfl⟩ := eq_inr_of_mem_levelCircle hx
    rw [tube_lower]
    refine hmem z _ ?_
    rw [signVal_one, one_mul, show (((1 : ℤˣ) : ℤ) : ℝ) * t = t by push_cast; ring]
    have := meridianWidth_pos ht.1
    have := abs_lt.1 (abs_meridianWidth_lt t)
    constructor <;> linarith

/-- Two discs with rims in one annulus of `R₋`, both cooriented up, are nice. -/
theorem isNice_twoLevelDiscs : (twoLevelDiscs 1 1).IsNice := by
  refine ⟨fun (x : ClosedBall 2 ⊕ ClosedBall 2) => ?_, ?_⟩
  · have hb : ‖(rimPoint 1).val‖ = 1 := by
      simp [rimPoint, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have : PreconnectedSpace (ClosedBall 2) := inferInstance
    rcases x with x | x
    · refine ⟨Sum.inl (rimPoint 1), (isPreconnected_range continuous_inl).subset_connectedComponent
        (mem_range_self x) (mem_range_self _), ?_⟩
      show Sum.inl (rimPoint 1) ∈ (𝓡∂ 2).boundary (ClosedBall 2 ⊕ ClosedBall 2)
      rw [ModelWithCorners.boundary_disjointUnion, ClosedBall.boundary_eq]
      exact Or.inl ⟨_, hb, rfl⟩
    · refine ⟨Sum.inr (rimPoint 1), (isPreconnected_range continuous_inr).subset_connectedComponent
        (mem_range_self x) (mem_range_self _), ?_⟩
      show Sum.inr (rimPoint 1) ∈ (𝓡∂ 2).boundary (ClosedBall 2 ⊕ ClosedBall 2)
      rw [ModelWithCorners.boundary_disjointUnion, ClosedBall.boundary_eq]
      exact Or.inr ⟨_, hb, rfl⟩
  intro v _ y hy _
  rw [twoLevelDiscs_component hy.2 ((carrier_twoLevelDiscs 1 1).subset hy.1),
    carrier_twoLevelDiscs, levels_inter_rMinus] at *
  have key : ∀ q ∈ levelCircle (1 / 4) ∪ levelCircle (-(1 / 4)), ∃ s : ℝ,
      (s = 1 / 4 ∨ s = -(1 / 4)) ∧
        connectedComponentIn (levelCircle (1 / 4) ∪ levelCircle (-(1 / 4))) q = levelCircle s := by
    rintro q (h | h)
    exacts [⟨_, Or.inl rfl, connectedComponentIn_levelCircle (Or.inl rfl) h⟩,
      ⟨_, Or.inr rfl, connectedComponentIn_levelCircle (Or.inr rfl) h⟩]
  obtain ⟨s, hs, e⟩ := key y hy
  rw [e]
  refine ⟨fun _ w hw hd => absurd hd (not_disjoint_middle_sdiff hs hw), fun y' hy' _ hne => ?_⟩
  obtain ⟨s', hs', e'⟩ := key y' hy'
  rw [e'] at hne ⊢
  have hss : (s = 1 / 4 ∧ s' = -(1 / 4)) ∨ (s = -(1 / 4) ∧ s' = 1 / 4) := by
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp_all
  refine ⟨levelAnnulus s s', isEmbedding_levelAnnulus
    (by rcases hss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num), ?_, ?_, ?_, ?_⟩
  · rintro - ⟨⟨z, u⟩, rfl⟩
    rw [rMinus_twoSutures_eq]
    refine ⟨(z, _), ⟨trivial, ?_⟩, rfl⟩
    obtain ⟨h0, h1⟩ := u.2
    rcases hss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith
  · rw [levelAnnulus_image_end]; simp
  · rw [levelAnnulus_image_end]; simp
  · obtain ⟨hu, hl⟩ := pointsInto_between hss
    rcases hss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inr ⟨hu, hl⟩, Or.inl ⟨hl, hu⟩]

/-- Cooriented towards one another, the rims of the two discs are not parallel. -/
theorem not_areParallel_twoLevelDiscs :
    ¬ (twoLevelDiscs (-1) 1).AreParallel twoSutures.rMinus (levelCircle (1 / 4))
      (levelCircle (-(1 / 4))) := by
  rintro ⟨e, he, hR, h0, h3, hco⟩
  have hb := range_subset_between he hR (Or.inl ⟨rfl, rfl⟩) h0 h3
  rcases hco with ⟨-, hp⟩ | ⟨hp, -⟩
  · obtain ⟨ε, hε, hp⟩ := hp (Sum.inr (rimPoint 1)) ⟨(1, -(1 / 4)), ⟨trivial, rfl⟩,
      ((levelsMap_inr (-1) 1 _ _).trans ((narrowMap_rimPoint _ _ _ _).trans
        (by rw [meridianWidth_zero, mul_zero, add_zero]))).symm⟩
    have h' := hb _ (hp (ε / 2) ⟨by linarith, by linarith⟩)
    rw [tube_lower, val_band_two, signVal_one, one_mul,
      show (((-1 : ℤˣ) : ℤ) : ℝ) * (ε / 2) = -(ε / 2) by push_cast; ring, meridianWidth_neg,
      abs_le, ← bandHeight_neg, bandHeight_le_iff] at h'
    have := meridianWidth_pos (half_pos hε)
    linarith [h'.1]
  · obtain ⟨ε, hε, hp⟩ := hp (Sum.inl (rimPoint 1)) ⟨(1, 1 / 4), ⟨trivial, rfl⟩,
      ((levelsMap_inl (-1) 1 _ _).trans ((narrowMap_rimPoint _ _ _ _).trans
        (by rw [meridianWidth_zero, mul_zero, add_zero]))).symm⟩
    have h' := hb _ (hp (ε / 2) ⟨by linarith, by linarith⟩)
    rw [tube_upper, val_band_two, signVal_neg_one,
      show (((-1 : ℤˣ) : ℤ) : ℝ) * (ε / 2) = -(ε / 2) by push_cast; ring, meridianWidth_neg,
      abs_le, bandHeight_le_iff] at h'
    have := meridianWidth_pos (half_pos hε)
    linarith [h'.2]

/-- The rims bound an annulus in `R₋`, but they are not parallel in what is left of `R₋` without
the equator, which lies between them. -/
theorem not_areParallel_sdiff_equator :
    ¬ (twoLevelDiscs 1 1).AreParallel (twoSutures.rMinus \ levelCircle 0) (levelCircle (1 / 4))
      (levelCircle (-(1 / 4))) := by
  rintro ⟨e, -, hR, h0, h1, -⟩
  have := preconnectedSpace_circle
  obtain ⟨p, -, hp⟩ : band (1, 1 / 4) ∈ e '' {p | p.2 = 0} := h0 ▸ ⟨(1, _), ⟨trivial, rfl⟩, rfl⟩
  obtain ⟨p', -, hp'⟩ : band (1, -(1 / 4)) ∈ e '' {p | p.2 = 1} :=
    h1 ▸ ⟨(1, _), ⟨trivial, rfl⟩, rfl⟩
  obtain ⟨q, hq, hq0⟩ := (isPreconnected_range e.continuous).intermediate_value ⟨p', hp'⟩ ⟨p, hp⟩
    continuous_height.continuousOn (show bandHeight 0 ∈ _ by
      rw [val_band_two, val_band_two]
      constructor <;> rw [bandHeight_le_iff] <;> norm_num)
  obtain ⟨hm, hn⟩ := hR hq
  rw [rMinus_twoSutures_eq] at hm
  obtain ⟨⟨z, u⟩, -, rfl⟩ := hm
  have hq0 : bandHeight u = bandHeight 0 := (val_band_two _).symm.trans hq0
  obtain rfl : u = 0 := le_antisymm (bandHeight_le_iff.1 hq0.le) (bandHeight_le_iff.1 hq0.ge)
  exact hn ⟨(z, 0), ⟨trivial, rfl⟩, rfl⟩

/-- Non-example: cooriented towards one another, the two discs are not nice. -/
theorem not_isNice_twoLevelDiscs : ¬ (twoLevelDiscs (-1) 1).IsNice := by
  rintro ⟨-, h⟩
  have hy : band (1, 1 / 4) ∈ levelCircle (1 / 4) := ⟨(1, _), ⟨trivial, rfl⟩, rfl⟩
  have hy' : band (1, -(1 / 4)) ∈ levelCircle (-(1 / 4)) := ⟨(1, _), ⟨trivial, rfl⟩, rfl⟩
  obtain ⟨-, hm⟩ := levels_inter_rMinus.ge (Or.inl hy)
  have hV : connectedComponentIn twoSutures.surfaceR (band (1, 1 / 4)) = twoSutures.rMinus :=
    connectedComponentIn_middle hm
  have h1 := h (band (1, 1 / 4)) (Or.inr hm) (band (1, 1 / 4))
  rw [hV, carrier_twoLevelDiscs, levels_inter_rMinus,
    connectedComponentIn_levelCircle (Or.inl rfl) hy] at h1
  have h2 := (h1 (Or.inl hy) (nonempty_levelCircle_homeomorph _)).2 (band (1, -(1 / 4)))
    (Or.inr hy')
  rw [connectedComponentIn_levelCircle (Or.inr rfl) hy'] at h2
  refine not_areParallel_twoLevelDiscs (h2 (nonempty_levelCircle_homeomorph _) fun heq => ?_)
  obtain ⟨⟨w, u⟩, ⟨-, (rfl : u = -(1 / 4))⟩, e⟩ := heq ▸ hy
  have h' := congrArg Prod.snd (band_injective e)
  norm_num at h'

/-- Two discs with rims in one annulus of `R₋` can fail to be nice. -/
theorem exists_not_isNice_levels :
    ¬ ∀ S : DecomposingSurface twoSutures,
      S.carrier = {q | |q.val 2| = bandHeight (1 / 4)} → S.IsNice :=
  fun h => not_isNice_twoLevelDiscs (h _ (carrier_twoLevelDiscs _ _))

/-- Two discs with rims in one annulus of `R₋` can be nice. -/
theorem exists_isNice_levels :
    ∃ S : DecomposingSurface twoSutures,
      S.carrier = {q | |q.val 2| = bandHeight (1 / 4)} ∧ S.IsNice :=
  ⟨_, carrier_twoLevelDiscs 1 1, isNice_twoLevelDiscs⟩

/-! ### Tests over the definitions alone -/

/-- A decomposing surface can cross an annulus in an arc that meets the bottom edge once. -/
theorem exists_arc_meets_edge_once :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (S : DecomposingSurface γ)
      (i : Fin γ.numAnnuli) (y : X),
      y ∈ S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} ∧
        IsCrossingArc γ i
          (connectedComponentIn (S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) y) ∧
        ∃! z : Circle, γ.collar i (z, -1) ∈
          connectedComponentIn (S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) y := by
  let I : Circle := Circle.exp (Real.pi / 2)
  have hI : (I : ℂ).re = 0 := by simp [I, Circle.coe_exp]
  have hy : band (I, 0) ∈
      {q : ClosedBall 3 | q.val 0 = 0} ∩ band '' {p | p.2 ∈ Icc (-1 : ℝ) 1} :=
    ⟨by simp [band, bandPoint, hI], (I, 0), by simp, rfl⟩
  obtain ⟨w, -, e⟩ := connectedComponentIn_meridian hy
  refine ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, ballSutured, meridianDisc, ⟨0, Nat.one_pos⟩, band (I, 0), ?_⟩
  rw [carrier_meridianDisc, collar_image_ballSutured, e]
  exact ⟨hy, isCrossingArc_meridianArc _ w, w, band_mem_meridianArc_iff.2 ⟨rfl, by norm_num⟩,
    fun z hz => (band_mem_meridianArc_iff.1 hz).1⟩

/-- A nice surface can have its positive side outside a disc that it cuts from `R₋`. -/
theorem exists_isNice_out_of_disc :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (S : DecomposingSurface γ)
      (v y w : X),
      v ∈ γ.rMinus ∧ y ∈ S.carrier ∩ connectedComponentIn γ.surfaceR v ∧
      Nonempty
        (connectedComponentIn (S.carrier ∩ connectedComponentIn γ.surfaceR v) y ≃ₜ Circle) ∧
      (connectedComponentIn γ.surfaceR v ∩ γ.annuli).Nonempty ∧
      w ∈ connectedComponentIn γ.surfaceR v \
        connectedComponentIn (S.carrier ∩ connectedComponentIn γ.surfaceR v) y ∧
      w ∈ γ.rMinus ∧
      Disjoint (connectedComponentIn (connectedComponentIn γ.surfaceR v \
        connectedComponentIn (S.carrier ∩ connectedComponentIn γ.surfaceR v) y) w) γ.annuli ∧
      S.IsNice ∧
      ¬ PointsInto S.tube (connectedComponentIn (S.carrier ∩ connectedComponentIn γ.surfaceR v) y)
        (connectedComponentIn (connectedComponentIn γ.surfaceR v \
          connectedComponentIn (S.carrier ∩ connectedComponentIn γ.surfaceR v) y) w) 1 := by
  have h0 : (band ((1 : Circle), (0 : ℝ))).val 2 = 0 := by rw [val_band_two, bandHeight_zero]
  have hV : band (1, 0) ∈ connectedComponentIn highBall.surfaceR (band (1, 0)) :=
    lowerSphere_subset_component ⟨norm_bandPoint _, h0.le⟩
  have hy : band (1, 0) ∈ levelCircle 0 := ⟨(1, 0), ⟨trivial, rfl⟩, rfl⟩
  refine ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, highBall, highDisc 1, band (1, 0), band (1, 0), band (1, -1), ?_⟩
  rw [carrier_highDisc, high_trace, (isPreconnected_levelCircle 0).connectedComponentIn hy]
  refine ⟨connectedComponentIn_high_subset hV, hy, nonempty_levelCircle_homeomorph 0,
    high_component_inter_annuli, band_neg_one_mem,
    connectedComponentIn_high_subset band_neg_one_mem.1, disjoint_lower_annuli, isNice_highDisc,
    fun hp => ?_⟩
  obtain ⟨ε, hε, hp⟩ := hp (rimPoint 1)
    ⟨(1, 0), ⟨trivial, rfl⟩, by simp [highDisc, sliceMap, slice_rimPoint]⟩
  have h1 := neg_of_mem_lower (hp (ε / 2) ⟨by linarith, by linarith⟩)
  rw [show (highDisc 1).tube (rimPoint 1, ((1 : ℤˣ) : ℤ) * (ε / 2)) = band (1, ε / 4) by
    simp [highDisc, sliceMap, slice_rimPoint]; ring_nf, val_band_two, ← bandHeight_zero,
    bandHeight_lt_iff] at h1
  linarith

/-- Example: the equatorial disc of the ball without sutures, cooriented upwards. -/
def plainDisc : DecomposingSurface ballNoSuture where
  Surface := ClosedBall 2
  tube := sliceMap 2⁻¹ 0
  isDecomposingTube := by
    refine ⟨contMDiff_sliceMap 2⁻¹ 0, isOpenEmbedding_sliceMap (by norm_num) 0,
      bijective_mfderiv_sliceMap (by norm_num) 0, sliceMap_mem_boundary_iff 2⁻¹ 0,
      fun y hy => (show y ∈ (∅ : Set (ClosedBall 3)) from hy.2).elim, fun x hx t _ => ?_,
      fun i => i.elim0⟩
    have h (t : ℝ) : sliceMap 2⁻¹ 0 (x, t) ∈ ballNoSuture.rPlus :=
      ClosedBall.boundary_eq.subset ((sliceMap_mem_boundary_iff 2⁻¹ 0 (x, t)).2 hx)
    exact ⟨iff_of_true (h t) (h 0), Iff.rfl, by simp [annuli_ballNoSuture]⟩

theorem plainDisc_trace {v : ClosedBall 3} (hv : v ∈ ballNoSuture.surfaceR) :
    connectedComponentIn ballNoSuture.surfaceR v = {q | ‖q.val‖ = 1} ∧
      plainDisc.carrier ∩ {q | ‖q.val‖ = 1} = levelCircle 0 := by
  have hR : ballNoSuture.surfaceR = {q | ‖q.val‖ = 1} := union_empty _
  constructor
  · rw [hR] at hv ⊢
    exact (ClosedBall.boundary_eq (n := 3) ▸ isPreconnected_boundary_ball).connectedComponentIn hv
  · have h : plainDisc.carrier = {q | q.val 2 = 0} := by
      simpa [DecomposingSurface.carrier, plainDisc] using carrier_sliceMap 1
    rw [h, levelCircle_eq, bandHeight_zero]
    exact inter_comm _ _

theorem isNice_plainDisc : plainDisc.IsNice := by
  refine ⟨fun (x : ClosedBall 2) => ⟨rimPoint 1, ?_, ?_⟩, fun v hv y hy _ => ?_⟩
  · have : PreconnectedSpace (ClosedBall 2) := inferInstance
    exact this.connectedComponent_eq_univ x ▸ mem_univ _
  · show rimPoint 1 ∈ (𝓡∂ 2).boundary (ClosedBall 2)
    rw [ClosedBall.boundary_eq]
    simp [rimPoint, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · rw [(plainDisc_trace hv).1, (plainDisc_trace hv).2] at *
    have hC := isPreconnected_levelCircle 0
    rw [hC.connectedComponentIn hy]
    refine ⟨fun h => ?_, fun y' hy' _ hne => absurd (hC.connectedComponentIn hy').symm hne⟩
    rw [annuli_ballNoSuture, inter_empty] at h
    exact (not_nonempty_empty h).elim

/-- A circle in a component of `R₊` without boundary, which it cuts into two pieces, puts no
condition on the orientation: the positive side of a nice surface can lie outside of one of them. -/
theorem exists_isNice_out_of_piece :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (S : DecomposingSurface γ)
      (v y w : X),
      v ∈ γ.rPlus ∧ y ∈ S.carrier ∩ connectedComponentIn γ.surfaceR v ∧
      Nonempty
        (connectedComponentIn (S.carrier ∩ connectedComponentIn γ.surfaceR v) y ≃ₜ Circle) ∧
      Disjoint (connectedComponentIn γ.surfaceR v) γ.annuli ∧
      w ∈ connectedComponentIn γ.surfaceR v \
        connectedComponentIn (S.carrier ∩ connectedComponentIn γ.surfaceR v) y ∧
      w ∈ γ.rPlus ∧ S.IsNice ∧
      ¬ PointsInto S.tube (connectedComponentIn (S.carrier ∩ connectedComponentIn γ.surfaceR v) y)
        (connectedComponentIn (connectedComponentIn γ.surfaceR v \
          connectedComponentIn (S.carrier ∩ connectedComponentIn γ.surfaceR v) y) w) 1 := by
  have hv : band (1, 0) ∈ ballNoSuture.rPlus := norm_bandPoint _
  have hy : band (1, 0) ∈ levelCircle 0 := ⟨(1, 0), ⟨trivial, rfl⟩, rfl⟩
  refine ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, ballNoSuture, plainDisc, band (1, 0), band (1, 0), band (1, -1), hv, ?_⟩
  rw [(plainDisc_trace (Or.inl hv)).1, (plainDisc_trace (Or.inl hv)).2,
    (isPreconnected_levelCircle 0).connectedComponentIn hy, annuli_ballNoSuture]
  have hlow : (band ((1 : Circle), -1)).val 2 < 0 := by
    rw [val_band_two, ← bandHeight_zero, bandHeight_lt_iff]; norm_num
  have hw : band (1, -1) ∈ {q : ClosedBall 3 | ‖q.val‖ = 1} \ levelCircle 0 := by
    refine ⟨norm_bandPoint _, fun h => ?_⟩
    rw [levelCircle_eq, bandHeight_zero] at h
    exact hlow.ne h.2
  refine ⟨hy, nonempty_levelCircle_homeomorph 0, disjoint_empty _, hw, hw.1, isNice_plainDisc,
    fun hp => ?_⟩
  obtain ⟨ε, hε, hp⟩ := hp (rimPoint 1)
    ⟨(1, 0), ⟨trivial, rfl⟩, by simp [plainDisc, sliceMap, slice_rimPoint]⟩
  have h1 := hp (ε / 2) ⟨by linarith, by linarith⟩
  have hlt : 0 < (plainDisc.tube (rimPoint 1, ((1 : ℤˣ) : ℤ) * (ε / 2))).val 2 := by
    rw [show plainDisc.tube (rimPoint 1, ((1 : ℤˣ) : ℤ) * (ε / 2)) = band (1, ε / 4) by
      simp [plainDisc, sliceMap, slice_rimPoint]; ring_nf, val_band_two, ← bandHeight_zero,
      bandHeight_lt_iff]
    linarith
  refine hlow.not_gt (forall_lt_of_isPreconnected isPreconnected_connectedComponentIn
    (fun q hq h => ?_) h1 hlt _ (mem_connectedComponentIn hw))
  obtain ⟨hn, hq⟩ := connectedComponentIn_subset _ _ hq
  rw [levelCircle_eq, bandHeight_zero] at hq
  exact hq ⟨hn, h⟩

/-- Two curves of a surface can bound an annulus in `R₋` without being parallel. -/
theorem exists_not_areParallel_of_annulus :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (S : DecomposingSurface γ)
      (C C' : Set X),
      C ⊆ S.carrier ∧ C' ⊆ S.carrier ∧
      (∃ e : C(Circle × unitInterval, X), Topology.IsEmbedding e ∧ range e ⊆ γ.rMinus ∧
        e '' {p | p.2 = 0} = C ∧ e '' {p | p.2 = 1} = C') ∧
      ¬ S.AreParallel γ.rMinus C C' := by
  refine ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, twoSutures, twoLevelDiscs (-1) 1, levelCircle (1 / 4), levelCircle (-(1 / 4)), ?_, ?_,
    ⟨levelAnnulus (1 / 4) (-(1 / 4)), isEmbedding_levelAnnulus (by norm_num), ?_, ?_, ?_⟩,
    not_areParallel_twoLevelDiscs⟩
  · rw [carrier_twoLevelDiscs]
    exact fun q hq => (levels_inter_rMinus.ge (Or.inl hq)).1
  · rw [carrier_twoLevelDiscs]
    exact fun q hq => (levels_inter_rMinus.ge (Or.inr hq)).1
  · rintro - ⟨⟨z, u⟩, rfl⟩
    rw [rMinus_twoSutures_eq]
    refine ⟨(z, _), ⟨trivial, ?_⟩, rfl⟩
    obtain ⟨h0, h1⟩ := u.2
    constructor <;> linarith
  · rw [levelAnnulus_image_end]; simp
  · rw [levelAnnulus_image_end]; simp

/-- Each boundary component of two balls with one annulus each meets the annuli and `R₊`. -/
theorem bandPair_component_inter {a e a' e' : ℝ} (h : a < e) (h' : a' < e')
    {p : ClosedBall 3 ⊕ ClosedBall 3}
    (hp : p ∈ (𝓡∂ 3).boundary (ClosedBall 3 ⊕ ClosedBall 3)) :
    (connectedComponentIn ((𝓡∂ 3).boundary (ClosedBall 3 ⊕ ClosedBall 3)) p ∩
        (bandPair h h').annuli).Nonempty ∧
      (connectedComponentIn ((𝓡∂ 3).boundary (ClosedBall 3 ⊕ ClosedBall 3)) p ∩
        (bandPair h h').rPlus).Nonempty := by
  have hb : ∀ {a e : ℝ} (h : a < e),
      bandBetween a e (1, 1) ∈ (bandBall h).annuli ∩ (bandBall h).rPlus :=
    fun h => ⟨mem_iUnion.2 ⟨⟨0, Nat.one_pos⟩, (1, 1), by simp, rfl⟩,
      ((bandBall h).mem_rPlus_iff ⟨0, Nat.one_pos⟩ (1, 1)).2 le_rfl⟩
  have hbd : ∀ a e : ℝ, bandBetween a e (1, 1) ∈ (𝓡∂ 3).boundary (ClosedBall 3) := fun a e => by
    rw [ClosedBall.boundary_eq]; exact norm_bandPoint _
  rw [ModelWithCorners.boundary_disjointUnion] at hp ⊢
  rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · have hmem := (isPreconnected_boundary_ball.image Sum.inl continuous_inl.continuousOn
      ).subset_connectedComponentIn ⟨x, hx, rfl⟩
        (subset_union_left (t := Sum.inr '' (𝓡∂ 3).boundary (ClosedBall 3))) ⟨_, hbd a e, rfl⟩
    exact ⟨⟨_, hmem, (annuli_bandPair h h').ge (Or.inl ⟨_, (hb h).1, rfl⟩)⟩,
      ⟨_, hmem, Or.inl ⟨_, (hb h).2, rfl⟩⟩⟩
  · have hmem := (isPreconnected_boundary_ball.image Sum.inr continuous_inr.continuousOn
      ).subset_connectedComponentIn ⟨x, hx, rfl⟩
        (subset_union_right (s := Sum.inl '' (𝓡∂ 3).boundary (ClosedBall 3))) ⟨_, hbd a' e', rfl⟩
    exact ⟨⟨_, hmem, (annuli_bandPair h h').ge (Or.inr ⟨_, (hb h').1, rfl⟩)⟩,
      ⟨_, hmem, Or.inr ⟨_, (hb h').2, rfl⟩⟩⟩

/-- A connected set off the middle slab stays on one side of it. -/
theorem pos_iff_of_mem_component {q q' : ClosedBall 3}
    (hq' : q' ∈ connectedComponentIn {q : ClosedBall 3 | cutHeight ≤ |q.val 2|} q) :
    0 < q'.val 2 ↔ 0 < q.val 2 := by
  have hq := mem_connectedComponentIn
    (connectedComponentIn_nonempty_iff.1 ⟨q', hq'⟩)
  have hne : ∀ r ∈ connectedComponentIn {q : ClosedBall 3 | cutHeight ≤ |q.val 2|} q,
      r.val 2 ≠ 0 := fun r hr h0 => by
    have := connectedComponentIn_subset _ _ hr
    simp only [mem_ofPred_eq, h0, abs_zero] at this
    linarith [cutHeight_pos]
  exact ⟨fun h => forall_lt_of_isPreconnected isPreconnected_connectedComponentIn hne hq' h _ hq,
    fun h => forall_lt_of_isPreconnected isPreconnected_connectedComponentIn hne hq h _ hq'⟩

/-- Each new boundary component can meet the annuli although a piece of the cut manifold keeps no
old annulus: the band about the curves of the negative copy in `R₊` gives one. -/
theorem exists_isDecomposition_band :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (S : DecomposingSurface γ)
      (X' : Type) (_ : TopologicalSpace X') (_ : ChartedSpace (EuclideanHalfSpace 3) X')
      (_ : IsManifold (𝓡∂ 3) ∞ X') (_ : CompactSpace X') (_ : T2Space X')
      (o' : Manifold.Orientation (𝓡∂ 3) X') (γ' : SuturedManifold o') (y : X),
      S.IsDecomposition γ' ∧
      (∀ p ∈ (𝓡∂ 3).boundary X',
        (connectedComponentIn ((𝓡∂ 3).boundary X') p ∩ γ'.annuli).Nonempty) ∧
      y ∈ γ.rPlus ∩ S.cut ∧
      Disjoint (connectedComponentIn S.cut y)
        (γ.annuli ∪ γ.tori ∪ ((S.side 1 ∩ γ.rPlus) ∪ (S.side (-1) ∩ γ.rMinus))) := by
  have hh : cutHeight = bandHeight 2⁻¹ := rfl
  have hyz : (band ((1 : Circle), 2⁻¹)).val 2 = cutHeight := val_band_two _
  refine ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, lowBall, lowDisc, ClosedBall 3 ⊕ ClosedBall 3, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, _, cornerPair, band (1, 2⁻¹), isDecomposition_lowDisc,
    fun p hp => (bandPair_component_inter _ _ hp).1, ⟨⟨norm_bandPoint _, ?_⟩, ?_⟩, ?_⟩
  · rw [hyz, hh, bandHeight_le_iff]; norm_num
  · rw [cut_lowDisc, mem_ofPred_eq, hyz, abs_of_pos cutHeight_pos]
  rw [cut_lowDisc, side_lowDisc, side_lowDisc]
  refine disjoint_left.2 fun q hq h => ?_
  have hpos : 0 < q.val 2 := (pos_iff_of_mem_component hq).2 (hyz ▸ cutHeight_pos)
  have hc := cutHeight_pos
  rcases h with (h | h) | (⟨h, -⟩ | ⟨-, h⟩)
  · rw [lowBall, annuli_bandBall] at h
    linarith [h.2.2, bandHeight_lt_iff.2 (show (-1 : ℝ) < 0 by norm_num), bandHeight_zero]
  · exact h.elim
  · simp only [mem_ofPred_eq, signVal_one] at h
    linarith
  · linarith [h.2, bandHeight_lt_iff.2 (show (-2 : ℝ) < 0 by norm_num), bandHeight_zero]

/-- Each new boundary component can meet `R₊` although a piece of the cut manifold keeps no point
of the old one: the positive copy gives it. -/
theorem exists_isDecomposition_positive_copy :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (S : DecomposingSurface γ)
      (X' : Type) (_ : TopologicalSpace X') (_ : ChartedSpace (EuclideanHalfSpace 3) X')
      (_ : IsManifold (𝓡∂ 3) ∞ X') (_ : CompactSpace X') (_ : T2Space X')
      (o' : Manifold.Orientation (𝓡∂ 3) X') (γ' : SuturedManifold o') (y : X),
      S.IsDecomposition γ' ∧
      (∀ p ∈ (𝓡∂ 3).boundary X',
        (connectedComponentIn ((𝓡∂ 3).boundary X') p ∩ γ'.rPlus).Nonempty) ∧
      y ∈ γ.rMinus ∩ S.cut ∧
      Disjoint (connectedComponentIn S.cut y) (γ.rPlus ∪ S.side (-1)) := by
  have hneg : (band ((1 : Circle), (-2 : ℝ))).val 2 < 0 := by
    rw [val_band_two, ← bandHeight_zero, bandHeight_lt_iff]; norm_num
  refine ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, ballSutured, equatorSurface, ClosedBall 3 ⊕ ClosedBall 3, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, _, twoBalls, band (1, -2),
    isDecomposition_equatorSurface, fun p hp => (bandPair_component_inter _ _ hp).2,
    ⟨(band_mem_cap_neg _).2 (show (-2 : ℝ) ≤ -1 by norm_num), ?_⟩, ?_⟩
  · rw [cut_equatorSurface_eq, mem_ofPred_eq, abs_of_neg hneg, val_band_two, ← bandHeight_neg]
    exact bandHeight_le_iff.2 (show (2⁻¹ : ℝ) ≤ - -2 by norm_num)
  rw [cut_equatorSurface_eq, side_equatorSurface_eq]
  refine disjoint_left.2 fun q hq h => ?_
  have hn : ¬ 0 < q.val 2 := fun h' => lt_asymm ((pos_iff_of_mem_component hq).1 h') hneg
  rcases h with h | h
  · exact hn (cap_one_subset_upper h)
  · simp only [mem_ofPred_eq, signVal_neg_one] at h
    exact hn (by linarith [cutHeight_pos])

/-! ### Positive normals -/

/-- Every decomposing surface has a positive normal. -/
theorem exists_isPositiveNormal : ∀ (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
      (o : Manifold.Orientation (𝓡∂ 3) M) (γ : SuturedManifold o) (S : DecomposingSurface γ),
      ∃ ν, S.IsPositiveNormal ν :=
  fun _ _ _ _ _ _ _ _ S => ⟨_, S.isPositiveNormal_fibreVelocity⟩

/-- The positive normals form a convex family. -/
theorem isPositiveNormal_segment : ∀ (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
      (o : Manifold.Orientation (𝓡∂ 3) M) (γ : SuturedManifold o) (S : DecomposingSurface γ)
      (ν ν' : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0))),
      S.IsPositiveNormal ν → S.IsPositiveNormal ν' → ∀ r ∈ Set.Icc (0 : ℝ) 1,
        S.IsPositiveNormal fun x => (1 - r) • ν x + r • ν' x :=
  fun _ _ _ _ _ _ _ _ _ _ _ h h' _ hr => h.segment h' hr

/-- A positive normal is, at each point, the unit normal of the surface for some inner product. -/
theorem exists_inner_unit_normal : ∀ (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
      (o : Manifold.Orientation (𝓡∂ 3) M) (γ : SuturedManifold o) (S : DecomposingSurface γ)
      (ν : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0))), S.IsPositiveNormal ν →
      ∀ x, ∃ B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 3)),
        (∀ w w', B w w' = B w' w) ∧ (∀ w, w ≠ 0 → 0 < B w w) ∧ B (ν x) (ν x) = 1 ∧
          ∀ u : EuclideanSpace ℝ (Fin 2),
            B (ν x) (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, 0) (u, (0 : ℝ))) = 0 := by
  intro M _ _ _ _ _ o γ S ν hν x
  let e := S.tubeEquiv (x, 0)
  let a := S.normalCoord ν x
  have ha : 0 < a.2 := S.normalCoord_snd_pos hν x
  let Q : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    a.2⁻¹ • ((LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) ∘ₗ e.symm.toLinearMap)
  let P : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) ∘ₗ e.symm.toLinearMap - Q.smulRight a.1
  have hPν : P (ν x) = 0 ∧ Q (ν x) = 1 := by
    have hQ : Q (ν x) = 1 := inv_mul_cancel₀ ha.ne'
    refine ⟨?_, hQ⟩
    show a.1 - Q (ν x) • a.1 = 0
    rw [hQ, one_smul, sub_self]
  have hTS : ∀ u : EuclideanSpace ℝ (Fin 2), e.symm (S.tubeDeriv (x, 0) (u, 0)) = (u, 0) :=
    fun u => e.symm_apply_apply (u, 0)
  refine ⟨(innerₗ (EuclideanSpace ℝ (Fin 2))).compl₁₂ P P + (LinearMap.mul ℝ ℝ).compl₁₂ Q Q,
    fun w w' => ?_, fun w hw => ?_, ?_, fun u => ?_⟩
  · simp [real_inner_comm, mul_comm]
  · show 0 < ⟪P w, P w⟫ + Q w * Q w
    by_contra hle
    have hP : P w = 0 := inner_self_eq_zero.1 (le_antisymm
      (by nlinarith [mul_self_nonneg (Q w)]) real_inner_self_nonneg)
    have hQ : Q w = 0 := mul_self_eq_zero.1 (le_antisymm
      (by nlinarith [real_inner_self_nonneg (x := P w)]) (mul_self_nonneg _))
    have h2 : (e.symm w).2 = 0 := (mul_eq_zero.1 hQ).resolve_left (inv_ne_zero ha.ne')
    have h1 : (e.symm w).1 = 0 := by
      have : (e.symm w).1 - Q w • a.1 = 0 := hP
      rwa [hQ, zero_smul, sub_zero] at this
    exact hw (e.symm.map_eq_zero_iff.1 (Prod.ext h1 h2))
  · show ⟪P (ν x), P (ν x)⟫ + Q (ν x) * Q (ν x) = 1
    simp [hPν.1, hPν.2]
  · show ⟪P (ν x), _⟫ + Q (ν x) * Q (S.tubeDeriv (x, 0) (u, 0)) = 0
    rw [hPν.1, inner_zero_left, zero_add, hPν.2, one_mul]
    show a.2⁻¹ * (e.symm (S.tubeDeriv (x, 0) (u, 0))).2 = 0
    rw [hTS, mul_zero]

/-- The choice of positive normal is harmless, also where the boundary of the surface crosses the
annuli: every positive normal that some field is nowhere opposite to gives the same structures. -/
theorem isOuter_iff_every_positive_normal : ∀ (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
      (o : Manifold.Orientation (𝓡∂ 3) M) (γ : SuturedManifold o) (S : DecomposingSurface γ)
      (ν' : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0))), S.IsPositiveNormal ν' →
      (∃ v : ∀ p : M, TangentSpace (𝓡∂ 3) p, γ.IsBoundaryCompatible v ∧
        ∀ x : S.Surface, ¬ SuturedManifold.IsPositiveMultiple (v (S.tube (x, 0))) (-ν' x)) →
      ∀ s : γ.Spinc, (S.IsOuter s ↔
        ∃ (v : ∀ p : M, TangentSpace (𝓡∂ 3) p) (hv : γ.IsBoundaryCompatible v),
          SuturedManifold.Spinc.mk γ v hv = s ∧
            ∀ x : S.Surface, ¬ SuturedManifold.IsPositiveMultiple (v (S.tube (x, 0))) (-ν' x)) := by
  rintro M _ _ _ _ _ o γ S ν' hν' ⟨v, hv, h⟩
  refine (FurtherTheory.SuturedOuter.forall_opposite_or_isOuter_iff hν').resolve_left fun ho => ?_
  obtain ⟨x, hx⟩ := ho v hv
  exact h x hx

section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (S : DecomposingSurface γ)

/-- The surface is upright: along its boundary the height direction of the annuli is tangent to it
or points to its positive side. -/
def IsUpright : Prop :=
  ∀ x ∈ (𝓡∂ 2).boundary S.Surface, ∀ (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ),
    t ∈ Icc (-1 : ℝ) 1 → γ.collar i (z, t) = S.tube (x, 0) →
      ∃ (u : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 ≤ r ∧
        (show EuclideanSpace ℝ (Fin 3) from
            mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, 0) (u, r)) =
          (show EuclideanSpace ℝ (Fin 3) from
            mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t (1 : ℝ))

/-- A continuous field along the surface that points to its positive side, and off the annuli is
tangent to the boundary of `M`. -/
def IsTransverse (ν : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0))) : Prop :=
  Continuous (fun x => (⟨S.tube (x, 0), ν x⟩ : TangentBundle (𝓡∂ 3) M)) ∧
    (∀ x, ∃ (u : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, 0) (u, r) = ν x) ∧
    ∀ x ∈ (𝓡∂ 2).boundary S.Surface, S.tube (x, 0) ∉ γ.annuli →
      ¬ Manifold.IsOutwardPointing (𝓡∂ 3) (S.tube (x, 0)) (ν x) ∧
        ¬ Manifold.IsOutwardPointing (𝓡∂ 3) (S.tube (x, 0)) (-ν x)

/-- The unit normal of any metric will do when the surface is upright and meets `R(γ)` at right
angles: the transverse field need only be tangent to the boundary of `M` off the annuli. -/
theorem isOuter_iff_transverse_of_upright (hS : IsUpright S)
    (ν : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0))) (hν : IsTransverse S ν)
    (s : γ.Spinc) : S.IsOuter s ↔
      ∃ (v : ∀ p : M, TangentSpace (𝓡∂ 3) p) (hv : γ.IsBoundaryCompatible v),
        SuturedManifold.Spinc.mk γ v hv = s ∧
          ∀ x : S.Surface, ¬ SuturedManifold.IsPositiveMultiple (v (S.tube (x, 0))) (-ν x) := by
  obtain ⟨hc, hp, ht⟩ := hν
  refine FurtherTheory.SuturedOuter.isOuter_iff_exists_field_of_upright (fun x hx hA w hw => ?_) hc
    (fun x => ?_) ht s
  · obtain ⟨i, ⟨z, t⟩, ht, he⟩ := mem_iUnion.1 hA
    obtain ⟨c, hc, hcw⟩ := hw.2.2 i z t ht he
    obtain ⟨u, r, hr, hur⟩ := hS x hx i z t ht he
    have hw' : w = c • mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, 0) (u, r) :=
      hcw.trans (congrArg (c • ·) hur.symm)
    rw [hw', S.normalPart_smul, S.normalPart_mfderiv]
    exact mul_nonneg hc.le hr
  · obtain ⟨u, r, hr, hur⟩ := hp x
    rw [← hur, S.normalPart_mfderiv]
    exact hr

/-- A smooth isotopy of `M` that keeps `R₊`, `R₋` and the annuli. -/
def KeepsSutures (γ : SuturedManifold o) (G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun a : ℝ × M => G a.1 a.2) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun a : ℝ × M => (G a.1).symm a.2) ∧
    (∀ x, G 0 x = x) ∧ (∀ u x, G u x ∈ γ.rPlus ↔ x ∈ γ.rPlus) ∧
    (∀ u x, G u x ∈ γ.rMinus ↔ x ∈ γ.rMinus) ∧ ∀ u x, G u x ∈ γ.annuli ↔ x ∈ γ.annuli

/-- `O_S` does not change when the surface moves by an isotopy of `M` that keeps `R₊`, `R₋` and the
annuli. -/
theorem isOuter_iff_of_isotopy {G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M} (hG : KeepsSutures γ G)
    (h : IsDecomposingTube γ fun p => G 1 (S.tube p)) (s : γ.Spinc) :
    DecomposingSurface.IsOuter { S with tube := fun p => G 1 (S.tube p),
                                        isDecomposingTube := h } s ↔ S.IsOuter s := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hG
  by_cases hT : γ.tori = ∅
  · exact S.isOuter_withTube_iff ⟨h1, h2, h3, h4, h5, h6⟩ hT h fun _ => rfl
  · exact ⟨fun ⟨v, hv, _⟩ => absurd hv.2.2.2 hT, fun ⟨v, hv, _⟩ => absurd hv.2.2.2 hT⟩

end

/-- The velocity of the fibres can be a positive normal. -/
theorem exists_isPositiveNormal_fibre :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (S : DecomposingSurface γ)
      (ν : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0))) (x : S.Surface),
      S.IsPositiveNormal ν ∧ (show EuclideanSpace ℝ (Fin 3) from ν x) =
        (show EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun u : ℝ => S.tube (x, u)) 0 (1 : ℝ)) :=
  ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    ballSutured, capSurface (-1), _, rimPoint 1,
    (capSurface (-1)).isPositiveNormal_fibreVelocity, (capSurface (-1)).tubeDeriv_fibre_eq _ 0⟩

/-- A field can fail to make its class outer although it is not opposite to a positive normal at
some point of the surface. -/
theorem exists_good_point_not_isOuter :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (S : DecomposingSurface γ)
      (v : ∀ p : X, TangentSpace (𝓡∂ 3) p) (hv : γ.IsBoundaryCompatible v)
      (ν : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0))),
      S.IsPositiveNormal ν ∧
        (∃ x : S.Surface, ¬ SuturedManifold.IsPositiveMultiple (v (S.tube (x, 0))) (-ν x)) ∧
        ¬ S.IsOuter (SuturedManifold.Spinc.mk γ v hv) := by
  refine ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, ballSutured, capSurface (-1), ballFlow, isBoundaryCompatible_ballFlow, _,
    (capSurface (-1)).isPositiveNormal_fibreVelocity, ⟨rimPoint 1, ?_⟩, not_isOuter_capSurface _⟩
  have hx : rimPoint 1 ∈ (𝓡∂ 2).boundary (ClosedBall 2) := by
    simp [ClosedBall.boundary_eq, rimPoint, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hp : (capSurface (-1)).tube (rimPoint 1, 0) ∈ ballSutured.rPlus \ ballSutured.annuli := by
    rw [show (capSurface (-1)).tube (rimPoint 1, 0) = slice (rimPoint 1, 2) by
      simp [capSurface, sliceMap]]
    exact ⟨by rw [slice_rimPoint]; exact (band_mem_cap_one _).2 one_le_two,
      slice_two_notMem_annuli _⟩
  have hout := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1
    ((isBoundaryCompatible_ballFlow.2.2.1 _).1 hp)).2
  rintro ⟨c, -, h⟩
  let N : EuclideanSpace ℝ (Fin 3) := (capSurface (-1)).tubeDeriv (rimPoint 1, 0) (0, 1)
  have h0 : N 0 = 0 := ((capSurface (-1)).tubeDeriv_apply_zero_eq_zero_iff hx 0 (0, 1)).2 rfl
  refine hout.ne ((congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h).trans ?_)
  show (c • -N) 0 = 0
  simp [h0]

/-! ### The empty surface -/

/-- Example: the empty surface. -/
def emptySurface : DecomposingSurface ballSutured where
  Surface := Empty
  chartedSpace := ChartedSpace.empty _ Empty
  isManifold := @IsManifold.empty _ _ _ _ _ _ _ (𝓡∂ 2) ∞ Empty _ (ChartedSpace.empty _ Empty) _
  tube p := p.1.elim
  isDecomposingTube := by
    refine ⟨fun p => p.1.elim,
      ⟨⟨⟨Subsingleton.elim _ _⟩, fun p => p.1.elim⟩, by simp [range_eq_empty]⟩,
      fun p => p.1.elim, fun p => p.1.elim,
      fun y hy => (show y ∈ (∅ : Set (ClosedBall 3)) from hy.2).elim, fun x => x.elim,
      fun i y hy => ?_⟩
    obtain ⟨⟨p, -, -⟩, -⟩ := hy
    exact p.1.elim

/-- Every structure is outer for the empty surface. -/
theorem isOuter_emptySurface (s : ballSutured.Spinc) : emptySurface.IsOuter s := by
  induction s using Quot.inductionOn with
  | h v => exact ⟨v.1, v.2, rfl, fun (x : Empty) => x.elim,
      ⟨continuous_of_discreteTopology (α := Empty), fun (x : Empty) => x.elim,
        fun (x : Empty) => x.elim⟩, fun (x : Empty) => x.elim⟩

/-- The decomposition along the empty surface is the ball itself. -/
theorem isDecomposition_emptySurface : emptySurface.IsDecomposition ballSutured := by
  have hcut : emptySurface.cut = univ := by
    refine eq_univ_of_forall fun q => ?_
    rintro ⟨p, -, -⟩
    exact p.1.elim
  have hside : ∀ σ, emptySurface.side σ = ∅ := fun σ => by
    refine eq_empty_of_forall_notMem ?_
    rintro - ⟨p, -, -⟩
    exact p.1.elim
  have hdom : IsEmpty (↥((emptySurface.side 1 ∩ ballSutured.rMinus) ∪
      (emptySurface.side (-1) ∩ ballSutured.rPlus)) × Icc (-1 : ℝ) 1) :=
    ⟨fun z => by
      obtain ⟨⟨q, hq⟩, -⟩ := z
      simp [hside] at hq⟩
  refine ⟨id, Topology.IsEmbedding.id, by simp [hcut], contMDiffOn_id, fun p _ v hv => ?_,
    isEmptyElim, ⟨⟨Subsingleton.elim _ _⟩, fun z => isEmptyElim z⟩, fun z => ?_,
    fun a => isEmptyElim a, ?_, ?_, ?_, ?_⟩
  · simpa [mfderiv_id] using hv
  · exact isEmptyElim (z, (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1))
  · simp [range_eq_empty]
  · simp [hcut, range_eq_empty]
  · simp only [show ballSutured.tori = ∅ from rfl, hcut, hside, inter_univ, union_empty,
      range_eq_empty, image_id]
    exact (closure_diff_annuli 1 (Or.inl rfl)).symm
  · simp only [show ballSutured.tori = ∅ from rfl, hcut, hside, inter_univ, union_empty,
      range_eq_empty, image_id]
    exact (closure_diff_annuli (-1) (Or.inr rfl)).symm

/-- A decomposing surface can meet `R₊`, as the disc through the upper cap does. -/
theorem exists_tube_mem_rPlus :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (S : DecomposingSurface γ),
        ∃ x ∈ (𝓡∂ 2).boundary S.Surface, S.tube (x, 0) ∈ γ.rPlus := by
  refine ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, ballSutured, capSurface 1, rimPoint 1, ?_, ?_⟩
  · show rimPoint 1 ∈ (𝓡∂ 2).boundary (ClosedBall 2)
    simp [ClosedBall.boundary_eq, rimPoint, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · simpa [capSurface, sliceMap, slice_rimPoint, show ballSutured.rPlus = cap 1 from rfl] using
      (band_mem_cap_one ((1 : Circle), (2 : ℝ))).2 one_le_two

/-- A nice surface has interior points, as the equatorial disc has. -/
theorem exists_isNice_interior_point :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (S : DecomposingSurface γ),
        S.IsNice ∧ ∃ x : S.Surface, x ∉ (𝓡∂ 2).boundary S.Surface :=
  ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    ballSutured, equatorSurface, isNice_equatorSurface, ClosedBall.mk 0 (by simp), by
      show ClosedBall.mk 0 _ ∉ (𝓡∂ 2).boundary (ClosedBall 2)
      simp [ClosedBall.boundary_eq]⟩

/-- A continuous function on the circle has equal values at two opposite points. -/
theorem not_injective_circle {f : Circle → ℝ} (hf : Continuous f) : ¬ Function.Injective f := by
  have := preconnectedSpace_circle
  have h2 : ∀ z : Circle, z * Circle.exp Real.pi * Circle.exp Real.pi = z := fun z => by
    rw [mul_assoc, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi, mul_one]
  have hg : Continuous fun z => f z - f (z * Circle.exp Real.pi) :=
    hf.sub (hf.comp (continuous_mul_const _))
  obtain ⟨z, hz⟩ : (0 : ℝ) ∈ range fun z => f z - f (z * Circle.exp Real.pi) := by
    rcases le_total (f 1) (f (1 * Circle.exp Real.pi)) with h | h
    · exact mem_range_of_exists_le_of_exists_ge hg ⟨1, sub_nonpos.2 h⟩
        ⟨1 * Circle.exp Real.pi, by rw [h2]; exact sub_nonneg.2 h⟩
    · exact mem_range_of_exists_le_of_exists_ge hg
        ⟨1 * Circle.exp Real.pi, by rw [h2]; exact sub_nonpos.2 h⟩ ⟨1, sub_nonneg.2 h⟩
  intro hi
  have h := mul_left_cancel ((mul_one z).trans (hi (sub_eq_zero.1 hz)))
  exact Circle.exp_pi_ne_one h.symm

/-- The product disc is nice: it meets `R₊` and `R₋` in one arc each, in no closed curve. -/
theorem isNice_meridianDisc : meridianDisc.IsNice := by
  refine ⟨fun (x : ClosedBall 2) => ⟨rimPoint 1, ?_, ?_⟩, fun v hv y hy hC => ?_⟩
  · have : PreconnectedSpace (ClosedBall 2) := inferInstance
    exact this.connectedComponent_eq_univ x ▸ mem_univ _
  · show rimPoint 1 ∈ (𝓡∂ 2).boundary (ClosedBall 2)
    rw [ClosedBall.boundary_eq]
    simp [rimPoint, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · obtain ⟨σ, hσ, he⟩ := connectedComponentIn_surfaceR hv
    obtain ⟨e⟩ := hC
    have hsub : connectedComponentIn (meridianDisc.carrier ∩
        connectedComponentIn ballSutured.surfaceR v) y ⊆ {q | q.val 0 = 0} ∩ cap σ := by
      rw [← carrier_meridianDisc, ← he]
      exact connectedComponentIn_subset _ _
    refine absurd (fun z z' h => ?_) (not_injective_circle (f := fun z => (e.symm z).val.val 1)
      ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
        (ClosedBall.continuous_val.comp (continuous_subtype_val.comp e.symm.continuous))))
    refine e.symm.injective (Subtype.ext (ClosedBall.ext ?_))
    obtain ⟨h0, hn, h2⟩ := hsub (e.symm z).2
    obtain ⟨h0', hn', h2'⟩ := hsub (e.symm z').2
    have hs := sum_sq_of_norm_eq_one hn
    have hs' := sum_sq_of_norm_eq_one hn'
    have hp : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
    rw [h0, show (e.symm z).val.val 1 = _ from h] at hs
    rw [h0'] at hs'
    have h3 : σ * (e.symm z).val.val 2 = σ * (e.symm z').val.val 2 :=
      (pow_left_inj₀ (hp.le.trans h2) (hp.le.trans h2') two_ne_zero).1 (by
        rw [mul_pow, mul_pow]; linear_combination σ ^ 2 * (hs - hs'))
    ext i
    fin_cases i
    · exact h0.trans h0'.symm
    · exact h
    · exact mul_left_cancel₀ (fun h => by rw [h, zero_mul] at h2; exact hp.not_ge h2) h3

theorem disjoint_narrow_equator (x : ClosedBall 2) (t : ℝ) (q : FurtherNotions.InnerSphere.Sphere × ℝ)
    (ht : |t| < 1 / 4) : equatorSurface.tube (x, t) ≠ FurtherNotions.InnerSphere.tube q := fun h => by
  have h1 := FurtherNotions.InnerSphere.lt_tube_two q
  rw [← h] at h1
  rw [show equatorSurface.tube (x, t) = slice (x, 2⁻¹ * t) by simp [equatorSurface, sliceMap],
    val_slice_height] at h1
  have h2 : bandHeight (2⁻¹ * t) < bandHeight (1 / 8) :=
    bandHeight_lt_iff.2 (by linarith [(abs_lt.1 ht).2])
  have h3 : bandHeight (1 / 8) ≤ 1 / 8 :=
    div_le_self (by norm_num) (Real.one_le_sqrt.2 (by norm_num))
  exact (h1.trans (h2.trans_le h3)).false

/-- Example: the equatorial disc together with a small sphere inside the ball. -/
def discAndSphere : DecomposingSurface ballSutured :=
  FurtherNotions.ClosedComponent.addClosed rfl equatorSurface FurtherNotions.InnerSphere.tube
    FurtherNotions.InnerSphere.contMDiff_tube FurtherNotions.InnerSphere.isOpenEmbedding_tube
    FurtherNotions.InnerSphere.bijective_mfderiv_tube FurtherNotions.InnerSphere.tube_notMem_boundary
    disjoint_narrow_equator

theorem carrier_discAndSphere : discAndSphere.carrier =
    equatorSurface.carrier ∪ FurtherNotions.InnerSphere.tube '' {p | p.2 = 0} :=
  FurtherNotions.ClosedComponent.sumTube_image_zero _ _

theorem disjoint_discAndSphere_surfaceR :
    Disjoint discAndSphere.carrier ballSutured.surfaceR := by
  rw [carrier_discAndSphere, disjoint_union_left]
  refine ⟨disjoint_left.2 ?_, disjoint_left.2 ?_⟩
  · rintro _ ⟨⟨x, t⟩, (rfl : t = 0), rfl⟩ this
    have h0 : (sliceMap 2⁻¹ 0 (x, 0)).val 2 = 0 := by
      simp [sliceMap, val_slice, slicePoint_apply_two]
    rw [surfaceR_ballSutured] at this
    rcases this with h | h
    · exact absurd (cap_one_subset_upper h) (by simp [equatorSurface, h0])
    · exact absurd (cap_neg_subset_lower h) (by simp [equatorSurface, h0])
  · rintro _ ⟨p, -, rfl⟩ h
    refine FurtherNotions.InnerSphere.tube_notMem_boundary p ?_
    rw [surfaceR_ballSutured] at h
    rw [ClosedBall.boundary_eq]
    exact h.elim (·.1) (·.1)

/-- With a sphere inside the ball added, the equatorial disc is no longer nice. -/
theorem not_isNice_discAndSphere : ¬ discAndSphere.IsNice := by
  rintro ⟨h, -⟩
  obtain ⟨x, hx, hb⟩ := h (Sum.inr (FurtherNotions.InnerSphere.ofUnit
    ⟨EuclideanSpace.single 2 1, by simp⟩) : equatorSurface.Surface ⊕ FurtherNotions.InnerSphere.Sphere)
  have hr := isPreconnected_connectedComponent.subset_isClopen isClopen_range_inr
    ⟨_, mem_connectedComponent, mem_range_self _⟩ hx
  obtain ⟨y, rfl⟩ := hr
  have hb' : (Sum.inr y : equatorSurface.Surface ⊕ FurtherNotions.InnerSphere.Sphere) ∈
    (𝓡∂ 2).boundary (equatorSurface.Surface ⊕ FurtherNotions.InnerSphere.Sphere) := hb
  rw [ModelWithCorners.boundary_disjointUnion] at hb'
  simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb'

/-- A surface that misses `R(γ)` and has boundary need not be nice: the equatorial disc is not when
a sphere inside the ball is added. -/
theorem exists_not_isNice_of_closed_component :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (S : DecomposingSurface γ),
        Disjoint S.carrier γ.surfaceR ∧ ((𝓡∂ 2).boundary S.Surface).Nonempty ∧ ¬ S.IsNice := by
  refine ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, ballSutured, discAndSphere, disjoint_discAndSphere_surfaceR, ⟨Sum.inl (rimPoint 1), ?_⟩,
    not_isNice_discAndSphere⟩
  show (Sum.inl (rimPoint 1) : equatorSurface.Surface ⊕ FurtherNotions.InnerSphere.Sphere) ∈
    (𝓡∂ 2).boundary (equatorSurface.Surface ⊕ FurtherNotions.InnerSphere.Sphere)
  rw [ModelWithCorners.boundary_disjointUnion]
  refine Or.inl (mem_image_of_mem _ ?_)
  show rimPoint 1 ∈ (𝓡∂ 2).boundary (ClosedBall 2)
  simp [ClosedBall.boundary_eq, rimPoint, EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- The empty surface has outer classes. -/
theorem exists_isOuter_isEmpty :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (S : DecomposingSurface γ)
      (s : γ.Spinc),
        S.IsOuter s ∧ IsEmpty S.Surface :=
  ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    ballSutured, emptySurface, ballSpinc, isOuter_emptySurface ballSpinc,
    (inferInstance : IsEmpty Empty)⟩

/-- The decomposition along the empty surface keeps the annuli. -/
theorem exists_isDecomposition_isEmpty :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (S : DecomposingSurface γ)
      (γ' : SuturedManifold o),
        S.IsDecomposition γ' ∧ IsEmpty S.Surface ∧ 0 < γ'.numAnnuli :=
  ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    ballSutured, emptySurface, ballSutured, isDecomposition_emptySurface,
    (inferInstance : IsEmpty Empty), Nat.one_pos⟩

/-- The decomposition along the empty surface keeps the tori: the solid torus with toral boundary is
its own decomposition. -/
theorem exists_isDecomposition_tori :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (S : DecomposingSurface γ),
        S.IsDecomposition γ ∧ IsEmpty S.Surface ∧ γ.tori.Nonempty ∧
          γ.tori = (𝓡∂ 3).boundary X :=
  ⟨SolidTorus, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Checks.SuturedTori.toral, Checks.SuturedTori.emptySurface _,
    Checks.SuturedTori.isDecomposition_emptySurface _, (inferInstance : IsEmpty Empty),
    ⟨_, Checks.SuturedTori.range_torusPoint.subset (mem_range_self (1, 1))⟩, rfl⟩

/-- Cut along a disc whose boundary is a circle in `R₊`, the ball falls into two balls with one
suture each, the new one in a band about the circle on the upper copy of the disc. -/
theorem exists_isDecomposition_cornerPair :
    ∃ S : DecomposingSurface lowBall, S.cut = {q | cutHeight ≤ |q.val 2|} ∧
      S.side 1 = {q | q.val 2 = -cutHeight} ∧ S.side (-1) = {q | q.val 2 = cutHeight} ∧
        S.IsDecomposition cornerPair :=
  ⟨lowDisc, cut_lowDisc, by simpa [signVal_one] using side_lowDisc 1,
    by simpa [signVal_neg_one] using side_lowDisc (-1), isDecomposition_lowDisc⟩

/-- Cut along the equatorial disc, the ball with one suture falls into two such balls. -/
theorem exists_isDecomposition_twoBalls :
    ∃ S : DecomposingSurface ballSutured, S.cut = {q | cutHeight ≤ |q.val 2|} ∧
      S.side 1 = {q | q.val 2 = -cutHeight} ∧ S.side (-1) = {q | q.val 2 = cutHeight} ∧
        S.IsDecomposition twoBalls :=
  ⟨equatorSurface, cut_equatorSurface_eq, by simpa [signVal_one] using side_equatorSurface_eq 1,
    by simpa [signVal_neg_one] using side_equatorSurface_eq (-1), isDecomposition_equatorSurface⟩

/-- The product neighbourhood of a decomposing surface has no double points. -/
theorem injective_tube : ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
      [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
      (o : Manifold.Orientation (𝓡∂ 3) M) (γ : SuturedManifold o) (S : DecomposingSurface γ),
      Function.Injective S.tube :=
  fun _ _ _ _ _ _ _ _ S => S.isDecomposingTube.2.1.injective

/-- A decomposing surface is a compact subset of the manifold. -/
theorem isCompact_carrier :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
      [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] (o : Manifold.Orientation (𝓡∂ 3) M)
      (γ : SuturedManifold o) (S : DecomposingSurface γ), IsCompact S.carrier := by
  intro M _ _ _ _ _ o γ S
  rw [DecomposingSurface.carrier, show {p : S.Surface × ℝ | p.2 = 0} = univ ×ˢ {0} by ext; simp]
  exact (isCompact_univ.prod isCompact_singleton).image S.isDecomposingTube.2.1.continuous

/-- The core of an annulus separates it, so is no allowed trace on a torus. -/
theorem not_hasParallelToralTrace_separating :
    ¬ HasParallelToralTrace (univ : Set (Circle × ℝ)) (fun p : Circle × ℝ => p) := by
  intro h
  have hF : (fun p : Circle × ℝ => p) '' {p | p.2 = 0} ∩ univ = {p : Circle × ℝ | p.2 = 0} := by
    simp
  have hC : IsPreconnected {p : Circle × ℝ | p.2 = 0} := by
    have := preconnectedSpace_circle
    rw [show {p : Circle × ℝ | p.2 = 0} = univ ×ˢ {(0 : ℝ)} by ext; simp]
    exact isPreconnected_univ.prod isPreconnected_singleton
  obtain ⟨-, h, -⟩ := h ((1, 0) : Circle × ℝ) ⟨⟨(1, 0), rfl, rfl⟩, trivial⟩
  have := preconnectedSpace_circle
  rw [hF, hC.connectedComponentIn (show ((1, 0) : Circle × ℝ) ∈ _ from rfl),
    connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] at h
  obtain ⟨q, ⟨-, hq⟩, hq0⟩ := h.intermediate_value
    (show ((1, -1) : Circle × ℝ) ∈ _ from ⟨trivial, by simp⟩)
    (show ((1, 1) : Circle × ℝ) ∈ _ from ⟨trivial, by simp⟩) continuous_snd.continuousOn
    (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
  exact hq hq0

/-- A surface that misses the tori satisfies the condition on them. -/
theorem hasParallelToralTrace_of_disjoint {S X : Type*} [TopologicalSpace X] {T : Set X}
    {c : S × ℝ → X} (h : Disjoint (c '' {p | p.2 = 0}) T) : HasParallelToralTrace T c :=
  fun _ hy => (disjoint_left.1 h hy.1 hy.2).elim

/-- On a torus, two parallel circles with parallel coorientations are an allowed trace. -/
theorem hasParallelToralTrace_parallel :
    HasParallelToralTrace (univ : Set (Circle × Circle)) fun p : (Bool × Circle) × ℝ =>
      (if p.1.1 then Circle.exp p.2 else -Circle.exp p.2, p.1.2) := by
  open FurtherNotions.ParallelCircles in
  have h1 : (-1 : Circle) ≠ 1 := Circle.neg_ne_self 1
  have e : (fun p : (Bool × Circle) × ℝ =>
      ((if p.1.1 then Circle.exp p.2 else -Circle.exp p.2, p.1.2) : Circle × Circle)) =
        fibres 1 := by
    funext p
    rw [fibres, one_mul]
  rw [e]
  have hP : ∀ {z : Circle × Circle} {τ : ℤˣ}, 0 < ((τ : ℤ) : ℝ) * (z.1 : ℂ).im →
      PointsInto (fibres 1) {q | q.1 = 1}
          (connectedComponentIn (univ \ {q : Circle × Circle | q.1 = 1 ∨ q.1 = -1}) z) τ ∧
        PointsInto (fibres 1) {q | q.1 = -1}
          (connectedComponentIn (univ \ {q : Circle × Circle | q.1 = 1 ∨ q.1 = -1}) z) (-τ) := by
    intro z τ hz
    constructor <;> rintro ⟨_ | _, w⟩ hx
    · exact absurd (by simpa [fibres] using hx) h1
    · refine ⟨1, one_pos, fun t ht => mem_half hz ?_⟩
      have := Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (by linarith [Real.two_le_pi]))
      rw [im_fibres]
      rcases Int.units_eq_one_or τ with rfl | rfl <;> simpa using this
    · refine ⟨1, one_pos, fun t ht => mem_half hz ?_⟩
      have := Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (by linarith [Real.two_le_pi]))
      rw [im_fibres]
      rcases Int.units_eq_one_or τ with rfl | rfl <;> simpa using this
    · exact absurd (by simpa [fibres] using hx) h1.symm
  intro y hy
  rw [image_fibres] at hy ⊢
  rw [connectedComponentIn_trace hy, connectedComponentIn_torus]
  refine ⟨nonempty_homeomorph _, isPreconnected_diff _, fun y' hy' _ hne z hz => ?_⟩
  rw [connectedComponentIn_trace hy'] at hne hz ⊢
  have h2 : {q : Circle × Circle | q.1 = y.1} ∪ {q | q.1 = y'.1} = {q | q.1 = 1 ∨ q.1 = -1} := by
    rcases hy with hy | hy <;> rcases hy' with hy' | hy' <;> rw [hy, hy'] at hne ⊢
    · exact absurd rfl hne
    · rfl
    · exact union_comm _ _
    · exact absurd rfl hne
  rw [h2] at hz ⊢
  obtain ⟨τ, hτ⟩ := exists_unit_pos hz.2
  have h3 := hP hτ
  rcases hy with hy | hy <;> rcases hy' with hy' | hy' <;> rw [hy, hy'] at hne ⊢
  · exact absurd rfl hne
  · rcases Int.units_eq_one_or τ with rfl | rfl
    · exact Or.inl h3
    · exact Or.inr (neg_neg (1 : ℤˣ) ▸ h3)
  · rcases Int.units_eq_one_or τ with rfl | rfl
    · exact Or.inr h3.symm
    · exact Or.inl (neg_neg (1 : ℤˣ) ▸ h3.symm)
  · exact absurd rfl hne

/-- Non-example: with opposite coorientations they are not, as they do not represent one class. -/
theorem not_hasParallelToralTrace_opposite :
    ¬ HasParallelToralTrace (univ : Set (Circle × Circle)) fun p : (Bool × Circle) × ℝ =>
      (if p.1.1 then Circle.exp p.2 else -Circle.exp (-p.2), p.1.2) := by
  open FurtherNotions.ParallelCircles in
  have h1 : (-1 : Circle) ≠ 1 := Circle.neg_ne_self 1
  have e : (fun p : (Bool × Circle) × ℝ =>
      ((if p.1.1 then Circle.exp p.2 else -Circle.exp (-p.2), p.1.2) : Circle × Circle)) =
        fibres (-1) := by
    funext p
    rw [fibres, neg_one_mul]
  rw [e]
  intro h
  have hz : 0 < (Circle.exp (Real.pi / 2) : ℂ).im := by simp [Circle.coe_exp]
  obtain ⟨-, -, h⟩ := h (1, 1) (by rw [image_fibres]; exact Or.inl rfl)
  have h := h (-1, 1) (by rw [image_fibres]; exact Or.inr rfl)
  rw [image_fibres, connectedComponentIn_trace (y := (1, 1)) (Or.inl rfl),
    connectedComponentIn_trace (y := (-1, 1)) (Or.inr rfl), connectedComponentIn_torus,
    connectedComponentIn_torus] at h
  have h := h rfl (fun he => h1 (he.subset (rfl : ((-1, 1) : Circle × Circle).1 = -1)))
    (Circle.exp (Real.pi / 2), 1) ⟨trivial, by
      rintro (h | h) <;> simp [show Circle.exp (Real.pi / 2) = _ from h] at hz⟩
  have h2 : ∀ x : Bool × Circle, ∀ ε > 0, ∃ t ∈ Ioo (0 : ℝ) ε,
      ((fibres (-1) (x, (((-1 : ℤˣ) : ℤ) : ℝ) * t)).1 : ℂ).im ≤ 0 := fun x ε hε => by
    refine ⟨min (ε / 2) 1, ⟨by positivity, (min_le_left _ _).trans_lt (half_lt_self hε)⟩, ?_⟩
    have h3 := Real.sin_pos_of_pos_of_lt_pi (x := min (ε / 2) 1) (by positivity)
      ((min_le_right _ _).trans_lt (by linarith [Real.two_le_pi]))
    rw [im_fibres]
    rcases x with ⟨_ | _, w⟩ <;> simpa using h3.le
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · obtain ⟨ε, hε, h⟩ := h (false, 1) (by simp [fibres])
    obtain ⟨t, ht, h2⟩ := h2 (false, 1) ε hε
    exact h2.not_gt (im_pos_of_mem_half hz (h t ht))
  · obtain ⟨ε, hε, h⟩ := h (true, 1) (by simp [fibres])
    obtain ⟨t, ht, h2⟩ := h2 (true, 1) ε hε
    exact h2.not_gt (im_pos_of_mem_half hz (h t ht))

/-- The trace of a decomposing surface on the tori: two circles that cut a torus into two annuli are
one when the surface has the same direction at both, not when it has opposite directions, as they
then represent opposite classes; a separating circle is none either. -/
theorem hasParallelToralTrace_values :
    (∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
        [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] (o : Manifold.Orientation (𝓡∂ 3) M)
        (γ : SuturedManifold o) (S : DecomposingSurface γ), HasParallelToralTrace γ.tori S.tube) ∧
      HasParallelToralTrace (univ : Set (Circle × Circle)) (fun p : (Bool × Circle) × ℝ =>
        (if p.1.1 then Circle.exp p.2 else -Circle.exp p.2, p.1.2)) ∧
      ¬ HasParallelToralTrace (univ : Set (Circle × Circle)) (fun p : (Bool × Circle) × ℝ =>
        (if p.1.1 then Circle.exp p.2 else -Circle.exp (-p.2), p.1.2)) ∧
      ¬ HasParallelToralTrace (univ : Set (Circle × ℝ)) (fun p : Circle × ℝ => p) :=
  ⟨fun _ _ _ _ _ _ _ _ S => S.isDecomposingTube.2.2.2.2.1, hasParallelToralTrace_parallel,
    not_hasParallelToralTrace_opposite, not_hasParallelToralTrace_separating⟩

/-- A closed curve in which a decomposing surface meets the annulus of the ball runs round it: it
meets every segment from edge to edge, so it does not bound a disc there. -/
theorem exists_band_mem_of_circle (S : DecomposingSurface ballSutured) {y : ClosedBall 3}
    (hy : y ∈ S.carrier ∩ band '' {p | p.2 ∈ Icc (-1 : ℝ) 1})
    (hC : Nonempty (connectedComponentIn (S.carrier ∩ band '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) y ≃ₜ
      Circle)) (z : Circle) :
    ∃ s ∈ Icc (-1 : ℝ) 1,
      band (z, s) ∈ connectedComponentIn (S.carrier ∩ band '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) y := by
  have h := S.isDecomposingTube.2.2.2.2.2.2 ⟨0, Nat.one_pos⟩ y
    (by rw [collar_image_ballSutured]; exact hy)
  rw [collar_image_ballSutured] at h
  rcases h with ⟨⟨e, -⟩, -⟩ | ⟨-, h, -⟩
  · exact (not_nonempty_homeomorph_circle_unitInterval ⟨hC.some.symm.trans e.symm⟩).elim
  · by_contra! hs
    refine h z z ?_
    rw [collar_image_ballSutured]
    exact bottom_mem_connectedComponentIn fun u hu => hs u hu

/-- Two points cooriented to the right bound an interval in parallel. -/
theorem areCoorientedInParallel_right :
    AreCoorientedInParallel (fun p : Bool × ℝ => if p.1 then 1 + p.2 else p.2) {(0 : ℝ)} {1}
      (Icc 0 1) := by
  refine Or.inl ⟨fun x hx => ⟨1, one_pos, fun t ht => ?_⟩,
      fun x hx => ⟨1, one_pos, fun t ht => ?_⟩⟩ <;>
    cases x <;> simp at hx ht ⊢ <;> constructor <;> linarith [ht.1, ht.2]

/-- Two points cooriented to the left bound an interval in parallel. -/
theorem areCoorientedInParallel_left :
    AreCoorientedInParallel (fun p : Bool × ℝ => if p.1 then 1 - p.2 else -p.2) {(0 : ℝ)} {1}
      (Icc 0 1) := by
  refine Or.inr ⟨fun x hx => ⟨1, one_pos, fun t ht => ?_⟩,
      fun x hx => ⟨1, one_pos, fun t ht => ?_⟩⟩ <;>
    cases x <;> simp at hx ht ⊢ <;> constructor <;> linarith [ht.1, ht.2]

/-- The unit vector of the line crosses positively. -/
theorem unit_mem_positiveSide : ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) ∈ positiveSide :=
  (one_pos : (0 : ℝ) < 1)

section Lens

open Manifold3 FurtherNotions.ClosedSutured FurtherNotions.MirrorDecomposition

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- **A decomposition keeps the orientation.**  Cut along the empty surface, a closed 3-manifold is
itself, but it need not be its mirror image: the lens space `L(4, 1)` is not. -/
theorem exists_not_isDecomposition_mirror :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (γ' : SuturedManifold (-o))
      (S : DecomposingSurface γ), (𝓡∂ 3).boundary X = ∅ ∧ IsEmpty S.Surface ∧
        S.IsDecomposition γ ∧ ¬ S.IsDecomposition γ' :=
  have hX : (𝓡∂ 3).boundary (Manifold.OverHalfSpace 3 (SphereQuotient Quaternion.quarterSubgroup)) =
      ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  ⟨_, _, _, inferInstance, inferInstance, inferInstance,
    Manifold.OverHalfSpace.orientation 3 (SphereQuotient.orientation Quaternion.quarterSubgroup),
    noSutures hX _, noSutures hX _, FurtherNotions.MirrorDecomposition.emptySurface _, hX,
    inferInstance, isDecomposition_of_isEmpty hX _, not_isDecomposition_neg hX
      (not_preservesAt_neg Kirby.SurgerySanity.not_preservesAt_neg_lens) _ _⟩

end Lens

end

end Sutured.Test
