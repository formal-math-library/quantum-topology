/-
Regular triangulations of cells under Möbius transformations.
-/
import Canon.Lemmas.SpineCalculus.EpsteinPenner.Conjugation
import Canon.ThreeDIndex.Invariance.Proofs.Cells.Orientation
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Projective

/-!
# Regular triangulations of cells under Möbius transformations

A Möbius transformation is a projective map of the Klein model.  So it carries the regular
triangulations of a finite set of points at infinity to those of the image.

## Main results

* `SpineCalculus.kleinPoint_injective`: the sphere at infinity embeds in the Klein model.
* `SpineCalculus.isRegularTriangulation_moebius`: regular triangulations are moved to regular
  triangulations.
-/

noncomputable section

open Set Hyperbolic Hyperbolic.SiteCells Function
open SpineCalculus.EpsteinPenner
open scoped MatrixGroups OnePoint

namespace SpineCalculus

/-- The height and the three other coordinates determine a vector. -/
theorem injective_height_prod_kleinMap : Injective (height.prod kleinMap) := fun u w e => by
  refine frameEquiv.injective ?_
  show Matrix.vecCons (height u) (kleinMap u) = Matrix.vecCons (height w) (kleinMap w)
  rw [show height u = height w from congrArg Prod.fst e,
    show kleinMap u = kleinMap w from congrArg Prod.snd e]

/-- The height of a horoball vector is positive and its projection is the Klein point of its
centre times the height. -/
theorem kleinMap_horoballVector (G : SL(2, ℂ)) :
    0 < height (horoballVector G) ∧ kleinMap (horoballVector G) =
      height (horoballVector G) • kleinPoint (moebiusAtInfinity G ∞) := by
  obtain ⟨hc, h0, hq⟩ := horoballVector_mem G
  have hpos := height_pos hc h0
  refine ⟨hpos, ?_⟩
  rw [← nullPoint_horoballVector, ← klein_eq_kleinPoint hc h0 hq, klein,
    smul_inv_smul₀ hpos.ne']

/-- Different points at infinity have different points of the Klein model. -/
theorem kleinPoint_injective : Injective kleinPoint := fun p q e => by
  obtain ⟨G, rfl⟩ := exists_moebiusAtInfinity_infty_eq p
  obtain ⟨H, rfl⟩ := exists_moebiusAtInfinity_infty_eq q
  obtain ⟨hG, eG⟩ := kleinMap_horoballVector G
  obtain ⟨hH, eH⟩ := kleinMap_horoballVector H
  have hc : height (horoballVector G) / height (horoballVector H) ≠ 0 := (div_pos hG hH).ne'
  have heq : horoballVector G =
      (height (horoballVector G) / height (horoballVector H)) • horoballVector H := by
    refine injective_height_prod_kleinMap (Prod.ext ?_ ?_)
    · show height _ = height _
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hH.ne']
    · show kleinMap _ = kleinMap _
      rw [map_smul, eG, eH, smul_smul, div_mul_cancel₀ _ hH.ne', e]
  rw [← nullPoint_horoballVector, ← nullPoint_horoballVector, heq]
  generalize height (horoballVector G) / height (horoballVector H) = c at hc ⊢
  rcases eq_or_ne (horoballVector H).2.1 0 with hb | hb
  · simp [nullPoint, hb]
  · have hcb : (c • horoballVector H).2.1 ≠ 0 := mul_ne_zero hc hb
    rw [nullPoint, nullPoint, if_neg hb, if_neg hcb]
    congr 1
    show ((c : ℂ) * (horoballVector H).2.2) / ((c * (horoballVector H).2.1 : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hc)]

/-- **Regular triangulations move with Möbius transformations.** -/
theorem isRegularTriangulation_moebius (A : SL(2, ℂ)) {P : Set (OnePoint ℂ)} (hP : P.Finite)
    (hspan : affineSpan ℝ (kleinPoint '' P) = ⊤)
    (hspan' : affineSpan ℝ (kleinPoint '' (moebiusAtInfinity A '' P)) = ⊤)
    {𝓕 : Set (Set (OnePoint ℂ))} (h𝓕 : ∀ G ∈ 𝓕, G ⊆ P)
    (hR : Geometry.IsRegularTriangulation (kleinPoint '' P) ((fun G => kleinPoint '' G) '' 𝓕)) :
    Geometry.IsRegularTriangulation (kleinPoint '' (moebiusAtInfinity A '' P))
      ((fun G => kleinPoint '' (moebiusAtInfinity A '' G)) '' 𝓕) := by
  choose G hG using exists_moebiusAtInfinity_infty_eq
  have hL : Injective (congruence A) := fun u w e => by
    have e' := congrArg (congruence A⁻¹) e
    rwa [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply, Module.End.one_apply] at e'
  have hA : Injective (moebiusAtInfinity A) :=
    LeftInverse.injective (g := moebiusAtInfinity A⁻¹) (moebiusAtInfinity_inv_apply A)
  have hvec : ∀ p, congruence A (horoballVector (G p)) = horoballVector (A * G p) := fun p => by
    simp only [horoballVector, map_mul, Module.End.mul_apply]
  have hC : Regular.IsConeOver height kleinMap P kleinPoint fun p => horoballVector (G p) :=
    ⟨injective_height_prod_kleinMap, fun p _ => (kleinMap_horoballVector _).1,
      fun p _ => by rw [(kleinMap_horoballVector _).2, hG], kleinPoint_injective.injOn⟩
  have hC' : Regular.IsConeOver (height ∘ₗ congruence A) (kleinMap ∘ₗ congruence A) P
      (kleinPoint ∘ moebiusAtInfinity A) fun p => horoballVector (G p) := by
    refine ⟨injective_height_prod_kleinMap.comp hL, fun p _ => ?_, fun p _ => ?_,
      (kleinPoint_injective.comp hA).injOn⟩
    · show 0 < height (congruence A _)
      rw [hvec]
      exact (kleinMap_horoballVector _).1
    · show kleinMap (congruence A _) = height (congruence A _) • _
      rw [hvec, (kleinMap_horoballVector _).2, moebiusAtInfinity_mul, hG]
      rfl
  rw [← image_comp] at hspan' ⊢
  simp only [← image_comp]
  exact hC.isRegularTriangulation_transfer hC' hspan hspan' h𝓕 hP hR

end SpineCalculus

end
