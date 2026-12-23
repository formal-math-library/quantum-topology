/-
Triangulated polygons under Möbius transformations.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Transport.Cells
import Canon.ThreeDIndex.Subordinate

/-!
# Triangulated polygons under Möbius transformations

The projective map of a Möbius transformation carries the hull of some points at infinity onto the
hull of their images.  So it carries triangulations of polygons to triangulations.

## Main definitions

* `SpineCalculus.kleinMotion`: the projective map.

## Main results

* `SpineCalculus.kleinMotion_mem_convexHull`, `kleinMotion_inv`: it is a bijection of the hulls.
* `SpineCalculus.isPolygonTriangulation_moebius`: triangulations of polygons move.
-/

noncomputable section

open Set Hyperbolic Hyperbolic.SiteCells Function TuraevViro TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus

/-- The projective map of the Klein model of a Möbius transformation. -/
def kleinMotion (A : SL(2, ℂ)) (u : Fin 3 → ℝ) : Fin 3 → ℝ := klein (congruence A (ofKlein u))

/-- The map carries a hull of points at infinity into that of their images. -/
theorem kleinMotion_mem_convexHull (A : SL(2, ℂ)) {G : Set (OnePoint ℂ)} (hG : G.Finite)
    {u : Fin 3 → ℝ} (hu : u ∈ convexHull ℝ (kleinPoint '' G)) :
    0 < height (congruence A (ofKlein u)) ∧
      kleinMotion A u ∈ convexHull ℝ (kleinPoint '' (moebiusAtInfinity A '' G)) := by
  choose H hH using exists_moebiusAtInfinity_infty_eq
  lift G to Finset (OnePoint ℂ) using hG
  rw [← Finset.coe_image, Finset.mem_convexHull'] at hu
  obtain ⟨w, hw, hw1, hwu⟩ := hu
  rw [Finset.sum_image kleinPoint_injective.injOn] at hw1 hwu
  set c : OnePoint ℂ → ℝ := fun p => w (kleinPoint p) / height (horoballVector (H p)) with hc
  have hnn : ∀ p ∈ G, 0 ≤ c p := fun p hp =>
    div_nonneg (hw _ (Finset.mem_image_of_mem _ hp)) (kleinMap_horoballVector _).1.le
  have hu : ofKlein u = ∑ p ∈ G, c p • horoballVector (H p) := by
    have hmul : ∀ p, c p * height (horoballVector (H p)) = w (kleinPoint p) := fun p =>
      div_mul_cancel₀ _ (kleinMap_horoballVector _).1.ne'
    refine injective_height_prod_kleinMap (Prod.ext ?_ ?_)
    · show height (ofKlein u) = height _
      simp only [height_ofKlein, map_sum, map_smul, smul_eq_mul, hmul, hw1]
    · show kleinMap (ofKlein u) = kleinMap _
      have e : kleinMap (ofKlein u) = u := by
        have := klein_ofKlein u
        rwa [klein, height_ofKlein, inv_one, one_smul] at this
      rw [e, map_sum, ← hwu]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, (kleinMap_horoballVector _).2, hH, smul_smul, hmul]
  have hA : ∀ p, congruence A (horoballVector (H p)) = horoballVector (A * H p) := fun p => by
    simp only [horoballVector, map_mul, Module.End.mul_apply]
  have hsum : congruence A (ofKlein u) = ∑ p ∈ G, c p • horoballVector (A * H p) := by
    simp only [hu, map_sum, map_smul, hA]
  have hC : Regular.IsConeOver height kleinMap (univ : Set (OnePoint ℂ))
      (kleinPoint ∘ moebiusAtInfinity A) fun p => horoballVector (A * H p) :=
    ⟨injective_height_prod_kleinMap, fun p _ => (kleinMap_horoballVector _).1,
      fun p _ => by rw [(kleinMap_horoballVector _).2, moebiusAtInfinity_mul, hH]; rfl,
      (kleinPoint_injective.comp
        (LeftInverse.injective (g := moebiusAtInfinity A⁻¹) (moebiusAtInfinity_inv_apply A))).injOn⟩
  have hpos : 0 < height (∑ p ∈ G, c p • horoballVector (A * H p)) := by
    simp only [map_sum, map_smul, smul_eq_mul]
    obtain ⟨p, hp, hne⟩ : ∃ p ∈ G, w (kleinPoint p) ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (hw1.symm ▸ one_ne_zero)
    exact Finset.sum_pos' (fun q hq => mul_nonneg (hnn q hq) (kleinMap_horoballVector _).1.le)
      ⟨p, hp, mul_pos (div_pos ((hw _ (Finset.mem_image_of_mem _ hp)).lt_of_ne' hne)
        (kleinMap_horoballVector _).1) (kleinMap_horoballVector _).1⟩
  refine ⟨hsum ▸ hpos, ?_⟩
  rw [kleinMotion, hsum, klein]
  have := hC.sum_weights (subset_univ _) hnn hpos
  convert this using 2
  ext
  simp

/-- The inverse transformation gives the inverse map on hulls. -/
theorem kleinMotion_inv (A : SL(2, ℂ)) {G : Set (OnePoint ℂ)} (hG : G.Finite) {u : Fin 3 → ℝ}
    (hu : u ∈ convexHull ℝ (kleinPoint '' G)) : kleinMotion A⁻¹ (kleinMotion A u) = u := by
  have hh := (kleinMotion_mem_convexHull A hG hu).1
  set x := congruence A (ofKlein u) with hx
  have hback : congruence A⁻¹ x = ofKlein u := by
    rw [hx, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hof : ofKlein (klein x) = (height x)⁻¹ • x := by
    conv_rhs => arg 2; rw [← height_smul_ofKlein_klein hh.ne']
    rw [smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
  show klein (congruence A⁻¹ (ofKlein (klein x))) = u
  rw [hof, map_smul, hback, klein, map_smul, map_smul, smul_eq_mul, smul_smul, height_ofKlein,
    mul_one, inv_inv, mul_inv_cancel₀ hh.ne', one_smul]
  have := klein_ofKlein u
  rwa [klein, height_ofKlein, inv_one, one_smul] at this

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  {S : CompleteStructure ↥((𝓡∂ 3).interior M)} {S' : CompleteStructure ↥((𝓡∂ 3).interior M')}
  {T : GluedTetrahedra M} {T' : GluedTetrahedra M'}

/-- **Triangulations of polygons move with Möbius transformations.** -/
theorem isPolygonTriangulation_moebius (A : SL(2, ℂ)) {v : T.Lift S → Fin 4 → OnePoint ℂ}
    {v' : T'.Lift S' → Fin 4 → OnePoint ℂ} {F : Set (OnePoint ℂ)} {X : Set (T.Lift S × Fin 4)}
    {f : T.Lift S × Fin 4 → T'.Lift S' × Fin 4}
    (hf : ∀ s, sideVertices v' (f s) = moebiusAtInfinity A '' sideVertices v s)
    (hX : IsPolygonTriangulation v F X) :
    IsPolygonTriangulation v' (moebiusAtInfinity A '' F) (f '' X) := by
  obtain ⟨h3, hinj, hcard, hcover, hmeet⟩ := hX
  have hA : Injective (moebiusAtInfinity A) :=
    LeftInverse.injective (g := moebiusAtInfinity A⁻¹) (moebiusAtInfinity_inv_apply A)
  have hback : ∀ Q : Set (OnePoint ℂ),
      moebiusAtInfinity A⁻¹ '' (moebiusAtInfinity A '' Q) = Q := fun Q => by
    simp only [image_image, moebiusAtInfinity_inv_apply, image_id']
  have hfin : ∀ s, (sideVertices v s).Finite := fun s =>
    (toFinite {a : Fin 4 | a ≠ s.2}).image _
  have hF : F.Finite := finite_of_ncard_pos (by omega)
  have hright : ∀ {Q : Set (OnePoint ℂ)}, Q.Finite → ∀ {u},
      u ∈ convexHull ℝ (kleinPoint '' (moebiusAtInfinity A '' Q)) →
        kleinMotion A⁻¹ u ∈ convexHull ℝ (kleinPoint '' Q) ∧
          kleinMotion A (kleinMotion A⁻¹ u) = u := by
    intro Q hQ u hu
    have h1 := (kleinMotion_mem_convexHull A⁻¹ (hQ.image _) hu).2
    rw [hback] at h1
    have h2 := kleinMotion_inv A⁻¹ (hQ.image _) hu
    rw [inv_inv] at h2
    exact ⟨h1, h2⟩
  refine ⟨by rwa [ncard_image_of_injective _ hA], ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ e
    rw [hf, hf] at e
    rw [hinj hs ht (hA.image_injective e)]
  · rintro _ ⟨s, hs, rfl⟩
    rw [hf, ncard_image_of_injective _ hA]
    exact ⟨image_mono (hcard s hs).1, (hcard s hs).2⟩
  · refine subset_antisymm (iUnion₂_subset ?_) fun u hu => ?_
    · rintro _ ⟨s, hs, rfl⟩
      rw [hf]
      exact convexHull_mono (image_mono (image_mono (hcard s hs).1))
    obtain ⟨h1, h2⟩ := hright hF hu
    rw [← hcover] at h1
    simp only [mem_iUnion, exists_prop] at h1
    obtain ⟨s, hs, h1⟩ := h1
    refine mem_biUnion (mem_image_of_mem f hs) ?_
    rw [hf, ← h2]
    exact (kleinMotion_mem_convexHull A (hfin s) h1).2
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ u ⟨hus, hut⟩
    rw [hf] at hus hut
    obtain ⟨h1, h2⟩ := hright (hfin s) hus
    have := (kleinMotion_mem_convexHull A ((hfin s).inter_of_left _)
      (hmeet s hs t ht ⟨h1, (hright (hfin t) hut).1⟩)).2
    rw [h2, image_inter hA] at this
    rwa [hf, hf]

end SpineCalculus

end
