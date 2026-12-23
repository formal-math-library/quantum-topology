/-
The simplices of a regular triangulation fit together.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Facets
import Mathlib.Analysis.Convex.Combination

/-!
# How lower facets fit together

Two lower facets meet in the hull of their common points, a side of a facet has at most one facet
on either side, and one on a side exactly when the configuration has points there.  The facets of
a configuration on a supporting affine subspace are traces of facets of the whole.
-/

noncomputable section

open Finset
open scoped Classical

namespace SpineCalculus.Regular

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Finset E} {h : E → ℝ}

/-- **Facets meet properly**: a point in the hulls of two facets is a combination of their common
points only. -/
theorem IsFacet.weight_eq_zero {F F' : Finset E} (hF : IsFacet A h F) (hF' : IsFacet A h F')
    {x : E} {u v : E → ℝ} (hu : ∀ p ∈ F, 0 ≤ u p) (hu1 : ∑ p ∈ F, u p = 1)
    (hux : ∑ p ∈ F, u p • p = x) (hv : ∀ p ∈ F', 0 ≤ v p) (hv1 : ∑ p ∈ F', v p = 1)
    (hvx : ∑ p ∈ F', v p • p = x) {p : E} (hp : p ∈ F) (hpF' : p ∉ F') : u p = 0 := by
  obtain ⟨f, hf, rfl, -⟩ := hF
  obtain ⟨f', hf', rfl, -⟩ := hF'
  have h1 : ∑ q ∈ contact A h f, u q * (h q - f' q) = f x - f' x := by
    simp only [mul_sub, sum_sub_distrib, sum_mul_affine_eq hu1 hux f']
    rw [← sum_mul_affine_eq hu1 hux f]
    refine congrArg (· - f' x) (sum_congr rfl fun q hq => ?_)
    rw [(mem_contact.1 hq).2]
  have h2 : ∑ q ∈ contact A h f', v q * (h q - f q) = f' x - f x := by
    simp only [mul_sub, sum_sub_distrib, sum_mul_affine_eq hv1 hvx f]
    rw [← sum_mul_affine_eq hv1 hvx f']
    refine congrArg (· - f x) (sum_congr rfl fun q hq => ?_)
    rw [(mem_contact.1 hq).2]
  have n1 : ∀ q ∈ contact A h f, 0 ≤ u q * (h q - f' q) := fun q hq =>
    mul_nonneg (hu q hq) (sub_nonneg.2 (hf' q (contact_subset hq)))
  have n2 : 0 ≤ ∑ q ∈ contact A h f', v q * (h q - f q) := sum_nonneg fun q hq =>
    mul_nonneg (hv q hq) (sub_nonneg.2 (hf q (contact_subset hq)))
  have hsum : ∑ q ∈ contact A h f, u q * (h q - f' q) = 0 :=
    le_antisymm (by linarith) (sum_nonneg n1)
  refine (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg n1).1 hsum p hp)).resolve_right fun e => hpF' ?_
  exact mem_contact.2 ⟨contact_subset hp, (sub_eq_zero.1 e).symm⟩

/-- **At most one facet on a side.** If `G` with any point off it spans, then two facets
containing `G` and points on the same side of it are equal. -/
theorem IsFacet.eq_of_same_side {C C' G : Finset E} (hC : IsFacet A h C) (hC' : IsFacet A h C')
    (hG : G ⊆ C) (hG' : G ⊆ C') {g : E →ᵃ[ℝ] ℝ} (hg : ∀ p ∈ G, g p = 0)
    (hspan : ∀ q ∈ A, g q ≠ 0 →
      affineSpan ℝ ((insert q G : Finset E) : Set E) = affineSpan ℝ (A : Set E))
    {q q' : E} (hq : q ∈ C) (hq' : q' ∈ C') (hgq : g q < 0) (hgq' : g q' < 0) : C = C' := by
  obtain ⟨f, hf, rfl, -⟩ := hC
  obtain ⟨f', hf', rfl, -⟩ := hC'
  rw [mem_contact] at hq hq'
  have hlin : ∀ p ∈ A, f' p - f p = (f' q - f q) / g q * g p := fun p hp => by
    have := eqOn_affineSpan (f := f' - f) (g := ((f' q - f q) / g q) • g) (p := p) ?_
      (hspan q hq.1 hgq.ne ▸ subset_affineSpan ℝ _ (mem_coe.2 hp))
    · simpa using this
    · intro r hr
      rcases mem_insert.1 (mem_coe.1 hr) with rfl | hr
      · simp [hgq.ne]
      · simp [hg r hr, (mem_contact.1 (hG hr)).2, (mem_contact.1 (hG' hr)).2]
  set c := (f' q - f q) / g q
  have h1 : c * g q ≤ 0 := by linarith [hlin q hq.1, hf' q hq.1, hq.2]
  have h2 : 0 ≤ c * g q' := by linarith [hlin q' hq'.1, hf q' hq'.1, hq'.2]
  have hc : c = 0 := le_antisymm (nonpos_of_mul_nonneg_left h2 hgq')
    (nonneg_of_mul_nonpos_left h1 hgq)
  ext p
  simp only [mem_contact]
  refine and_congr_right fun hp => ?_
  rw [show f' p = f p from sub_eq_zero.1 (by simp [hlin p hp, hc])]

/-- **A facet on every side with points.** If points of `A` lie on the negative side of a subset
`G` of a facet, a facet contains `G` and such a point. -/
theorem IsFacet.exists_neighbour {F G : Finset E} (hF : IsFacet A h F) (hG : G ⊆ F)
    {g : E →ᵃ[ℝ] ℝ} (hg : ∀ p ∈ G, g p = 0)
    (hspan : ∀ q ∈ A, g q ≠ 0 →
      affineSpan ℝ ((insert q G : Finset E) : Set E) = affineSpan ℝ (A : Set E))
    (hp : ∃ p ∈ A, g p < 0) : ∃ C, IsFacet A h C ∧ G ⊆ C ∧ ∃ q ∈ C, g q < 0 := by
  by_cases hF' : ∃ q ∈ F, g q < 0
  · exact ⟨F, hF, hG, hF'⟩
  push Not at hF'
  obtain ⟨f, hf, rfl, -⟩ := hF
  obtain ⟨p, hp⟩ := hp
  obtain ⟨r, hr, hmin⟩ := exists_min_image (A.filter fun p => g p < 0)
    (fun p => (h p - f p) / -g p) ⟨p, mem_filter.2 hp⟩
  rw [mem_filter] at hr
  set c := (h r - f r) / -g r
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.2 (hf r hr.1)) (by linarith [hr.2])
  have hle : ∀ q ∈ A, (f - c • g) q ≤ h q := fun q hq => by
    rcases le_or_gt 0 (g q) with hgq | hgq
    · simp; linarith [mul_nonneg hc hgq, hf q hq]
    · have := (le_div_iff₀ (neg_pos.2 hgq)).1 (hmin q (mem_filter.2 ⟨hq, hgq⟩))
      simp; linarith
  have hsub : G ⊆ contact A h (f - c • g) := fun q hq => by
    simp [(mem_contact.1 (hG hq)).1, (mem_contact.1 (hG hq)).2, hg q hq]
  have hr' : r ∈ contact A h (f - c • g) := by
    have : c * -g r = h r - f r := div_mul_cancel₀ _ (neg_ne_zero.2 hr.2.ne)
    simp [hr.1]; linarith
  exact ⟨_, ⟨f - c • g, hle, rfl, le_antisymm (affineSpan_mono ℝ (by simpa using contact_subset))
    (hspan r hr.1 hr.2.ne ▸ affineSpan_mono ℝ (by exact_mod_cast insert_subset hr' hsub))⟩,
    hsub, r, hr', hr.2⟩

/-- The part of `A` on which an affine function vanishes. -/
def zeroSet (A : Finset E) (l : E →ᵃ[ℝ] ℝ) : Finset E :=
  A.filter fun p => l p = 0

/-- Membership in the zero set. -/
@[simp]
theorem mem_zeroSet {l : E →ᵃ[ℝ] ℝ} {p : E} : p ∈ zeroSet A l ↔ p ∈ A ∧ l p = 0 :=
  mem_filter

/-- **The facets of a face are traces of facets**: for `l ≥ 0` on `A`, the facets of the part
where `l` vanishes are the intersections with it of facets of `A` that have the same span
there. -/
theorem isFacet_zeroSet_iff {l : E →ᵃ[ℝ] ℝ} (hl : ∀ p ∈ A, 0 ≤ l p) {G : Finset E} :
    IsFacet (zeroSet A l) h G ↔ ∃ F, IsFacet A h F ∧ G = F ∩ zeroSet A l ∧
      affineSpan ℝ (G : Set E) = affineSpan ℝ (zeroSet A l : Set E) := by
  constructor
  · rintro ⟨f, hf, rfl, hs⟩
    obtain ⟨M, hM⟩ := ((A.filter fun p => 0 < l p).image fun p => (f p - h p) / l p).bddAbove
    have hle : ∀ p ∈ A, (f - M • l) p ≤ h p := fun p hp => by
      rcases (hl p hp).eq_or_lt with h0 | h0
      · simpa [← h0] using hf p (by simp [hp, h0.symm])
      · have := (div_le_iff₀ h0).1 (hM (mem_coe.2 (mem_image_of_mem _ (mem_filter.2 ⟨hp, h0⟩))))
        simp; linarith
    obtain ⟨f', -, h2, h3, h4⟩ := exists_facet_superset _ hle
    have hon : ∀ p ∈ contact (zeroSet A l) h f, f' p = f p := fun p hp => by
      simp only [mem_contact, mem_zeroSet] at hp
      rw [h4 p (by simp [hp.1.1, hp.1.2, hp.2])]
      simp [hp.1.2]
    refine ⟨_, h2, ?_, hs⟩
    ext p
    simp only [mem_inter, mem_contact, mem_zeroSet]
    constructor
    · rintro ⟨hp, he⟩
      exact ⟨⟨hp.1, by rw [hon p (by simp [hp.1, hp.2, he]), he]⟩, hp⟩
    · rintro ⟨⟨-, he⟩, hp⟩
      refine ⟨hp, ?_⟩
      rw [← he, eqOn_affineSpan (f := f) (g := f') (fun q hq => (hon q (mem_coe.1 hq)).symm)
        (hs ▸ subset_affineSpan ℝ _ (mem_coe.2 (mem_zeroSet.2 hp)))]
  · rintro ⟨F, ⟨f, hf, rfl, -⟩, rfl, hs⟩
    exact ⟨f, fun p hp => hf p (mem_zeroSet.1 hp).1, by ext p; simp; tauto, hs⟩

/-- A face of a configuration with simplicial heights has simplicial heights. -/
theorem IsSimplicial.zeroSet (hh : IsSimplicial A h) {l : E →ᵃ[ℝ] ℝ} (hl : ∀ p ∈ A, 0 ≤ l p) :
    IsSimplicial (zeroSet A l) h := by
  intro G hG
  obtain ⟨F, hF, rfl, -⟩ := (isFacet_zeroSet_iff hl).1 hG
  exact (hh F hF).mono (s := ((F ∩ Regular.zeroSet A l : Finset E) : Set E))
    (t := (F : Set E)) (by simp)

end SpineCalculus.Regular

end
