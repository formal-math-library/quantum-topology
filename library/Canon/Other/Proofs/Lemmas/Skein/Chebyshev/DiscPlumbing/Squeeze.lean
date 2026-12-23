import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.DiscPlumbing.PlanarSqueeze
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.Squeeze

/-!
# Squeezing the thickened twice-punctured disc onto its core

The core of the thickened twice-punctured disc is the spine at the middle height together with a
box over the window around the crossing. The planar squeeze together with shrinking of the heights
gives a smooth family of orientation preserving embeddings of the thickened disc into itself that
starts at the identity, keeps the core and ends in any given neighbourhood of it.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Filter Function

namespace Canon.Skein.DiscPlumbing

open TwicePuncturedDisc
open Plumbing (squeezeHeight)

/-- The window lies in the disc. -/
lemma window_subset_disc : window ⊆ twicePuncturedDisc := fun p hp => by
  obtain ⟨h1, h2⟩ := mem_window.1 hp
  have h1' := abs_le.1 h1
  have h2' := abs_le.1 h2
  have hk := holeScale_div_four_lt
  refine mem_twicePuncturedDisc.2 ⟨by nlinarith, fun e => ?_, fun e => ?_⟩ <;>
  · rw [e] at h1'
    simp only at h1'
    linarith [h1'.1, h1'.2]

/-- The spine lies in the disc. -/
lemma spine_subset_disc : spine ⊆ twicePuncturedDisc := by
  rintro p (⟨t, rfl⟩ | hp)
  · exact (isDiscLink_kinkCurve unitInterval.zero_mem).mem 0 t
  · exact window_subset_disc hp

/-- The squeezed figure eight is compact. -/
lemma isCompact_range_kinkCurve : IsCompact (range (kinkCurve 0)) := by
  have h := isDiscLink_kinkCurve unitInterval.zero_mem
  rw [← Function.Periodic.image_uIcc (c := 1) (a := 0) (fun t => h.periodic 0 t) one_ne_zero]
  exact isCompact_uIcc.image (h.smooth 0).continuous

/-- The spine is compact. -/
lemma isCompact_spine : IsCompact spine :=
  isCompact_range_kinkCurve.union (isCompact_Icc.prod isCompact_Icc)

/-- The core: the spine at the middle height and the box over the window whose heights are within
`3/32` of the middle. -/
def core : Set (twicePuncturedDisc × openUnitInterval) :=
  (Subtype.val ⁻¹' spine) ×ˢ {middleHeight} ∪
    (Subtype.val ⁻¹' window) ×ˢ {t : openUnitInterval | |(t : ℝ) - 1 / 2| ≤ 3 / 32}

/-- The spine, seen in the disc, is compact. -/
lemma isCompact_preimage_spine :
    IsCompact (Subtype.val ⁻¹' spine : Set twicePuncturedDisc) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,
    image_preimage_eq_of_subset (by simpa using spine_subset_disc)]
  exact isCompact_spine

/-- The core is compact. -/
lemma isCompact_core : IsCompact core := by
  have h1 : IsCompact (Subtype.val ⁻¹' window : Set twicePuncturedDisc) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,
      image_preimage_eq_of_subset (by simpa using window_subset_disc)]
    exact isCompact_Icc.prod isCompact_Icc
  have h2 : IsCompact {t : openUnitInterval | |(t : ℝ) - 1 / 2| ≤ 3 / 32} := by
    have he : {t : openUnitInterval | |(t : ℝ) - 1 / 2| ≤ 3 / 32} =
        Subtype.val ⁻¹' Metric.closedBall (1 / 2 : ℝ) (3 / 32) := by
      ext t; simp [Real.dist_eq]
    rw [he, Topology.IsEmbedding.subtypeVal.isCompact_iff,
      image_preimage_eq_of_subset fun t ht => ?_]
    · exact isCompact_closedBall _ _
    · rw [Subtype.range_coe]
      have ht' := abs_le.1 (show |t - 1 / 2| ≤ 3 / 32 from ht)
      exact ⟨by linarith, by linarith⟩
  exact (isCompact_preimage_spine.prod isCompact_singleton).union (h1.prod h2)

/-- Every neighbourhood of the core receives the thickened disc by a smooth family of orientation
preserving embeddings from the identity that keeps the core. -/
theorem exists_squeeze {W : Set (twicePuncturedDisc × openUnitInterval)} (hW : IsOpen W)
    (hKW : core ⊆ W) :
    ∃ S : ℝ → twicePuncturedDisc × openUnitInterval → twicePuncturedDisc × openUnitInterval,
      ContMDiff (𝓘(ℝ).prod discModel) discModel ∞
        (fun p : ℝ × (twicePuncturedDisc × openUnitInterval) => S p.1 p.2) ∧
      (∀ x, S 0 x = x) ∧ (∀ s, Injective (S s)) ∧
      (∀ s, IsOrientationPreserving (thickeningOrientation orientation)
        (thickeningOrientation orientation) (S s)) ∧
      (∀ x, S 1 x ∈ W) ∧ ∀ s, MapsTo (S s) core core := by
  obtain ⟨U, V, hU, hV, hAU, hmV, hUV⟩ := generalized_tube_lemma isCompact_preimage_spine
    isCompact_singleton hW fun x hx => hKW (Or.inl hx)
  obtain ⟨F, hFD, hFsm, hF0, hFinj, hFdet, hF1, hFfix⟩ := exists_planar_squeeze
    (twicePuncturedDisc.isOpen.isOpenMap_subtype_val _ hU)
    fun p hp => ⟨⟨p, spine_subset_disc hp⟩, hAU hp, rfl⟩
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV middleHeight (hmV rfl)
  set d := min ε 1
  have hd : d ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hε zero_lt_one, min_le_right _ _⟩
  let g : ℝ → twicePuncturedDisc → twicePuncturedDisc := fun s p => toDisc (F s p.1)
  have hval : ∀ s (p : twicePuncturedDisc), (g s p : ℝ × ℝ) = F s p.1 := fun s p =>
    coe_toDisc (hFD s p p.2)
  have hg : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun q : ℝ × twicePuncturedDisc => g q.1 q.2 := by
    refine contMDiff_toDisc (fun q => ?_) fun q => hFD q.1 q.2 q.2.2
    exact ContMDiffAt.comp q (g := fun r : ℝ × (ℝ × ℝ) => F r.1 r.2)
      (f := fun q : ℝ × twicePuncturedDisc => (q.1, (q.2 : ℝ × ℝ)))
      (hFsm q.1 q.2 q.2.2).contMDiffAt
      (contMDiff_fst.prodMk_space (contMDiff_subtype_val.comp contMDiff_snd)).contMDiffAt
  have hgs : ∀ s, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (g s) := fun s =>
    ContMDiff.comp (g := fun q : ℝ × twicePuncturedDisc => g q.1 q.2) (f := fun p => (s, p)) hg
      (contMDiff_const.prodMk contMDiff_id)
  have hvd : ∀ p : twicePuncturedDisc, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (Subtype.val : twicePuncturedDisc → ℝ × ℝ) p := fun p =>
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hgo : ∀ s, IsOrientationPreserving orientation orientation (g s) := fun s p => by
    have hFs : ContDiffAt ℝ ∞ (F s) (p : ℝ × ℝ) :=
      (hFsm s p p.2).comp (p : ℝ × ℝ) (contDiffAt_const.prodMk contDiffAt_id)
    have hFp : PreservesOrientationAt Torus.planeManifoldOrientation
        Torus.planeManifoldOrientation (F s) (p : ℝ × ℝ) := by
      unfold PreservesOrientationAt
      rw [show differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (F s) (p : ℝ × ℝ) = fderiv ℝ (F s) p.1 from
        mfderiv_eq_fderiv]
      exact (preservesOrientation_self_iff_det_pos _ _).2 (hFdet s p p.2)
    have hcomp := hFp.comp (isOrientationPreserving_val p)
      (hFs.differentiableAt (by simp)).mdifferentiableAt (hvd p)
    rw [show F s ∘ Subtype.val = Subtype.val ∘ g s from funext fun q => (hval s q).symm] at hcomp
    exact PreservesOrientationAt.of_comp_left (isOrientationPreserving_val (g s p)) hcomp (hvd _)
      ((hgs s).mdifferentiableAt (by simp))
  refine ⟨fun s x => (g s x.1, squeezeHeight d s x.2), ?_,
    fun x => Prod.ext (Subtype.ext ((hval 0 _).trans (hF0 _))) (Plumbing.squeezeHeight_zero hd x.2),
    fun s x y h => Prod.ext (Subtype.ext (hFinj s x.1.2 y.1.2 ?_))
      (Plumbing.squeezeHeight_injective hd s (congrArg Prod.snd h)),
    fun s => (hgo s).prodMap (Plumbing.isOrientationPreserving_squeezeHeight hd s)
      ((hgs s).mdifferentiable (by simp))
      ((Plumbing.contMDiff_squeezeHeight_time hd s).mdifferentiable (by simp)),
    fun x => hUV (Set.mk_mem_prod ?_
      (hεV ((Plumbing.dist_squeezeHeight_one_lt hd x.2).trans_le (min_le_left _ _)))),
    fun s x hx => ?_⟩
  · exact (ContMDiff.comp (g := fun q : ℝ × twicePuncturedDisc => g q.1 q.2)
      (f := fun p : ℝ × (twicePuncturedDisc × openUnitInterval) => (p.1, p.2.1)) hg
      (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (ContMDiff.comp (g := fun q : ℝ × openUnitInterval => squeezeHeight d q.1 q.2)
        (f := fun p : ℝ × (twicePuncturedDisc × openUnitInterval) => (p.1, p.2.2))
        (Plumbing.contMDiff_squeezeHeight hd)
        (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)))
  · rw [← hval, ← hval]
    exact congrArg Subtype.val (congrArg Prod.fst h)
  · obtain ⟨q, hq, hqe⟩ := hF1 x.1 x.1.2
    rwa [show g 1 x.1 = q from Subtype.ext ((hval 1 x.1).trans hqe.symm)]
  · have hfix : (x.1 : ℝ × ℝ) ∈ spine → g s x.1 = x.1 := fun h =>
      Subtype.ext ((hval s x.1).trans (hFfix s _ h))
    show (g s x.1, squeezeHeight d s x.2) ∈ core
    rcases hx with ⟨hxa, hxm⟩ | ⟨h1, h2⟩
    · refine .inl ⟨by rw [mem_preimage, hfix hxa]; exact hxa, ?_⟩
      rw [mem_singleton_iff] at hxm ⊢
      rw [show ((g s x.1, squeezeHeight d s x.2).2) = squeezeHeight d s x.2 from rfl, hxm,
        Plumbing.squeezeHeight_middleHeight hd]
    · exact .inr ⟨by rw [mem_preimage, hfix (Or.inr h1)]; exact h1,
        (Plumbing.abs_squeezeHeight_sub_le hd s x.2).trans h2⟩

end Canon.Skein.DiscPlumbing

end
