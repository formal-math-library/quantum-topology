import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Other.Proofs.Lemmas.Skein.Grading
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.InteriorPush
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# Local relations in the interior

The members of an inward family preserve orientations, as they are joined to the identity. So
they carry Kauffman triples and extensions by a trivial circle to ones of isotopic links, and a
relation may be moved into the interior.
-/

noncomputable section

open Set Bundle Function
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M}

/-- The members of an inward family preserve orientations. -/
lemma IsInwardFamily.isOrientationPreserving {g : ℝ → M → M} (hg : IsInwardFamily I g) (s : ℝ) :
    IsOrientationPreserving o o (g s) := fun x => by
  have key := preservesOrientation_family (x := x) (f := fun z : ℝ × M => g (s * z.1) z.2)
    (fun t => ((hg.contMDiff.comp
      ((((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd))).of_le (by simp)).contMDiffAt) (fun t => ⟨hg.immersed (s * t) x,
      LinearMap.surjective_of_injective
        (f := (show E →L[ℝ] E from mfderiv I I (g (s * t)) x).toLinearMap)
        (hg.immersed (s * t) x)⟩) (o.orient x) o ?_
  · simp only [mul_one] at key
    exact key
  · simp only [mul_zero]
    rw [show (fun v => g 0 v) = id from funext hg.map_zero, hg.map_zero]
    exact isOrientationPreserving_id o x

omit [FiniteDimensional ℝ E] in
/-- A framed link is isotopic to its image under a member of an inward family. -/
lemma IsInwardFamily.isIsotopic_map {g : ℝ → M → M} (hg : IsInwardFamily I g)
    (L : FramedLink I M) :
    L.IsIsotopic (L.map (hg.contMDiff_apply 1) (hg.injective 1) (hg.immersed 1)) := by
  have hfam := FramedLink.isSmoothFamily_map L hg.contMDiff hg.injective hg.immersed
  refine .trans _ (hfam.member 0) _
    (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => ?_) hfam.isIsotopic
  show tangentMap I I (g 0) (L.band i t) = L.band i t
  rw [show g 0 = id from funext hg.map_zero, tangentMap_id, id]

namespace Skein

/-- A positive embedding has its image in the interior. -/
lemma IsPositiveEmbedding.range_subset_interior {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsPositiveEmbedding o φ) : range φ ⊆ I.interior M := by
  rintro _ ⟨p, rfl⟩
  exact ((hφ.2.1 p).mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
    (hφ.bijective_mfderiv p).surjective BoundarylessManifold.isInteriorPoint

variable [T2Space M]

/-- A compact set of points is pushed into the interior by one map of an inward family. -/
private lemma exists_push (L : FramedLink I M) :
    ∃ g : ℝ → M → M, IsInwardFamily I g ∧ ∀ hg : IsInwardFamily I g,
      (L.map (hg.contMDiff_apply 1) (hg.injective 1) (hg.immersed 1)).image ⊆ I.interior M := by
  obtain ⟨g, hg, hgK⟩ := exists_inward_family (I := I) (K := L.image)
    L.isCompact_image
  refine ⟨g, hg, fun h x hx => ?_⟩
  obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
  exact hgK 1 one_ne_zero _ (L.proj_band_mem_image i t)

/-- A Kauffman triple is, link by link, isotopic to one whose crossed link lies in the
interior. -/
theorem IsKauffmanTriple.exists_interior {L LA LB : FramedLink I M}
    (h : IsKauffmanTriple o L LA LB) :
    ∃ L' LA' LB' : FramedLink I M, L.IsIsotopic L' ∧ LA.IsIsotopic LA' ∧ LB.IsIsotopic LB' ∧
      L'.image ⊆ I.interior M ∧ IsKauffmanTriple o L' LA' LB' := by
  obtain ⟨g, hg, hint⟩ := exists_push L
  exact ⟨_, _, _, hg.isIsotopic_map L, hg.isIsotopic_map LA, hg.isIsotopic_map LB, hint hg,
    h.map_union (hg.contMDiff_apply 1) (hg.injective 1) (hg.isOrientationPreserving 1) (C := ∅)
      (by simp) (by rw [FramedLink.support_map, union_empty])
      (by rw [FramedLink.support_map, union_empty]) (by rw [FramedLink.support_map, union_empty])⟩

/-- An extension by a trivial circle is, link by link, isotopic to one whose smaller link lies in
the interior. -/
theorem IsTrivialCircleExtension.exists_interior {L L₁ : FramedLink I M}
    (h : IsTrivialCircleExtension o L L₁) :
    ∃ L' L₁' : FramedLink I M, L.IsIsotopic L' ∧ L₁.IsIsotopic L₁' ∧
      L'.image ⊆ I.interior M ∧ IsTrivialCircleExtension o L' L₁' := by
  obtain ⟨g, hg, hint⟩ := exists_push L
  exact ⟨_, _, hg.isIsotopic_map L, hg.isIsotopic_map L₁, hint hg,
    h.map_union (hg.contMDiff_apply 1) (hg.injective 1) (hg.isOrientationPreserving 1) (C := ∅)
      (by simp) (by rw [FramedLink.support_map, union_empty])
      (by rw [FramedLink.support_map, union_empty])⟩

end Skein

end Canon
