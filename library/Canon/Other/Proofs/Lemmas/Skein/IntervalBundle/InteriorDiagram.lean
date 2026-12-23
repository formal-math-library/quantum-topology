import Canon.Other.Proofs.Lemmas.Skein.ThreadedBasis.InteriorPush

/-!
# Simple diagrams in the interior

Every simple diagram is isotopic to one in the interior, and so every multicurve is the class of
one there.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

/-- Every simple diagram is isotopic to one in the interior. -/
theorem SimpleDiagram.exists_isIsotopic_interior (hE : finrank ℝ E = 2) (D : SimpleDiagram I F) :
    ∃ D' : SimpleDiagram I F, D.IsIsotopic D' ∧
      ∀ i t, I.IsInteriorPoint (D'.component i t) := by
  have hK : IsCompact D.support := isCompact_iUnion fun i => by
    have hp : Periodic (D.component i).toFun 1 := (D.component i).periodic
    exact hp.compact_of_continuous one_ne_zero (D.component i).contMDiff_toFun.continuous
  obtain ⟨g, hg, hgK⟩ := exists_inward_family (I := I) hK
  let push : ℝ → SimpleClosedCurve I F → SimpleClosedCurve I F := fun s γ =>
    γ.map (hg.contMDiff_apply s) (hg.injective s) (hg.immersed s)
  have hdisj : ∀ s, Pairwise fun i j => Disjoint (push s (D.component i)).range
      (push s (D.component j)).range := fun s i j hij => by
    simp only [push, SimpleClosedCurve.range_map]
    exact (disjoint_image_iff (hg.injective s)).2 (D.disjoint hij)
  refine ⟨⟨D.numComponents, fun i => push 1 (D.component i), hdisj 1,
      fun i h => D.not_boundsDisc i (SimpleClosedCurve.boundsDisc_of_map_inward hE hg 1 h)⟩,
    ⟨fun i s => push s (D.component i), fun i => ?_, hdisj, fun i => ?_, rfl⟩, fun i t => ?_⟩
  · exact hg.contMDiff.comp (contMDiff_fst.prodMk
      ((D.component i).contMDiff_toFun.comp contMDiff_snd))
  · funext t
    exact hg.map_zero _
  · exact hgK 1 one_ne_zero _ (mem_iUnion.2 ⟨i, t, rfl⟩)

/-- Every multicurve is the class of a diagram in the interior. -/
theorem Multicurve.exists_interior (hE : finrank ℝ E = 2) (q : Multicurve I F) :
    ∃ D : SimpleDiagram I F, (Quot.mk _ D : Multicurve I F) = q ∧
      ∀ i t, I.IsInteriorPoint (D.component i t) := by
  obtain ⟨D, rfl⟩ := Quot.exists_rep q
  obtain ⟨D', h, hD'⟩ := D.exists_isIsotopic_interior hE
  exact ⟨D', (Quot.sound h).symm, hD'⟩

end Canon
