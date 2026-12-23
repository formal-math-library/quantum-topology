/-
Triangulations read along a layout fill the canonical cells.
-/
import Canon.Lemmas.SpineCalculus.EpsteinPenner.CanonicalCells
import Canon.ThreeDIndex.Invariance.Proofs.Realisation.Bridges

/-!
# Readings fill the cells

When the lifts of a triangulation are read as the tetrahedra of a layout whose simplices
triangulate every cell regularly, the lifts fill the canonical cells.

## Main results

* `SpineCalculus.Realisation.IsReading.simplices_eq`: the simplices of the solid lifts.
* `SpineCalculus.Realisation.IsReading.isFilled`
-/

noncomputable section

open Set Function Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure TuraevViro
  TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner SpineCalculus.Filling
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus.Realisation.IsReading

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}
  {k : ℕ} {g : Fin k → SL(2, ℂ)} {hS : S.IsOriented} {m l : Fin k → S.Γ}
  {a b : Fin k → ℂ} {h : S.IsCuspCoordinates m l g a b} {hk : 0 < k}
  {L : Layout (CuspSite hS g)} {v : T.Lift S → Fin 4 → OnePoint ℂ}
  {node : T.Lift S → Node (CuspSite hS g)} (N : IsReading h hk L v node)
  (hL : IsLayout (cuspSites (hΓ := hS) hk h) L)

include N hL

/-- The simplices of the solid lifts in a cell are those of the layout. -/
theorem simplices_eq {A : Finset (CuspSite hS g)}
    (hA : IsCellSet (cuspSites (hΓ := hS) hk h) A) :
    {s | ∃ y, IsSolidIn v (cuspPoint hS g '' (A : Set (CuspSite hS g))) y ∧ s = range (v y)} =
      {s | ∃ t ∈ L.tri A, s = cuspPoint hS g '' (t : Set (CuspSite hS g))} := by
  ext s
  simp only [N.isSolidIn_iff hL hA, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨t, ht, hy⟩, rfl⟩
    exact ⟨t, ht, by rw [N.range_v, hy]; rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨y, hy⟩ := N.exists_node_eq (u := Sum.inl (A, t)) ⟨hA, ht⟩
    exact ⟨y, ⟨t, ht, hy⟩, by rw [N.range_v, hy]; rfl⟩

/-- **The lifts fill the canonical cells** if the layout triangulates the cells regularly. -/
theorem isFilled (hg : S.IsEqualVolumeSystem g)
    (hreg : ∀ A, IsCellSet (cuspSites (hΓ := hS) hk h) A → Geometry.IsRegularTriangulation
      (kleinPoint '' (cuspPoint hS g '' (A : Set (CuspSite hS g))))
      {R | ∃ t ∈ L.tri A, R = kleinPoint '' (cuspPoint hS g '' (t : Set (CuspSite hS g)))}) :
    IsFilled v {P | S.IsCanonicalCell g P} := by
  set C := cuspSites (hΓ := hS) hk h
  have hinj := cuspPoint_injective (hΓ := hS) h
  have hiff := isCanonicalCell_iff_exists_isVertex (hΓ := hS) h hk hg
  have hcanon : ∀ A, IsCellSet C A →
      S.IsCanonicalCell g (cuspPoint hS g '' (A : Set (CuspSite hS g))) := fun A hA =>
    (hiff _).2 ⟨_, hA.centre_spec.1, congrArg _ hA.centre_spec.2.symm⟩
  have hcell : ∀ P, S.IsCanonicalCell g P → ∃ A, IsCellSet C A ∧
      P = cuspPoint hS g '' (A : Set (CuspSite hS g)) := fun P hP => by
    obtain ⟨x, hx, rfl⟩ := (hiff P).1 hP
    exact ⟨hx.1.finite_contact.toFinset, ⟨x, hx, by simp [C]⟩,
      congrArg _ hx.1.finite_contact.coe_toFinset.symm⟩
  refine ⟨fun P hP => ⟨?_, ?_⟩, fun P hP P' hP' hne h3 => ?_, fun y => ?_⟩
  · obtain ⟨A, hA, rfl⟩ := hcell P hP
    convert hreg A hA using 1
    ext F
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨t, ht, e'⟩ := (N.simplices_eq hL hA).subset ⟨y, hy, rfl⟩
      exact ⟨t, ht, by rw [e']⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨y, hy, e'⟩ := (N.simplices_eq hL hA).symm.subset ⟨t, ht, rfl⟩
      exact ⟨y, hy, by rw [e']⟩
  · obtain ⟨A, hA, rfl⟩ := hcell P hP
    intro y hy z hz he
    rw [Set.mem_ofPred_eq, N.isSolidIn_iff hL hA] at hy hz
    obtain ⟨s, -, hs⟩ := hy
    obtain ⟨s', -, hs'⟩ := hz
    refine N.node_injective ?_
    simp only [N.range_v, hs, hs'] at he
    rw [hs, hs', show s = s' from Finset.coe_injective (hinj.image_injective he)]
  · obtain ⟨A, hA, rfl⟩ := hcell P hP
    obtain ⟨B, hB, rfl⟩ := hcell P' hP'
    have hAB : A ≠ B := fun e' => hne (by rw [e'])
    rw [← image_inter hinj, ncard_image_of_injective _ hinj, ← Finset.coe_inter,
      ncard_coe_finset] at h3
    have hF : IsTwoCell C (A ∩ B) := ⟨A, B, hA, hB, hAB, rfl, h3⟩
    obtain ⟨list, -, hfw, hbw⟩ := N.exists_isBridge hL hF
    rcases hL.eq_below_or_above hF hA Finset.inter_subset_left with e₁ | e₁ <;>
      rcases hL.eq_below_or_above hF hB Finset.inter_subset_right with e₂ | e₂
    · exact absurd (e₁.trans e₂.symm) hAB
    · exact ⟨list, by rwa [← e₁, ← e₂] at hfw⟩
    · exact ⟨list.reverse, by rwa [← e₁, ← e₂] at hbw⟩
    · exact absurd (e₁.trans e₂.symm) hAB
  · have ht := N.isTet_node y
    rcases hu : node y with ⟨A, s⟩ | ⟨F, j⟩ <;> rw [hu] at ht
    · exact .inl ⟨_, hcanon A ht.1, (N.isSolidIn_iff hL ht.1).2 ⟨s, ht.2, hu⟩⟩
    · obtain ⟨hb, ha, hba, hi⟩ := hL.cells F ht.1
      obtain ⟨list, hl, hfw, -⟩ := N.exists_isBridge hL ht.1
      refine .inr ⟨_, hcanon _ hb, _, hcanon _ ha,
        fun e' => hba (Finset.coe_injective (hinj.image_injective e')), ?_, list, hfw, ?_⟩
      · rw [← image_inter hinj, ncard_image_of_injective _ hinj, ← Finset.coe_inter,
          ncard_coe_finset, hi]
        exact (hL.twoCell_spec ht.1).2.2.1
      · have hmem : node y ∈ list.map node := by
          rw [hl, hu]
          exact List.mem_map.2 ⟨j, List.mem_range.2 ht.2, rfl⟩
        obtain ⟨z, hz, e'⟩ := List.mem_map.1 hmem
        exact N.node_injective e' ▸ hz

end SpineCalculus.Realisation.IsReading

end
