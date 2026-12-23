import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.EndReorder
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.SimpleNormal
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Triangle.Unique

/-!
# Simple diagrams in positive order in an ideal triangle are fixed by their numbers of ends

A simple diagram in an ideal triangle has no loop and no arc with both ends on one edge. When two
such diagrams have positive order and as many ends on each edge, their ends correspond by their
ranks in height on each edge, so they are isotopic.

## Main results

* `Canon.Skein.Tangle.exists_endEquiv_of_endsOn_eq`
* `Canon.Skein.Tangle.IsSimple.not_sameBoundaryEdge`
* `Canon.Skein.Tangle.IsSimple.isIsotopic_of_endsOn_eq`
-/

noncomputable section

open Set Function Finset
open scoped Manifold ContDiff

namespace Canon.Skein

namespace Tangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {T T' : Tangle F}

/-- An end has a smaller rank than another of its edge exactly when it lies above it. -/
lemma rank_lt_iff {p q : T.End} (h : T.endComponent p = T.endComponent q) :
    T.rank q < T.rank p ↔ T.IsAbove p q := by
  have hs := (sameBoundaryEdge_iff_endComponent_eq p q).2 h
  refine ⟨fun hlt => ⟨hs, ?_⟩, rank_lt⟩
  rcases lt_trichotomy (T.endPoint p).height (T.endPoint q).height with h' | h' | h'
  · exact h'
  · rcases eq_or_ne p q with rfl | hne
    · exact absurd hlt (lt_irrefl _)
    · exact absurd h' (T.isTangleBand.heights_ne p q hne hs)
  · exact absurd (rank_lt ⟨hs.symm, h'⟩ : T.rank p < T.rank q) (lt_asymm hlt)

/-- An end is fixed by its edge and its rank. -/
lemma injective_endComponent_rank : Injective fun p : T.End => (T.endComponent p, T.rank p) := by
  intro p q h
  obtain ⟨hc, hr⟩ := Prod.ext_iff.1 h
  by_contra hne
  have hs := (sameBoundaryEdge_iff_endComponent_eq p q).2 hc
  rcases lt_or_gt_of_ne (T.isTangleBand.heights_ne p q hne hs) with h' | h'
  · exact (rank_lt (T := T) ⟨hs, h'⟩).ne' hr
  · exact (rank_lt (T := T) ⟨hs.symm, h'⟩).ne hr

/-- When two tangles have as many ends on each edge, an end of one has a partner in the other on
its edge with the same rank. -/
lemma exists_end_of_endsOn_eq (h : T.endsOn = T'.endsOn) (p : T.End) :
    ∃ q : T'.End, T'.endComponent q = T.endComponent p ∧ T'.rank q = T.rank p := by
  classical
  set x := (T.endPoint p).proj.1
  have hlt : ∀ {U : Tangle F} (q : U.End), U.endComponent q = T.endComponent p →
      U.rank q < U.endsOn x := by
    intro U q hq
    rw [endsOn, Nat.card_eq_fintype_card, Fintype.card_subtype, rank]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun r hr => ?_).2 ⟨q, ?_, ?_⟩)
    · refine Finset.mem_filter.2 ⟨mem_univ _, ?_⟩
      have h1 := (sameBoundaryEdge_iff_endComponent_eq q r).1 (Finset.mem_filter.1 hr).2.1
      show _ ∈ T.endComponent p
      rw [← hq, h1]
      exact mem_connectedComponentIn (U.isTangleBand.end_boundary r.1 r.2)
    · refine Finset.mem_filter.2 ⟨mem_univ _, ?_⟩
      show _ ∈ T.endComponent p
      rw [← hq]
      exact mem_connectedComponentIn (U.isTangleBand.end_boundary q.1 q.2)
    · exact fun hqq => lt_irrefl _ (Finset.mem_filter.1 hqq).2.2
  let g : {q : T'.End // SameBoundaryEdge x (T'.endPoint q).proj.1} → Fin (T'.endsOn x) :=
    fun q => ⟨T'.rank q.1, hlt q.1 (connectedComponentIn_eq q.2).symm⟩
  have hg : Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).2 ⟨fun a b e => Subtype.ext
      (injective_endComponent_rank (Prod.ext ((connectedComponentIn_eq a.2).symm.trans
        (connectedComponentIn_eq b.2)) (congrArg Fin.val e :))), ?_⟩
    rw [Fintype.card_fin, endsOn, Nat.card_eq_fintype_card]
  obtain ⟨⟨q, hq⟩, e⟩ := hg.2 ⟨T.rank p, by rw [← h]; exact hlt p rfl⟩
  exact ⟨q, (connectedComponentIn_eq hq).symm, congrArg Fin.val e⟩

/-- Tangles with as many ends on each edge have their ends matched edge by edge in the order of
heights. -/
theorem exists_endEquiv_of_endsOn_eq (h : T.endsOn = T'.endsOn) :
    ∃ e : T.End ≃ T'.End, (∀ p, T'.endComponent (e p) = T.endComponent p) ∧
      ∀ p q, T.IsAbove p q → T'.IsAbove (e p) (e q) := by
  choose a ha hr using exists_end_of_endsOn_eq h
  choose b hb hr' using exists_end_of_endsOn_eq h.symm
  refine ⟨⟨a, b, fun p => injective_endComponent_rank (Prod.ext ((hb _).trans (ha p))
    ((hr' _).trans (hr p))), fun q => injective_endComponent_rank (Prod.ext ((ha _).trans (hb q))
    ((hr _).trans (hr' q)))⟩, ha, fun p q hpq => ?_⟩
  have hc := (sameBoundaryEdge_iff_endComponent_eq p q).1 hpq.1
  show T'.IsAbove (a p) (a q)
  rw [← rank_lt_iff ((ha p).trans (hc.trans (ha q).symm)), hr, hr]
  exact rank_lt hpq

end Tangle

open StripModel

namespace Tangle.IsSimple

variable {S : MarkedSurface} {T T' : Tangle S.punctured}

/-- A diffeomorphism carries a simple diagram to one. -/
lemma map {F F' : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] [TopologicalSpace F'] [ChartedSpace (EuclideanHalfSpace 2) F']
    [IsManifold (𝓡∂ 2) ∞ F'] {T : Tangle F} (h : T.IsSimple) (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F') :
    (T.map ψ).IsSimple :=
  ⟨IsEmbeddedDiagram.map h.1 ψ, fun i hi => h.2.1 i hi.of_map, fun i hi => h.2.2 i hi.of_map⟩

/-- A simple diagram in an ideal triangle has no loop. -/
theorem numLoops_eq_zero (hT : T.IsSimple) (hS : S.IsIdealTriangle) (τ : IdealTriangulation S) :
    T.numLoops = 0 := by
  obtain ⟨(d : (surface false).punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured), -⟩ :=
    hS.exists_diffeomorph_model τ
  exact numLoops_eq_zero_of_isSimple (hT.map d.symm)

/-- An arc of a simple diagram in an ideal triangle joins two different edges. -/
theorem not_sameBoundaryEdge (hT : T.IsSimple) (hS : S.IsIdealTriangle)
    (τ : IdealTriangulation S) (i : Fin T.numArcs) :
    ¬SameBoundaryEdge (T.endPoint (i, false)).proj.1 (T.endPoint (i, true)).proj.1 := by
  obtain ⟨(d : (surface false).punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured), -⟩ :=
    hS.exists_diffeomorph_model τ
  exact fun h => halfPlaneSide_endPlace_ne (hT.map d.symm) i
    ((sameBoundaryEdge_endPoint_iff (T := T.map d.symm) (T' := T.map d.symm) (i, false)
      (i, true)).1 (h.map d.symm))

/-- Simple diagrams in positive order in an ideal triangle with as many ends on each edge are
isotopic. -/
theorem isIsotopic_of_endsOn_eq (hT : T.IsSimple) (hT' : T'.IsSimple) (hS : S.IsIdealTriangle)
    (τ : IdealTriangulation S) (hp : T.IsPositivelyOrdered) (hp' : T'.IsPositivelyOrdered)
    (h : T.endsOn = T'.endsOn) : T.IsIsotopic T' := by
  obtain ⟨e, he, habove⟩ := exists_endEquiv_of_endsOn_eq h
  have hedge : ∀ p, SameBoundaryEdge (T.endPoint p).proj.1 (T'.endPoint (e p)).proj.1 := fun p => by
    show _ ∈ T.endComponent p
    rw [← he p]
    exact mem_connectedComponentIn (T'.isTangleBand.end_boundary _ _)
  refine StatedTangle.IsIsotopic.toTangle (α := ⟨T, fun _ => 1⟩) (β := ⟨T', fun _ => 1⟩)
    (StatedTangle.isIsotopic_of_endEquiv hS τ hT.1 hT'.1 (hT.numLoops_eq_zero hS τ)
      (hT'.numLoops_eq_zero hS τ) (hT.not_sameBoundaryEdge hS τ) (hT'.not_sameBoundaryEdge hS τ) e
      hedge (fun p q hpq => ?_) habove fun _ => rfl)
  have hne : p ≠ q := fun h => lt_irrefl _ (h ▸ hp p q hpq)
  have hab := habove p q ⟨sameBoundaryEdge_of_boundaryPrecedes hpq, hp p q hpq⟩
  have hne' : (T'.endPoint (e p)).proj.1 ≠ (T'.endPoint (e q)).proj.1 := fun h => by
    obtain ⟨h1, h2⟩ := hT'.1.2.2.2.2 (e p).1 (e q).1 _ (endTime_mem _) _ (endTime_mem _) h
    refine hne (e.injective (Prod.ext h1 ?_))
    rcases hb : (e p).2 <;> rcases hc : (e q).2 <;> simp [hb, hc, endTime] at h2 ⊢
  exact (boundaryPrecedes_or hab.1 hne').resolve_right fun h => lt_asymm hab.2 (hp' _ _ h)

end Tangle.IsSimple

end Canon.Skein

end
