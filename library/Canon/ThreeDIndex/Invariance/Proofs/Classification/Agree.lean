/-
Layouts that differ on one orbit of 2-cells.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Classification.LaidOut
import Canon.Lemmas.SpineCalculus.PolygonFlips.Basic

/-!
# Layouts that differ on one orbit

The triangulations of a 2-cell in a layout are a chain of flips and determine the vertices of the
flips.  So layouts with the same cells below and above and the same triangulations of the 2-cells
lay out the same triangulations; for two layouts that agree off one orbit this is decided at one
2-cell of the orbit.

## Main definitions

* `SpineCalculus.Filling.Layout.AgreeOff`: agreement off one orbit.

## Main results

* `SpineCalculus.Filling.IsLayout.isChain_stageList`: the triangulations are a chain of flips.
* `SpineCalculus.IsLaidOut.congr`: layouts with the same triangulations lay out alike.
* `SpineCalculus.IsChoiceLayout.stageList_eq_of_agreeOff`
-/

noncomputable section

open Hyperbolic Hyperbolic.CompleteStructure Hyperbolic.SiteCells TuraevViro
  TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner SpineCalculus.PolygonFlips
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus

namespace Filling

variable {ι : Type*} [DecidableEq ι] {S : Sites ι} {L L' : Layout ι}

/-- The triangles of a flip span the quadrilateral: the vertices of a flip are determined by the
triangulations before and after. -/
theorem IsFlip.biUnion_sdiff {V : Type*} [AddCommGroup V] [Module ℝ V] {w : ι → V}
    {T T' : Finset (Finset ι)} {q : Fin 4 → ι} (h : IsFlip w T T' q) :
    (T \ T').biUnion id = quadSet q := by
  have hd : ∀ t ∈ oldPair q, t ∉ newPair q := fun t ht hn => by
    simp only [oldPair, newPair, Finset.mem_insert, Finset.mem_singleton] at ht hn
    have key : ∀ {s s' : Finset ι} (i : Fin 4), q i ∈ s → q i ∉ s' → s ≠ s' :=
      fun i hi hi' e => hi' (e ▸ hi)
    rcases ht with rfl | rfl <;> rcases hn with hn | hn
    · exact key 2 (by simp) (by simp [h.injective.eq_iff]) hn
    · exact key 0 (by simp) (by simp [h.injective.eq_iff]) hn
    · exact key 2 (by simp) (by simp [h.injective.eq_iff]) hn
    · exact key 0 (by simp) (by simp [h.injective.eq_iff]) hn
  have e : T \ T' = oldPair q := by
    ext t
    rw [h.eq_union]
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨ht, hn⟩ => by_contra fun ho => hn (Or.inl ⟨ht, ho⟩),
      fun ho => ⟨h.old_subset ho, fun hn => hn.elim (fun hn => hn.2 ho) (hd t ho)⟩⟩
  rw [e, quadSet_eq, oldPair]
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id, exists_eq_or_imp,
    exists_eq_left]
  tauto

/-- Two layouts agree off the orbit of one 2-cell. -/
def Layout.AgreeOff (G : Type*) [Group G] [MulAction G ι] (F₀ : Finset ι) (L L' : Layout ι) :
    Prop :=
  L'.tri = L.tri ∧ L'.below = L.below ∧ L'.above = L.above ∧
    ∀ F, (∀ g : G, F₀.image (g • ·) ≠ F) →
      L'.len F = L.len F ∧ L'.flip F = L.flip F ∧ L'.stage F = L.stage F

/-- The triangulations of a 2-cell in a layout are a chain of flips. -/
theorem IsLayout.isChain_stageList (hL : IsLayout S L) {F : Finset ι} (hF : IsTwoCell S F) :
    List.IsChain PolygonFlips.IsFlip (L.stageList F) := by
  refine List.isChain_iff_getElem.2 fun j hj => ?_
  simp only [Layout.stageList, List.getElem_map, List.getElem_range]
  have hj' : j < L.len F := by simpa [Layout.stageList] using hj
  have hf := hL.isFlip F hF j hj'
  have hi := hf.injective
  refine ⟨L.flip F j 0, L.flip F j 1, L.flip F j 2, L.flip F j 3, L.stage F j \ oldPair (L.flip F
      j),
    ?_, ?_, ?_, ?_⟩
  · exact (List.nodup_ofFn.2 hi :)
  · rw [Finset.disjoint_left]
    intro t ht hn
    obtain ⟨htT, hto⟩ := Finset.mem_sdiff.1 ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with hn | hn | hn | hn
    · exact hto (by simp [oldPair, hn])
    · exact hto (by simp [oldPair, hn])
    all_goals
      exact hf.notMem_of_mem_newPair ((hL.isFlipSequence hF).det_ne j hj')
        (hL.isTriangulation F hF j hj'.le) (by simp [newPair, hn]) htT
  · exact (Finset.union_sdiff_of_subset hf.old_subset).symm
  · rw [hf.eq_union, Finset.union_comm]
    rfl

/-- A list of triangulations of a 2-cell determines the number of flips and their vertices. -/
theorem IsLayout.quadSet_eq_of_stageList_eq (hL : IsLayout S L) (hL' : IsLayout S L')
    {F : Finset ι} (hF : IsTwoCell S F) (h : L.stageList F = L'.stageList F) :
    L'.len F = L.len F ∧ ∀ j < L.len F, quadSet (L'.flip F j) = quadSet (L.flip F j) := by
  have hn : L'.len F = L.len F := by
    simpa [Layout.stageList] using (congrArg List.length h).symm
  have hs : ∀ j ≤ L.len F, L'.stage F j = L.stage F j := fun j hj => by
    have := List.getElem_of_eq h (i := j) (by simp [Layout.stageList]; omega)
    simpa [Layout.stageList] using this.symm
  refine ⟨hn, fun j hj => ?_⟩
  rw [← (hL'.isFlip F hF j (hn ▸ hj)).biUnion_sdiff, hs j hj.le, hs (j + 1) hj,
    (hL.isFlip F hF j hj).biUnion_sdiff]

end Filling

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {S : CompleteStructure ↥((𝓡∂ 3).interior M)} {k : ℕ} {g : Fin k → SL(2, ℂ)}
  {m l : Fin k → S.Γ} {a b : Fin k → ℂ} {hS : S.IsOriented}
  {h : S.IsCuspCoordinates m l g a b} {hk : 0 < k}
  {R : Space → Finset (Fin 4 → CuspSite hS g)}

/-- Layouts with the same triangulations of the 2-cells lay out the same triangulations. -/
theorem IsLaidOut.congr {L L' : Filling.Layout (CuspSite hS g)} {T : GluedTetrahedra M}
    {v : T.Lift S → Fin 4 → OnePoint ℂ} (hT : IsLaidOut h hk R L T v)
    (hL : IsChoiceLayout h hk R L) (hL' : IsChoiceLayout h hk R L') (hb : L'.below = L.below)
    (ha : L'.above = L.above)
    (hs : ∀ F, Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F → L'.stageList F = L.stageList F) :
    IsLaidOut h hk R L' T v := by
  refine ⟨hT.isRealised, fun F hF => ?_⟩
  obtain ⟨list, hbr, he⟩ := hT.bridge F hF
  obtain ⟨hn, hq⟩ := hL.isLayout.quadSet_eq_of_stageList_eq hL'.isLayout hF (hs F hF).symm
  refine ⟨list, by rwa [hb, ha], ?_⟩
  rw [he, hn]
  exact List.map_congr_left fun j hj => by rw [hq j (List.mem_range.1 hj)]

/-- Layouts that agree off the orbit of a 2-cell and have one list there agree everywhere. -/
theorem IsChoiceLayout.stageList_eq_of_agreeOff {L L' : Filling.Layout (CuspSite hS g)}
    (hL : IsChoiceLayout h hk R L) (hL' : IsChoiceLayout h hk R L')
    {F₀ : Finset (CuspSite hS g)} (hF₀ : Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F₀)
    (hoff : L.AgreeOff S.Γ F₀ L') (he : L'.stageList F₀ = L.stageList F₀) :
    ∀ F, Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F → L'.stageList F = L.stageList F :=
        fun F hF => by
  by_cases horb : ∀ γ : S.Γ, F₀.image (γ • ·) ≠ F
  · rw [Filling.Layout.stageList, Filling.Layout.stageList, (hoff.2.2.2 F horb).1,
      (hoff.2.2.2 F horb).2.2]
  · obtain ⟨γ, rfl⟩ := not_forall_not.1 horb
    obtain ⟨-, -, hn, -, hs⟩ := hL.isEquivariant.twoCell γ F₀ hF₀
    obtain ⟨-, -, hn', -, hs'⟩ := hL'.isEquivariant.twoCell γ F₀ hF₀
    have key : ∀ (L : Filling.Layout (CuspSite hS g)),
        L.len (F₀.image (γ • ·)) = L.len F₀ →
        (∀ j, L.stage (F₀.image (γ • ·)) j = (L.stage F₀ j).image (Finset.image (γ • ·))) →
          L.stageList (F₀.image (γ • ·)) =
            (L.stageList F₀).map (Finset.image (Finset.image (γ • ·))) := fun L hn hs => by
      simp only [Filling.Layout.stageList, hn, List.map_map]
      exact List.map_congr_left fun j _ => hs j
    rw [key L hn hs, key L' hn' hs', he]

end SpineCalculus

end
