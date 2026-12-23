/-
The dual spine of a gluing is a special polyhedron.
-/
import Canon.Topology.PiecewiseLinear.Spine.Witnesses.SpineEdges
import Canon.Topology.PiecewiseLinear.Spine.Witnesses.SpineRegions
import Canon.Models.SuspendedTetrahedronGraph

/-!
# The dual spine is special

The union of the butterflies in the space of a finite gluing is a special polyhedron: its vertices
are the centres of the tetrahedra, its edges the triple lines of the faces and its regions the discs
at the edges. An edge may be glued to itself backwards.

* `TetrahedralGluing.isSpecialPolyhedron_spineSet`: the spine is special.
* `TetrahedralGluing.spineVertices_spineSet`: its vertices are the centres.
* `TetrahedralGluing.spineSingularSet_spineSet`: its singular set is made of the triple lines.

This file holds proof lemmas only.
-/

noncomputable section

open Equiv Set Topology SpineModel SpinePointKinds

namespace TetrahedralGluing

universe u

section Centres

variable {τ : Type u} (G : TetrahedralGluing τ)

/-- The centres are read off from the coordinates. -/
theorem spineMk_mem_range_spineCentre_iff (p : SpinePre (τ := τ)) :
    G.spineMk p ∈ range G.spineCentre ↔ ∀ c c', (p.1.2 : Fin 4 → ℝ) c = (p.1.2 : Fin 4 → ℝ) c' := by
  constructor
  · rintro ⟨t, h⟩ c c'
    have e := eq_of_mk_eq_of_interior (fun c => (cornerWeights_pos (by simp) c).ne')
      (G.mk_eq_of_spineMk_eq h)
    rw [← e]
    change cornerWeights 0 c = cornerWeights 0 c'
    simp [cornerWeights]
  · intro h
    refine ⟨p.1.1, congrArg G.spineMk (Subtype.ext ?_)⟩
    obtain ⟨⟨t, y⟩, hy⟩ := p
    refine congrArg (Sigma.mk t) (Subtype.ext (funext fun c => ?_))
    have hs : (y : Fin 4 → ℝ) 0 + (y : Fin 4 → ℝ) 1 + (y : Fin 4 → ℝ) 2 + (y : Fin 4 → ℝ) 3 = 1 :=
      (Fin.sum_univ_four (f := fun i => (y : Fin 4 → ℝ) i)).symm.trans y.2.2
    have key : ∀ c', (y : Fin 4 → ℝ) c = (y : Fin 4 → ℝ) c' := h c
    change cornerWeights 0 c = (y : Fin 4 → ℝ) c
    simp only [cornerWeights, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_div, sub_zero]
    linarith [key 0, key 1, key 2, key 3]

/-- A centre is not at a face. -/
theorem not_mem_edgeSet_of_mem_range_spineCentre {x : G.spineSet} (hx : x ∈ range G.spineCentre)
    (f : τ × Fin 4) : x ∉ G.edgeSet f := by
  obtain ⟨p, rfl⟩ := G.surjective_spineMk x
  rw [G.spineMk_mem_range_spineCentre_iff] at hx
  rw [edgeSet, G.spineMk_mem_image_iff fun _ _ h => G.faceStarPoint_of_glued h]
  rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact h.ne_const hx

/-- The centres are on the triple lines. -/
theorem range_spineCentre_subset : range G.spineCentre ⊆ G.tripleSet := by
  rintro _ ⟨t, rfl⟩
  refine (G.spineMk_mem_tripleSet_iff _).2 ⟨0, fun k _ c => le_of_eq ?_⟩
  change cornerWeights 0 c = cornerWeights 0 k
  simp [cornerWeights]

end Centres

variable {τ : Type} (G : TetrahedralGluing τ) [Finite τ]

/-- A point of the spine is a centre, a point of a triple line or a point of a region. -/
theorem spineSet_cases (x : G.spineSet) : x ∈ range G.spineCentre ∨
    (∃ f, x ∈ G.edgeSet f ∩ G.tripleSet) ∨ (x ∉ G.tripleSet ∧ ∃ s, x ∈ G.regionSet s) := by
  obtain ⟨p, rfl⟩ := G.surjective_spineMk x
  rcases p.2.cases with h | ⟨d, hd, ht⟩ | ⟨π, hπ⟩
  · exact .inl ((G.spineMk_mem_range_spineCentre_iff p).2 h)
  · exact .inr (.inl ⟨(p.1.1, d), ⟨p, .inl ⟨rfl, hd⟩, rfl⟩,
      (G.spineMk_mem_tripleSet_iff p).2 ⟨d, ht⟩⟩)
  · exact .inr (.inr ⟨fun h => hπ.not_isTriplePoint ((G.spineMk_mem_tripleSet_iff p).1 h),
      _, G.spineMk_mem_regionSet hπ⟩)

/-- The singular set of the spine is made of the triple lines with the centres. -/
theorem spineSingularSet_spineSet : spineSingularSet G.spineSet = G.tripleSet := by
  have := G.t2Space_space
  ext x
  rcases G.spineSet_cases x with ⟨t, rfl⟩ | ⟨f, hf⟩ | ⟨hn, s, hs⟩
  · exact iff_of_true (.inr (G.kind_spineCentre t)) (G.range_spineCentre_subset ⟨t, rfl⟩)
  · exact iff_of_true (.inl (G.kind_of_mem_edgeSet_inter_tripleSet f hf)) hf.2
  · refine iff_of_false ?_ hn
    rintro (h | h)
    · exact not_disc_of_tripleLine h (G.kind_of_mem_regionSet s hs)
    · exact not_disc_of_vertexCone h (G.kind_of_mem_regionSet s hs)

/-- The vertices of the spine are the centres. -/
theorem spineVertices_spineSet : spineVertices G.spineSet = range G.spineCentre := by
  have := G.t2Space_space
  ext x
  rcases G.spineSet_cases x with ⟨t, rfl⟩ | ⟨f, hf⟩ | ⟨hn, s, hs⟩
  · exact iff_of_true (G.kind_spineCentre t) ⟨t, rfl⟩
  · exact iff_of_false
      (fun h => not_tripleLine_of_vertexCone h (G.kind_of_mem_edgeSet_inter_tripleSet f hf))
      fun h => G.not_mem_edgeSet_of_mem_range_spineCentre h f hf.1
  · exact iff_of_false (fun h => not_disc_of_vertexCone h (G.kind_of_mem_regionSet s hs))
      fun h => hn (G.range_spineCentre_subset h)

/-- The spine of a gluing with a tetrahedron is a simple polyhedron. -/
theorem isSimpleSpine_spineSet [Nonempty τ] : IsSimpleSpine G.spineSet := by
  have := G.t2Space_space
  have := G.compactSpace_spineSet
  refine ⟨⟨G.spineCentre (Classical.arbitrary τ)⟩, inferInstance, inferInstance, fun x => ?_⟩
  rcases G.spineSet_cases x with ⟨t, rfl⟩ | ⟨f, hf⟩ | ⟨-, s, hs⟩
  · exact .inr (.inr (G.kind_spineCentre t))
  · exact .inr (.inl (G.kind_of_mem_edgeSet_inter_tripleSet f hf))
  · exact .inl (G.kind_of_mem_regionSet s hs)

/-- The component of a point off the triple lines is the region at its edge. -/
theorem connectedComponentIn_tripleSet_compl {s : τ × Perm (Fin 4)} {x : G.spineSet}
    (hx : x ∈ G.regionSet s) :
    connectedComponentIn G.tripleSetᶜ x = G.regionSet s := by
  let R : (Σ _ : τ, stdSimplex ℝ (Fin 4)) → Prop := fun q => IsSpinePoint q.2 ∧
    ∃ i, q.1 = (G.sectorState s i).1 ∧ IsSheetPoint (G.sectorState s i).2 q.2
  have hR : ∀ p q, G.Glued p q → R p → R q := fun p q h => G.isSheetPoint_of_glued s h
  have hQ : ∀ p q, G.Glued p q → ¬IsTriplePoint p.2 ∧ ¬R p → ¬IsTriplePoint q.2 ∧ ¬R q :=
    fun p q h hp => ⟨fun h' => hp.1 ((G.isTriplePoint_iff_of_glued h).2 h'),
      fun h' => hp.2 (hR q p h.symm h')⟩
  have hsub : G.regionSet s ⊆ G.tripleSetᶜ := by
    rintro _ ⟨p, ⟨i, -, hi⟩, rfl⟩ h
    exact hi.not_isTriplePoint ((G.spineMk_mem_tripleSet_iff p).1 h)
  have hV : IsOpen {q : SpinePre (τ := τ) | ¬IsTriplePoint q.1.2 ∧ ¬R q.1} := by
    refine isOpen_iff_forall_mem_open.2 fun p hp => ?_
    rcases p.2.cases with h | ⟨d, -, h⟩ | ⟨π, hπ⟩
    · exact absurd ⟨0, fun k _ c => (h c k).le⟩ hp.1
    · exact absurd ⟨d, h⟩ hp.1
    · refine ⟨{q | q.1.1 = p.1.1 ∧ (q.1.2 : Fin 4 → ℝ) ∈ {y | IsSheetPoint π y}}, ?_,
        isOpen_setOf_at _ ?_, rfl, hπ⟩
      · rintro q ⟨hqt, hq⟩
        refine ⟨hq.not_isTriplePoint, fun ⟨_, i, hi, hqi⟩ =>
          hp.2 ⟨p.2, i, hqt.symm.trans hi, ?_⟩⟩
        exact hπ.congr p.2 (hq.labels_eq hqi q.2)
      · simp only [IsSheetPoint, ofPred_and]
        have hlt : ∀ a b : Fin 4, IsOpen {y : Fin 4 → ℝ | y a < y b} := fun a b =>
          isOpen_lt (continuous_apply a) (continuous_apply b)
        exact (hlt _ _).inter ((hlt _ _).inter ((hlt _ _).inter (hlt _ _)))
  have hpre : IsPreconnected (G.regionSet s) := by
    obtain ⟨e⟩ := G.nonempty_regionSet_homeomorph s
    exact isPreconnected_iff_preconnectedSpace.2
      (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous)
  have hinter : G.tripleSetᶜ ∩ G.regionSet s = G.regionSet s := inter_eq_right.2 hsub
  rw [SuspendedTetrahedronGraph.componentIn_eq (U := G.regionSet s)
    (V := G.spineMk '' {q | ¬IsTriplePoint q.1.2 ∧ ¬R q.1}) (G.isOpen_regionSet s)
    (G.isOpen_image_spineMk hQ hV) ?_ ?_ (hinter.symm ▸ hpre) (hinter.symm ▸ hx), hinter]
  · rw [hinter, Set.disjoint_left]
    intro y hy hy'
    obtain ⟨p, rfl⟩ := G.surjective_spineMk y
    exact ((G.spineMk_mem_image_iff hQ p).1 hy').2
      ⟨p.2, (G.spineMk_mem_regionSet_iff s p).1 hy⟩
  · intro y hy
    obtain ⟨p, rfl⟩ := G.surjective_spineMk y
    by_cases h : R p.1
    · exact .inl ((G.spineMk_mem_regionSet_iff s p).2 h.2)
    · exact .inr ⟨p, ⟨fun h' => hy ((G.spineMk_mem_tripleSet_iff p).2 h'), h⟩, rfl⟩

/-- The component of a point of a triple line is the line of its face. -/
theorem connectedComponentIn_tripleSet_diff {f : τ × Fin 4} {x : G.spineSet}
    (hx : x ∈ G.edgeSet f ∩ G.tripleSet) :
    connectedComponentIn (G.tripleSet \ range G.spineCentre) x = G.edgeSet f ∩ G.tripleSet := by
  have hinter : (G.tripleSet \ range G.spineCentre) ∩ G.edgeSet f = G.edgeSet f ∩ G.tripleSet := by
    ext y
    exact ⟨fun h => ⟨h.2, h.1.1⟩,
      fun h => ⟨⟨h.2, fun hc => G.not_mem_edgeSet_of_mem_range_spineCentre hc f h.1⟩, h.1⟩⟩
  have hpre : IsPreconnected (G.edgeSet f ∩ G.tripleSet) := by
    obtain ⟨e⟩ := G.nonempty_edgeSet_inter_tripleSet_homeomorph f
    exact isPreconnected_iff_preconnectedSpace.2
      (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous)
  rw [SuspendedTetrahedronGraph.componentIn_eq (U := G.edgeSet f)
    (V := ⋃ g ∈ ({f, G.partner f}ᶜ : Set (τ × Fin 4)), G.edgeSet g) (G.isOpen_edgeSet f)
    (isOpen_biUnion fun g _ => G.isOpen_edgeSet g) ?_ ?_ (hinter.symm ▸ hpre) (hinter.symm ▸ hx),
    hinter]
  · rw [hinter, Set.disjoint_left]
    rintro y ⟨hy, -⟩ hy'
    obtain ⟨g, hg, hy'⟩ := mem_iUnion₂.1 hy'
    obtain ⟨p, rfl⟩ := G.surjective_spineMk y
    rw [edgeSet, G.spineMk_mem_image_iff fun _ _ h => G.faceStarPoint_of_glued h] at hy hy'
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hg
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hy' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hg.1 (Prod.ext (h3.symm.trans h1) (h4.eq h2))
    · exact hg.2 (by rw [← G.partner_partner g,
        show G.partner g = f from Prod.ext (h3.symm.trans h1) (h4.eq h2)])
    · exact hg.2 (Prod.ext (h3.symm.trans h1) (h4.eq h2))
    · exact hg.1 (by rw [← G.partner_partner g,
        show G.partner g = G.partner f from Prod.ext (h3.symm.trans h1) (h4.eq h2),
        G.partner_partner])
  · intro y hy
    rcases G.spineSet_cases y with h | ⟨g, hg⟩ | ⟨h, -⟩
    · exact absurd h hy.2
    · by_cases hgf : g = f
      · exact .inl (hgf ▸ hg.1)
      by_cases hgp : g = G.partner f
      · refine .inl ?_
        obtain ⟨p, hp, rfl⟩ := hg.1
        refine ⟨p, ?_, rfl⟩
        rw [hgp] at hp
        rcases hp with hp | hp
        · exact .inr hp
        · rw [G.partner_partner] at hp
          exact .inl hp
      exact .inr (mem_iUnion₂.2 ⟨g, by simp [hgf, hgp], hg.1⟩)
    · exact absurd hy.1 h

/-- The spine of a gluing with a tetrahedron is a special polyhedron. -/
theorem isSpecialPolyhedron_spineSet [Nonempty τ] : IsSpecialPolyhedron G.spineSet := by
  refine ⟨G.isSimpleSpine_spineSet, fun x hx => ?_, fun x hx => ?_⟩
  · rw [G.spineSingularSet_spineSet] at hx ⊢
    rcases G.spineSet_cases x with h | ⟨f, hf⟩ | ⟨-, s, hs⟩
    · exact absurd (G.range_spineCentre_subset h) hx
    · exact absurd hf.2 hx
    · rw [G.connectedComponentIn_tripleSet_compl hs]
      exact G.nonempty_regionSet_homeomorph s
  · rw [G.spineSingularSet_spineSet, G.spineVertices_spineSet] at hx ⊢
    rcases G.spineSet_cases x with h | ⟨f, hf⟩ | ⟨h, -⟩
    · exact absurd h hx.2
    · rw [G.connectedComponentIn_tripleSet_diff hf]
      exact G.nonempty_edgeSet_inter_tripleSet_homeomorph f
    · exact absurd hx.1 h

end TetrahedralGluing

end
