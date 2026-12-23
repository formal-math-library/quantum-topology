/-
Trees in the three-cells of a block decomposition.
-/
import Canon.Lemmas.HandleCalculus.Shadow.Defs
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.CellTree
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Collar
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Pieces

/-!
# Trees in the three-cells

In each three-cell of a block decomposition a tree joins the centres of the discs in its boundary,
so that the cell collapses onto the tree and the discs, with charts at the centres and flows
with prescribed ends there.

## Main definitions and results

* `HandleCalculus.Shadow.BlockDecomposition.IsEdgeTree`: what is asked of such a tree.
* `HandleCalculus.Shadow.BlockDecomposition.exists_edgeTree`: trees exist.
* `HandleCalculus.Shadow.BlockDecomposition.cell_subset_of_subset`,
  `HandleCalculus.Shadow.BlockDecomposition.exists_common_triangle`: how cells meet.
-/

noncomputable section

namespace HandleCalculus.Shadow

open Set Filter Topology Geometry Geometry.SimplicialComplex
open Canon (plSphere IsPiecewiseAffineOn)
open Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W N : Set E}

namespace BlockDecomposition

variable (B : BlockDecomposition W N)

/-- The cell of a larger simplex lies in the cell of a smaller one. -/
theorem cell_subset_of_subset {s t : Finset E} (hs : s ∈ B.simplices) (ht : t ∈ B.simplices)
    (hst : s ⊆ t) : B.cell t ⊆ B.cell s := by
  classical
  have h := B.cell_inter s hs t ht (by rwa [Finset.union_eq_right.2 hst])
  rw [Finset.union_eq_right.2 hst] at h
  exact h.symm.subset.trans inter_subset_left

/-- Two three-cells meet at most in the disc of the triangle on their edges. -/
theorem exists_common_triangle {e e' : Finset E} (he : e ∈ B.simplices) (he' : e' ∈ B.simplices)
    (hc : e.card = 2) (hc' : e'.card = 2) (hne : e ≠ e') {x : E} (hx : x ∈ B.cell e)
    (hx' : x ∈ B.cell e') :
    ∃ t ∈ B.simplices, t.card = 3 ∧ e ⊆ t ∧ e' ⊆ t ∧ x ∈ B.cell t := by
  classical
  by_cases hu : e ∪ e' ∈ B.simplices
  · refine ⟨_, hu, le_antisymm (B.card_le _ hu) ?_, Finset.subset_union_left,
      Finset.subset_union_right, B.cell_inter e he e' he' hu ▸ ⟨hx, hx'⟩⟩
    by_contra hlt
    have h1 : e = e ∪ e' :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
    have h2 : e' = e ∪ e' :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
    exact hne (h1.trans h2.symm)
  · exact absurd hx' (disjoint_left.1 (B.disjoint_cell e he e' he' hu) hx)

/-- The discs of two triangles are disjoint. -/
theorem disjoint_triangles {t t' : Finset E} (ht : t ∈ B.simplices) (ht' : t' ∈ B.simplices)
    (hc : t.card = 3) (hc' : t'.card = 3) (hne : t ≠ t') : Disjoint (B.cell t) (B.cell t') := by
  classical
  refine B.disjoint_cell t ht t' ht' fun hu => hne ?_
  have h := B.card_le _ hu
  have h1 : t = t ∪ t' := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
  have h2 : t' = t ∪ t' := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
  exact h1.trans h2.symm

/-- A tree in the three-cell of the edge `e` joining the centres `ψ t 0` of the discs there. -/
structure IsEdgeTree (ψ : Finset E → (Fin 2 → ℝ) → E) (e : Finset E) (T : Set E) : Prop where
  /-- The tree is a graph with the centres as leaves. -/
  graph : IsLeafedGraph T {x | ∃ t ∈ B.simplices, e ⊂ t ∧ ψ t 0 = x}
  /-- It lies in the cell. -/
  subset : T ⊆ B.cell e
  /-- It meets a disc in the centre. -/
  inter_cell : ∀ t ∈ B.simplices, e ⊂ t → T ∩ B.cell t = {ψ t 0}
  /-- The cell collapses onto the tree and the discs. -/
  collapses : PolyhedronCollapses (B.cell e)
    (T ∪ ⋃ t : {t // t ∈ B.simplices ∧ e ⊂ t}, B.cell t)
  /-- Off the centres the tree is in the interior of a chart of the cell. -/
  exists_chart : ∃ χ : (Fin 3 → ℝ) → E, IsPLEmbeddingOn (Icc (-1) 1) χ ∧
    χ '' Icc (-1) 1 = B.cell e ∧
    ∀ x ∈ T, (∀ t ∈ B.simplices, e ⊂ t → ψ t 0 ≠ x) →
      ∃ q : Fin 3 → ℝ, (∀ i, |q i| < 1) ∧ χ q = x ∧ (⋃ v ∈ e, B.cell {v}) ∈ 𝓝[W] x
  /-- At a centre the tree is the axis of a column over the disc. -/
  exists_column : ∀ t ∈ B.simplices, e ⊂ t → ∃ κ : (Fin 2 → ℝ) × ℝ → E,
    IsPiecewiseAffineOn κ columnBox ∧ InjOn κ columnBox ∧ MapsTo κ columnBox (B.cell e) ∧
    (∀ z ∈ Icc (-1 : Fin 2 → ℝ) 1, κ (z, 0) = ψ t z) ∧
    (∀ p ∈ columnBox, 0 < p.2 → κ p ∉ B.cell t) ∧
    ∀ p ∈ columnBox, κ p ∈ T ↔ p.1 = 0
  /-- With two or more discs it has flows with prescribed ends at their centres. -/
  exists_flow : ∀ P : E → ℝ, 2 ≤ Nat.card {t // t ∈ B.simplices ∧ e ⊂ t} →
    (∀ t ∈ B.simplices, e ⊂ t → P (ψ t 0) = 0 ∨ P (ψ t 0) = 1) →
    (Nat.card {t // t ∈ B.simplices ∧ e ⊂ t} = 2 → ∀ t ∈ B.simplices, ∀ t' ∈ B.simplices,
      e ⊂ t → e ⊂ t' → t ≠ t' → P (ψ t 0) + P (ψ t' 0) = 1) →
    ∃ 𝒜, IsFlow T {x | ∃ t ∈ B.simplices, e ⊂ t ∧ ψ t 0 = x} P 𝒜

/-- A three-cell has a tree. -/
theorem exists_edgeTree [FiniteDimensional ℝ E] (ψ : Finset E → (Fin 2 → ℝ) → E)
    (hψ : ∀ t ∈ B.simplices, t.card = 3 →
      IsPLEmbeddingOn (Icc (-1) 1) (ψ t) ∧ ψ t '' Icc (-1) 1 = B.cell t)
    {e : Finset E} (he : e ∈ B.simplices) (hc : e.card = 2) : ∃ T, B.IsEdgeTree ψ e T := by
  classical
  obtain ⟨χ, hχ, himg, hbdry, hn⟩ := B.exists_chart e he 3 (by omega)
  set C := Icc (-1 : Fin 3 → ℝ) 1 with hC
  have hχpa := isPiecewiseAffineOn_of_isPLEmbeddingOn hχ
  set χi := Function.invFunOn χ C with hχi
  have hleft : LeftInvOn χi χ C := hχ.1.leftInvOn_invFunOn
  have hχipa : IsPiecewiseAffineOn χi (χ '' C) :=
    isPiecewiseAffineOn_invFunOn (isCompactPolyhedron_cube 3) hχpa hχ.1
  let ι := {t // t ∈ B.simplices ∧ e ⊂ t}
  have : Finite ι := Finite.of_injective (fun i : ι => (⟨i.1, i.2.1⟩ : ↥B.simplices))
    fun i j h => Subtype.ext (congrArg Subtype.val h :)
  have hcard : ∀ i : ι, i.1.card = 3 := fun i => by
    have := Finset.card_lt_card i.2.2
    have := B.card_le _ i.2.1
    omega
  have hsub : ∀ i : ι, B.cell i.1 ⊆ χ '' C := fun i => (hbdry i i.2.1 i.2.2).trans
    (image_mono fun p hp => hp.1)
  let d : ι → (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun i => χi ∘ ψ i.1
  have hψmaps : ∀ i : ι, MapsTo (ψ i.1) (Icc (-1) 1) (B.cell i.1) := fun i z hz =>
    (hψ i i.2.1 (hcard i)).2 ▸ mem_image_of_mem _ hz
  have hd : ∀ i, ∀ z ∈ Icc (-1 : Fin 2 → ℝ) 1, χ (d i z) = ψ i.1 z ∧ d i z ∈ plSphere 2 := by
    intro i z hz
    obtain ⟨p, ⟨hp, j, hj⟩, hpe⟩ := hbdry i i.2.1 i.2.2 (hψmaps i hz)
    have hpd : d i z = p := by
      simp only [d, Function.comp_apply, ← hpe]
      exact hleft hp
    rw [hpd]
    exact ⟨hpe, fun k => abs_le.2 ⟨hp.1 k, hp.2 k⟩, j, hj⟩
  have hdC : ∀ i, ∀ z ∈ Icc (-1 : Fin 2 → ℝ) 1, d i z ∈ C := fun i z hz =>
    ⟨fun k => (abs_le.1 ((hd i z hz).2.1 k)).1, fun k => (abs_le.1 ((hd i z hz).2.1 k)).2⟩
  obtain ⟨G, κ, hG, hGC, hGbd, hκ, hcol, hflow⟩ := exists_cellTree d
    (fun i => hχipa.comp (isPiecewiseAffineOn_of_isPLEmbeddingOn (hψ i i.2.1 (hcard i)).1)
      fun z hz => hsub i (hψmaps i hz))
    (fun i z hz z' hz' h => (hψ i i.2.1 (hcard i)).1.1 hz hz' (by
      rw [← (hd i z hz).1, ← (hd i z' hz').1, h]))
    (fun i z hz => (hd i z hz).2)
    (by
      intro i j hij
      refine disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz⟩
      refine disjoint_left.1 (B.disjoint_triangles i.2.1 j.2.1 (hcard i) (hcard j)
        fun h => hij (Subtype.ext h)) (hψmaps i hz) ?_
      rw [← (hd i z hz).1, ← hzz, (hd j z' hz').1]
      exact hψmaps j hz')
  have h0 : (0 : Fin 2 → ℝ) ∈ Icc (-1 : Fin 2 → ℝ) 1 := zero_mem_square
  have hcell : ∀ i : ι, χ '' (d i '' Icc (-1) 1) = B.cell i.1 := fun i => by
    rw [image_image, ← (hψ i i.2.1 (hcard i)).2]
    exact image_congr fun z hz => (hd i z hz).1
  have hbd3 : ∀ p ∈ C, χ p ∈ ⋃ i : ι, B.cell i.1 → p ∈ plSphere 2 := by
    intro p hp hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨p', ⟨hp', j, hj⟩, hpe⟩ := hbdry i i.2.1 i.2.2 hi
    obtain rfl := hχ.1 hp' hp hpe
    exact ⟨fun k => abs_le.2 ⟨hp'.1 k, hp'.2 k⟩, j, hj⟩
  have hleaves : χ '' range (fun i => d i 0) = {x | ∃ t ∈ B.simplices, e ⊂ t ∧ ψ t 0 = x} := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, i.2.1, i.2.2, (hd i 0 h0).1.symm⟩
    · rintro ⟨t, ht, het, rfl⟩
      exact ⟨_, ⟨⟨t, ht, het⟩, rfl⟩, (hd ⟨t, ht, het⟩ 0 h0).1⟩
  refine ⟨χ '' G, ⟨hleaves ▸ hG.image (hχpa.mono hGC) (hχ.1.mono hGC), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact himg ▸ image_mono hGC
  · intro t ht het
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨?_, ?_⟩)
    · rintro x ⟨⟨p, hp, rfl⟩, hx⟩
      obtain ⟨i, hi⟩ := hGbd p hp (hbd3 p (hGC hp) (mem_iUnion.2 ⟨⟨t, ht, het⟩, hx⟩))
      have hi' : χ p = ψ i.1 0 := by rw [← hi, (hd i 0 h0).1]
      by_cases hit : i.1 = t
      · rw [hi', hit]
        exact mem_singleton _
      · refine absurd hx (disjoint_left.1 (B.disjoint_triangles i.2.1 ht (hcard i)
          (hcard ⟨t, ht, het⟩) hit) ?_)
        exact hi' ▸ hψmaps i h0
    · exact ⟨_, hG.2.1 ⟨⟨t, ht, het⟩, rfl⟩, (hd ⟨t, ht, het⟩ 0 h0).1⟩
    · exact hψmaps ⟨t, ht, het⟩ h0
  · have h := polyhedronCollapses_image hχ subset_rfl hcol
    rw [himg, image_union, image_iUnion] at h
    simp only [hcell] at h
    exact h
  · refine ⟨χ, hχ, himg, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ hne
    have hint : ∀ i, |p i| < 1 := fun i => by
      refine (abs_le.2 ⟨(hGC hp).1 i, (hGC hp).2 i⟩).lt_of_ne fun h1 => ?_
      obtain ⟨j, hj⟩ := hGbd p hp ⟨fun k => abs_le.2 ⟨(hGC hp).1 k, (hGC hp).2 k⟩, i, h1⟩
      exact hne j j.2.1 j.2.2 (by rw [← hj, (hd j 0 h0).1])
    exact ⟨p, hint, rfl, hn p (hGC hp) hint⟩
  · intro t ht het
    obtain ⟨hpa, hinj, hmaps, hbase, hoff, hpre⟩ := hκ ⟨t, ht, het⟩
    refine ⟨χ ∘ κ ⟨t, ht, het⟩, hχpa.comp hpa hmaps, hχ.1.comp hinj hmaps,
      fun p hp => himg ▸ mem_image_of_mem _ (hmaps hp), fun z hz => ?_, fun p hp hp0 hpt => ?_,
      fun p hp => ?_⟩
    · rw [Function.comp_apply, hbase z hz, (hd ⟨t, ht, het⟩ z hz).1]
    · exact hoff p hp hp0 (hbd3 _ (hmaps hp) (mem_iUnion.2 ⟨⟨t, ht, het⟩, hpt⟩))
    · rw [Function.comp_apply, ← hpre p hp]
      exact hχ.1.mem_image_iff hGC (hmaps hp)
  · intro P hcard hP htwo
    obtain ⟨𝒜, h𝒜⟩ := hflow (P ∘ χ) hcard
      (fun i => by
        rw [Function.comp_apply, (hd i 0 h0).1]
        exact hP i.1 i.2.1 i.2.2)
      (fun h2 i j hij => by
        rw [Function.comp_apply, Function.comp_apply, (hd i 0 h0).1, (hd j 0 h0).1]
        exact htwo h2 i.1 i.2.1 j.1 j.2.1 i.2.2 j.2.2 fun e => hij (Subtype.ext e))
    have h := h𝒜.image hG.2.1 (hχpa.1.mono hGC) (hleft.mono hGC)
    rw [hleaves] at h
    refine ⟨_, { h with leaf := fun x hx => ?_ }⟩
    obtain ⟨t, ht, het, rfl⟩ := id hx
    have e : ((P ∘ χ) ∘ χi) (ψ t 0) = P (ψ t 0) := by
      simp only [Function.comp_apply]
      rw [← (hd ⟨t, ht, het⟩ 0 h0).1, hleft (hdC ⟨t, ht, het⟩ 0 h0)]
    obtain ⟨a, ha, hxa, e1, e2, hu⟩ := h.leaf _ hx
    exact ⟨a, ha, hxa, e1.trans e, e ▸ e2, hu⟩

end BlockDecomposition

end HandleCalculus.Shadow
