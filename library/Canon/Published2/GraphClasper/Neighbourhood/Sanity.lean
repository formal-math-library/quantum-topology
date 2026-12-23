import Canon.Clasper.Graph.Sanity
import Canon.Lemmas.Clasper.AtlasTransport
import Canon.Published2.GraphClasper.Neighbourhood

/-!
# Tests for regular neighbourhoods of graph claspers

Every graph clasper has a regular neighbourhood, an open set between the surface and the interior of
the manifold; it shrinks into every open set that contains the surface, by a diffeomorphism fixing
the surface; the neighbourhoods are those in which surgery on the clasper takes place; the link
avoids them if there are no disk-leaves; and the surface of two discs and a band is not a regular
neighbourhood of itself.
-/

namespace Published2.GraphClasper.NeighbourhoodSanity

open scoped Manifold ContDiff
open _root_.Clasper

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {G : _root_.Clasper.GraphClasper o γ} {N : Set M}

/-- The regular neighbourhoods are the neighbourhoods that contain the framed link of the clasper,
on which surgery is done. -/
theorem isRegularNeighbourhood_iff_exists_isSurgeryTube :
    IsRegularNeighbourhood G N ↔ ∃ κ, G.IsSurgeryTube N κ := by
  constructor
  · rintro ⟨ends, twist, χ, h, rfl⟩
    exact ⟨fun x tw => χ (endConstituent (ends.symm x))
      (slotRot (endSlot (ends.symm x)) (stdTube tw)), ends, twist, χ, h, rfl, fun x t w _ => by
        simp only [Equiv.symm_apply_apply]⟩
  · rintro ⟨κ, ends, twist, χ, h, hN, -⟩
    exact ⟨ends, twist, χ, h, hN⟩

/-- Every graph clasper has a regular neighbourhood. -/
theorem exists_isRegularNeighbourhood (G : _root_.Clasper.GraphClasper o γ) :
    ∃ N, IsRegularNeighbourhood G N := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  exact ⟨_, ends, twist, χ, h, rfl⟩

/-- A regular neighbourhood contains the surface and lies in the interior of the manifold. -/
theorem carrier_subset_and_subset_interior (h : IsRegularNeighbourhood G N) :
    G.carrier ⊆ N ∧ N ⊆ I.interior M := by
  obtain ⟨κ, hκ⟩ := isRegularNeighbourhood_iff_exists_isSurgeryTube.1 h
  exact ⟨hκ.carrier_subset, hκ.subset_interior⟩

/-- The link does not meet a regular neighbourhood of a clasper without disk-leaves. -/
theorem disjoint_of_numDiskLeaves_eq_zero (h : IsRegularNeighbourhood G N)
    (hG : G.numDiskLeaves = 0) : Disjoint N γ := by
  obtain ⟨ends, twist, χ, ⟨-, -, -, -, -, -, -, hl, hn, -⟩, rfl⟩ := h
  rw [Set.disjoint_left]
  intro p hp
  obtain ⟨l | d | v, q, hq, rfl⟩ := Set.mem_iUnion.1 hp
  · exact hl l q hq
  · exact (hG ▸ d).elim0
  · exact hn v q hq

end General

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompleteSpace E] {o : Manifold.Orientation I M} {γ : Set M}
  {G : _root_.Clasper.GraphClasper o γ} {N : Set M}

/-- A regular neighbourhood is open. -/
theorem isOpen_of_isRegularNeighbourhood (h : IsRegularNeighbourhood G N) : IsOpen N := by
  obtain ⟨ends, twist, χ, h, rfl⟩ := h
  exact h.isOpen_iUnion_image

/-- **Regular neighbourhoods shrink.** Inside every open set `U` that contains the surface there is
a regular neighbourhood, the image of `N` under an orientation-preserving diffeomorphism that fixes
the surface. -/
theorem exists_shrink [Nonempty M] (h : IsRegularNeighbourhood G N) {U : Set M} (hU : IsOpen U)
    (hGU : G.carrier ⊆ U) :
    ∃ J : M → M, IsRegularNeighbourhood G (J '' N) ∧ J '' N ⊆ U ∩ N ∧ Set.InjOn J N ∧
      (∀ p ∈ N, ContMDiffAt I I ∞ J p ∧ o.PreservesAt o J p) ∧ ∀ p ∈ G.carrier, J p = p := by
  obtain ⟨ends, twist, χ, h, rfl⟩ := h
  obtain ⟨χ', h', hsub, heq⟩ := h.exists_isAtlas_subset_eqOn hU hGU
  obtain ⟨J, hJ, hinj, hsm, hor⟩ := h.exists_comparison_of_corners h'
  have himg : J '' (⋃ c, χ c '' chartDomain c) = ⋃ c, χ' c '' chartDomain c := by
    rw [Set.image_iUnion]
    refine Set.iUnion_congr fun c => ?_
    rw [Set.image_image]
    exact Set.image_congr fun p hp => hJ c p hp
  refine ⟨J, ⟨ends, twist, χ', h', himg⟩, ?_, hinj, fun p hp => ⟨hsm p hp, hor p hp⟩, ?_⟩
  · rw [himg]
    exact Set.iUnion_subset fun c => (hsub c).trans
      (Set.inter_subset_inter_right _ (Set.subset_iUnion (fun c => χ c '' chartDomain c) c))
  · intro p hp
    have hp' := h.iUnion_image_stdStar.ge hp
    obtain ⟨c, q, hq, rfl⟩ := Set.mem_iUnion.1 hp'
    rw [hJ c q (stdStar_subset_chartDomain c hq), heq c hq]

end Smooth

/-- Example. A regular neighbourhood of two discs joined by the standard band. -/
theorem isRegularNeighbourhood_stdTree :
    IsRegularNeighbourhood stdTree (diskLeafDomain ∪ stdFlip false '' diskLeafDomain) := by
  refine ⟨exEnds, fun _ => false, exChart, isAtlas_example _ exChart_mem_stdLines, ?_⟩
  refine Set.Subset.antisymm (Set.union_subset ?_ ?_) (Set.iUnion_subset fun c => ?_)
  · exact fun p hp => Set.mem_iUnion.2 ⟨Sum.inr (Sum.inl (0 : Fin 2)), p, hp, rfl⟩
  · exact fun p hp => Set.mem_iUnion.2 ⟨Sum.inr (Sum.inl (1 : Fin 2)), hp⟩
  · obtain l | d | v := c
    · exact l.elim0
    · change Fin 2 at d
      fin_cases d
      · exact (Set.image_id _).le.trans Set.subset_union_left
      · exact Set.subset_union_right
    · exact v.elim0

/-- Non-example. The surface is not a regular neighbourhood of itself. -/
theorem not_isRegularNeighbourhood_carrier : ¬ IsRegularNeighbourhood stdTree stdTree.carrier := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_of_isRegularNeighbourhood h) (0, 0)
    (stdTree_carrier.ge (Or.inl (Or.inl zero_mem_stdDisc)))
  have h1 : (ε / 2, (0 : ℂ)) ∈ stdTree.carrier := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero,
      abs_of_pos (half_pos hε), max_eq_left (half_pos hε).le]
    exact half_lt_self hε)
  rw [stdTree_carrier] at h1
  rcases h1 with (h1 | ⟨q, hq, hq'⟩) | h1
  · exact (half_pos hε).ne' h1.1
  · rw [stdFlip_false] at hq'
    exact (half_pos hε).ne' ((congrArg Prod.fst hq').symm.trans hq.1)
  · exact (half_pos hε).ne' h1.1

/-- Non-example. The closed slab around the plane of the surface is not a regular neighbourhood. -/
theorem not_isRegularNeighbourhood_slab :
    ¬ IsRegularNeighbourhood stdTree {p | |p.1| ≤ 1} := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_of_isRegularNeighbourhood h) (1, 0)
    (by simp)
  have hmem : ((1 + ε / 2 : ℝ), (0 : ℂ)) ∈ Metric.ball ((1 : ℝ), (0 : ℂ)) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos (half_pos hε), max_eq_left (half_pos hε).le]
    exact half_lt_self hε
  have h1 : |1 + ε / 2| ≤ 1 := hball hmem
  linarith [le_abs_self (1 + ε / 2)]

end Published2.GraphClasper.NeighbourhoodSanity
