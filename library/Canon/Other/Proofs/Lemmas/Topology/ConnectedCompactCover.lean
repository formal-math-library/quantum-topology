import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Covering compact sets by connected compact sets

In a finite-dimensional normed space a compact subset of an open set lies in finitely many
disjoint connected compact subsets of the open set, one in each component that it meets.

## Main results

* `Canon.exists_connected_compact_cover`
-/

open Set Metric

namespace Canon

/-- A compact subset of an open set lies in finitely many disjoint, non-empty, connected compact
subsets of the open set. -/
theorem exists_connected_compact_cover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K W : Set E} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ (n : ℕ) (P : Fin n → Set E),
      (∀ i, IsCompact (P i) ∧ IsPreconnected (P i) ∧ (P i).Nonempty ∧ P i ⊆ W) ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧ K ⊆ ⋃ i, P i := by
  classical
  obtain ⟨δ, hδ, hδW⟩ := hK.exists_cthickening_subset_open hW hKW
  obtain ⟨t, htK, htfin, hcov⟩ := hK.finite_cover_balls hδ
  have := htfin.fintype
  have hball : ∀ x ∈ t, closedBall x δ ⊆ W := fun x hx =>
    (closedBall_subset_cthickening (htK hx) δ).trans hδW
  -- the components that meet the set
  let C : E → Set E := connectedComponentIn W
  let ι := {c // c ∈ t.toFinset.image C}
  have hrep : ∀ c : ι, ∃ x ∈ t, C x = c.1 := fun c => by
    obtain ⟨x, hx, hxc⟩ := Finset.mem_image.1 c.2
    exact ⟨x, mem_toFinset.1 hx, hxc⟩
  choose r hrt hr using hrep
  have hmem : ∀ x ∈ t, x ∈ C x := fun x hx => mem_connectedComponentIn (hKW (htK hx))
  have hpc : ∀ c : ι, IsPathConnected (c.1 : Set E) := fun c => by
    rw [← hr c]
    exact (hW.connectedComponentIn).isConnected_iff_isPathConnected.1
      ⟨⟨_, hmem _ (hrt c)⟩, isPreconnected_connectedComponentIn⟩
  have hballC : ∀ x ∈ t, closedBall x δ ⊆ C x := fun x hx =>
    (convex_closedBall x δ).isPreconnected.subset_connectedComponentIn
      (mem_closedBall_self hδ.le) (hball x hx)
  have hjoin : ∀ (c : ι) (x : E), x ∈ t → C x = c.1 →
      ∃ γ : Path (r c) x, range γ ⊆ c.1 := fun c x hx hxc => by
    obtain ⟨γ, hγ⟩ := (hpc c).joinedIn (r c) (hr c ▸ hmem _ (hrt c)) x (hxc ▸ hmem x hx)
    exact ⟨γ, range_subset_iff.2 hγ⟩
  choose γ hγ using hjoin
  let P : ι → Set E := fun c => ⋃ x : {x // x ∈ t ∧ C x = c.1},
    range (γ c x.1 x.2.1 x.2.2) ∪ closedBall x.1 δ
  have hPc : ∀ c, P c ⊆ c.1 := fun c => iUnion_subset fun x =>
    union_subset (hγ c x.1 x.2.1 x.2.2) ((hballC x.1 x.2.1).trans x.2.2.le)
  have : ∀ c : ι, Finite {x // x ∈ t ∧ C x = c.1} := fun c =>
    Finite.of_injective (fun x => (⟨x.1, x.2.1⟩ : t)) fun x y h =>
      Subtype.ext (congrArg Subtype.val h :)
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨_, fun i => P (e i), fun i => ⟨isCompact_iUnion fun x =>
      (isCompact_range (Path.continuous _)).union (isCompact_closedBall _ _), ?_,
    ⟨_, mem_iUnion.2 ⟨⟨r (e i), hrt _, hr _⟩, .inr (mem_closedBall_self hδ.le)⟩⟩, ?_⟩,
    fun i j hij => ?_, fun k hk => ?_⟩
  · refine isPreconnected_of_forall (r (e i)) fun y hy => ?_
    obtain ⟨x, hx⟩ := mem_iUnion.1 hy
    refine ⟨_, subset_iUnion (fun x : {x // x ∈ t ∧ C x = (e i).1} =>
      range (γ (e i) x.1 x.2.1 x.2.2) ∪ closedBall x.1 δ) x, .inl ⟨0, Path.source _⟩, hx, ?_⟩
    exact (isPreconnected_range (Path.continuous _)).union x.1 ⟨1, Path.target _⟩
      (mem_closedBall_self hδ.le) (convex_closedBall _ _).isPreconnected
  · exact (hPc _).trans (hr (e i) ▸ connectedComponentIn_subset _ _)
  · refine disjoint_left.2 fun z hzi hzj => hij (e.injective (Subtype.ext ?_))
    have h1 := hPc _ hzi
    have h2 := hPc _ hzj
    rw [← hr (e i)] at h1 ⊢
    rw [← hr (e j)] at h2 ⊢
    exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
  · obtain ⟨x, hx, hkx⟩ := mem_iUnion₂.1 (hcov hk)
    refine mem_iUnion.2 ⟨e.symm ⟨C x, Finset.mem_image_of_mem C (mem_toFinset.2 hx)⟩, ?_⟩
    rw [e.apply_symm_apply]
    exact mem_iUnion.2 ⟨⟨x, hx, rfl⟩, .inr (ball_subset_closedBall hkx)⟩

end Canon
