/-
Regular triangulations of convex polygons as trees.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Polygon
import Canon.Lemmas.SpineCalculus.PolygonFlips.Trees

/-!
# Regular triangulations of polygons are trees

With the vertices in cyclic order the triangles of a regular triangulation of a convex polygon
are those of a binary tree on the side from the first to the last vertex.
-/

noncomputable section

open Finset
open scoped Classical
open SpineCalculus.PolygonFlips

namespace SpineCalculus.Regular.IsCyclicEnum

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Finset E} {h : E → ℝ} {n : ℕ} {e : ℕ → E}
  (he : IsCyclicEnum A n e)
include he

/-- The triangles within the ends of a side of a facet are those of a tree. -/
theorem exists_tree_between (hA : IsConvexPosition A) (hn : ∀ G, IsBasisIn A G → G.card = 3)
    (hh : IsSimplicial A h) {i k : ℕ} (hik : i < k) (hk : k < n)
    (hF : ∃ F, IsFacet A h F ∧ e i ∈ F ∧ e k ∈ F) :
    ∃ t : PolygonTree, t.leaves = k - i ∧ ∀ F : Finset E, F ∈ t.tris e i ↔
      ∃ a b c, i ≤ a ∧ a < b ∧ b < c ∧ c ≤ k ∧ F = {e a, e b, e c} ∧ IsFacet A h F := by
  induction hd : k - i using Nat.strong_induction_on generalizing i k with
  | _ d ih =>
  by_cases h2 : i + 1 < k
  swap
  · refine ⟨.side, by simp [PolygonTree.leaves]; omega, fun F => ?_⟩
    simp only [PolygonTree.tris, notMem_empty, false_iff]
    rintro ⟨a, b, c, h1, h3, h4, h5, -⟩
    omega
  obtain ⟨j, ⟨hij, hjk, hT⟩, -⟩ := he.existsUnique_triangle hA hn hh h2 hk hF
  obtain ⟨l, hl, hlmem⟩ := ih (j - i) (by omega) hij (by omega) ⟨_, hT, by simp, by simp⟩ rfl
  obtain ⟨r, hr, hrmem⟩ := ih (k - j) (by omega) hjk hk ⟨_, hT, by simp, by simp⟩ rfl
  refine ⟨.join l r, by simp [PolygonTree.leaves, hl, hr]; omega, fun F => ?_⟩
  rw [PolygonTree.tris, show i + l.leaves = j by omega, show j + r.leaves = k by omega,
    mem_insert, mem_union, hlmem, hrmem]
  constructor
  · rintro (rfl | ⟨a, b, c, h1, h3, h4, h5, h6⟩ | ⟨a, b, c, h1, h3, h4, h5, h6⟩)
    · exact ⟨i, j, k, le_rfl, hij, hjk, le_rfl, rfl, hT⟩
    · exact ⟨a, b, c, h1, h3, h4, by omega, h6⟩
    · exact ⟨a, b, c, by omega, h3, h4, h5, h6⟩
  · rintro ⟨a, b, c, h1, h3, h4, h5, rfl, hfac⟩
    rcases he.triangle_cases hA hn hh hij hjk hk hT h3 h4 h1 h5 hfac with h | h | ⟨rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨a, b, c, h1, h3, h4, h, rfl, hfac⟩)
    · exact Or.inr (Or.inr ⟨a, b, c, h, h3, h4, h5, rfl, hfac⟩)
    · exact Or.inl rfl

/-- **A regular triangulation of a convex polygon is the set of triangles of a tree.** -/
theorem exists_polygonTree (hA : IsConvexPosition A) (hn : ∀ G, IsBasisIn A G → G.card = 3)
    (hh : IsSimplicial A h) (h2 : 2 ≤ n) :
    Set.InjOn e (Set.Iic (n - 1)) ∧ ∃ t : PolygonTree, t.leaves = n - 1 ∧
      t.tris e 0 = simplices A h := by
  refine ⟨fun a ha b hb hab => he.injOn (by simp at ha ⊢; omega) (by simp at hb ⊢; omega) hab, ?_⟩
  obtain ⟨t, ht, hmem⟩ := he.exists_tree_between hA hn hh (i := 0) (k := n - 1) (by omega)
    (by omega) (he.exists_outer h h2)
  refine ⟨t, by omega, ?_⟩
  ext F
  rw [hmem, hh.mem_simplices]
  constructor
  · rintro ⟨a, b, c, -, -, -, -, -, hF⟩
    exact hF
  · intro hF
    obtain ⟨a, b, c, hab, hbc, hc, rfl⟩ := he.exists_eq_triangle hh hn hF
    exact ⟨a, b, c, Nat.zero_le a, hab, hbc, by omega, rfl, hF⟩

end SpineCalculus.Regular.IsCyclicEnum

end
