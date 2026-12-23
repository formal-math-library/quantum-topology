import Canon.Published3.FactorizationHomology.OpenFramedManifold

/-!
# Tests for open subsets of framed manifolds

* `support_openFramedManifold`: the points are those of the open subset.
* `mem_graph_iff`: at these points the tangent vectors and their coordinates are unchanged.
* `openFramedManifold_top`, `openFramedManifold_bot`: the whole manifold and the empty manifold.
-/

namespace Published3.OpenFramedManifoldSanity

open _root_.FactorizationHomology

variable {n : ℕ} (M : FramedManifold n) (U : TopologicalSpace.Opens M.support)

/-- The points of the open part are the points of the open subset. -/
theorem support_openFramedManifold :
    (openFramedManifold M U).support = Subtype.val '' (U : Set M.support) := by
  ext y
  constructor
  · rintro ⟨u, v, h⟩
    exact h.2
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨u, v, h⟩ := y.2
    exact ⟨u, v, h, y, hy, rfl⟩

/-- At the points of the open subset the framing is that of the manifold. -/
theorem mem_graph_iff (y : M.support) (hy : y ∈ U) (u : Inf n) (v : Fin n → ℝ) :
    ((y : Inf n), u, v) ∈ (openFramedManifold M U).graph ↔ ((y : Inf n), u, v) ∈ M.graph :=
  ⟨fun h => h.1, fun h => ⟨h, y, hy, rfl⟩⟩

/-- The whole manifold. -/
theorem openFramedManifold_top : openFramedManifold M ⊤ = M :=
  FramedManifold.ext <| Set.ext fun g =>
    ⟨fun h => h.1, fun h => ⟨h, ⟨g.1, g.2.1, g.2.2, h⟩, trivial, rfl⟩⟩

/-- The empty open subset is the empty manifold. -/
theorem openFramedManifold_bot : (openFramedManifold M ⊥).support = ∅ := by
  rw [support_openFramedManifold]
  exact Set.image_empty _

end Published3.OpenFramedManifoldSanity
