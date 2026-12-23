/-
Ideal triangulations without loop edges of marked surfaces exist.
-/
import Canon.Lemmas.Surface.IdealTriangulationExistence
import Canon.Port.IdealTriangulationExistence.Statements

/-!
# Existence of ideal triangulations, proof

Each component is triangulated with some more marked points, the triangles are closed up at
the marked points, and their barycentric subdivision has no loop edge.
-/

open scoped Manifold ContDiff

namespace Surface

/-- After finitely many marked points are added, a marked surface has an ideal triangulation in
which every edge has two different endpoints.

Route: the triangulation of each component comes from the bordered case or, without boundary,
from the classification of closed surfaces; the triangles are closed up at the marked points,
and subdividing each triangle into six at its centre and the middles of its sides makes the two
ends of every side differ. -/
theorem exists_idealTriangulation_without_loops_proved {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) :
    ∃ V : Finset S, M ⊆ V ∧
      ∃ (F E : Type) (T : IdealTriangulation ↥(↑V : Set S)ᶜ F E),
        ∀ e : E, ∃ a b : S, a ≠ b ∧ closure (Subtype.val '' T.edgeSet e) ∩ ↑V = {a, b} := by
  obtain ⟨P, hMP, F, E, ⟨T₀⟩⟩ := exists_puncturedIdealTriangulation_superset o M.finite_toSet
  obtain ⟨V, T', hPV, hne⟩ := T₀.exists_distinct_ends
  obtain ⟨V, rfl⟩ := T'.finite_punctures.exists_finset_coe
  refine ⟨V, fun x hx => Finset.mem_coe.1 (hPV (hMP (Finset.mem_coe.2 hx))), _, _,
    T'.toIdealTriangulation, fun e => ?_⟩
  obtain ⟨q, l, rfl⟩ := T'.side_surjective e
  exact ⟨_, _, hne q l, T'.closure_edgeSet_inter q l⟩

end Surface
