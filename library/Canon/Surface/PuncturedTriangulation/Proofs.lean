/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.PuncturedTriangulationCount
import Canon.Surface.PuncturedTriangulation.Statements

/-!
# The number of arcs of an ideal triangulation: proof

* `Surface.PuncturedIdealTriangulation.card_edges_proved`.
-/

namespace Surface.PuncturedIdealTriangulation

variable {Sbar : Type*} [TopologicalSpace Sbar] {F E : Type*} {g n : ℕ}

/-- **The number of arcs of an ideal triangulation.**

Route: the Euler characteristic count of
`Surface.PuncturedIdealTriangulation.card_edges_add_six`, where every edge has two sides and the
vertices are the punctures. -/
theorem card_edges_proved (hS : IsOfType Sbar g 0 0) (hn : 1 ≤ n)
    (hχ : 2 - 2 * (g : ℤ) - (n : ℤ) < 0) (v : Fin n → Sbar) (hv : Function.Injective v)
    (T : PuncturedIdealTriangulation Sbar (Set.range v) F E) :
    Finite E ∧ (Nat.card E : ℤ) = 6 * (g : ℤ) - 6 + 3 * (n : ℤ) ∧
      Nonempty ((E → {x : ℝ // 0 < x}) ≃
        (Fin (6 * g + 3 * n - 6) → {x : ℝ // 0 < x})) := by
  have hcard := T.card_edges_add_six hS hv
  have hfin : Finite E := by
    have := T.finite_faces
    exact Finite.of_surjective (fun q : F × Fin 3 => T.side q.1 q.2) fun e => by
      obtain ⟨f, k, h⟩ := T.side_surjective e
      exact ⟨(f, k), h⟩
  refine ⟨hfin, by omega, ⟨Equiv.arrowCongr ?_ (Equiv.refl _)⟩⟩
  exact (Finite.equivFin E).trans (finCongr (by omega))

end Surface.PuncturedIdealTriangulation
