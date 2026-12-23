/-
Flow boxes at the saddles of index two of a handle order: statement.
-/
import Canon.Manifold.FlowBox
import Canon.Manifold.HandleOrder
import Canon.Manifold.Orientation

/-!
# Boxes at the saddles of index two

For a handle order the two-handles are seen as finitely many disjoint flow boxes, whose cocores
together with what flows from the handles of index at most one exhaust the complement of the
orbits from the handles of index at least three.
-/

open Filter Metric Set
open scoped Manifold ContDiff Topology

namespace Manifold

/-- Let `(f, X, φ)` be handle-ordered between `a` and `b` on an oriented smooth four-manifold, and
let every orbit into a zero of index two pass the level `a` outside the closed set `A`. Then there
are finitely many flow boxes `c i`, of pairwise disjoint open boxes, centred exactly at the zeros
of index two, continuous on `‖u‖ ≤ 1`, `‖w‖ ≤ 2`, such that each point of a side `‖u‖ = 1`,
`‖w‖ ≤ 2` flows to the level `a` outside `A`, each orbit meets at most one point of all the sides,
no orbit through a cocore point `(0, y)` with `‖y‖ < 2` comes from a zero of index at most one,
and the points that come from such zeros form, with the orbits of the cocores, the complement of
the orbits from zeros of index at least three.

Convention: the manifold is Hausdorff and compact; without compactness the claim fails as we read it, as on a four-sphere less a regular point, with the field damped there, the orbits above that point have no origin.
Catalogue: qt-thm-w-alias-ishandleorder-exists-boxes -/
theorem exists_flowBoxes_of_isHandleOrdered {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    (o : Orientation (𝓡 4) M) {f : M → ℝ} {X : ∀ x : M, TangentSpace (𝓡 4) x} {φ : ℝ → M → M}
    {a b : ℝ} (h : IsHandleOrdered f X φ a b) {A : Set M} (hA : IsClosed A)
    (hdesc : ∀ p, X p = 0 → morseIndexB (𝓡 4) f p = 2 → ∀ x, x ≠ p →
      Tendsto (fun t => φ t x) atTop (𝓝 p) → ∃ t, f (φ t x) = a ∧ φ t x ∉ A) :
    ∃ (n : ℕ) (c : Fin n → ℂ × ℂ → M),
      (∀ i, IsFlowBox φ (c i)) ∧
      (Pairwise fun i j => Disjoint (c i '' ball 0 2) (c j '' ball 0 2)) ∧
      (∀ p, X p = 0 ∧ morseIndexB (𝓡 4) f p = 2 ↔ ∃ i, c i 0 = p) ∧
      (∀ i, ContinuousOn (c i) (closedBall 0 1 ×ˢ closedBall 0 2)) ∧
      (∀ i, ∀ u w : ℂ, ‖u‖ = 1 → ‖w‖ ≤ 2 →
        ∃ t, f (φ t (c i (u, w))) = a ∧ φ t (c i (u, w)) ∉ A) ∧
      (∀ i j, ∀ p ∈ sphere (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 2,
        ∀ p' ∈ sphere (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 2,
          ∀ t, φ t (c i p) = c j p' → i = j ∧ p = p') ∧
      (∀ i, ∀ y : ℂ, ‖y‖ < 2 → ∀ t q, X q = 0 → morseIndexB (𝓡 4) f q ≤ 1 →
        ¬ Tendsto (fun s => φ s (φ t (c i (0, y)))) atBot (𝓝 q)) ∧
      {x | ∃ q, X q = 0 ∧ morseIndexB (𝓡 4) f q ≤ 1 ∧ Tendsto (fun t => φ t x) atBot (𝓝 q)} ∪
          {x | ∃ i, ∃ y : ℂ, ‖y‖ < 2 ∧ ∃ t, φ t (c i (0, y)) = x} =
        {x | ∃ q, X q = 0 ∧ 3 ≤ morseIndexB (𝓡 4) f q ∧
          Tendsto (fun t => φ t x) atBot (𝓝 q)}ᶜ :=
  sorry

end Manifold
