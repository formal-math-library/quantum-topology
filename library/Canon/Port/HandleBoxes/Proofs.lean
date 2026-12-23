/-
Flow boxes at the saddles of index two of a handle order: proof.
-/
import Canon.Bridge.Proofs.Morse.BoxesTransfer
import Canon.Port.HandleBoxes.Statements

/-!
# Proof that the saddles of index two of a handle order have boxes

At half speed a handle order has rate one at its zeros, and there the saddles of index two are
put in disjoint boxes whose sides are in general position; doubling the time gives the boxes.
-/

open Filter Metric Set
open scoped Manifold ContDiff Topology

namespace Manifold

section

-- The statement is elaborated with the distance of the normed field of complex numbers.
attribute [local instance 50] CommCStarAlgebra.toNormedCommRing

/-- A handle order on an oriented compact four-manifold has flow boxes at its zeros of index two,
whose cocores and the low orbits are complementary to the high orbits.

Route: half the field is gradient-like of rate one in the charts of its normal form, which gives
linear boxes with pairwise separated sides; at double time they are boxes of rate two. A compact
manifold in any universe is replaced by a homeomorphic one in the lowest. -/
theorem exists_flowBoxes_of_isHandleOrdered_proved {M : Type*} [TopologicalSpace M] [T2Space M]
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
  exists_flowBoxes_of_isHandleOrdered_anyUniverse o h hA hdesc

end

end Manifold
