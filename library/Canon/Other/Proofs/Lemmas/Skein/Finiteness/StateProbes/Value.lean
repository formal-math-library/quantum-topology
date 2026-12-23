import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ProbeMatrix
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StateProbes.Bands

/-!
# The value of two states with a polynomial in loops on every edge

Two states drawn over boxes at the edges, with a polynomial in loops in every box, reduce to split
tangles in all boxes. When these close up to trivial circles and weigh the inverse Gram matrices,
the value is the entry of the probe matrix, times the polynomial at the loop value for each edge.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space)
open TL (GraphState rowSize probeCycles probeMatrix gramMatrix)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M} {K : Type*} [Field K]
  {A : Kˣ}

open Classical in
/-- Links that hold the rows of two states with loops in disjoint boxes combine to the entry of
the probe matrix times the empty link, when the reductions of the rows weigh the inverse Gram
matrices and the links holding split tangles are worth their circles and cycles. -/
theorem exists_sum_eq_probeMatrix {V Ed : Type} [Fintype Ed] {endPoint : Ed × Bool → V}
    {deg : V → ℕ} {ports : ∀ v, Fin (deg v) ≃ {p : Ed × Bool // endPoint p = v}} {N : ℕ}
    (s t : GraphState endPoint ports N) {φ : Ed → Space → M}
    (hφ : ∀ e, IsPositiveEmbedding o (φ e))
    (hd : Pairwise fun e e' => Disjoint (φ e '' modelBox) (φ e' '' modelBox))
    {x : ∀ e, Fin (rowSize s t e) → ℝ} {δ : K} (q : K[X]) {τ : Ed → ℕ → Finset ℝ}
    (hτ : ∀ e, ∀ j ≤ q.natDegree, (τ e j).card = j ∧ ∀ u ∈ τ e j, |u| < 3 / 4)
    {C : Set (TangentBundle I M)} {L : (Ed → Fin (q.natDegree + 1)) → FramedLink I M}
    (hL : ∀ j, HoldsInBoxes φ C (fun e => loopedRow (x e) (τ e (j e))) (L j))
    (hred : ∀ e, ∃ (ι : Type) (_ : Fintype ι) (coef : ι → K) (T : ι → SplitTangle (x e)),
      Reduces o A (x e) q coef T)
    (hweight : SkeinModule.mk o K A (FramedLink.emptyLink I M) ≠ 0 →
      ∀ (e : Ed) (ι : Type) [Fintype ι] (coef : ι → K) (T : ι → SplitTangle (x e)),
      Reduces o A (x e) q coef T → ∀ D D',
      (∑ i, if (T i).lowerMatching = D ∧ (T i).upperMatching = D' then
        coef i * δ ^ (T i).circles else 0) = q.eval δ * (gramMatrix δ (rowSize s t e))⁻¹ D D')
    (hvalue : ∀ (T : ∀ e, SplitTangle (x e)) (L' : FramedLink I M),
      HoldsInBoxes φ C (fun e => (T e).framedPoints) L' → SkeinModule.mk o K A L' =
        δ ^ ((∑ e, (T e).circles) +
          probeCycles s t (fun e => (T e).lowerMatching) (fun e => (T e).upperMatching)) •
          SkeinModule.mk o K A (FramedLink.emptyLink I M)) :
    ∑ j, (∏ e, q.coeff (j e)) • SkeinModule.mk o K A (L j) =
      (q.eval δ ^ Fintype.card Ed * probeMatrix endPoint ports N δ s t) •
        SkeinModule.mk o K A (FramedLink.emptyLink I M) := by
  choose κ _ coef T hT using hred
  obtain ⟨L', hL', hsum⟩ := exists_sum_reduce q hφ hd hT hτ hL
  rw [hsum, Finset.sum_congr rfl fun i _ => by rw [hvalue _ _ (hL' i), ← mul_smul],
    ← Finset.sum_smul]
  rcases eq_or_ne (SkeinModule.mk o K A (FramedLink.emptyLink I M)) 0 with h0 | h0
  · rw [h0, smul_zero, smul_zero]
  · congr 1
    exact TL.sum_prod_eq_probeMatrix s t coef (fun e i => (T e i).circles)
      (fun e i => (T e i).lowerMatching) (fun e i => (T e i).upperMatching) _
      fun e D D' => hweight h0 e _ _ _ (hT e) D D'

end Canon.Skein.Encircling

end
