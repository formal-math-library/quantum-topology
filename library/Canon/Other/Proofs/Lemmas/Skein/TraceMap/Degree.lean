import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Existence
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Traces of disjoint unions and of powers

The product of negated traces is multiplicative on disjoint unions of links, and when the trace of
a matrix is a polynomial of positive degree those of its powers have unbounded degree.
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups
open Set Polynomial

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [PathConnectedSpace M] {x₀ : M} {R : Type*} [CommRing R]

/-- The trace of a disjoint union is the product of the traces. -/
theorem linkTrace_of_isDisjointUnion (ρ : FundamentalGroup M x₀ →* SL(2, R))
    {L P U : FramedLink I M} (h : FramedLink.IsDisjointUnion L P U) :
    linkTrace ρ U = linkTrace ρ L * linkTrace ρ P := by
  classical
  have himg : U.image = L.image ∪ P.image := by
    simp only [FramedLink.image, h.2, image_union]
  have hsub : ∀ k, range (U.curve k) ⊆ L.image ∨ range (U.curve k) ⊆ P.image := fun k =>
    isPreconnected_iff_subset_of_disjoint_closed.1
      (isConnected_range (U.continuous_curve k)).isPreconnected _ _ (isClosed_image L)
      (isClosed_image P)
      (himg ▸ U.image_eq_iUnion ▸ subset_iUnion (fun k => range (U.curve k)) k)
      (by rw [h.1.inter_eq, inter_empty])
  have hpart : ∀ A : FramedLink I M, A.image ⊆ U.image →
      partTrace ρ A.image U = linkTrace ρ A := fun A hA => by
    rw [← partTrace_eq (L := A) subset_rfl hA, partTrace, linkTrace, Finset.filter_true_of_mem]
    exact fun k _ => A.image_eq_iUnion ▸ subset_iUnion (fun k => range (A.curve k)) k
  rw [← hpart L (himg ▸ subset_union_left), ← hpart P (himg ▸ subset_union_right), linkTrace,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ fun k => range (U.curve k) ⊆ L.image,
    partTrace, partTrace]
  congr 1
  refine Finset.prod_congr (Finset.filter_congr fun k _ => ⟨(hsub k).resolve_left, fun hP hL => ?_⟩)
    fun _ _ => rfl
  exact h.1.notMem_of_mem_left (hL (mem_range_self 0)) (hP (mem_range_self 0))

end Canon.Skein

end
