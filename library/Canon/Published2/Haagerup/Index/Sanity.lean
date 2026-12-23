/-
Tests for the index of the Haagerup subfactor.
-/
import Canon.Lemmas.LambdaLattice.PrincipalGraph
import Canon.Lemmas.SmallIndexSubfactors.StandardInvariantClass
import Canon.PrincipalGraph.Norm.Sanity
import Canon.Published2.Haagerup.Index

/-!
# Tests for the index of the Haagerup subfactor

The index is the larger root of `x² - 5 x + 3`, it lies between `4.302` and `4.303`, and its square
root is the norm of both graphs of the Haagerup pair. Every subfactor whose standard invariant has
the first of these graphs as its principal graph has this index.
-/

namespace Published2.Haagerup.IndexSanity

open PointedGraph

/-- Value. The index is greater than `4.302`. -/
theorem lt_index : 4.302 < index := by
  have : 3.604 < √13 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold index
  linarith

/-- Value. The index is less than `4.303`. -/
theorem index_lt : index < 4.303 := by
  have : √13 < 3.606 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold index
  linarith

/-- Property. The index is a root of `x² - 5 x + 3`. -/
theorem index_root : index ^ 2 - 5 * index + 3 = 0 := by
  have : √13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  unfold index
  linear_combination this / 4

/-- Characterisation. The index is the only root above `4` of `x² - 5 x + 3`. -/
theorem eq_index_iff (x : ℝ) : x = index ↔ x ^ 2 - 5 * x + 3 = 0 ∧ 4 < x := by
  refine ⟨fun h => h ▸ ⟨index_root, by linarith [lt_index]⟩, fun ⟨hx, hx4⟩ => ?_⟩
  have h : (x - index) * (x + index - 5) = 0 := by linear_combination hx - index_root
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (by linarith [lt_index]))

/-- Link. The square root of the index is the norm of both graphs of the Haagerup pair. -/
theorem graphNorm_haagerup :
    haagerup.graphNorm = ENNReal.ofReal √index ∧ haagerupDual.graphNorm = ENNReal.ofReal √index :=
  ⟨PointedGraph.graphNorm_haagerup, PointedGraph.graphNorm_haagerupDual⟩

/-- Example. A subfactor whose standard invariant has the first graph of the Haagerup pair as its
principal graph has this index. -/
theorem jonesIndex_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N M : VonNeumannAlgebra H} {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    {L : LambdaLattice 𝔄} (hL : Subfactor.IsStandardInvariant N M L.toCommutingSquareLattice)
    (hG : L.principalGraph.Isomorphic haagerup) :
    VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal index := by
  obtain ⟨e, -⟩ := id hG
  have h1 := L.graphNorm_principalGraph_of_hasFiniteDepth (Finite.of_equiv _ e.symm)
  rw [PointedGraph.Isomorphic.graphNorm_eq hG, graphNorm_haagerup.1,
    ENNReal.ofReal_eq_ofReal_iff (Real.sqrt_nonneg _) L.modulus_pos.le] at h1
  have h2 : L.toCommutingSquareLattice.modulus = L.modulus := rfl
  rw [SmallIndexSubfactors.jonesIndex_eq_modulus_sq hL, h2, ← h1,
    Real.sq_sqrt (by linarith [lt_index])]

end Published2.Haagerup.IndexSanity
