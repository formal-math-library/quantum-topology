/-
Tests for the index of the extended Haagerup subfactor.
-/
import Canon.Lemmas.LambdaLattice.PrincipalGraph
import Canon.Lemmas.SmallIndexSubfactors.StandardInvariantClass
import Canon.PrincipalGraph.IndexBelowFive.Sanity
import Canon.Published2.ExtendedHaagerup.Index

/-!
# Tests for the index of the extended Haagerup subfactor

The index is the only root above `4` of `x³ - 8 x² + 17 x - 5`, it lies between `4.3772` and
`4.3773`, and its square root is the norm of both graphs of the extended Haagerup pair.  Every
subfactor whose standard invariant has the first of these graphs as its principal graph has this
index.
-/

namespace Published2.ExtendedHaagerup.IndexSanity

open PointedGraph

/-- Property. The index is a root of `x³ - 8 x² + 17 x - 5`. -/
theorem index_root : index ^ 3 - 8 * index ^ 2 + 17 * index - 5 = 0 :=
  IndexBelowFiveSanity.extendedHaagerupIndex_spec.1

/-- Value. The index is greater than `4.3772`. -/
theorem lt_index : 4.3772 < index := by
  have h := index_root
  have h4 : 4 < index := IndexBelowFiveSanity.extendedHaagerupIndex_spec.2.1
  by_contra h'
  nlinarith [mul_nonneg (sub_nonneg.2 h4.le) (sub_nonneg.2 (not_lt.1 h'))]

/-- Value. The index is less than `4.3773`. -/
theorem index_lt : index < 4.3773 := by
  have h := index_root
  have h5 : index < 5 := IndexBelowFiveSanity.extendedHaagerupIndex_spec.2.2
  by_contra h'
  nlinarith [mul_nonneg (sub_nonneg.2 h5.le) (sub_nonneg.2 (not_lt.1 h'))]

/-- Characterisation. The index is the only root above `4` of `x³ - 8 x² + 17 x - 5`. -/
theorem eq_index_iff (x : ℝ) : x = index ↔ x ^ 3 - 8 * x ^ 2 + 17 * x - 5 = 0 ∧ 4 < x := by
  have h4 : 4 < index := IndexBelowFiveSanity.extendedHaagerupIndex_spec.2.1
  refine ⟨fun h => h ▸ ⟨index_root, h4⟩, fun ⟨hx, hx4⟩ => ?_⟩
  have h : (x - index) * (x ^ 2 + x * index + index ^ 2 - 8 * (x + index) + 17) = 0 := by
    linear_combination hx - index_root
  refine sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right ?_)
  nlinarith [mul_pos (sub_pos.2 hx4) (sub_pos.2 h4)]

/-- Link. The square root of the index is the norm of the first graph of the extended Haagerup
pair. -/
theorem graphNorm_extendedHaagerup : extendedHaagerup.graphNorm = ENNReal.ofReal √index := by
  have h4 : 4 < index := IndexBelowFiveSanity.extendedHaagerupIndex_spec.2.1
  have hs : √index ^ 2 = index := Real.sq_sqrt (by linarith)
  exact (IndexBelowFiveSanity.graphNorm_extendedHaagerup_of_root (Real.sqrt_nonneg _)
    (by rw [hs]; exact index_root) (by rw [hs]; exact h4)).1

/-- Link. The square root of the index is the norm of the second graph of the extended Haagerup
pair. -/
theorem graphNorm_extendedHaagerupDual :
    extendedHaagerupDual.graphNorm = ENNReal.ofReal √index := by
  have h4 : 4 < index := IndexBelowFiveSanity.extendedHaagerupIndex_spec.2.1
  have hs : √index ^ 2 = index := Real.sq_sqrt (by linarith)
  exact (IndexBelowFiveSanity.graphNorm_extendedHaagerup_of_root (Real.sqrt_nonneg _)
    (by rw [hs]; exact index_root) (by rw [hs]; exact h4)).2

/-- Example. A subfactor whose standard invariant has the first graph of the extended Haagerup
pair as its principal graph has this index. -/
theorem jonesIndex_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N M : VonNeumannAlgebra H} {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    {L : LambdaLattice 𝔄} (hL : Subfactor.IsStandardInvariant N M L.toCommutingSquareLattice)
    (hG : L.principalGraph.Isomorphic extendedHaagerup) :
    VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal index := by
  obtain ⟨e, -⟩ := id hG
  have h1 := L.graphNorm_principalGraph_of_hasFiniteDepth (Finite.of_equiv _ e.symm)
  rw [PointedGraph.Isomorphic.graphNorm_eq hG, graphNorm_extendedHaagerup,
    ENNReal.ofReal_eq_ofReal_iff (Real.sqrt_nonneg _) L.modulus_pos.le] at h1
  have h2 : L.toCommutingSquareLattice.modulus = L.modulus := rfl
  rw [SmallIndexSubfactors.jonesIndex_eq_modulus_sq hL, h2, ← h1,
    Real.sq_sqrt (by linarith [lt_index])]

/-- Non-example. The Haagerup subfactor has a smaller index. -/
theorem haagerup_lt_index : (5 + √13) / 2 < index := by
  have h := lt_index
  have : √13 < 3.7 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith

end Published2.ExtendedHaagerup.IndexSanity
