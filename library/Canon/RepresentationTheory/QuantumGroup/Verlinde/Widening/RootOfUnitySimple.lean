import Canon.RepresentationTheory.QuantumGroup.Verlinde
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.NormNum

namespace QuantumGroup.RootOfUnitySimpleWidening

/-- The trace of `g` on the block `block q b d` is `q^b + q^{b+1} + ⋯ + q^{b+d-1}`.

Catalogue: rt-def-simple-objects-v-c-q-root-unity. -/
theorem trace_block_g {k : Type} [Field k] (q : kˣ) (b : ℤ) (d : ℕ) :
    LinearMap.trace k (HqRep.block q b d).V (HqRep.block q b d).g =
      ∑ i ∈ Finset.range d, (q : k) ^ (b + (i : ℤ)) := by
  refine (LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin d)) (HqRep.block q b d).g).trans ?_
  rw [Matrix.trace, ← Fin.sum_univ_eq_sum_range (fun i => (q : k) ^ (b + (i : ℤ))) d]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply]
  refine (LinearMap.toMatrix_apply (Pi.basisFun k (Fin d)) (Pi.basisFun k (Fin d))
    (HqRep.block q b d).g i i).trans ?_
  refine (Pi.basisFun_repr k (Fin d) _ i).trans ?_
  exact (show (q : k) ^ (b + ((i : ℕ) : ℤ)) * Pi.basisFun k (Fin d) i i = _ by
    rw [Pi.basisFun_apply, Pi.single_eq_same, mul_one])

/-- `q = -1 ∈ ℚˣ`, a primitive square root of unity.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered (the order
`2` of the instance, which the print excludes).
Catalogue: rt-def-simple-objects-v-c-q-root-unity. -/
def qNegOne : ℚˣ := -1

/-- `q = -1` is a primitive `2`-nd root of unity in `ℚ`: the order of the instance is `n = 2`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered.
Catalogue: rt-def-simple-objects-v-c-q-root-unity. -/
theorem isPrimitiveRoot_qNegOne : IsPrimitiveRoot (qNegOne : ℚ) 2 := by
  have h : (qNegOne : ℚ) = -1 := by simp [qNegOne]
  rw [h]
  exact IsPrimitiveRoot.neg_one 0 (by norm_num)

/-- The object `V(1, 3)` of the family at `n = 2`, `q = -1` over `ℚ`: the block of size `3` with
`g`-exponents `-1, 0, 1` (top exponent `m = 1`); `2 ∤ 3`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered.
Catalogue: rt-def-simple-objects-v-c-q-root-unity. -/
def vOneThree : HqRep ℚ qNegOne :=
  HqRep.rootOfUnitySimple qNegOne 2 ⟨(⟨1, by norm_num⟩, 3), by decide⟩

/-- Evaluation at the named instance: `V(1, 3)` at `n = 2`, `q = -1` is three-dimensional and
`tr(g) = q^{-1} + q^0 + q^1 = -1`, nonzero.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered.
Catalogue: rt-def-simple-objects-v-c-q-root-unity. -/
theorem vOneThree_finrank_trace :
    Module.finrank ℚ vOneThree.V = 3 ∧ LinearMap.trace ℚ _ vOneThree.g = -1 := by
  refine ⟨Module.finrank_fin_fun ℚ, ?_⟩
  rw [vOneThree, HqRep.rootOfUnitySimple, trace_block_g]
  simp [qNegOne, Finset.sum_range_succ]

/-- The assumption that the source makes and this instance drops: the order `n = 2` is not an
odd number `≥ 3`.
See more: Etingof–Ostrik, On semisimplification of tensor categories, §5.2, unnumbered (`n ≥ 3`
odd).
Catalogue: rt-def-simple-objects-v-c-q-root-unity. -/
theorem not_odd_ge_three_two : ¬ (3 ≤ (2 : ℕ) ∧ Odd (2 : ℕ)) := by
  decide

end QuantumGroup.RootOfUnitySimpleWidening
