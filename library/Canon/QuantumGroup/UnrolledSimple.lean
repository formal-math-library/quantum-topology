/-
The simple weight modules of the unrolled quantum group of `sl(2)` at a root of unity.
-/
import Canon.QuantumGroup.UnrolledHighestWeight

/-!
# Simple weight modules of `U_q^H sl(2)` at `q = exp (π i / r)`

The named families of weight modules of the unrolled quantum group at level `r`, as objects of
the category `WeightModuleB r`. Each is a highest weight module, given by explicit matrices in a
basis `v_0, v_1, …` of weight vectors (`highestWeightRep`).

## Main definitions

* `QuantumGroup.UnrolledSl2.typicalModule r α`: the module `V_α` of dimension `r` and highest
  weight `α + r - 1`; it is simple exactly when `α` is not an integer or is a multiple of `r`.
* `QuantumGroup.UnrolledSl2.standardModule r i`: the simple module `S_i` of dimension `i + 1`
  and highest weight `i`, for `i < r`.
* `QuantumGroup.UnrolledSl2.oneDimModule r k`: the one-dimensional module on which `E` and `F`
  act by zero and `H` by `k r`.
* `QuantumGroup.UnrolledSl2.sigmaModule r k`: the module `σ ^ k`, on which `H` acts by `2 k r'`
  with `r' = r` for odd `r` and `r' = r / 2` for even `r`.
-/

namespace QuantumGroup

namespace UnrolledSl2

/-- The module `V_α` of the unrolled quantum group at level `r`: the highest weight module of
dimension `r` and highest weight `α + r - 1`. It has a basis `v_0, …, v_(r-1)` with
`H v_j = (α + r - 1 - 2 j) v_j`, `K v_j = q ^ (α + r - 1 - 2 j) v_j`, `F v_j = v_(j+1)`,
`F v_(r-1) = 0` and `E v_j = ({j}{α + r - j} / {1}²) v_(j-1)`, where `{α + r - j} = {j - α}`.
For `α` in `(ℂ ∖ ℤ) ∪ r ℤ` this is the simple (typical) module `V_α` of the sources.

See more: bcgp-non-semisimple-tqft p.7
See more: costantino-geer-patureau-surgery-non-semisimple p.38
Convention: the same matrices are kept outside the sources' range (`r ≥ 2`, `α ∈ (ℂ ∖ ℤ) ∪ r ℤ`): for `α ∈ ℤ ∖ r ℤ` they give a non-simple module; for `r = 1` the module is one-dimensional, of weight `α`, and `E`, `F` act by zero; for `r = 0` the module is zero. -/
noncomputable abbrev typicalModule (r : ℕ) (α : ℂ) : WeightModuleB r :=
  ⟨highestWeightRep r r (α + r - 1) (hwCoeff_cast_self r _),
    isWeightModule_highestWeightRep _ le_rfl⟩

/-- The simple module `S_i` of the unrolled quantum group at level `r`, for `i < r`: the highest
weight module of dimension `i + 1` and highest weight `i`. It has a basis `v_0, …, v_i` with
`H v_j = (i - 2 j) v_j`, `K v_j = q ^ (i - 2 j) v_j`, `F v_j = v_(j+1)`, `F v_i = 0` and
`E v_j = ({j}{i + 1 - j} / {1}²) v_(j-1)`.

See more: bcgp-non-semisimple-tqft p.6
Convention: the same formulas are kept for every `r ≥ 1`, also outside the source's range (`r ≥ 2`, odd or twice an odd number), that is for `r = 1`, where the only module is the trivial module `S_0`, and for `r` divisible by `4`; for `r = 0` there is no index `i`. -/
noncomputable abbrev standardModule (r : ℕ) (i : Fin r) : WeightModuleB r :=
  ⟨highestWeightRep r (Nat.succ i) (i : ℕ) (hwCoeff_natCast_succ r i),
    isWeightModule_highestWeightRep _ i.2⟩

/-- The one-dimensional module `ℂ^H_(k r)` of the unrolled quantum group at level `r ≥ 1`, for
an integer `k`: `E` and `F` act by zero, `H` acts by `k r` and `K` by `q ^ (k r) = (-1) ^ k`.

See more: bcgp-non-semisimple-tqft p.6
Convention: the same formula is kept for every `r ≥ 1`, also for `r = 1` and for `r` divisible by `4`, outside the source's range (`r ≥ 2`, odd or twice an odd number); for `r = 0` no module is defined. -/
noncomputable abbrev oneDimModule (r : ℕ) [NeZero r] (k : ℤ) : WeightModuleB r :=
  ⟨highestWeightRep r 1 (k * r) (hwCoeff_intCast_mul_one (NeZero.ne r) k),
    isWeightModule_highestWeightRep _ (NeZero.one_le)⟩

/-- The module `σ ^ k` of the unrolled quantum group at level `r ≥ 1`, for an integer `k`: the
one-dimensional module on which `H` acts by `2 k r'`, where `r' = r` when `r` is odd and
`r' = r / 2` when `r` is even; so `H` acts by `2 k r` and `K` by `1` for odd `r`, and `H` acts by
`k r` and `K` by `(-1) ^ k` for even `r`.

See more: bcgp-non-semisimple-tqft p.7
Convention: for `r = 1` and for `r` divisible by `4`, outside the source's range (`r ≥ 2`, odd or twice an odd number), the same formula is kept: `H` acts by `2 k r` for odd `r` and by `k r` for even `r`; for `r = 0` no module is defined. -/
noncomputable abbrev sigmaModule (r : ℕ) [NeZero r] (k : ℤ) : WeightModuleB r :=
  oneDimModule r (if Even r then k else 2 * k)

end UnrolledSl2

end QuantumGroup
