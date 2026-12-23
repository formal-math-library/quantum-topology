import Canon.QuantumGroup.UnrolledSimple

/-!
# The standard simple modules of the quantum group of `sl(2)` at a root of unity

Blanchet, Costantino, Geer and Patureau-Mirand call standard simple modules the simple weight
modules `S_0, …, S_(r-1)` of the unrolled quantum group of `sl(2)` at `q = exp (π i / r)`: the
module `S_i` has highest weight `i` and dimension `i + 1`. They are the modules that enter the
Reshetikhin–Turaev invariants.

## Main definitions

* `QuantumGroup.UnrolledSl2.standardSimple r i`: the standard simple module `S_i` at level `r`,
  an object of the category `WeightModuleB r` of finite-dimensional weight modules.
-/

namespace QuantumGroup

namespace UnrolledSl2

/-- The *standard simple module* `S_i` at level `r`, for an integer `i` with `0 ≤ i ≤ r - 1`:
the simple module of highest weight `i` and dimension `i + 1` in the category of
finite-dimensional weight modules of the unrolled quantum group of `sl(2)` at
`q = exp (π i / r)`. It is the module `standardModule r i`, which has a basis `v_0, …, v_i` of
weight vectors with `H v_j = (i - 2 j) v_j`, `E v_0 = 0`, `F v_j = v_(j+1)` and `F v_i = 0`; its
degree in the grading of the category by `ℂ / 2 ℤ` is the class of `i`.

See more: bcgp-non-semisimple-tqft p.6
See more: bcgp-non-semisimple-tqft p.6
Convention: the index is an element of `Fin r`, so that there is no module for `r = 0`; for `r = 1`, outside the source's range `r ≥ 2`, the only module is the trivial module `S_0`. -/
noncomputable def standardSimple (r : ℕ) (i : Fin r) : WeightModuleB r :=
  ⟨highestWeightRep r (Nat.succ i) (i : ℕ) (hwCoeff_natCast_succ r i),
    isWeightModule_highestWeightRep _ i.2⟩

end UnrolledSl2

end QuantumGroup
