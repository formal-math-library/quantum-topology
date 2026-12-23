import Canon.CategoryTheory.Monoidal.Fusion.RankFive
import Canon.FusionRules.SmallRank

/-!
# The fusion rules of the prime modular categories of small rank

Up to the equality of their fusion rules there are twelve prime modular categories of rank two to
five. Every one of them comes from a quantum group at a root of unity.

* `Published3.primeModularFusionRules`: the list of their fusion rules.
-/

namespace Published3

/-- The fusion rules of the **prime modular categories** of rank two, three, four and five, one for
each class of such categories with the same fusion rules. A member of the list is a rank `r` with
a table `N`, and `N i j l` is the multiplicity of the label `l` in the product of the labels `i`
and `j`. The twelve rules are, in this order:

* in rank 2, the Fibonacci rules of `PSU(2)₃` and the group `ℤ/2` of `SU(2)₁`;
* in rank 3, the group `ℤ/3` of `SU(3)₁`, the Ising rules of `SU(2)₂` and those of `PSU(2)₅`;
* in rank 4, the group `ℤ/4` of `SU(4)₁`, the group `ℤ/2 × ℤ/2` of `SO(8)₁`, whose labels are added
  as binary numbers without carry, and the rules of `PSU(2)₇`;
* in rank 5, the group `ℤ/5` of `SU(5)₁` and the rules of `SU(2)₄`, `PSU(2)₉` and `PSU(3)₄`.

See more: rowell-wang-math-tqc p.42
Convention: a class of categories with the same fusion rules is recorded by these rules, and the label `0` is that of the unit object. -/
def primeModularFusionRules : List (Σ r : ℕ, Fin r → Fin r → Fin r → ℕ) :=
  [⟨2, FusionRules.fibonacci⟩,
    ⟨2, fun i j l => if l = i + j then 1 else 0⟩,
    ⟨3, fun i j l => if l = i + j then 1 else 0⟩,
    ⟨3, fun i j l => FusionTable.su2 2 i j l⟩,
    ⟨3, FusionRules.a15Half⟩,
    ⟨4, fun i j l => if l = i + j then 1 else 0⟩,
    ⟨4, fun i j l => if (l : ℕ) = (i : ℕ) ^^^ (j : ℕ) then 1 else 0⟩,
    ⟨4, FusionRules.a17Half⟩,
    ⟨5, fun i j l => FusionTable.cyclicFive i l j⟩,
    ⟨5, fun i j l => FusionTable.su2Four i l j⟩,
    ⟨5, fun i j l => FusionTable.su2NineEven i l j⟩,
    ⟨5, fun i j l => FusionTable.su3FourAdjoint i l j⟩]

end Published3
