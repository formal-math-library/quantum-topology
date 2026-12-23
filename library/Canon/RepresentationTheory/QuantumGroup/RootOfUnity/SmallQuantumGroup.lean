import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.Basic
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.BraidAction
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Topology.Algebra.InfiniteSum.Defs


noncomputable section

open scoped Matrix

namespace QuantumGroup.DrinfeldJimbo

variable (k : Type*) [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] (A P C : Matrix ι ι ℤ)
  {M : Type*} [AddCommGroup M] [Module (DrinfeldJimbo k A P C) M]

local notation "𝕧" => ratParam k

def lusztigBraidOperator (i : ι) (n : ℤ) (x : M) : M :=
  ∑ᶠ t : ℕ × ℕ × ℕ, if (t.1 : ℤ) - t.2.1 + t.2.2 = n then
    (algebraMap (RatFunc k) (DrinfeldJimbo k A P C) ((-1) ^ t.2.1 *
        ((𝕧 ^ (((t.1 * t.2.2 : ℕ) - t.2.1 : ℤ) * (A i i / 2)) : (RatFunc k)ˣ) : RatFunc k)) *
      (balancedDividedPower 𝕧 (A i i / 2) (F i) t.1 *
        balancedDividedPower 𝕧 (A i i / 2) (E i) t.2.1 *
        balancedDividedPower 𝕧 (A i i / 2) (F i) t.2.2)) • x
  else 0

end QuantumGroup.DrinfeldJimbo
