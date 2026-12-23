/-
The universal invariant of bottom tangles for the quantum group over power series in `√h`.
-/
import Canon.Hadic.BottomTangleInvariant
import Canon.QuantumGroup.UhCore
import Canon.QuantumGroup.UhHopf
import Canon.QuantumGroup.UhRMatrix
import Canon.QuantumInvariant.WeightForm

/-!
# The universal invariant `J_T` of `U_√h`

The core subalgebra of Habiro and Lê lives in `U_√h`, so the universal invariant of bottom tangles
that it is compared with is the one of the ribbon Hopf algebra `U_√h`.  At the half parameter
the invariant is `QuantumGroup.UhB.universalInvariant`.

## Main definition

* `QuantumGroup.UhSqrt.universalInvariant k C hC w T n`: the universal invariant of the bottom
  tangle with `n` components drawn by the sliced word `T`, for `U_√h` along the word `w`.
-/

open PowerSeries

namespace QuantumGroup

namespace UhSqrt

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I)

/-- The universal invariant `J_T` in `U_√h^{⊗̂ n}` of the bottom tangle with `n` components drawn
by `T`: the invariant `Hadic.bottomTangleInvariant` of the ribbon Hopf algebra `U_√h`, formed
from the antipode, the universal R-matrix `R = D Θ⁻¹` along `w` and the balanced element
`K_{-2ρ}`, all at the parameter `X / 2`, where `X = √h`.

See more: habiro-le-unified-simple-lie p.46
See more: habiro-le-unified-simple-lie p.19
See more: habiro-le-unified-simple-lie p.20
See more: habiro-le-unified-simple-lie p.10
Convention: `g = u r⁻¹` is `K_{-2ρ}`; `w` is a longest reduced word, on which the value does not depend; `k` is any commutative `ℚ`-algebra and `C` of finite type; scalars are extended along `h ↦ X²`; the value is meant for `n`-component bottom tangle words. -/
noncomputable def universalInvariant (hC : C.IsFiniteType)
    (w : {w : List I // C.IsLongestWord w}) (T : List (List Diagram.Elementary)) (n : ℕ) :
    Hadic.completedPower k (UhSqrt k C) n :=
  Hadic.bottomTangleInvariant k (A := UhSqrt k C) (UhB.antipode k C (parameter k))
    (UhB.rMatrixOp k C (parameter k) hC w)
    (UhB.rootK k C (parameter k) (-C.twoRho) : UhB k C (parameter k)) T n

end UhSqrt

end QuantumGroup
