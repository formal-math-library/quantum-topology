/-
The right trace and the normalised trace of a planar algebra, after V. F. R. Jones,
Planar algebras I, section 1.
-/
import Canon.PlanarAlgebra.Trace

/-!
# The right trace of a planar algebra

Closing all the strings of a tangle around the right gives a closed network, and the partition
function of this closure is the right trace of the element that the tangle presents.  Divided
by the right power of the loop parameter it is a normalised trace on each level of a spherical
planar algebra.

## Main definitions

* `PlanarAlgebraB.Presentation.rightTrace`: the right trace on each level, the partition
  function of the closure around the right.
* `PlanarAlgebraB.Presentation.normalizedTrace`: the normalised trace on each level.

## Main results

* `PlanarAlgebraB.Presentation.rightTrace_toFun`: the right trace of the image of a combination
  of tangles is computed from that combination.
* `PlanarAlgebraB.Presentation.normalizedTrace_toFun`: the same for the normalised trace.
-/

universe u v w

namespace PlanarAlgebraB

variable {L : ℕ → Type u}

/-- The tangle with all its strings closed around the right, the last one innermost. -/
def TangleB.closureRight {s : Bool} : (k : ℕ) → TangleB L s k k → TangleB L s 0 0
  | 0, T => T
  | k + 1, T => closureRight k T.closeRight

/-- Closing all the strings around the right, the last one first, is the operation
`TangleB.closure`. -/
theorem TangleB.closureRight_eq_closure {s : Bool} (k : ℕ) (T : TangleB L s k k) :
    TangleB.closureRight k T = TangleB.closure k T := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih T.closeRight

variable {K : Type w} {P : ℕ → Type v}

section CommRing

variable [CommRing K] [∀ k, Ring (P k)] [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The right trace of a presentation on `P k`: the partition function of the closed network
obtained from a combination of tangles presenting the element by closing all the strings
around the right, the last one innermost.

See more: jones-planar-algebras-i p.24
Convention: stated for every presentation, with the default value zero of the partition function where the closed network presents no scalar; the value does not depend on the combination of tangles chosen to present the element. -/
noncomputable def Presentation.rightTrace (Φ : Presentation K L P incl) (k : ℕ) (x : P k) : K :=
  Φ.partitionFunction false
    (MonoidAlgebra.mapDomain (TangleB.closureRight k) (Function.surjInv (Φ.surjective k) x))

/-- The right trace of the image of a combination of tangles is computed from that combination:
the choice in `rightTrace` is harmless. -/
theorem Presentation.rightTrace_toFun (Φ : Presentation K L P incl) (k : ℕ)
    (y : MonoidAlgebra K (TangleB L false k k)) :
    Φ.rightTrace k (Φ.toFun k y) =
      Φ.partitionFunction false (MonoidAlgebra.mapDomain (TangleB.closureRight k) y) := by
  have hc : (TangleB.closureRight k : TangleB L false k k → TangleB L false 0 0) =
      TangleB.closure k := funext (TangleB.closureRight_eq_closure k)
  unfold Presentation.rightTrace
  rw [hc]
  apply Presentation.partitionFunction_false_congr
  set y' := Function.surjInv (Φ.surjective k) (Φ.toFun k y) with hy'
  have h1 : Φ.toFun k y' = Φ.toFun k y := Function.surjInv_eq (Φ.surjective k) _
  have h2 : Φ.toFun k (y' - y) = 0 := by rw [map_sub, h1, sub_self]
  have h3 := Presentation.toFun_mapDomain_closure_eq_zero Φ k _ h2
  have h4 : MonoidAlgebra.mapDomain (TangleB.closure k) y' =
      MonoidAlgebra.mapDomain (TangleB.closure k) (y' - y) +
        MonoidAlgebra.mapDomain (TangleB.closure k) y := by
    rw [← MonoidAlgebra.mapDomain_add, sub_add_cancel]
  rw [h4, map_add, h3, zero_add]

end CommRing

section Field

variable [Field K] [∀ k, Ring (P k)] [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The normalised trace of a presentation on `P k`: the right trace divided by the `k`-th power
of the loop parameter.

See more: jones-planar-algebras-i p.24
Convention: a zero loop parameter, which no planar algebra has, is given the inverse zero; the right trace and the loop with unshaded outer region are used, the left ones agreeing on spherical planar algebras. -/
noncomputable def Presentation.normalizedTrace (Φ : Presentation K L P incl) (k : ℕ) (x : P k) :
    K :=
  (Φ.loopParameter false)⁻¹ ^ k * Φ.rightTrace k x

/-- The normalised trace of the image of a combination of tangles is computed from that
combination. -/
theorem Presentation.normalizedTrace_toFun (Φ : Presentation K L P incl) (k : ℕ)
    (y : MonoidAlgebra K (TangleB L false k k)) :
    Φ.normalizedTrace k (Φ.toFun k y) = (Φ.loopParameter false)⁻¹ ^ k *
      Φ.partitionFunction false (MonoidAlgebra.mapDomain (TangleB.closureRight k) y) := by
  unfold Presentation.normalizedTrace
  rw [Presentation.rightTrace_toFun]

end Field

end PlanarAlgebraB
