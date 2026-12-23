/-
Integral and weakly integral fusion rings.
-/
import Canon.RingTheory.FrobeniusPerronDim

/-!
# Integral and weakly integral fusion rings

* `Published3.IsWeaklyIntegralFusionRing b`: the Frobenius–Perron dimension of the fusion ring with
  basis `b` is an integer.
* `Published3.IsIntegralFusionRing b`: the Frobenius–Perron dimension of every element is one.
-/

namespace Published3

open Module

variable {ι A : Type*} [Ring A]

/-- A fusion ring `A` with basis `b` is **weakly integral** when its Frobenius–Perron dimension, the
sum of the squares of the dimensions of the basis elements, is an integer.

See more: egno-tensor-categories p.76 -/
def IsWeaklyIntegralFusionRing (b : Basis ι ℤ A) : Prop :=
  IsFusionRing b ∧ ∃ n : ℤ, ZPlusRingB.FPdimRing b = n

/-- A fusion ring `A` with basis `b` is **integral** when the Frobenius–Perron dimension of every
element of `A` is an integer.

See more: egno-tensor-categories p.76 -/
def IsIntegralFusionRing (b : Basis ι ℤ A) : Prop :=
  IsFusionRing b ∧ ∀ x : A, ∃ n : ℤ, ZPlusRingB.FPdim b x = n

end Published3
