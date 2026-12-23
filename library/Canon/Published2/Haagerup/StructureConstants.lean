/-
Izumi's structure constants for the Haagerup subfactor.
-/
import Canon.Published2.Izumi.Family
import Mathlib.Data.ZMod.Basic

/-!
# Izumi's structure constants for the group of order three

## Main definitions

* `Published2.Haagerup.structureConstant`: the structure constants with which Izumi's formulas give
  the Haagerup subfactor.
-/

noncomputable section

open ComplexConjugate

namespace Published2.Haagerup

/-- Izumi's **structure constants** `A h k` for the group of order three, which give the Haagerup
subfactor. With `d = (3 + √13) / 2` and `τ = (1 + i √(4 d - 1)) / 2` the number `(d - 1) A h k` is
`d - 2` for `h = k = 0`, it is `τ` for `(h, k) = (1, 2)` and the conjugate of `τ` for
`(h, k) = (2, 1)`, and it is `-1` otherwise.

Original citation: Izumi, The structure of sectors associated with Longo-Rehren inclusions II.
See more: Evans and Gannon, The exoticness and realisability of twisted Haagerup-Izumi modular data,
arXiv:1006.1326, Section 4.1, proof of Theorem 5 (after Izumi, 2001)
Convention: the complex conjugate numbers are the other solution; the automorphism of the group exchanges the two. -/
def structureConstant (h k : ZMod 3) : ℂ :=
  (Izumi.dim (ZMod 3) - 1 : ℂ)⁻¹ *
    if (h, k) = (0, 0) then (Izumi.dim (ZMod 3) - 2 : ℂ)
    else if (h, k) = (1, 2) then (1 + Complex.I * √(4 * Izumi.dim (ZMod 3) - 1)) / 2
    else if (h, k) = (2, 1) then (1 - Complex.I * √(4 * Izumi.dim (ZMod 3) - 1)) / 2
    else -1

end Published2.Haagerup
