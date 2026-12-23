import Canon.Anyon.MeasurementOnly.Teleportation
import Canon.Lemmas.TensorCat.Measurement.Protocol

/-!
# The exchange of two anyons by measurements

In measurement-only topological quantum computation the anyons never move. Two anyons of charge
`a` are exchanged by means of an auxiliary pair of anyons of charges `ā` and `a`, created from the
vacuum: three pairs of the four anyons are forced, one after the other, into the vacuum.

## Main definitions

* `Published.Anyon.exchangeProtocol C`: the three forced measurements, for the exchange and for its
  inverse.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat Measurement
open _root_.Anyon (AdaptiveProtocol forcedMeasurement)

namespace Published.Anyon

/-- **The exchange of two anyons by forced measurements.** Four anyons `1`, `2`, `3`, `4` of charges
`a`, `ā`, `a`, `a` stand in a row, with the inner two in the vacuum. The braiding `R` of the outer
two, at `true`, is the product of the forced measurements `12 ← 23`, `24 ← 12` and `23 ← 24`, in
this order of time, and its inverse, at `false`, that of `24 ← 23`, `12 ← 24` and `23 ← 12`. Here
`s ← t` stands for the forced measurement of the pair `s` when the pair `t` is in the vacuum: the
two pairs are measured in turn, `s` first, until `s` is in the vacuum, too.

Convention: the anyons `1`, `2`, `3`, `4` of the source have the numbers `0`, `1`, `2`, `3`.

See more: bfn-measurement-only-topological p.6 -/
noncomputable def exchangeProtocol (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [IsFusion ℂ C] (ε : Bool) :
    AdaptiveProtocol (Fin 4 × Fin 4) (SimpleClass C) :=
  let force (s t : Fin 4 × Fin 4) (h : List (SimpleClass C)) : Option (Fin 4 × Fin 4) :=
    ((forcedMeasurement C).next h).map fun b => if b then s else t
  ⟨if ε then seq (force (0, 1) (1, 2)) (seq (force (1, 3) (0, 1)) (force (1, 2) (1, 3)))
    else seq (force (1, 3) (1, 2)) (seq (force (0, 1) (1, 3)) (force (1, 2) (0, 1)))⟩

end Published.Anyon
