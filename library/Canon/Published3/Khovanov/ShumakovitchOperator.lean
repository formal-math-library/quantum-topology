/-
Shumakovitch's operator on the Khovanov chains of a link diagram.
-/
import Canon.Khovanov.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Shumakovitch's operator on Khovanov chains

The Khovanov chains of a diagram are free on its enhanced states, which label every circle of a
smoothing by `1` or `x`.  Shumakovitch's operator changes the label of one circle from `x` to `1`,
in all possible ways.  With coefficients in the field of two elements it commutes with the
Khovanov differential, and the operator that it induces on Khovanov homology is acyclic.

## Main definition

* `Published3.Khovanov.shumakovitchNu R D`: the operator `ν` on the chains with coefficients in `R`.
-/

namespace Published3.Khovanov

open Diagram KhovanovB

/-- **Shumakovitch's operator `ν`** on the Khovanov chains of the link diagram `D`.  It sends the
basis vector of an enhanced state `S` to the sum of the basis vectors of the enhanced states that
have the smoothings of `S` and the labels of `S` on all circles but one, which is labelled `x` in
`S` and `1` in the other.  It keeps the height and raises the degree by two.

See more: shumakovitch-torsion-khovanov-homology p.10
Convention: the plus and minus signs of the source, of degrees `-1` and `+1`, are the labels `x` (`true`) and `1` (`false`); the source takes `R = ℤ/2`, and only in characteristic two is `ν` a differential that commutes with Khovanov's; here `R` is any commutative ring. -/
noncomputable def shumakovitchNu (R : Type*) [CommRing R] (D : PD) :
    Module.End R (EnhancedState D → R) :=
  (Pi.basisFun R (EnhancedState D)).constr R fun S =>
    ∑ C with S.label C = true, Pi.single ⟨S.state, Function.update S.label C false⟩ 1

end Published3.Khovanov
