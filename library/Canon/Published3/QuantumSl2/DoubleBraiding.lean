/-
The double braiding of two weight modules of quantum `sl₂`.
-/
import Canon.QuantumSl2.RMatrix

/-!
# The double braiding

The braiding `c_{X,Y} : X ⊗ Y → Y ⊗ X` of two modules of a quasitriangular Hopf algebra is the
action of the universal R-matrix followed by the flip.  Going on with `c_{Y,X}` gives an
endomorphism of `X ⊗ Y`, the double braiding or monodromy, which measures how far the braiding is
from being symmetric.  It is the action of `R₂₁ R`.  This file gives its matrix for two weight
modules of quantum `sl₂`.

## Main definitions

* `Published3.QuantumSl2.doubleBraiding X Y`: the matrix of `R₂₁ R` on `X ⊗ Y`.
-/

namespace Published3.QuantumSl2

open _root_.QuantumSl2 _root_.QuantumSl2.WeightModuleB

universe u

variable {k : Type u} [Field k] {s : kˣ}

/-- The double braiding, or monodromy, of two weight modules `X` and `Y` of quantum `sl₂` at
`q = s ^ 2`: the matrix of `R₂₁ R` on `X ⊗ Y` in the product of the two weight bases.  First the
R-matrix of `X` and `Y` acts, then that of `Y` and `X`, with its two tensor factors exchanged.
It is the composite of the two braidings `X ⊗ Y → Y ⊗ X → X ⊗ Y`.

See more: jordan-quantum-d-modules p.12
See more: habiro-bottom-tangles p.42
Convention: the column of a basis vector is its image; `R` is `QuantumSl2.WeightModuleB.rMatrix`, so that a vector `v ⊗ w` with `E v = 0` and `E w = 0` is multiplied by `s` to twice the product of the weights. -/
def doubleBraiding (X Y : WeightModuleB (s ^ 2)) : Matrix (X.ι × Y.ι) (X.ι × Y.ι) k :=
  (rMatrix Y X).submatrix Prod.swap Prod.swap * rMatrix X Y

end Published3.QuantumSl2
