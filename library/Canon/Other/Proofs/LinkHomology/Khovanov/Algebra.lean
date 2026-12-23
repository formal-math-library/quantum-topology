import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype

/-!
# The rank two Frobenius algebras of Khovanov homology

Khovanov's algebra is free of rank two on `1 = v₊` and `x = v₋`.  The deformations used in link
homology depend on two parameters `h` and `t` and are determined by `x * x = h x + t`.  The
pair `(h, t) = (0, 0)` gives Khovanov's theory and `(0, 1)` gives Lee's.

The structure constants are given on the basis, since the cube of resolutions only sees those.
-/

namespace Canon.LinkHomology

/-- The two basis elements `1 = v₊` and `x = v₋` of Khovanov's algebra. A state of a link
diagram is labelled by putting one of them on each circle.



-/
inductive KhovanovLabel where
  /-- The unit `1`, also written `v₊`. -/
  | one
  /-- The generator `x`, also written `v₋`. -/
  | x
  deriving DecidableEq

namespace KhovanovLabel

instance : Fintype KhovanovLabel := derive_fintype% KhovanovLabel

/-- The degree of a label: `1` has degree `+1` and `x` has degree `-1`.

-/
def degree : KhovanovLabel → ℤ
  | one => 1
  | _ => -1

end KhovanovLabel

variable {R : Type*} [CommRing R]

open KhovanovLabel in
/-- `frobeniusMul h t a b c` is the coefficient of the basis element `c` in the product `a * b`
of the algebra with basis `1, x`, unit `1` and `x * x = h x + t`.

With `h = t = 0` it is Khovanov's multiplication `m`, with `h = 0, t = 1` Lee's.



-/
def frobeniusMul (h t : R) : KhovanovLabel → KhovanovLabel → KhovanovLabel → R
  | one, b, c => if b = c then 1 else 0
  | x, one, c => if c = x then 1 else 0
  | x, x, one => t
  | _, _, _ => h

open KhovanovLabel in
/-- `frobeniusComul h t a b c` is the coefficient of `b ⊗ c` in the coproduct of the basis
element `a`, namely `Δ 1 = 1 ⊗ x + x ⊗ 1 - h (1 ⊗ 1)` and `Δ x = x ⊗ x + t (1 ⊗ 1)`.

With `h = t = 0` it is Khovanov's comultiplication `Δ`, with `h = 0, t = 1` Lee's.



-/
def frobeniusComul (h t : R) : KhovanovLabel → KhovanovLabel → KhovanovLabel → R
  | one, one, one => -h
  | one, one, x => 1
  | one, x, one => 1
  | one, x, x => 0
  | x, one, one => t
  | x, x, x => 1
  | _, _, _ => 0

open KhovanovLabel in
/-- The unit of the algebra on the basis: the coefficient of a label in the element `1`.

-/
def frobeniusUnit : KhovanovLabel → R
  | one => 1
  | _ => 0

open KhovanovLabel in
/-- The counit of the algebra on the basis: `ε 1 = 0` and `ε x = 1`.

-/
def frobeniusCounit : KhovanovLabel → R
  | one => 0
  | _ => 1

end Canon.LinkHomology
