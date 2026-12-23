/-
The universal enveloping algebra of the Lie algebra presented from a Cartan datum.
-/
import Mathlib.Algebra.Lie.SerreConstruction
import Mathlib.Data.Complex.Basic
import Canon.QuantumGroup.RootLatticeLusztigForm
import Canon.Algebra.Lie.UniversalEnveloping.HopfAlgebra

/-!
# The enveloping algebra of a Cartan datum

A Cartan datum `C` gives the Lie algebra `Matrix.ToLieAlgebra ℂ C.cartan` presented by the
generators and relations of Chevalley and Serre; for `C` of finite type it is the semisimple Lie
algebra of that type.

## Main definitions

* `QuantumGroup.CartanDatum.Enveloping C`: its universal enveloping algebra `U(𝔤)`, a Hopf
  algebra, with the Chevalley generators `Enveloping.e`, `.f`, `.h`.
-/

noncomputable section

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [DecidableEq I] (C : CartanDatum I)

-- The derived ring and algebra structures are those of the enveloping algebra itself, so that
-- its lemmas and its Hopf structure apply.
set_option backward.inferInstanceAs.wrap false in
/-- The universal enveloping algebra `U(𝔤)` over `ℂ` of the Lie algebra `𝔤` with the Cartan
matrix of `C`, presented by the Chevalley generators `e_i`, `f_i`, `h_i` and Serre's
relations.

See more: standard textbooks
Convention: only the semisimple case is meant, one `h_i` per simple root, a reductive group having `ReductiveDatum.envelopingAlgebra`; `𝔤` is Serre's presentation for `a_ij = α_j(h_i)`, by Serre's theorem the semisimple Lie algebra of that type when `C` is of finite type. -/
def Enveloping : Type _ :=
  UniversalEnvelopingAlgebra ℂ (Matrix.ToLieAlgebra ℂ C.cartan)
deriving Ring, Algebra ℂ

namespace Enveloping

/-- `U(𝔤)` is a Hopf algebra in which the elements of `𝔤` are primitive. -/
instance instHopfAlgebra : HopfAlgebra ℂ C.Enveloping :=
  UniversalEnvelopingAlgebra.hopfAlgebra ℂ _

/-- The image in `U(𝔤)` of a letter of Serre's presentation of `𝔤`. -/
def ofGenerator (x : CartanMatrix.Generators I) : C.Enveloping :=
  UniversalEnvelopingAlgebra.ι ℂ
    (LieSubmodule.Quotient.mk
      (N := CartanMatrix.Relations.toIdeal ℂ C.cartan) (FreeLieAlgebra.of ℂ x) :
      Matrix.ToLieAlgebra ℂ C.cartan)

/-- The Chevalley generator `e_i` in `U(𝔤)`. -/
def e (i : I) : C.Enveloping := ofGenerator C (.E i)

/-- The Chevalley generator `f_i` in `U(𝔤)`. -/
def f (i : I) : C.Enveloping := ofGenerator C (.F i)

/-- The Chevalley generator `h_i` in `U(𝔤)`. -/
def h (i : I) : C.Enveloping := ofGenerator C (.H i)

end Enveloping

end CartanDatum

end QuantumGroup

end
