/-
The quantum coordinate ring `O_q(SL(2))` over a ring with a unit `A`, at `q = A²`.
-/
import Canon.QuantumGroup.OqSL2

/-!
# The quantum coordinate ring `O_q(SL(2))` at `q = A²`

The stated skein algebras of surfaces are defined over a commutative ring `R` with a unit `A`,
and the stated skein algebra of the bigon is the quantum coordinate ring of `SL(2)` whose
parameter is the square of `A`.  This file names that algebra by its datum `A`.

## Main definitions

* `QuantumGroup.OqSL2OfSqrt R A`: the quantum coordinate ring `O_q(SL(2))` over `R` with
  `q = A ^ 2`, a Hopf algebra over `R` with four generators `QuantumGroup.OqSL2OfSqrt.a`, `.b`,
  `.c` and `.d`.
-/

namespace QuantumGroup

/-- The quantum coordinate ring `O_q(SL(2))` over a commutative ring `R` with a unit `A`, where
`q = A ^ 2`: the `R`-algebra on four generators `a`, `b`, `c`, `d` with the seven relations
`a b = q⁻¹ b a`, `a c = q⁻¹ c a`, `d b = q b d`, `d c = q c d`, `a d = 1 + q⁻¹ b c`,
`d a = 1 + q b c` and `b c = c b`.  It is the algebra `QuantumGroup.OqSL2 R (A ^ 2)`, with its
structure of a Hopf algebra; its generators are `QuantumGroup.OqSL2OfSqrt.a`, `.b`, `.c` and
`.d`.

See more: karuo-korinman-semi-weight p.39
See more: costantino-le-stated-skein p.24
See more: karuo-korinman-semi-weight p.39
See more: costantino-le-stated-skein p.24
Convention: the datum is the unit `A`, and `q` stands for `A ^ 2`; the parameter of `QuantumGroup.OqSL2` is the scalar in `b a = q a b`, which is the relation `a b = q⁻¹ b a`. -/
def OqSL2OfSqrt (R : Type*) [CommRing R] (A : Rˣ) : Type _ :=
  OqSL2 R (A ^ 2)

namespace OqSL2OfSqrt

variable {R : Type*} [CommRing R] {A : Rˣ}

instance instRing : Ring (OqSL2OfSqrt R A) :=
  inferInstanceAs (Ring (OqSL2 R _))

instance instAlgebra : Algebra R (OqSL2OfSqrt R A) :=
  inferInstanceAs (Algebra R (OqSL2 R _))

noncomputable instance instHopfAlgebra : HopfAlgebra R (OqSL2OfSqrt R A) :=
  inferInstanceAs (HopfAlgebra R (OqSL2 R _))

/-- The generator `a` of `O_q(SL(2))`, the upper left entry of the quantum matrix. -/
def a : OqSL2OfSqrt R A := (OqSL2.a : OqSL2 R _)

/-- The generator `b` of `O_q(SL(2))`, the upper right entry of the quantum matrix. -/
def b : OqSL2OfSqrt R A := (OqSL2.b : OqSL2 R _)

/-- The generator `c` of `O_q(SL(2))`, the lower left entry of the quantum matrix. -/
def c : OqSL2OfSqrt R A := (OqSL2.c : OqSL2 R _)

/-- The generator `d` of `O_q(SL(2))`, the lower right entry of the quantum matrix. -/
def d : OqSL2OfSqrt R A := (OqSL2.d : OqSL2 R _)

end OqSL2OfSqrt

end QuantumGroup
