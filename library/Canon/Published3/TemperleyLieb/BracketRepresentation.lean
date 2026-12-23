/-
The representations of the braid groups on tensor powers in which a crossing is resolved as in the
Kauffman bracket.
-/
import Canon.Export.Invariant.TLTensorAction
import Canon.Skein.Braid.Representation

/-!
# The bracket representation of the braid groups

* `Published3.TemperleyLieb.bracketRep`: braids acting on the tensor powers of the natural module of
  quantum `sl₂` through the Temperley–Lieb algebra.
-/

noncomputable section

namespace Published3.TemperleyLieb

variable {R : Type*} [CommRing R] (A : Rˣ) (n : ℕ)

/-- The **bracket representation** of the braid group on `n` strands on the tensor power `V^⊗n` of a
free module `V` with the basis `v₀`, `v₁`. A crossing is resolved as in the Kauffman bracket: the
generator `σ_i` acts by `A + A⁻¹ e_i`, and its inverse by `A⁻¹ + A e_i`, where `e_i` is a cap
followed by a cup on the tensor factors `i` and `i + 1`. On `v₀ ⊗ v₁` and `v₁ ⊗ v₀` the operator
`e_i` has the matrix with the diagonal entries `-A²` and `-A⁻²` and with the entries `1` off the
diagonal, and it is zero on `v₀ ⊗ v₀` and `v₁ ⊗ v₁`, so that a circle has the value `-A² - A⁻²`. A
vector is the function of its coordinates on the words in the two basis vectors.

See more: costantino-le-stated-skein p.48
See more: aharonov-jones-landau p.8
Convention: `v₀`, `v₁` and `A` are the first source's `g₊`, `g₋` and `q`, and `A` is the inverse of the second source's `A`; it may be any unit of a commutative ring. Strands are numbered from `0`. -/
def bracketRep : Representation R (BraidGroup n) ((Fin n → Fin 2) → R) :=
  (Export.tlTensorAction (A ^ 2) n).toMonoidHom.comp
    ((Units.coeHom _).comp (TemperleyLieb.braidRep n A))

end Published3.TemperleyLieb
