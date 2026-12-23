/-
The basis variables of a quantum torus.
-/
import Canon.Skein.QuantumTorus

/-!
# The basis variables of a quantum torus

The quantum torus `Skein.QuantumTorus R q ω` of the lattice `ι → ℤ` with an integer form `ω` has the
basis of the normalized monomials `e k`, `k : ι → ℤ`. The monomials of the standard basis vectors of
the lattice are its basis variables `x i`. They are invertible, they satisfy
`x i * x j = q ^ (2 * A i j) • (x j * x i)` for the matrix `A` of a skew-symmetric form, and these
relations present the algebra.

## Main definitions

* `Published2.QuantumTorus.basisVariable q ω i`: the basis variable `x i`.
-/

namespace Published2

namespace QuantumTorus

/-- The *basis variable* `x i` of the quantum torus over `R` of the lattice `ι → ℤ` with the integer
form `ω` and the parameter `q`: the basis element `e k` of the vector `k` whose coordinate is `1` at
`i` and `0` at the other indices.

See more: le-quantum-teichmuller-trace-map p.4 ; le-yu-quantum-traces-sl p.14
Convention: the parameter `q` is that of `e k * e l = q ^ ω k l • e (k + l)`, so that `x i * x j` and `x j * x i` differ by a power of `q ^ 2`; the index set need not be finite, nor the form skew-symmetric. -/
noncomputable def basisVariable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (q : Rˣ)
    (ω : (ι → ℤ) →+ (ι → ℤ) →+ ℤ) (i : ι) : Skein.QuantumTorus R q ω :=
  Skein.QuantumTorus.e q ω (Pi.single i 1)

end QuantumTorus

end Published2
