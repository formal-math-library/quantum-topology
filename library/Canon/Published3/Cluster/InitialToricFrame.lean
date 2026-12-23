/-
The toric frame of the monomials of a quantum torus.
-/
import Canon.Cluster.TriangulationQuiver
import Canon.Lemmas.Cluster.TorusModel

/-!
# The initial toric frame

A skew-symmetric integer matrix `Λ` is the quasi-commutation matrix of the toric frame that is
formed by the monomials of its own quantum torus.  Up to an automorphism of the skew field and a
change of basis of the lattice every toric frame is of this kind, so the toric frame of the initial
seed of a quantum cluster algebra may be taken to be this one.

## Main definitions

* `Published3.initialToricFrame v Λ`: the toric frame of the monomials of the quantum torus of `Λ`.
-/

namespace Published3

open Skein

/-- The *initial toric frame* of a skew-symmetric integer matrix `Λ`: it sends the integer vector
`c` to the monomial `X ^ c` of the quantum torus of `Λ`, as an element of the skew field of
fractions of this quantum torus.

See more: berenstein-zelevinsky-quantum-cluster p.15
Convention: the ground ring is any commutative domain `R` with a unit `v` in the part of `q ^ (1 / 2)`, so `X ^ a * X ^ b = v ^ Λ(a, b) • X ^ (a + b)`; any integer matrix is allowed. -/
noncomputable def initialToricFrame {R : Type*} [CommRing R] [IsDomain R] (v : Rˣ) {ι : Type*}
    [Fintype ι] (Λ : Matrix ι ι ℤ) (c : ι → ℤ) :
    QuantumTorus.FractionField R v (Cluster.quiverForm Λ) :=
  Cluster.TorusModel.monomial v Λ c

end Published3
