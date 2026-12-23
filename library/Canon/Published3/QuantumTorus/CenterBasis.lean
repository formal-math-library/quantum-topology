/-
The quantum torus as a free module over its centre.
-/
import Canon.Lemmas.Links3.QuantumTorus.Center

/-!
# A basis of the quantum torus over its centre

* `Published3.QuantumTorus.centerBasis s hs`: over a domain, the generators `e (s c)` attached to
  representatives `s c` of the classes `c` of the lattice modulo the central exponents, as a basis
  of the quantum torus over its centre.
-/

namespace Published3.QuantumTorus

open Skein.QuantumTorus

variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ]
  {ω : Λ →+ Λ →+ ℤ}

/-- A **basis of the quantum torus over its centre**, indexed by the classes of the lattice `Λ`
modulo the central exponents: the generators `e (s c)`, for a representative `s c` of each class
`c`. So the quantum torus is a free module over its centre, and its rank is the index of the
subgroup of central exponents.

See more: korinman-unicity-reduced-stated p.7
Convention: the coefficients form a domain and `q` is any unit; a change of the representatives multiplies each basis vector by a central unit. -/
noncomputable def centerBasis (s : Λ ⧸ centralExponents q ω → Λ)
    (hs : ∀ c, (s c : Λ ⧸ centralExponents q ω) = c) :
    Module.Basis (Λ ⧸ centralExponents q ω)
      (Subalgebra.center R (Skein.QuantumTorus R q ω)) (Skein.QuantumTorus R q ω) :=
  Module.Basis.mk (v := fun c => e q ω (s c)) (linearIndependent_e_section hs)
    (span_e_section hs).ge

end Published3.QuantumTorus
