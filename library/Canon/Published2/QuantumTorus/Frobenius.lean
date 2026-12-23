/-
The Frobenius homomorphism of a quantum torus on an arbitrary lattice.
-/
import Canon.Lemmas.Skein.QuantumTorusPower

/-!
# The Frobenius homomorphism of a quantum torus

The quantum torus `Skein.QuantumTorus R q ω` of an additive group `Λ` with an integer form `ω` has
a basis `e a`, `a : Λ`, with `e a * e b = q ^ ω a b • e (a + b)`. For a natural number `N` the
elements `e (N • a)` multiply like the basis of the quantum torus with the parameter `q ^ N ^ 2`.
So `e a ↦ e (N • a)` is an algebra map from that torus to the one with the parameter `q`, the
Frobenius homomorphism.

## Main definitions

* `Published2.QuantumTorus.frobenius q ω N`: the Frobenius homomorphism.
-/

namespace Published2

namespace QuantumTorus

variable {R : Type*} [CommRing R] {Λ : Type*} [AddCommGroup Λ]

/-- The *Frobenius homomorphism* of the quantum torus of the additive group `Λ` with the form `ω`
and the parameter `q`, for a natural number `N`: the algebra map from the quantum torus with the
parameter `q ^ N ^ 2` to the quantum torus with the parameter `q` that sends the basis element
`e a` to the basis element `e (N • a)`, for every `a : Λ`. When `ω a a = 0`, as for a
skew-symmetric form, this is the power `e a ^ N`.

When `q ^ N ^ 2 = 1` its source is the quantum torus with the parameter `1`, which is the group
algebra of `Λ`.

See more: korinman-stated-skein-survey p.17 ; korinman-stated-skein-survey p.18 ; bonahon-wong-representations-II p.5
Convention: the parameter of the source algebra is `q ^ N ^ 2` for every natural number `N`, which is `1` for a root of unity `q` of order `N`; neither that `q` is a root of unity nor that `Λ` is free nor that `ω` is skew-symmetric is required; `N = 0`, outside the sources, sends every `e a` to `1`. -/
noncomputable def frobenius (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (N : ℕ) :
    Skein.QuantumTorus R (q ^ N ^ 2) ω →ₐ[R] Skein.QuantumTorus R q ω :=
  Skein.QuantumTorus.lift (fun a => Skein.QuantumTorus.e q ω (N • a))
    (fun a b => Skein.QuantumTorus.e_nsmul_mul_e_nsmul N a b)
    (by rw [smul_zero]; exact Skein.QuantumTorus.e_zero)

end QuantumTorus

end Published2
