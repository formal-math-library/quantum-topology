/-
The Frobenius homomorphism of the Chekhov–Fock algebra.
-/
import Canon.Skein.ChekhovFock
import Canon.Lemmas.Skein.QuantumTorusPower

/-!
# The Frobenius homomorphism of the Chekhov–Fock algebra

Let `T^q` be the Chekhov–Fock algebra `Skein.ChekhovFock R q side` of an ideal triangulation,
with a generator `Z i` for every edge and `Z i * Z j = q ^ (2 * σ i j) • (Z j * Z i)`. For a unit
`ω` and a natural number `N` the `N`-th powers of the generators of `T^ω` satisfy the relations
of the generators of `T^ι` with `ι = ω ^ N ^ 2`. The Frobenius homomorphism is the algebra map
`T^ι → T^ω` sending the generator of every edge to the `N`-th power of the generator of the same
edge.

## Main definitions

* `Skein.ChekhovFock.frobenius ω side N`: the Frobenius homomorphism.
-/

namespace Skein

namespace ChekhovFock

variable {F E : Type*} [Fintype F] {R : Type*} [CommRing R]

/-- The *Frobenius homomorphism* `F^ω : T^ι → T^ω` of the Chekhov–Fock algebra with parameter
`ω`, for a natural number `N` and `ι = ω ^ N ^ 2`: the algebra map from the Chekhov–Fock algebra
with parameter `ι` to the one with parameter `ω` sending the monomial with exponent `k` to the
monomial with exponent `N • k`, hence the generator `Z i` of every edge to the `N`-th power
`Z i ^ N` of the generator of the same edge. With finitely many edges it is the only algebra map
doing so.

See more: bonahon-wong-representations-I p.14
Convention: `N = 0`, outside the source, gives the map sending every generator to `1`; the map is given on the Weyl ordered monomials, `(Z ^ k) ↦ (Z ^ (N k))`, which sends each generator `Z i` to `Z i ^ N`; the ring is any commutative ring with a unit `ω`, the edges any type. -/
noncomputable def frobenius (ω : Rˣ) (side : F → Fin 3 → E) (N : ℕ) :
    ChekhovFock R (ω ^ N ^ 2) side →ₐ[R] ChekhovFock R ω side :=
  QuantumTorus.lift (fun k => QuantumTorus.e _ _ (N • k))
    (fun k l => QuantumTorus.e_nsmul_mul_e_nsmul N k l)
    (by rw [smul_zero]; exact QuantumTorus.e_zero)

end ChekhovFock

end Skein
