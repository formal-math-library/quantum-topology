import Canon.RingTheory.HopfAlgebra.QuantumSLTwo.FrobeniusInjective.Basis

universe u

namespace QuantumSLTwo

variable {k : Type u} [CommRing k] {q : kˣ} {N : ℕ}

/-- A Frobenius morphism `O[SL₂] → O_q[SL₂]`, `x ↦ x^N` on `a, b, c, d`, with `0 < N` is
injective: it sends the basis of normal monomials of `O[SL₂]` to distinct normal monomials of
`O_q[SL₂]`, which are linearly independent. No condition on `q` is needed.
See more: karuo-korinman-semi-weight, Definition 8.3(3).
Catalogue: qt-con-frobenius-morphism-quantum-groups. -/
theorem Frobenius.toAlgHom_injective (F : Frobenius k q N) (hN : 0 < N) :
    Function.Injective F.toAlgHom :=
  QuantumSLTwoBasis.frobeniusInjective q N hN F

/-- The Frobenius morphism of the source's regime is an embedding: `Fr : O[SL₂] → O_q[SL₂]` is
injective, as Definition 8.3(3) says (⸤the central embedding⸥).
Existence of `Fr` is not included: `F` is an argument.
See more: karuo-korinman-semi-weight, Definition 8.3(3).
Catalogue: qt-con-frobenius-morphism-quantum-groups. -/
theorem CentralFrobenius.toAlgHom_injective (F : CentralFrobenius k q N) :
    Function.Injective F.toAlgHom :=
  F.toFrobenius.toAlgHom_injective F.odd.pos

end QuantumSLTwo
