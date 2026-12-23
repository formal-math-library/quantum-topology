/-
Adams operations on the group ring of a weight lattice.
-/
import Canon.QuantumGroup.WeylCharacter
import Canon.RootSystem.Alcove

/-!
# Adams operations and their expansions in Weyl characters

The formal characters of the finite-dimensional representations of a semisimple Lie algebra lie in
the group ring `ℤ[P]` of its weight lattice.  The `m`-th Adams operation of the representation
ring is, on characters, the endomorphism `e^ν ↦ e^(m ν)` of this group ring.

## Main definitions

* `AddMonoidAlgebra.adamsOperation m`: the ring endomorphism `e^ν ↦ e^(m ν)` of `ℤ[P]`.
* `QuantumGroup.CartanDatum.IsAdamsExpansion C m x c`: the integers `c μ` are the coefficients of
  the `m`-th Adams operation of the simple module of highest weight `x` in the simple modules.
-/

namespace AddMonoidAlgebra

/-- The `m`-th Adams operation `ψ_m` on the group ring `ℤ[P]` of a commutative group, or monoid,
`P`, for instance a weight lattice: the ring endomorphism that sends `e^ν` to `e^(m ν)`.  On the
formal character of a representation of a compact Lie group it is the operation
`χ ↦ (x ↦ χ (x ^ m))`.

See more: bar-natan-vassiliev-invariants p.40
See more: standard textbooks
Convention: the operation is given on formal characters, where `χ (x ^ m)` reads `e^ν ↦ e^(m ν)`; for `m = 0` every `e^ν` goes to `e^0`, so a character goes to its dimension. -/
noncomputable def adamsOperation {P : Type*} [AddCommMonoid P] (m : ℕ) :
    AddMonoidAlgebra ℤ P →+* AddMonoidAlgebra ℤ P :=
  mapDomainRingHom ℤ (nsmulAddMonoidHom m)

end AddMonoidAlgebra

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The finitely supported family of integers `c` is the expansion of the `m`-th Adams operation
of the simple module of highest weight `x` in the simple modules, for the semisimple Lie algebra
of the Cartan datum `C`: the datum is of finite type, `x` is dominant, `c μ` is zero unless `μ` is
dominant, and `ψ_m χ_x = ∑ μ, c μ • χ_μ` in the group ring of the weight lattice, where `χ_μ` is
the Weyl character, the formal character of the simple module of highest weight `μ`.

See more: bar-natan-vassiliev-invariants p.40
See more: standard textbooks
Convention: the characters of the simple modules are given by Weyl's character formula; a relation, which holds for no family unless `C` is of finite type and `x` is dominant. -/
def IsAdamsExpansion (m : ℕ) (x : I → ℤ) (c : (I → ℤ) →₀ ℤ) : Prop :=
  C.IsFiniteType ∧ C.IsDominant x ∧ (∀ μ ∈ c.support, C.IsDominant μ) ∧
    AddMonoidAlgebra.adamsOperation m (C.weylCharacter x) =
      c.sum fun μ a => a • C.weylCharacter μ

end CartanDatum

end QuantumGroup
