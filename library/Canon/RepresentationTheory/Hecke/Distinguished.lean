import Canon.RepresentationTheory.Hecke.Dual

noncomputable section

open LaurentPolynomial

namespace Module.Basis

variable {W H : Type*} [Ring H] [Algebra ℤ[T;T⁻¹] H] (c : Module.Basis W ℤ[T;T⁻¹] H)

/-- Lusztig's set `D = {z ∈ W | a(z) = Δ(z)}` of distinguished involutions, for the basis `c`
and the trace `τ` (for the Kazhdan–Lusztig basis and the standard trace, `Δ(z) = −deg p_{1,z}`).
The inequality `a(z) ≤ Δ(z)` is P1, one of Lusztig's conjectural properties of §14.2 (proved in
cases such as `L = ℓ`; see the module header); where it holds, `D` is where it is an equality.
For the Kazhdan–Lusztig basis and the standard trace, `D` is stable under `z ↦ z⁻¹` and
`1 ∈ D` since `a(1) = Δ(1) = 0`. Here `W` is a bare index type and `c`, `τ` are arbitrary, so
these two facts are not asserted of the general definition.
See more: Lusztig, *Hecke algebras with unequal parameters*, §14.1, p. 58.
Catalogue: rt-def-lusztig-s-set-d. -/
def distinguishedInvolutions (τ : H →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) : Set W :=
  {z | c.lusztigA z = c.lusztigDelta τ z}

/-- Membership in `D`: `z ∈ D ↔ a(z) = Δ(z)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §14.1, p. 58.
Catalogue: rt-def-lusztig-s-set-d. -/
@[simp]
theorem mem_distinguishedInvolutions (τ : H →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) (z : W) :
    z ∈ c.distinguishedInvolutions τ ↔ c.lusztigA z = c.lusztigDelta τ z :=
  Iff.rfl

end Module.Basis

namespace CoxeterSystem

variable {B W H : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [Ring H] [Algebra ℤ[T;T⁻¹] H] (c : Module.Basis W ℤ[T;T⁻¹] H)
  (τ : H →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹])

/-- `d` is a distinguished involution for `x`: `d ∈ D` and `d` lies in the left cell of `x`
(`x ∼L d`). For `x` in a two-sided cell `c` this is Lusztig's condition `d ∈ D ∩ c`, `x ∼L d`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.15, unnumbered, p. 88.
Catalogue: rt-def-distinguished-involution-d-x-attached-x-two-sided-cell. -/
def IsDistinguishedInvolutionOf (x d : W) : Prop :=
  d ∈ c.distinguishedInvolutions τ ∧ d ∈ cs.klLeftCell c x

open Classical in
/-- The distinguished involution `d_x` attached to `x`: the unique `d ∈ D` in the left cell of
`x` (its existence and uniqueness is Lusztig's P13). If there is no such `d`, or more than one,
the value is `x` itself; so `d_x = x` whenever `x ∈ D`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.15, unnumbered, p. 88.
Catalogue: rt-def-distinguished-involution-d-x-attached-x-two-sided-cell. -/
def distinguishedInvolution (x : W) : W :=
  if h : ∃! d, cs.IsDistinguishedInvolutionOf c τ x d then h.exists.choose else x

/-- Unfolding `IsDistinguishedInvolutionOf`: `d ∈ D` and `d ∼L x`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.15, unnumbered, p. 88.
Catalogue: rt-def-distinguished-involution-d-x-attached-x-two-sided-cell. -/
@[simp]
theorem isDistinguishedInvolutionOf_iff (x d : W) :
    cs.IsDistinguishedInvolutionOf c τ x d ↔
      d ∈ c.distinguishedInvolutions τ ∧ d ∈ cs.klLeftCell c x :=
  Iff.rfl

end CoxeterSystem
