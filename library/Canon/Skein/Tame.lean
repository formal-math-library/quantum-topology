import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Tame modules over the Laurent polynomial ring `ℚ[A, A⁻¹]`

Detcherry, Kalfagianni and Sikora call a module over `ℚ[A, A⁻¹]` *tame* when it splits into
cyclic pieces and misses one cyclotomic torsion type of order `2N`, `N` odd.  Tameness of the
Kauffman bracket skein module `S(M, ℚ[A, A⁻¹])` is the hypothesis of their comparison between
`dim S(M, ℚ(A))` and the `SL₂(ℂ)`-character scheme of a closed 3-manifold `M`.

## Main definitions

* `Skein.IsTame S`: the `ℚ[A, A⁻¹]`-module `S` is tame.
-/

namespace Skein

open Polynomial LaurentPolynomial

open scoped Classical in
/-- A module `S` over the Laurent polynomial ring `ℚ[A, A⁻¹]` (Mathlib's `ℚ[T;T⁻¹]`) is *tame*
if

* `S` is the internal direct sum of the cyclic submodules `ℚ[A, A⁻¹] ∙ x`, with `x` running
  over some set `g` of elements of `S`; and
* there is an odd natural number `N` such that no submodule of `S` is linearly isomorphic to
  `ℚ[A, A⁻¹] ⧸ (φ_{2N})`, where `φ_{2N}` is the cyclotomic polynomial of order `2N` over `ℚ`,
  mapped into the Laurent polynomial ring.

See more: detcherry-kalfagianni-sikora-small-manifolds p.2
See more: detcherry-kalfagianni-sikora-small-manifolds p.12 -/
def IsTame (S : Type*) [AddCommGroup S] [Module ℚ[T;T⁻¹] S] : Prop :=
  (∃ g : Set S, DirectSum.IsInternal fun x : g => Submodule.span ℚ[T;T⁻¹] {(x : S)}) ∧
    ∃ N : ℕ, Odd N ∧ ∀ p : Submodule ℚ[T;T⁻¹] S,
      IsEmpty (p ≃ₗ[ℚ[T;T⁻¹]] ℚ[T;T⁻¹] ⧸ Ideal.span {toLaurent (cyclotomic (2 * N) ℚ)})

end Skein
