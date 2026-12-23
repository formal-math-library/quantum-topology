/-
The sectors of a star-algebra.
-/
import Canon.Published2.Sector.Basic
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Sectors

A sector of a star-algebra is an amplified endomorphism that respects the adjoint, up to unitary
equivalence. Sectors describe the bimodules over the algebra that are finitely generated and
projective as right modules and carry an inner product.

## Main definitions

* `Published2.StarAmplifiedEnd A`: the amplified endomorphisms of `A` that respect the adjoint.
* `Published2.StarAmplifiedEnd.Equivalent`: their unitary equivalence.
* `Published2.Sector A`: the sectors of `A`.
-/

universe u

namespace Published2

open scoped Matrix

/-- An **amplimorphism** of a star-algebra `A` over the complex numbers: a finite set of indices and
a homomorphism of star-algebras, not necessarily unital, from `A` to the square matrices over `A`
with these indices. It is an amplified endomorphism that respects the adjoint.

See more: standard notion (K. Szlachányi and P. Vecsernyés, Quantum symmetry and braid group statistics in G-spin models, Communications in Mathematical Physics 156) -/
structure StarAmplifiedEnd (A : Type u) [Ring A] [StarRing A] [Algebra ℂ A] extends
    AmplifiedEnd ℂ A where
  /-- The homomorphism respects the adjoint. -/
  map_star : ∀ a, toHom (star a) = (toHom a)ᴴ

variable {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A]

/-- Two amplimorphisms `ρ` and `σ` are **unitarily equivalent** if there is an intertwiner `w` from
`ρ` to `σ` that is a partial isometry with `w* w = ρ(1)` and `w w* = σ(1)`. For endomorphisms of `A`
this means that `σ(a) = w ρ(a) w*` for a unitary element `w` of `A`.

See more: standard textbooks -/
def StarAmplifiedEnd.Equivalent (ρ σ : StarAmplifiedEnd A) : Prop :=
  ∃ w ∈ ρ.toAmplifiedEnd.intertwiners σ.toAmplifiedEnd, wᴴ * w = ρ.toHom 1 ∧ w * wᴴ = σ.toHom 1

variable (A) in
/-- A **sector** of a star-algebra `A`: a class of amplimorphisms up to unitary equivalence.

See more: standard notion (R. Longo, Index of subfactors and statistics of quantum fields I, Communications in Mathematical Physics 126) -/
def Sector : Type _ :=
  Quot (StarAmplifiedEnd.Equivalent (A := A))

end Published2
