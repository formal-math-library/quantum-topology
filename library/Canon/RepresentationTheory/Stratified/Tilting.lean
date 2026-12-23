import Canon.Lemmas.Tilting.Filtration
import Canon.RepresentationTheory.Stratified.Basic

/-!
# Tilting modules over a standardly stratified algebra

Let `A` be an algebra with a standard stratification and an anti-automorphism. A standard module
is the standardization `Sᵢ(P)` of a projective module `P` over the algebra of a stratum `i`, and a
standardization is a module `Sᵢ(Q)` with `Q` arbitrary. An `A`-module is tilting when it has a
finite filtration by standard modules and its dual has a finite filtration by standardizations.

## Main definitions

* `StandardStratification.IsTilting`: tilting modules.
-/

universe u

namespace StandardStratification

variable {k : Type*} [Field k] {A : Type u} [Ring A] [Algebra k A]

/-- A module `M` over a standardly stratified algebra `A` with an anti-automorphism `ψ` is
*tilting* when

* `M` has a finite filtration whose successive quotients are standard modules: modules
  `Sᵢ(P)`, for a stratum `i` and a projective module `P` over the algebra `Cᵢ` of the stratum;
* the dual module `M⋆` has a finite filtration whose successive quotients are
  standardizations: modules `Sᵢ(Q)`, for a stratum `i` and any module `Q` over `Cᵢ`.

Here `Sᵢ` is the standardization functor `StandardStratification.standardization`, the two
families are `StandardStratification.standardModule` and
`StandardStratification.standardizationModule`, and `M⋆` is the linear dual of `M` with the
action of `A` twisted by `ψ` (`Module.TwistedDual`). The zero module is tilting, by the empty
filtrations. The dual is taken for every `M`, also of infinite dimension.

Convention: the stratification is a chain of idempotents with projective layers, its strata numbered along the chain; `Sᵢ(N) = (A/Jᵢ)ēᵢ ⊗ N` over `ēᵢ(A/Jᵢ)ēᵢ`; `M⋆` is the linear dual twisted by a given anti-automorphism of `A`; the zero module counts as tilting.

See more: webster-knot-invariants-higher-rep p.68
See more: bezrukavnikov-two-realizations-affine-hecke p.16
See more: webster-knot-invariants-higher-rep p.68 -/
def IsTilting (S : StandardStratification A) (ψ : A ≃ₐ[k] Aᵐᵒᵖ) (M : Type*) [AddCommGroup M]
    [Module k M] [Module A M] [IsScalarTower k A M] : Prop :=
  Tilting.HasFiltration A (fun x => S.standardModule x) M ∧
    Tilting.HasFiltration A (fun x => S.standardizationModule x) (Module.TwistedDual ψ M)

end StandardStratification
