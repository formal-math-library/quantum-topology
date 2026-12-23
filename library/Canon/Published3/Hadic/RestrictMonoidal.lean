/-
Restriction of topologically free modules along a homomorphism of topological bialgebras.
-/
import Canon.Lemmas.Hadic.ModuleCategory
import Canon.Lemmas.Hadic.ModuleRestrict

/-!
# Restriction along a homomorphism of topological bialgebras

Let `A` and `B` be topological bialgebras over `k⟦X⟧`, `h = X`, and `ψ : B → A` a homomorphism of
bialgebras.  Restriction along `ψ` makes `B`-modules of the `A`-modules: `b` acts as `ψ b`.  Since
`ψ` preserves the coproduct and the counit, it carries tensor products to tensor products and the
unit module to the unit module.

## Main definitions

* `Published3.restrictMonoidal`: restriction along `ψ` as a monoidal functor.
-/

universe u v w

open CategoryTheory PowerSeries Hadic Hadic.TopologicallyFreeModule
open scoped TensorProduct

namespace Published3

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A] {B : Type w} [Ring B]
  [Algebra k⟦X⟧ B] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧}
  {Δ' : B →ₐ[k⟦X⟧] completedTensor k B B} {ε' : B →ₐ[k⟦X⟧] k⟦X⟧}

/-- Restriction of topologically free modules along a homomorphism `ψ : B → A` of topological
bialgebras, as a **monoidal functor** from the `A`-modules to the `B`-modules.  The tensor product
of two restricted modules and the restriction of their tensor product are both `(V ⊗ W)[[h]]`, the
unit module and its restriction are both `k[[h]]`, and the comparison isomorphisms are the
identities.

See more: standard textbooks -/
@[instance_reducible]
noncomputable def restrictMonoidal (hA : IsBialgebra k Δ ε) (hB : IsBialgebra k Δ' ε')
    (ψ : B →ₐ[k⟦X⟧] A) (hΔ : ∀ b, completedTensorMap k ψ ψ (Δ' b) = Δ (ψ b))
    (hε : ∀ b, ε (ψ b) = ε' b) :
    letI := monoidalCategory hA
    letI := monoidalCategory hB
    (restrict ψ).Monoidal :=
  letI := monoidalCategory hA
  letI := monoidalCategory hB
  Functor.CoreMonoidal.toMonoidal
    { εIso := restrictUnitIso ψ hε
      μIso := restrictTensorIso ψ hΔ
      μIso_hom_natural_left := fun f X => rTensorHom_comp_restrictTensorIso ψ hΔ f X
      μIso_hom_natural_right := fun X f => lTensorHom_comp_restrictTensorIso ψ hΔ X f
      associativity := fun X Y Z => restrictTensorIso_associativity ψ hΔ X Y Z _ rfl _ rfl
      left_unitality := fun X => restrictTensorIso_left_unitality ψ hΔ hε X _ rfl _ rfl
      right_unitality := fun X => restrictTensorIso_right_unitality ψ hΔ hε X _ rfl _ rfl }

end Published3
