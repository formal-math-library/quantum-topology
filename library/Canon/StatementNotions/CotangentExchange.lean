/-
Symmetries of Hamiltonian algebras and the exchange of the two copies of a group in its cotangent
bundle.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Power
import Canon.AlgebraicGeometry.Hamiltonian.Slice
import Canon.StatementNotions.ChevalleyTwist

/-!
# Symmetries and the cotangent bundle

The Hamiltonian algebras of Ginzburg and Kazhdan come with an action of the permutations of the
copies of the group.  For two copies the algebra is that of `T*G`, one copy acting through a
Chevalley involution `θ`, and the exchange of the copies is induced by `g ↦ θ(g)⁻¹`.

## Main definitions

* `StatementNotions.IsSymmetry X σ`: the permutations of the factors act on `X` through `σ`.
* `StatementNotions.IsCotangentThrough θ X σ`: `X` with the symmetry `σ` is `T*G` with one copy of `G`
  acting through `θ`.
-/

noncomputable section

open HopfAlgebra ComplexAlgebraicGroup

namespace StatementNotions

variable {G : ComplexAlgebraicGroup}

/-- The permutations of the copies of `G` act on the Hamiltonian algebra `X` of the power `G^α`
through `σ`, by Poisson automorphisms that permute the actions of the copies and their comoment maps
compatibly.

See more: standard textbooks -/
def IsSymmetry {α : Type} (X : HamiltonianAlgebra fun _ : α ↦ G)
    (σ : Equiv.Perm α →* (X.carrier ≃ₐ[ℂ] X.carrier)) : Prop :=
  (∀ p a b, σ p (X.poisson.bracket a b) = X.poisson.bracket (σ p a) (σ p b)) ∧
  (∀ p i g a, σ p ((X.action i).act g a) = (X.action (p i)).act g (σ p a)) ∧
  ∀ p i ξ, σ p ((X.action i).comoment ξ) = (X.action (p i)).comoment ξ

/-- The map `θ` is an involution of `G`, and the Hamiltonian algebra `X` of `G × G` with the
symmetry `σ` is that of the cotangent bundle `T*G ≅ G × 𝔤*`, on which the copies of `G` act by left
and by right translations, with one copy acting through `θ`.  The copies are exchanged by the
cotangent lift of the map `g ↦ θ(g)⁻¹`.  As `θ` is its own inverse, this lift is
`(g, ν) ↦ (θ(g)⁻¹, -(Ad*_g ν) ∘ θ)`.

See more: standard textbooks
Convention: the permutation of the two copies is the cotangent lift of `g ↦ θ(g)⁻¹`. -/
def IsCotangentThrough (θ : G.functions →ₐc[ℂ] G.functions)
    (X : HamiltonianAlgebra fun _ : Fin 2 ↦ G)
    (σ : Equiv.Perm (Fin 2) →* (X.carrier ≃ₐ[ℂ] X.carrier)) : Prop :=
  Function.Involutive θ ∧
  ∃ (i : Fin 2) (u : Unit ⊕ Unit ≃ Fin 2) (e : G.CotangentFunctions ≃ₐ[ℂ] X.carrier),
    ((actThrough θ X i).reindex u).split.IsCotangentTrivialization e ∧
    ∀ (g : G.Point) (ν : Module.Dual ℂ G.LieAlg) (x : G.CotangentFunctions),
      cotangentEval g ν (e.symm (σ (Equiv.swap 0 1) (e x))) =
        cotangentEval (pointInv (g.comp (θ : G.functions →ₐ[ℂ] G.functions)))
          (-(ν ∘ₗ PointDerivation.adjoint (pointInv g) ∘ₗ (PointDerivation.map θ).toLinearMap)) x

end StatementNotions
