/-
Chevalley involutions of complex algebraic groups and Hamiltonian actions read through them.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Algebra
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.StatementNotions.HopfHomomorphism
import Mathlib.Algebra.Lie.CartanSubalgebra

/-!
# Chevalley involutions and twisted factors

Ginzburg and Kazhdan glue two Hamiltonian algebras along one copy of a group `G` in each, and let
`G` act on the second of them through a Chevalley involution.

## Main definitions

* `StatementNotions.IsChevalleyInvolution θ`: the involution `θ` of a complex algebraic group is `-1`
  on a Cartan subalgebra.
* `StatementNotions.actThrough θ X i`: the Hamiltonian algebra `X` of a power of `G` with the copy
  `i` of `G` acting through the endomorphism `θ`.
-/

noncomputable section

open HopfAlgebra

namespace StatementNotions

variable {G : ComplexAlgebraicGroup}

/-- The endomorphism of the complex algebraic group `G` given on functions by `θ` is a
**Chevalley involution**: it is an involution, and its differential is `-1` on some Cartan
subalgebra of the Lie algebra.  If `G` is connected and reductive, such a subalgebra is the Lie
algebra of a maximal torus, whose elements `θ` sends to their inverses.

See more: bezrukavnikov-mirkovic-noncommutative-springer p.84
Convention: that a Cartan subgroup is inverted is asked on its Lie algebra, a Cartan subalgebra; for connected reductive groups, the source's case, Cartan subgroups are tori and the two agree. -/
structure IsChevalleyInvolution (θ : G.functions →ₐc[ℂ] G.functions) : Prop where
  /-- The endomorphism is an involution. -/
  involutive : Function.Involutive θ
  /-- Its differential is `-1` on a Cartan subalgebra. -/
  exists_cartan : ∃ H : LieSubalgebra ℂ G.LieAlg, H.IsCartanSubalgebra ∧
    ∀ ξ ∈ H, PointDerivation.map θ ξ = -ξ

section Action

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}

/-- A Hamiltonian action of `G` composed with an endomorphism `θ` of `G`: the point `g` acts as
`θ(g)`, and the comoment map is composed with the differential of `θ`. -/
def throughAction (θ : G.functions →ₐc[ℂ] G.functions) (a : HamiltonianAction P G) :
    HamiltonianAction P G where
  coaction := corestrict θ.toCoalgHom a.coaction
  coact_one := by
    show θ.toCoalgHom.toLinearMap.lTensor A (a.coaction.coact 1) = 1
    rw [a.coact_one, Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul]
    exact congrArg _ (map_one θ)
  coact_mul x y := by
    show Algebra.TensorProduct.map (AlgHom.id ℂ A) (θ : G.functions →ₐ[ℂ] G.functions)
      (a.coaction.coact (x * y)) = _
    rw [a.coact_mul, map_mul]
    rfl
  act_bracket g x y := by
    rw [formAction_corestrict]
    exact a.act_bracket (g.comp (θ : G.functions →ₐ[ℂ] G.functions)) x y
  comoment := a.comoment ∘ₗ (PointDerivation.map θ).toLinearMap
  comoment_lie ξ η := by
    show a.comoment (PointDerivation.map θ ⁅ξ, η⁆) = _
    rw [LieHom.map_lie, a.comoment_lie]
    rfl
  comoment_adjoint g ξ := by
    rw [formAction_corestrict]
    exact (a.comoment_adjoint (g.comp (θ : G.functions →ₐ[ℂ] G.functions)) _).trans
      (congrArg a.comoment (PointDerivation.ext fun f ↦
        congrArg (PointDerivation.toForm ℂ G.functions ξ) (apply_pointConjugation θ g f)))
  bracket_comoment ξ x := by
    rw [formAction_corestrict]
    exact a.bracket_comoment (PointDerivation.map θ ξ) x

/-- A point acts as its image. -/
theorem act_throughAction (θ : G.functions →ₐc[ℂ] G.functions) (a : HamiltonianAction P G)
    (g : G.Point) :
    (throughAction θ a).act g = a.act (g.comp (θ : G.functions →ₐ[ℂ] G.functions)) :=
  AlgHom.ext fun x ↦ by
    rw [HamiltonianAction.act_apply, HamiltonianAction.act_apply]
    exact LinearMap.congr_fun (formAction_corestrict θ.toCoalgHom a.coaction g.toLinearMap) x

end Action

/-- The Hamiltonian algebra `X` of the power `G^α` of the complex algebraic group `G` with the copy
`i` of `G` acting through the endomorphism `θ` of `G`, the pullback of its action along `θ`: an
element `g` of this copy acts as `θ(g)` did, and an element `ξ` of its Lie algebra has the comoment
that `θ(ξ)` had.  The algebra, the bracket and the other copies stay as they are.

See more: standard textbooks -/
def actThrough {α : Type} [DecidableEq α] (θ : G.functions →ₐc[ℂ] G.functions)
    (X : HamiltonianAlgebra fun _ : α ↦ G) (i : α) : HamiltonianAlgebra fun _ : α ↦ G where
  carrier := X.carrier
  poisson := X.poisson
  action := Function.update X.action i (throughAction θ (X.action i))
  act_comm j k hjk g h x := by
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_of_ne hjk.symm, act_throughAction]
      exact X.act_comm _ _ hjk _ _ _
    · rw [Function.update_of_ne hj]
      by_cases hk : k = i
      · subst hk
        rw [Function.update_self, act_throughAction]
        exact X.act_comm _ _ hjk _ _ _
      · rw [Function.update_of_ne hk]
        exact X.act_comm _ _ hjk _ _ _
  act_comoment j k hjk g ξ := by
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_of_ne hjk.symm, act_throughAction]
      exact X.act_comoment _ _ hjk _ _
    · rw [Function.update_of_ne hj]
      by_cases hk : k = i
      · subst hk
        rw [Function.update_self]
        exact X.act_comoment _ _ hjk _ _
      · rw [Function.update_of_ne hk]
        exact X.act_comoment _ _ hjk _ _

end StatementNotions
