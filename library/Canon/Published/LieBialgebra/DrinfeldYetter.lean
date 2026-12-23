/-
Drinfeld–Yetter modules over a Lie bialgebra, after P. Etingof and D. Kazhdan.
-/
import Canon.Algebra.Lie.Bialgebra.Defs

/-!
# Drinfeld–Yetter modules over a Lie bialgebra

A Drinfeld–Yetter module over a Lie bialgebra `L` is a module of the Lie algebra `L` which is also
a comodule of the Lie coalgebra `L`, the action and the coaction being compatible. When `L` is
finite free, this is the same thing as a module of the Drinfeld double of `L`: the dual Lie algebra
acts through the coaction.

## Main definitions

* `Published.LieBialgebra.DrinfeldYetterModule`: Drinfeld–Yetter modules.
* `Published.LieBialgebra.DrinfeldYetterModule.trivial`: the trivial ones.
* `Published.LieBialgebra.DrinfeldYetterModule.IsHom`: their morphisms.
* `Published.LieBialgebra.DrinfeldYetterModule.casimir`: the operator `Ω` of a tensor product.
-/

noncomputable section

open TensorProduct

namespace Published.LieBialgebra

variable {R L V W : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

variable (R L V) in
/-- The action of a Lie algebra on a module as a linear map `L ⊗ V → V`. -/
def actionMap [LieRingModule L V] [LieModule R L V] : L ⊗[R] V →ₗ[R] V :=
  (LieModule.toModuleHom R L V : L ⊗[R] V →ₗ[R] V)

/-- A Drinfeld–Yetter module over a Lie bialgebra `B` on `L`, also called a dimodule: a module `V`
of the Lie algebra `L` with a coaction `ρ : V → L ⊗ V` such that

* `V` is a comodule of the Lie coalgebra `L`, that is `(δ ⊗ 1) ρ = (τ ⊗ 1)(1 ⊗ ρ) ρ - (1 ⊗ ρ) ρ`
  with `τ` the flip of the first two factors;
* `ρ (x · v) = x · ρ v - (1 ⊗ π)(δ x ⊗ v)` with `π : L ⊗ V → V` the action and `x` acting on both
  factors of `L ⊗ V`.

See more: standard notion (Etingof–Kazhdan, Quantization of Lie bialgebras, II)
Convention: the signs are those for which `φ · v = (φ ⊗ 1) ρ v` is an action of the dual Lie algebra with the bracket `[φ, ψ] = (φ ⊗ ψ) δ` and, with the action of `L`, one of the Drinfeld double. -/
structure DrinfeldYetterModule (B : LieBialgebra R L) (V : Type*) [AddCommGroup V]
    [Module R V] [LieRingModule L V] [LieModule R L V] where
  /-- The coaction. -/
  coaction : V →ₗ[R] L ⊗[R] V
  comodule : (TensorProduct.assoc R L L V).toLinearMap ∘ₗ B.cobracket.rTensor V ∘ₗ coaction =
    (TensorProduct.leftComm R L L V).toLinearMap ∘ₗ coaction.lTensor L ∘ₗ coaction -
      coaction.lTensor L ∘ₗ coaction
  coaction_lie : ∀ (x : L) (v : V), coaction ⁅x, v⁆ =
    ⁅x, coaction v⁆ -
      (actionMap R L V).lTensor L (TensorProduct.assoc R L L V (B.cobracket x ⊗ₜ[R] v))

namespace DrinfeldYetterModule

variable {B : LieBialgebra R L} [LieRingModule L V] [LieModule R L V] [LieRingModule L W]
  [LieModule R L W]

/-- The trivial Drinfeld–Yetter module on a module on which the Lie algebra acts by zero: its
coaction is zero too.

See more: standard notion (Etingof–Kazhdan, Quantization of Lie bialgebras, II) -/
def trivial (B : LieBialgebra R L) (V : Type*) [AddCommGroup V] [Module R V]
    [LieRingModule L V] [LieModule R L V] [LieModule.IsTrivial L V] : DrinfeldYetterModule B V where
  coaction := 0
  comodule := by simp
  coaction_lie x v := by
    have h : actionMap R L V = 0 := TensorProduct.ext' fun y w => by
      simp [actionMap, trivial_lie_zero]
    simp [h]

/-- A linear map `f` is a morphism of Drinfeld–Yetter modules over a homomorphism `φ` of the Lie
algebras when it commutes with the actions, `f (x · v) = φ x · f v`, and with the coactions,
`(φ ⊗ f) ρ = ρ f`. For the identity of `L` these are the morphisms of Drinfeld–Yetter modules over
one Lie bialgebra.

See more: standard notion (Etingof–Kazhdan, Quantization of Lie bialgebras, II) -/
structure IsHom {L' : Type*} [LieRing L'] [LieAlgebra R L'] {B' : LieBialgebra R L'}
    {V' : Type*} [AddCommGroup V'] [Module R V'] [LieRingModule L' V'] [LieModule R L' V']
    (φ : L →ₗ⁅R⁆ L') (M : DrinfeldYetterModule B V) (M' : DrinfeldYetterModule B' V')
    (f : V →ₗ[R] V') : Prop where
  map_lie : ∀ (x : L) (v : V), f ⁅x, v⁆ = ⁅φ x, f v⁆
  map_coaction : TensorProduct.map (φ : L →ₗ[R] L') f ∘ₗ M.coaction = M'.coaction ∘ₗ f

/-- The operator `Ω` on the tensor product of two Drinfeld–Yetter modules: with
`ρ v = ∑ v₁ ⊗ v₀` it sends `v ⊗ w` to `∑ v₀ ⊗ v₁ · w + ∑ w₁ · v ⊗ w₀`.

See more: etingof-kazhdan-quantization-lie-bialgebras p.28 -/
def casimir (M : DrinfeldYetterModule B V) (N : DrinfeldYetterModule B W) :
    V ⊗[R] W →ₗ[R] V ⊗[R] W :=
  (actionMap R L W).lTensor V ∘ₗ (TensorProduct.leftComm R L V W).toLinearMap ∘ₗ
      (TensorProduct.assoc R L V W).toLinearMap ∘ₗ M.coaction.rTensor W +
    (actionMap R L V).rTensor W ∘ₗ (TensorProduct.assoc R L V W).symm.toLinearMap ∘ₗ
      (TensorProduct.leftComm R V L W).toLinearMap ∘ₗ N.coaction.lTensor V

end DrinfeldYetterModule

end Published.LieBialgebra
