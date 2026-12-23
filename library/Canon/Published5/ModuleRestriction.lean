/-
The monoidal structure of the restriction of topologically free modules along an algebra map.
-/
import Canon.Published5.ModuleRestriction.Functor

/-!
# Restriction of topologically free modules along an algebra map

Let `A` and `B` be algebras over `k⟦X⟧`, `h = X`, and `φ* = restriction φ` the restriction functor
along an algebra map `φ : A → B`.  Let `A` and `B` have coproducts `Δ`, `Δ'` and counits `ε`, `ε'`
with values in the completed tensor squares and in `k⟦X⟧`.  When `φ` respects the coproducts, the
tensor product of two restricted modules is the restriction of their tensor product; when it
respects the counits, the unit module `k[[h]]` of `A` is the restriction of that of `B`.  For a map
of bialgebras these two isomorphisms make `φ*` a monoidal functor.

## Main definitions

* `Published5.restrictionTensorIso hφ M N`: the isomorphism `φ*M ⊗ φ*N ≅ φ*(M ⊗ N)`.
* `Published5.restrictionUnitIso hφ`: the isomorphism from the unit module of `A` to the
  restriction of the unit module of `B`.

## See more

* C. Kassel, *Quantum groups*, Graduate Texts in Mathematics 155.
-/

universe u v w

open CategoryTheory PowerSeries
open scoped TensorProduct

namespace Published5

open Hadic TopologicallyFreeModule

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A] {B : Type w} [Ring B]
  [Algebra k⟦X⟧ B] {φ : A →ₐ[k⟦X⟧] B}

/-- An element `z` of `A ⊗̂ A` acts on `φ*M ⊗ φ*N` as `(φ ⊗̂ φ) z` does on `M ⊗ N`: the identity
of `(V ⊗ W)[[h]]` intertwines the two actions. -/
theorem intertwines_tensorAction_restriction (M N : TopologicallyFreeModule k B)
    (z : completedTensor k A A) :
    Intertwines (FormalHom.const (LinearEquiv.refl k (M.V ⊗[k] N.V)).toLinearMap)
      (tensorAction ((restriction φ).obj M) ((restriction φ).obj N) z)
      (tensorAction M N (completedTensorMap k φ φ z)) := by
  refine intertwines_of_toCompletion (tensorAction ((restriction φ).obj M) ((restriction φ).obj N))
    ((tensorAction M N).comp (completedTensorMap k φ φ)) _ (fun s => ?_) z
  induction s using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero, map_zero]
    exact intertwines_zero _
  | tmul a b =>
    have h : ((tensorAction M N).comp (completedTensorMap k φ φ)) (tmul k a b) =
        tensorAction M N (tmul k (φ a) (φ b)) :=
      congrArg (tensorAction M N) (completedTensorMap_tmul k φ φ a b)
    change Intertwines _ (tensorAction _ _ (tmul k a b))
      (((tensorAction M N).comp (completedTensorMap k φ φ)) (tmul k a b))
    rw [h, tensorAction_tmul, tensorAction_tmul]
    exact intertwines_id _
  | add s s' hs hs' =>
    rw [map_add, map_add, map_add]
    exact hs.add hs'

/-- When `φ` respects the coproducts, the identity of `(V ⊗ W)[[h]]` commutes with the actions of
`A` on `φ*M ⊗ φ*N` and on `φ*(M ⊗ N)`. -/
theorem intertwines_tensorObj_restriction {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {Δ' : B →ₐ[k⟦X⟧] completedTensor k B B}
    (hφ : ∀ a, Δ' (φ a) = completedTensorMap k φ φ (Δ a)) (M N : TopologicallyFreeModule k B)
    (a : A) :
    Intertwines (FormalHom.const (LinearEquiv.refl k (M.V ⊗[k] N.V)).toLinearMap)
      ((tensorObj Δ ((restriction φ).obj M) ((restriction φ).obj N)).ρ a)
      (((restriction φ).obj (tensorObj Δ' M N)).ρ a) := by
  have h := intertwines_tensorAction_restriction (φ := φ) M N (Δ a)
  rw [← hφ a] at h
  exact h

/-- When `φ` respects the counits, the identity of `k[[h]]` commutes with the actions of `A` on its
own unit module and on the restriction of the unit module of `B`. -/
theorem intertwines_unit_restriction {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {ε' : B →ₐ[k⟦X⟧] k⟦X⟧}
    (hφ : ∀ a, ε' (φ a) = ε a) (a : A) :
    Intertwines (FormalHom.const (LinearEquiv.refl k k).toLinearMap) ((unit ε).ρ a)
      (((restriction φ).obj (unit ε')).ρ a) := by
  have h : ((restriction φ).obj (unit ε')).ρ a = (unit ε).ρ a :=
    congrArg (algebraMap k⟦X⟧ (FormalSeries (Module.End k k))) (hφ a)
  rw [h]
  exact intertwines_id _

/-- The **tensor isomorphism** `φ*M ⊗ φ*N ≅ φ*(M ⊗ N)` of the restriction functor along an algebra
map `φ : A → B` that respects the coproducts, `Δ' (φ a) = (φ ⊗̂ φ)(Δ a)`.  For `M = V[[h]]` and
`N = W[[h]]` both sides are the module `(V ⊗ W)[[h]]`, on which `a` acts as `(φ ⊗̂ φ)(Δ a)` on the
left and as `Δ' (φ a)` on the right, and the isomorphism is the identity map.

Original citation: Kassel, Quantum Groups.
See more: standard notion (Flake, Laugwitz, Posur, Projection formulas and induced functors on centers of
monoidal categories, arXiv:2402.10094, Section 7: restriction along a morphism of bialgebras is a
tensor functor) -/
noncomputable def restrictionTensorIso {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {Δ' : B →ₐ[k⟦X⟧] completedTensor k B B}
    (hφ : ∀ a, Δ' (φ a) = completedTensorMap k φ φ (Δ a)) (M N : TopologicallyFreeModule k B) :
    tensorObj Δ ((restriction φ).obj M) ((restriction φ).obj N) ≅
      (restriction φ).obj (tensorObj Δ' M N) :=
  isoOfLinearEquiv (LinearEquiv.refl k (M.V ⊗[k] N.V)) (intertwines_tensorObj_restriction hφ M N)

/-- The **unit isomorphism** of the restriction functor along an algebra map `φ : A → B` that
respects the counits, `ε' (φ a) = ε a`: the isomorphism from the unit module of `A` to the
restriction of the unit module of `B`.  Both are the module `k[[h]]`, on which `a` acts by the
scalar `ε a` and by the scalar `ε' (φ a)`, and the isomorphism is the identity map of `k[[h]]`.

Original citation: Kassel, Quantum Groups.
See more: standard notion (Flake, Laugwitz, Posur, Projection formulas and induced functors on centers of
monoidal categories, arXiv:2402.10094, Section 7: restriction along a morphism of bialgebras is a
tensor functor) -/
noncomputable def restrictionUnitIso {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {ε' : B →ₐ[k⟦X⟧] k⟦X⟧}
    (hφ : ∀ a, ε' (φ a) = ε a) : unit ε ≅ (restriction φ).obj (unit ε') :=
  isoOfLinearEquiv (LinearEquiv.refl k k) (intertwines_unit_restriction hφ)

end Published5
