/-
The comparison of tensor products along a twist of the coproduct.
-/
import Canon.Published2.DrinfeldDeformation.Module

/-!
# Deformation of representations and tensor products

Let `ψ : A ≃ B` be an isomorphism of algebras over the power series in `h`, each with a coproduct,
that carries the coproduct of `A` to the twist of the coproduct of `B` by an invertible element `J`
of `B ⊗̂ B`.  The tensor product of two modules over `B` is then the same, read over `A`, whether it
is formed before or after the passage to `A`, up to the action of `J`.

* `Published2.DrinfeldDeformation.tensorComparison ψ J h X Y`: the isomorphism given by `J`.
-/

universe u v w

open CategoryTheory PowerSeries
open scoped TensorProduct

namespace Published2.DrinfeldDeformation

open Hadic TopologicallyFreeModule

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A] {B : Type w} [Ring B]
  [Algebra k⟦X⟧ B]

/-- The isomorphism from a topologically free module `V[[h]]` to the module with the same constant
terms and the action `ρ'`, given by an invertible series `r` of endomorphisms of `V` that
intertwines the two actions. -/
private noncomputable def isoOfUnit (X : TopologicallyFreeModule k A)
    (ρ' : A →ₐ[k⟦X⟧] FormalSeries (Module.End k X.V)) (r : (FormalSeries (Module.End k X.V))ˣ)
    (h : ∀ a, ↑r * X.ρ a = ρ' a * ↑r) : X ≅ ⟨X.V, ρ'⟩ where
  hom := ⟨FormalHom.ofSeries (FormalSeries.toPowerSeries ↑r), fun a => intertwines_ofSeries (h a)⟩
  inv := ⟨FormalHom.ofSeries (FormalSeries.toPowerSeries ↑r⁻¹), fun a => intertwines_ofSeries
    (by rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, h a, mul_assoc, Units.mul_inv, mul_one])⟩
  hom_inv_id := Subtype.ext ((FormalHom.ofSeries_mul _ _).symm.trans
    (by rw [← map_mul, Units.inv_mul, map_one, FormalHom.ofSeries_one]; rfl))
  inv_hom_id := Subtype.ext ((FormalHom.ofSeries_mul _ _).symm.trans
    (by rw [← map_mul, Units.mul_inv, map_one, FormalHom.ofSeries_one]; rfl))

private theorem map_mul_map_conj {R S F : Type*} [Ring R] [Ring S] [FunLike F R S]
    [RingHomClass F R S] (T : F) (J : Rˣ) (d : R) : T ↑J * T (↑J⁻¹ * d * ↑J) = T d * T ↑J := by
  rw [← map_mul, mul_assoc, Units.mul_inv_cancel_left, map_mul]

/-- Let `ψ : A ≃ B` be an isomorphism of algebras over the power series in `h` that carries the
coproduct `Δ` of `A` to the **twist** of the coproduct `Δ'` of `B` by an invertible element `J` of
`B ⊗̂ B`, so that `(ψ ⊗ ψ) (Δ a) = J⁻¹ * Δ' (ψ a) * J`.  The **comparison of tensor products** of
two topologically free modules `V[[h]]` and `W[[h]]` over `B` is the isomorphism of modules over `A`
from the tensor product over `Δ` of the two modules over `A` that they become through `ψ`, to the
module over `A` that their tensor product over `Δ'` becomes.  It is the action of `J` on
`(V ⊗ W)[[h]]`, its first factor on `V` and its second on `W`.

For `A = U_h(𝔤)` and `B = U(𝔤)[[h]]` these isomorphisms make the deformation of representations
compatible with tensor products.

See more: egno-tensor-categories p.132 -/
noncomputable def tensorComparison (ψ : A ≃ₐ[k⟦X⟧] B) {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {Δ' : B →ₐ[k⟦X⟧] completedTensor k B B} (J : (completedTensor k B B)ˣ)
    (h : ∀ a, completedTensorMap k ψ.toAlgHom ψ.toAlgHom (Δ a) = ↑J⁻¹ * Δ' (ψ a) * ↑J)
    (X Y : TopologicallyFreeModule k B) :
    tensorObj Δ (deform ψ X) (deform ψ Y) ≅ deform ψ (tensorObj Δ' X Y) :=
  isoOfUnit (tensorObj Δ (deform ψ X) (deform ψ Y))
    ((deform ψ (tensorObj Δ' X Y)).ρ : A →ₐ[k⟦X⟧] FormalSeries (Module.End k (X.V ⊗[k] Y.V)))
    (Units.map (tensorAction X Y : completedTensor k B B →*
      FormalSeries (Module.End k (X.V ⊗[k] Y.V))) J)
    fun a => (congrArg (tensorAction X Y ↑J * ·) ((tensorAction_restrict ψ.toAlgHom X Y (Δ a)).trans
      (congrArg (tensorAction X Y) (h a)))).trans (map_mul_map_conj (tensorAction X Y) J (Δ' (ψ a)))

end Published2.DrinfeldDeformation
