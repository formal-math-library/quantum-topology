/-
The tensor structure of the deformation functor, from the representations of a Lie algebra to those
of a quantized enveloping algebra.
-/
import Canon.Lemmas.Hadic.ModuleRestrict
import Canon.Published5.DeformationFunctor.Basic

/-!
# The tensor structure of the deformation functor

Let `A` be an algebra over `k[[ℏ]]` with a coproduct `Δ : A → A ⊗̂ A`, such as the quantum group
`U_ℏ(g)` of a semisimple Lie algebra `g`, and let `ψ` be an isomorphism of algebras from `A` onto
`U(g)[[ℏ]]`.  Through `ψ` a representation `V[[ℏ]]` of `g` becomes a representation of `A`, its
deformation.  The isomorphism `ψ` does not respect the coproducts in general: for the quantum group
it carries `Δ` to a twist `x ↦ J⁻¹ Δ₀(x) J` of the coproduct `Δ₀` of `U(g)[[ℏ]]`, where `J` is an
invertible series over `U(g) ⊗ U(g)`.  The tensor product of the deformations of two
representations is then isomorphic to the deformation of their tensor product, not by the identity
but by the action of `J`.

## Main definitions

* `Published5.IsTwistedBy ψ Δ J`: the isomorphism `ψ` carries `Δ` to the twist of the coproduct of
  `U(g)[[ℏ]]` by `J`.
* `Published5.deformationTensorIso`: the isomorphism from the tensor product of two deformations
  to the deformation of the tensor product.

## See more

* V. G. Drinfeld, *Quasi-Hopf algebras*, Leningrad Math. J. 1 (1990)
* P. Etingof, D. Kazhdan, *Quantization of Lie bialgebras, I*, Sections 3.3, 6.3
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, Sections 5.12, 5.14, 8.27.7
-/

universe u v

open CategoryTheory PowerSeries
open scoped TensorProduct

namespace Published5

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]
  {A : Type v} [Ring A] [Algebra k⟦X⟧ A]
  (ψ : A ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
  (Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A)
  (J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)

/-- The isomorphism `ψ` from `A` onto `U(g)[[ℏ]]` carries the coproduct `Δ` of `A` to the twist
`x ↦ J⁻¹ Δ₀(x) J` of the coproduct `Δ₀` of `U(g)[[ℏ]]` by the invertible series `J`. -/
def IsTwistedBy : Prop :=
  ∀ a : A, Hadic.FormalSeries.toPowerSeries
      (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
        (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom (Δ a))) =
    ↑J⁻¹ * PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom
      (Hadic.FormalSeries.toPowerSeries (ψ a)) * ↑J

variable {ψ Δ J}

/-- An element of `A ⊗̂ A` acts on the tensor product of two deformations as its image among the
series over `U(g) ⊗ U(g)` does. -/
theorem tensorAction_deformation (X Y : TopologicallyFreeLieModule k g)
    (z : Hadic.completedTensor k A A) :
    Hadic.FormalSeries.toPowerSeries (Hadic.TopologicallyFreeModule.tensorAction
        ((deformation ψ).obj X) ((deformation ψ).obj Y) z) =
      TopologicallyFreeLieModule.actSeries₂ X Y (Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom z))) :=
  (congrArg Hadic.FormalSeries.toPowerSeries (DFunLike.congr_fun
    (Hadic.TopologicallyFreeModule.tensorAction_mk_comp ψ.toAlgHom
      (Hadic.FormalSeries.extend X.act) (Hadic.FormalSeries.extend Y.act)) z)).trans
    (TopologicallyFreeLieModule.toPowerSeries_tensorAction X Y _ _
      (Hadic.FormalSeries.toPowerSeries_extend X.act)
      (Hadic.FormalSeries.toPowerSeries_extend Y.act) _)

/-- An element `a` of `A` acts on the tensor product of two deformations as `J⁻¹ Δ₀(ψ a) J`
does. -/
theorem IsTwistedBy.tensorObj_ρ (h : IsTwistedBy ψ Δ J) (X Y : TopologicallyFreeLieModule k g)
    (a : A) :
    Hadic.FormalSeries.toPowerSeries ((Hadic.TopologicallyFreeModule.tensorObj Δ
        ((deformation ψ).obj X) ((deformation ψ).obj Y)).ρ a) =
      TopologicallyFreeLieModule.actSeries₂ X Y ↑J⁻¹ *
        TopologicallyFreeLieModule.actSeries₂ X Y
          (PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom
            (Hadic.FormalSeries.toPowerSeries (ψ a))) *
        TopologicallyFreeLieModule.actSeries₂ X Y ↑J := by
  rw [← map_mul, ← map_mul, ← h a]
  exact tensorAction_deformation X Y (Δ a)

/-- An element `a` of `A` acts on the deformation of a tensor product as `Δ₀(ψ a)` does. -/
theorem deformation_tensorObj_ρ (X Y : TopologicallyFreeLieModule k g) (a : A) :
    Hadic.FormalSeries.toPowerSeries
        (((deformation ψ).obj (TopologicallyFreeLieModule.tensorObj X Y)).ρ a) =
      TopologicallyFreeLieModule.actSeries₂ X Y
        (PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom
          (Hadic.FormalSeries.toPowerSeries (ψ a))) :=
  (TopologicallyFreeLieModule.toPowerSeries_seriesAction _ (ψ a)).symm.trans
    (TopologicallyFreeLieModule.toPowerSeries_seriesAction_tensorObj X Y (ψ a))

/-- The isomorphisms `J_{V,W}` of the **tensor structure of the deformation functor**: when `ψ`
carries the coproduct of `A` to the twist `x ↦ J⁻¹ Δ₀(x) J`, the action of `J` on `(V ⊗ W)[[ℏ]]` is
an isomorphism of representations of `A` from the tensor product of the deformations of `V[[ℏ]]`
and `W[[ℏ]]` to the deformation of their tensor product `(V ⊗ W)[[ℏ]]`.

See more: etingof-kazhdan-quantization-lie-bialgebras p.21
See more: egno-tensor-categories p.132
See more: egno-tensor-categories p.128
Convention: `J` need not satisfy the cocycle condition of a bialgebra twist, nor be `1` after the counit on either factor. -/
noncomputable def deformationTensorIso (h : IsTwistedBy ψ Δ J)
    (X Y : TopologicallyFreeLieModule k g) :
    Hadic.TopologicallyFreeModule.tensorObj Δ ((deformation ψ).obj X) ((deformation ψ).obj Y) ≅
      (deformation ψ).obj (TopologicallyFreeLieModule.tensorObj X Y) where
  hom := ⟨FormalHom.ofSeries (TopologicallyFreeLieModule.actSeries₂ X Y ↑J), fun a =>
    Hadic.intertwines_of_toPowerSeries (h.tensorObj_ρ X Y a) (deformation_tensorObj_ρ X Y a)
      (FormalHom.comp_ofSeries_conj_left _
        (TopologicallyFreeLieModule.actSeries₂_mul_inv X Y J))⟩
  inv := ⟨FormalHom.ofSeries (TopologicallyFreeLieModule.actSeries₂ X Y ↑J⁻¹), fun a =>
    Hadic.intertwines_of_toPowerSeries (deformation_tensorObj_ρ X Y a) (h.tensorObj_ρ X Y a)
      (FormalHom.comp_ofSeries_conj_right _
        (TopologicallyFreeLieModule.actSeries₂_mul_inv X Y J))⟩
  hom_inv_id := Subtype.ext (FormalHom.comp_ofSeries_of_mul_eq_one
    (TopologicallyFreeLieModule.actSeries₂_inv_mul X Y J))
  inv_hom_id := Subtype.ext (FormalHom.comp_ofSeries_of_mul_eq_one
    (TopologicallyFreeLieModule.actSeries₂_mul_inv X Y J))

end Published5
