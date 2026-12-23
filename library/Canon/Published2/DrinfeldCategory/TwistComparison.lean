/-
The comparison of tensor products of modules that belongs to a twist of a coproduct.
-/
import Canon.Published2.DrinfeldCategory.EnvelopingModule

/-!
# Twisted coproducts and tensor products of topologically free modules

The algebra `U(g)[[ℏ]]` has other coproducts than the usual one, among them those that come from it
by a twist with a series `F` over `U(g) ⊗ U(g)`.  For a semisimple Lie algebra `g` in characteristic
zero, every quantum enveloping algebra of `g` is isomorphic to one of these.  The tensor product of
two modules depends on the coproduct, and the action of `F⁻¹` compares the tensor product for the
twisted coproduct with the usual one.

## Main definitions

* `Published2.DrinfeldCategory.twistTensorIso`: the comparison of the tensor products.
* `Published2.DrinfeldCategory.twistUnitIso`: the comparison of the unit objects.
-/

universe u

open CategoryTheory PowerSeries TopologicallyFreeLieModule
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace Published2.DrinfeldCategory

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

variable {Δ : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧]
    Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
      (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))}
  {F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}

private theorem comp_actSeries₂ (X Y : TopologicallyFreeLieModule k g)
    {a b : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)} (h : a * b = 1) :
    FormalHom.comp (FormalHom.ofSeries (actSeries₂ X Y a)) (FormalHom.ofSeries (actSeries₂ X Y b)) =
      FormalHom.const LinearMap.id := by
  rw [← FormalHom.ofSeries_mul, ← map_mul, h, map_one, FormalHom.ofSeries_one]

/-- The comparison of tensor products that belongs to a twist `F`, an invertible series over
`U(g) ⊗ U(g)`.  Let `Δ` be the coproduct of `U(g)[[ℏ]]` twisted by `F`, so that
`Δ(x) = F Δ₀(x) F⁻¹` for the usual coproduct `Δ₀`.  The two modules `X` and `Y` of `g` have a tensor
product `X ⊗ Y` as modules over `U(g)[[ℏ]]` with `Δ` and another one as modules of `g`.  The
isomorphism from the first to the second is the action of `F⁻¹`, with the first factor acting on `X`
and the second on `Y`.

See more: egno-tensor-categories p.129 ; egno-tensor-categories p.128
Convention: the source's twist is `J = F⁻¹`, with the coproduct `J⁻¹ Δ₀ J`; it is applied to the bialgebra `U(g)[[ℏ]]`, and the modules are topologically free. -/
noncomputable def twistTensorIso
    (hΔ : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (Δ x) =
        F.1 * PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom x * F⁻¹.1)
    (X Y : TopologicallyFreeLieModule k g) :
    Hadic.TopologicallyFreeModule.tensorObj Δ (envelopingModule.obj X) (envelopingModule.obj Y) ≅
      envelopingModule.obj (tensorObj X Y) where
  hom := ⟨FormalHom.ofSeries (actSeries₂ X Y F⁻¹.1), intertwines_inv X Y hΔ⟩
  inv := ⟨FormalHom.ofSeries (actSeries₂ X Y F.1), fun x => (intertwines_inv X Y hΔ x).inverse
    (comp_actSeries₂ X Y F.mul_inv) (comp_actSeries₂ X Y F.inv_mul)⟩
  hom_inv_id := Subtype.ext (comp_actSeries₂ X Y F.mul_inv)
  inv_hom_id := Subtype.ext (comp_actSeries₂ X Y F.inv_mul)

private theorem intertwines_unit
    {ε : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧] k⟦X⟧}
    (hε : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      ε x = PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom x)
    (x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) :
    Hadic.Intertwines (FormalHom.const (LinearEquiv.refl k k).toLinearMap)
      ((Hadic.TopologicallyFreeModule.unit ε).ρ x) (extendSeries (unit k g).act x) := by
  rw [extendSeries_act_unit, ← hε]
  exact Hadic.intertwines_id _

/-- The comparison of unit objects.  The unit object of the modules over `U(g)[[ℏ]]` is `k[[ℏ]]`
with the action through the counit `ε`.  When `ε` is the usual counit, which vanishes on `g`, this
is the trivial module of `g`, and the isomorphism is the identity of `k[[ℏ]]`.

See more: egno-tensor-categories p.128 -/
noncomputable def twistUnitIso
    {ε : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧] k⟦X⟧}
    (hε : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      ε x = PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom x) :
    Hadic.TopologicallyFreeModule.unit ε ≅ envelopingModule.obj (unit k g) :=
  Hadic.TopologicallyFreeModule.isoOfLinearEquiv (LinearEquiv.refl k k) (intertwines_unit hε)

end Published2.DrinfeldCategory
