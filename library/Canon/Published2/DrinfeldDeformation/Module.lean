/-
Deformation of representations along an isomorphism of the quantum group with `U(𝔤)[[h]]`.
-/
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Lie.UniversalEnveloping
import Canon.Lemmas.Hadic.ModuleRestrict

/-!
# Deformation of representations

Let `A` be an algebra over the power series ring `k⟦X⟧`, `h = X`, for instance a quantum group
`U_h(𝔤)`, with an isomorphism `ψ` to the algebra `S[[h]]` of formal series over a `k`-algebra `S`,
for instance the enveloping algebra of `𝔤`.  Through `ψ` every module over `S[[h]]` is a module
over `A`, and a module `V` over `S` gives the module `V[[h]]` over `A`.

* `Published2.DrinfeldDeformation.deform ψ X`: the module `X` over `B` as a module over `A`.
* `Published2.DrinfeldDeformation.deformEquivalence ψ`: this is an equivalence of categories.
* `Published2.DrinfeldDeformation.formalDeformation ψ ρ`: the representation `V[[h]]` of the
  quantum group that the representation `ρ` of `𝔤` on `V` gives.
* `Published2.DrinfeldDeformation.formalDeformationFunctor ψ`: the functor from the modules over
  `S` to the modules over `A`.
-/

universe u v w

open CategoryTheory PowerSeries

attribute [local instance] LieRing.ofAssociativeRing

namespace Published2.DrinfeldDeformation

open Hadic TopologicallyFreeModule

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A] {B : Type w} [Ring B]
  [Algebra k⟦X⟧ B]

/-- The module over `A` that a topologically free module `V[[h]]` over `B` becomes through an
isomorphism `ψ : A ≃ B` of algebras over the power series in `h`: an element `a` of `A` acts on
`V[[h]]` as `ψ a`.  For the isomorphism of a quantum group `U_h(𝔤)` with `U(𝔤)[[h]]` it is the
representation of the quantum group obtained by letting the generators `E i` and `F i` act as the
series over `U(𝔤)` that are their images.

See more: egno-tensor-categories p.286 -/
noncomputable def deform (ψ : A ≃ₐ[k⟦X⟧] B) (X : TopologicallyFreeModule k B) :
    TopologicallyFreeModule k A :=
  (restrict ψ.toAlgHom).obj X

/-- The equivalence between the categories of topologically free modules over two isomorphic
algebras over the power series in `h`: it sends a module `V[[h]]` over `B` to the module
`deform ψ (V[[h]])` over `A` and leaves the series of linear maps that are the morphisms as they
are; its inverse does the same with the inverse of `ψ`, and the composites are the identity
functors by the identity of `V[[h]]`.

See more: egno-tensor-categories p.286 -/
noncomputable def deformEquivalence (ψ : A ≃ₐ[k⟦X⟧] B) :
    TopologicallyFreeModule k B ≌ TopologicallyFreeModule k A where
  functor := restrict ψ.toAlgHom
  inverse := restrict ψ.symm.toAlgHom
  unitIso := NatIso.ofComponents
    (fun X => isoMkOfEq X _ fun b => congrArg X.ρ (ψ.apply_symm_apply b).symm)
    fun f => Subtype.ext ((FormalHom.const_id_comp f.1).trans (FormalHom.comp_const_id f.1).symm)
  counitIso := NatIso.ofComponents
    (fun X => (isoMkOfEq X ((restrict ψ.toAlgHom).obj ((restrict ψ.symm.toAlgHom).obj X)).ρ
      fun a => congrArg X.ρ (ψ.symm_apply_apply a).symm).symm)
    fun f => Subtype.ext ((FormalHom.const_id_comp f.1).trans (FormalHom.comp_const_id f.1).symm)
  functor_unitIso_comp _ := Subtype.ext (FormalHom.const_id_comp _)

/-- The **deformation of a representation** `ρ` of the Lie algebra `𝔤` on a free `k`-module `V`
through an isomorphism `ψ` from an algebra `A` over the power series in `h`, such as the quantum
group `U_h(𝔤)`, to the algebra `U(𝔤)[[h]]`: the module `V[[h]]` of formal series with coefficients
in `V`, on which an element `a` of `A` acts as the series `ψ a` over the enveloping algebra,
coefficient by coefficient.

See more: egno-tensor-categories p.286
See more: le-murakami-universal-vk p.21
See more: le-murakami-universal-vk p.22 -/
noncomputable def formalDeformation {g : Type*} [LieRing g] [LieAlgebra k g]
    (ψ : A ≃ₐ[k⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra k g)) {V : Type u} [AddCommGroup V]
    [Module k V] [Module.Free k V] (ρ : g →ₗ⁅k⁆ Module.End k V) : TopologicallyFreeModule k A :=
  deform ψ ⟨V, FormalSeries.map (UniversalEnvelopingAlgebra.lift k ρ)⟩

open scoped ModuleCat in
/-- The **deformation functor** of an isomorphism `ψ` from an algebra `A` over the power series in
`h`, such as the quantum group `U_h(𝔤)`, to the algebra `S[[h]]` of formal series over an algebra
`S` over a field, such as the enveloping algebra of `𝔤`: it sends a module `V` over `S` to the
module `V[[h]]` over `A`, on which an element `a` acts as the series `ψ a` over `S`, coefficient by
coefficient, and a homomorphism `V → W` to the same map on coefficients.

See more: egno-tensor-categories p.286 -/
noncomputable def formalDeformationFunctor {k : Type u} [Field k] {A : Type v} [Ring A]
    [Algebra k⟦X⟧ A] {S : Type w} [Ring S] [Algebra k S] (ψ : A ≃ₐ[k⟦X⟧] FormalSeries S) :
    ModuleCat.{u} S ⥤ TopologicallyFreeModule k A where
  obj V := deform ψ ⟨V, FormalSeries.map (Algebra.lsmul k k V)⟩
  map f := ⟨FormalHom.const (f.hom.restrictScalars k), fun a =>
    FormalHom.const_comp_eq_comp_const fun n => LinearMap.ext fun v =>
      f.hom.map_smul (coeff n (FormalSeries.toPowerSeries (ψ a))) v⟩
  map_id _ := rfl
  map_comp f f' := Subtype.ext
    (FormalHom.const_comp_const (f'.hom.restrictScalars k) (f.hom.restrictScalars k)).symm

end Published2.DrinfeldDeformation
