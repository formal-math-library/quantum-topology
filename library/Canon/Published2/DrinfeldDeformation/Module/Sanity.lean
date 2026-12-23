/-
Tests for the deformation of representations.
-/
import Canon.Lemmas.Links2.QuantumGroup.SlTwoTrivial
import Canon.Published2.DrinfeldDeformation.Module
import Canon.Published2.DrinfeldDeformation.Trivialisation
import Canon.Published2.UhUniversal

/-!
# Tests for the deformation of representations

* `deform_refl`, `deform_trans`: deformation along the identity and along a composite.
* `finrank_deform`, `finrank_formalDeformationFunctor`: deformation keeps the dimension.
* `deformEquivalence_map`, `deformEquivalence_unit`: the equivalence leaves the series of linear
  maps that are the morphisms as they are, and its unit is the identity of `V[[h]]`.
* `deform_ρ_eq_lift`: the quantum group acts on the deformed module by the homomorphism that the
  operators of its generators give.
* `constantCoeff_formalDeformation`: modulo `h` the generators of the quantum group act on the
  deformation of a representation as the Chevalley generators act on the representation.
* `formalDeformation_H`: if the isomorphism fixes the Cartan generators, then these act as on the
  representation, to all orders in `h`, so that the weights are the same.
* `exists_formalDeformation_slTwo`: every representation of `sl₂` has such a deformation.
* `formalDeformationFunctor_obj`: the functor sends a module to its deformation.
* `formalDeformationFunctor_faithful`, `not_formalDeformationFunctor_full`: the functor is faithful
  and not full: the multiplication by `h` is no homomorphism of representations of `𝔤`.
-/

namespace Published2.DrinfeldDeformation.ModuleSanity

universe u v w

open CategoryTheory PowerSeries Hadic TopologicallyFreeModule QuantumGroup FormalSeries

section Restrict

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A] {B : Type w} [Ring B]
  [Algebra k⟦X⟧ B]

/-- The deformation along the identity is the module itself. -/
theorem deform_refl (X : TopologicallyFreeModule k A) : deform AlgEquiv.refl X = X :=
  rfl

/-- The deformation keeps the rank. -/
theorem finrank_deform (ψ : A ≃ₐ[k⟦X⟧] B) (X : TopologicallyFreeModule k B) :
    Module.finrank k (deform ψ X).V = Module.finrank k X.V :=
  rfl

/-- The deformation along a composite is the composite of the deformations. -/
theorem deform_trans {B' : Type*} [Ring B'] [Algebra k⟦X⟧ B'] (ψ : A ≃ₐ[k⟦X⟧] B)
    (ψ' : B ≃ₐ[k⟦X⟧] B') (X : TopologicallyFreeModule k B') :
    deform (ψ.trans ψ') X = deform ψ (deform ψ' X) :=
  rfl

/-- The equivalence is the deformation on modules. -/
theorem deformEquivalence_obj (ψ : A ≃ₐ[k⟦X⟧] B) (X : TopologicallyFreeModule k B) :
    (deformEquivalence ψ).functor.obj X = deform ψ X :=
  rfl

/-- The equivalence leaves the series of linear maps that are the morphisms as they are. -/
theorem deformEquivalence_map (ψ : A ≃ₐ[k⟦X⟧] B) {X Y : TopologicallyFreeModule k B} (f : X ⟶ Y) :
    ((deformEquivalence ψ).functor.map f).1 = f.1 :=
  rfl

/-- The composite of the equivalence and its inverse is the identity by the identity of `V[[h]]`. -/
theorem deformEquivalence_unit (ψ : A ≃ₐ[k⟦X⟧] B) (X : TopologicallyFreeModule k B) :
    ((deformEquivalence ψ).unit.app X).1 = FormalHom.const LinearMap.id :=
  rfl

end Restrict

section Quantum

variable {k : Type u} [CommRing k] [Algebra ℚ k] {I : Type*} {C : CartanDatum I} {t : k⟦X⟧}
  {g : Type*} [LieRing g] [LieAlgebra k g]
  {ψ : UhB k C t ≃ₐ[k⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra k g)} {e f x : I → g}
  {V : Type u} [AddCommGroup V] [Module k V] [Module.Free k V]

attribute [local instance] LieRing.ofAssociativeRing

/-- The action of the quantum group on the deformed module is the homomorphism that the operators of
its generators give by the universal property of the quantum group. -/
theorem deform_ρ_eq_lift {B : Type*} [Ring B] [Algebra k⟦X⟧ B] (ψ : UhB k C t ≃ₐ[k⟦X⟧] B)
    (X : TopologicallyFreeModule k B)
    (h : UhUniversal.SatisfiesRelations C t (fun i => X.ρ (ψ (UhB.E k C t i)))
      (fun i => X.ρ (ψ (UhB.F k C t i))) fun i => X.ρ (ψ (UhB.H k C t i))) :
    (deform ψ X).ρ = UhUniversal.lift C t h := by
  refine UhB.hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
  · exact (UhB.lift_E _ _ _ (UhB.preEval_eq_zero_of_relations _ _ _ h.1 h.2 h.3 h.4 h.5 h.6 h.7)
      i).symm
  · exact (UhB.lift_F _ _ _ (UhB.preEval_eq_zero_of_relations _ _ _ h.1 h.2 h.3 h.4 h.5 h.6 h.7)
      i).symm
  · exact (UhB.lift_H _ _ _ (UhB.preEval_eq_zero_of_relations _ _ _ h.1 h.2 h.3 h.4 h.5 h.6 h.7)
      i).symm

/-- Modulo `h` the generators of the quantum group act on the deformation of a representation as
the Chevalley generators act on the representation. -/
theorem constantCoeff_formalDeformation (h : IsTrivialisation ψ e f x)
    (ρ : g →ₗ⁅k⁆ Module.End k V) (i : I) :
    constantCoeff (toPowerSeries ((formalDeformation ψ ρ).ρ (UhB.E k C t i))) = ρ (e i) ∧
      constantCoeff (toPowerSeries ((formalDeformation ψ ρ).ρ (UhB.F k C t i))) = ρ (f i) ∧
      constantCoeff (toPowerSeries ((formalDeformation ψ ρ).ρ (UhB.H k C t i))) = ρ (x i) := by
  have key : ∀ u y, constantCoeff (toPowerSeries (ψ u)) = UniversalEnvelopingAlgebra.ι k y →
      constantCoeff (toPowerSeries ((formalDeformation ψ ρ).ρ u)) = ρ y := fun u y hu => by
    rw [← coeff_zero_eq_constantCoeff_apply] at hu ⊢
    exact (coeff_map (UniversalEnvelopingAlgebra.lift k ρ).toRingHom 0 (toPowerSeries (ψ u))).trans
      ((congrArg (UniversalEnvelopingAlgebra.lift k ρ) hu).trans
        (UniversalEnvelopingAlgebra.lift_ι_apply k ρ y))
  exact ⟨key _ _ (h i).1, key _ _ (h i).2.1, key _ _ (h i).2.2⟩

/-- If the isomorphism fixes the Cartan generators, then they act on the deformation of a
representation as on the representation, to all orders in `h`. -/
theorem formalDeformation_H (h : FixesCartan ψ x) (ρ : g →ₗ⁅k⁆ Module.End k V) (i : I) :
    toPowerSeries ((formalDeformation ψ ρ).ρ (UhB.H k C t i)) = PowerSeries.C (ρ (x i)) :=
  (congrArg (PowerSeries.map (UniversalEnvelopingAlgebra.lift k ρ).toRingHom) (h i)).trans
    ((PowerSeries.map_C _ _).trans
      (congrArg PowerSeries.C (UniversalEnvelopingAlgebra.lift_ι_apply k ρ (x i))))

open LieAlgebra in
/-- Every representation of `sl₂` has a deformation on which `H` acts as `h` does, and `E` acts as
`e` modulo `h`. -/
theorem exists_formalDeformation_slTwo {K : Type u} [Field K] [CharZero K] [Algebra ℚ K] (t : K⟦X⟧)
    (ht : constantCoeff t ≠ 0) {W : Type u} [AddCommGroup W] [Module K W]
    (ρ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K W) :
    ∃ ψ : UhB K (CartanDatum.typeA 1) t ≃ₐ[K⟦X⟧]
        FormalSeries (UniversalEnvelopingAlgebra K (SpecialLinear.sl (Fin 2) K)),
      constantCoeff (toPowerSeries ((formalDeformation ψ ρ).ρ (UhB.E K _ t 0))) =
          ρ ((Sl2Chevalley.basisFin K).e 0) ∧
        toPowerSeries ((formalDeformation ψ ρ).ρ (UhB.H K _ t 0)) =
          PowerSeries.C (ρ ((Sl2Chevalley.basisFin K).h 0)) := by
  obtain ⟨ψ, hE, hF, hH⟩ := SlTwoTrivial.exists_algEquiv t ht
  have h : IsTrivialisation ψ (Sl2Chevalley.basisFin K).e (Sl2Chevalley.basisFin K).f
      (Sl2Chevalley.basisFin K).h := fun i =>
    ⟨hE i, by rw [hF, constantCoeff_C], by rw [hH, constantCoeff_C]⟩
  exact ⟨ψ, (constantCoeff_formalDeformation h ρ 0).1, formalDeformation_H hH ρ 0⟩

end Quantum

section Functor

open scoped ModuleCat

variable {K : Type u} [Field K] {A : Type v} [Ring A] [Algebra K⟦X⟧ A]

attribute [local instance] LieRing.ofAssociativeRing in
/-- The functor sends a module over the enveloping algebra to the deformation of the representation
of the Lie algebra on it. -/
theorem formalDeformationFunctor_obj {g : Type w} [LieRing g] [LieAlgebra K g]
    (ψ : A ≃ₐ[K⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra K g))
    (V : ModuleCat.{u} (UniversalEnvelopingAlgebra K g)) :
    (formalDeformationFunctor ψ).obj V =
      formalDeformation ψ ((Algebra.lsmul K K V : _ →ₐ[K] Module.End K V).toLieHom.comp
        (UniversalEnvelopingAlgebra.ι K)) := by
  have h : (Algebra.lsmul K K V : UniversalEnvelopingAlgebra K g →ₐ[K] Module.End K V) =
      UniversalEnvelopingAlgebra.lift K
        ((Algebra.lsmul K K V : UniversalEnvelopingAlgebra K g →ₐ[K] Module.End K V).toLieHom.comp
          (UniversalEnvelopingAlgebra.ι K)) :=
    (UniversalEnvelopingAlgebra.lift_unique K _ _).mp rfl
  rw [formalDeformation, ← h]
  rfl

variable {S : Type w} [Ring S] [Algebra K S] (ψ : A ≃ₐ[K⟦X⟧] FormalSeries S)

/-- The deformation functor keeps the dimension. -/
theorem finrank_formalDeformationFunctor (V : ModuleCat.{u} S) :
    Module.finrank K ((formalDeformationFunctor ψ).obj V).V = Module.finrank K V :=
  rfl

/-- The deformation functor is faithful. -/
theorem formalDeformationFunctor_faithful : (formalDeformationFunctor ψ).Faithful where
  map_injective h := ModuleCat.hom_ext <| LinearMap.ext fun v =>
    DFunLike.congr_fun (congrFun (congrArg Subtype.val h) 0) v

/-- The deformation functor is not full, as soon as there is a module that is not zero: the
multiplication by `h` is a homomorphism of modules over `A` only. -/
theorem not_formalDeformationFunctor_full (V : ModuleCat.{u} S) [Nontrivial V] :
    ¬ (formalDeformationFunctor ψ).Full := by
  intro h
  let f : (formalDeformationFunctor ψ).obj V ⟶ (formalDeformationFunctor ψ).obj V :=
    ⟨FormalHom.ofSeries (toPowerSeries (algebraMap K⟦X⟧ (FormalSeries (Module.End K V)) X)),
      fun a => intertwines_ofSeries (V := V) (Algebra.commutes (A := FormalSeries (Module.End K V))
        X (FormalSeries.map (Algebra.lsmul K K V) (ψ a)))⟩
  obtain ⟨f', hf'⟩ := h.map_surjective f
  have h1 : (0 : Module.End K V) = coeff 1 (PowerSeries.map (algebraMap K (Module.End K V)) X) :=
    congrFun (congrArg Subtype.val hf') 1
  rw [PowerSeries.map_X, coeff_one_X] at h1
  exact zero_ne_one h1

end Functor

end Published2.DrinfeldDeformation.ModuleSanity
