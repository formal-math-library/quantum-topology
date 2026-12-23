/-
Tests for the centered bimodule category of module functors.
-/
import Canon.Lemmas.Links3.BraidedMorita.RegularModule
import Canon.Lemmas.PrTensor.CenteredTwist
import Canon.Lemmas.PrTensor.ZeroCentered
import Canon.Published3.BraidedMorita.ModuleFunctors
import Canon.TensorCat.BimoduleBalancedAction

/-!
# Tests for centered bimodules of module functors

* `Hom_C (C, N)` is `N`: the object `n` is the functor `c ↦ c ⊙ₗ n`.
* The centered structure is determined: a twist of the regular bimodule is not `Hom_C (C, C)`
  through this evaluation.
* The zero bimodule category is not `Hom_C (C, C)` unless the unit object of `C` is zero.
* The equivalence of `P` with `Hom_C (M, N)` commutes with the actions of `D` and of `E`.
* `Hom_C (M, N)` is unique up to an equivalence compatible with the evaluations.
-/

namespace Published3

open CategoryTheory MonoidalCategory PrTensor

open Functor.OplaxRightLinear TensorCat.BalancedFunctor BraidedMorita

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D E : CentralAlg A B}

/-- The cocontinuous `C`-module functors from `C` to a bimodule category `N` are the functors
`c ↦ c ⊙ₗ n` for the objects `n` of `N`. -/
theorem CocontinuousModuleFunctor.isEquivalence_regular {C E : TensCat k} (N : BimodCatB C E) :
    (CocontinuousModuleFunctor.ofBalanced
      (ofLeftAction k C.carrier N.carrier N.leftAction_bilinear.isRightExactBilinear)
      (ofLeftAction.bimoduleStructure k C.carrier E.carrier N.carrier
        N.leftAction_bilinear.isRightExactBilinear) N.leftAction_bilinear).IsEquivalence := by
  let G := CocontinuousModuleFunctor.ofBalanced
    (ofLeftAction k C.carrier N.carrier N.leftAction_bilinear.isRightExactBilinear)
    (ofLeftAction.bimoduleStructure k C.carrier E.carrier N.carrier
      N.leftAction_bilinear.isRightExactBilinear) N.leftAction_bilinear
  have h {n n' : N.carrier} (g : G.obj n ⟶ G.obj n') :
      ∃! f : n ⟶ n', ∀ c : C.carrier, c ⊴ₗ f = g.hom.natTrans.app c :=
    existsUnique_of_regular (fun c => g.hom.natTrans.app c)
      (fun f => g.hom.natTrans.naturality f) fun c c' => (g.hom.comm c c').symm
  have hf : G.Faithful := ⟨fun {_ _ a b} hab => (h (G.map a)).unique (fun _ => rfl)
    fun c => congrArg (fun t => t.hom.natTrans.app c) hab.symm⟩
  have hf' : G.Full := ⟨fun g => (h g).exists.imp fun f hf =>
    ObjectProperty.hom_ext _ (ModuleFunctor.hom_ext (NatTrans.ext (funext hf)))⟩
  have hs : G.EssSurj := ⟨fun F => by
    obtain ⟨e, he⟩ := exists_iso_of_regular F.obj.toFunctor
    exact ⟨F.obj.toFunctor.obj (𝟙_ C.carrier), ⟨ObjectProperty.isoMk _ (ModuleFunctor.isoMk e he)⟩⟩⟩
  exact ⟨hf, hf', hs⟩

namespace ModuleFunctorPresentation

/-- `Hom_C (C, N)` is `N`: the object `n` of `N` is the functor `c ↦ c ⊙ₗ n`, and the
structure isomorphisms are the associators of the two actions on `N`. -/
theorem exists_regular (N : CenteredBimod C E) :
    ∃ p : ModuleFunctorPresentation (CenteredBimod.regular C) N N,
      p.eval = ofLeftAction k C.carrier N.carrier
          N.toBimodCatB.leftAction_bilinear.isRightExactBilinear ∧
        HEq p.bimoduleStructure (ofLeftAction.bimoduleStructure k C.carrier E.carrier N.carrier
          N.toBimodCatB.leftAction_bilinear.isRightExactBilinear) := by
  refine ⟨⟨_, _, N.toBimodCatB.leftAction_bilinear,
    CocontinuousModuleFunctor.isEquivalence_regular N.toBimodCatB,
    fun p (c : C.carrier) n => ?_⟩, rfl, HEq.rfl⟩
  change c ⊴ₗ (N.centering p n).hom ≫
      (TensorCat.BimoduleCategory.middleAssocIso c n (E.functor.obj p).1).inv =
    (αₗ c (C.functor.obj p).1 n).inv ≫ ((C.functor.obj p).2.β c).inv ⊵ₗ n ≫
      (αₗ (C.functor.obj p).1 c n).hom ≫ (N.centering p (c ⊙ₗ n)).hom
  rw [N.centering_left]
  simp

/-- The centered structure of `Hom_C (C, C)` is that of the regular centered bimodule: the
tensor product of `C`, with the associators as structure isomorphisms, is the evaluation of
`Hom_C (C, C)` on the twist of the regular centered bimodule by `θ` exactly when `θ` is the
identity. -/
theorem exists_regular_twist_iff (C : CentralAlg A B) (θ : C.functor ≅ C.functor)
    [NatTrans.IsMonoidal θ.hom] :
    (∃ p : ModuleFunctorPresentation (CenteredBimod.regular C) (CenteredBimod.regular C)
        ((CenteredBimod.regular C).twist θ),
      p.eval = ofLeftAction k C.carrier C.carrier
          C.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.isRightExactBilinear ∧
        HEq p.bimoduleStructure (ofLeftAction.bimoduleStructure k C.carrier C.carrier C.carrier
          C.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.isRightExactBilinear)) ↔
      ∀ p : A.carrier × B.bop.carrier, θ.hom.app p = 𝟙 (C.functor.obj p) := by
  constructor
  · rintro ⟨⟨ev, s, _, _, h3⟩, rfl, hs⟩ p
    obtain rfl := eq_of_heq hs
    have h4 : 𝟙_ C.carrier ◁ ((θ.hom.app p).f ▷ 𝟙_ C.carrier ≫
          ((C.functor.obj p).2.β (𝟙_ C.carrier)).hom) ≫
            (α_ (𝟙_ C.carrier) (𝟙_ C.carrier) (C.functor.obj p).1).inv =
        (α_ (𝟙_ C.carrier) (C.functor.obj p).1 (𝟙_ C.carrier)).inv ≫
          ((C.functor.obj p).2.β (𝟙_ C.carrier)).inv ▷ 𝟙_ C.carrier ≫
            (α_ (C.functor.obj p).1 (𝟙_ C.carrier) (𝟙_ C.carrier)).hom ≫
              ((C.functor.obj p).2.β (𝟙_ C.carrier ⊗ 𝟙_ C.carrier)).hom :=
      h3 p (𝟙_ C.carrier) (𝟙_ C.carrier)
    have h5 : 𝟙_ C.carrier ◁ ((θ.hom.app p).f ▷ 𝟙_ C.carrier ≫
        ((C.functor.obj p).2.β (𝟙_ C.carrier)).hom) =
          𝟙_ C.carrier ◁ ((C.functor.obj p).2.β (𝟙_ C.carrier)).hom := by
      rw [← cancel_mono (α_ (𝟙_ C.carrier) (𝟙_ C.carrier) (C.functor.obj p).1).inv, h4,
        HalfBraiding.monoidal]
      simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]
    have h6 : (θ.hom.app p).f ▷ 𝟙_ C.carrier = 𝟙 (C.functor.obj p).1 ▷ 𝟙_ C.carrier := by
      rw [MonoidalCategory.id_whiskerRight,
        ← cancel_mono ((C.functor.obj p).2.β (𝟙_ C.carrier)).hom, Category.id_comp]
      exact (MonoidalCategory.whiskerLeft_iff _ _).1 h5
    exact Center.ext _ _ ((MonoidalCategory.whiskerRight_iff _ _).1 h6)
  · intro h
    obtain ⟨⟨ev, s, h1, h2, h3⟩, he⟩ := exists_regular (CenteredBimod.regular C)
    refine ⟨⟨ev, s, h1, h2, fun p m (x : C.carrier) => ?_⟩, he⟩
    have h6 : (((CenteredBimod.regular C).twist θ).centering p x).hom =
        ((CenteredBimod.regular C).centering p x).hom := by
      change (θ.hom.app p).f ▷ x ≫ ((C.functor.obj p).2.β x).hom = ((C.functor.obj p).2.β x).hom
      rw [h p]
      exact (congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _)).trans (Category.id_comp _)
    exact (congrArg (fun t => (ev.functor.obj m).map t ≫ _) h6).trans (h3 p m x)

section Actions

variable {M : CenteredBimod C D} {N : CenteredBimod C E} {P : CenteredBimod D E}
  (p : ModuleFunctorPresentation M N P)

/-- The functor from `P` to `Hom_C (M, N)` commutes with the left actions of `D`, by the isomorphisms
`φ (m ⊙ᵣ d) ≅ (d ⊙ₗ φ) m` of the presentation. -/
theorem exists_leftAction_iso (d : D.carrier) (φ : P.carrier) :
    let G := CocontinuousModuleFunctor.ofBalanced p.eval p.bimoduleStructure
      p.isCocontinuousBilinear
    ∃ e : (CocontinuousModuleFunctor.bimoduleStructure M.toBimodCatB.rightAction_bilinear.1
        N.toBimodCatB.rightAction_bilinear.1).leftAction.actionObj d (G.obj φ) ≅ G.obj (d ⊙ₗ φ),
      ∀ m : M.carrier, e.hom.hom.natTrans.app m = (p.eval.balancing m d φ).hom :=
  ⟨ObjectProperty.isoMk _ (ModuleFunctor.isoMk (NatIso.ofComponents
    (fun m => p.eval.balancing m d φ) fun {m m'} f => by
      have h := p.eval.balancing_naturality f (𝟙 d) (𝟙 φ)
      rw [MonoidalRightAction.actionHom_id, MonoidalLeftAction.id_actionHom,
        CategoryTheory.Functor.map_id, MonoidalLeftAction.actionHomRight_id,
        CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h
      exact h) fun c m =>
      (p.bimoduleStructure.2.2.2.2.1 c m d φ).trans (Category.assoc _ _ _).symm), fun _ => rfl⟩

/-- The functor from `P` to `Hom_C (M, N)` commutes with the right actions of `E`, by the
isomorphisms `(φ ⊙ᵣ e) m ≅ φ m ⊙ᵣ e` of the presentation. -/
theorem exists_rightAction_iso (φ : P.carrier) (e : E.carrier) :
    let G := CocontinuousModuleFunctor.ofBalanced p.eval p.bimoduleStructure
      p.isCocontinuousBilinear
    let := p.bimoduleStructure.1.2
    ∃ i : G.obj (φ ⊙ᵣ e) ≅
        (CocontinuousModuleFunctor.bimoduleStructure M.toBimodCatB.rightAction_bilinear.1
          N.toBimodCatB.rightAction_bilinear.1).rightAction.actionObj (G.obj φ) e,
      ∀ m : M.carrier, i.hom.hom.natTrans.app m = δᵣ (p.eval.functor.obj m) φ e :=
  let := p.bimoduleStructure.1.2
  ⟨ObjectProperty.isoMk _ (ModuleFunctor.isoMk (NatIso.ofComponents
    (fun m => (Functor.RightLinear.μᵣIso (p.eval.functor.obj m) φ e).symm) fun {m m'} f =>
      p.bimoduleStructure.2.2.1 f φ e) fun c m => by
      have h := p.bimoduleStructure.2.2.2.1 c m φ e
      exact h.symm), fun _ => rfl⟩

end Actions

/-- `Hom_C (M, N)` is unique up to an equivalence compatible with the evaluations. -/
theorem exists_equivalence {M : CenteredBimod C D} {N : CenteredBimod C E}
    {P P' : CenteredBimod D E} (p : ModuleFunctorPresentation M N P)
    (p' : ModuleFunctorPresentation M N P') :
    ∃ e : P.carrier ≌ P'.carrier,
      Nonempty (e.functor ⋙ p'.eval.functor.flip ≅ p.eval.functor.flip) := by
  have := p.isEquivalence
  have := p'.isEquivalence
  let G := CocontinuousModuleFunctor.ofBalanced p.eval p.bimoduleStructure
    p.isCocontinuousBilinear
  let G' := CocontinuousModuleFunctor.ofBalanced p'.eval p'.bimoduleStructure
    p'.isCocontinuousBilinear
  let U : CocontinuousModuleFunctor k C.carrier M.carrier N.carrier ⥤ M.carrier ⥤ N.carrier :=
    { obj := fun F => F.obj.toFunctor
      map := fun η => η.hom.natTrans }
  exact ⟨G.asEquivalence.trans G'.asEquivalence.symm,
    ⟨Functor.isoWhiskerRight (Functor.isoWhiskerLeft G G'.asEquivalence.counitIso) U⟩⟩

/-- The zero bimodule category is not `Hom_C (C, C)`, unless the unit object of `C` is zero. -/
theorem isEmpty_zero (C : CentralAlg A B) (hC : ¬ Limits.IsZero (𝟙_ C.carrier)) :
    IsEmpty (ModuleFunctorPresentation (CenteredBimod.regular C) (CenteredBimod.regular C)
      (CenteredBimod.zero C C)) := by
  refine ⟨fun p => ?_⟩
  obtain ⟨q, _⟩ := exists_regular (CenteredBimod.regular C)
  obtain ⟨e, _⟩ := q.exists_equivalence p
  exact hC (Limits.IsZero.of_full_of_faithful_of_isZero e.functor _
    (CenteredBimod.isZero_zero C C _))

end ModuleFunctorPresentation

end Published3
