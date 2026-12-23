/-
Invertible bimodule categories between multifusion categories are finite semisimple.
-/
import Canon.BraidedDualizability.Base.Proofs.Universal
import Canon.BraidedDualizability.BrFus.Proofs.Closure.CompactProjective
import Canon.BraidedDualizability.BrFus.Proofs.Closure.MultifusionOfInd
import Canon.Lemmas.BraidedDualizability.Associator
import Canon.Lemmas.PrTensor.Bimodule
import Canon.Lemmas.PrTensor.Fusion
import Canon.Lemmas.PrTensor.RelativeProductGenerators
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Semisimple
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Invertible.SimpleObjects
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Invertible.Splitting

/-!
# Invertible bimodule categories between multifusion categories

Let `M` from `C` to `D` have an inverse `N`. The unit of `C` is a finite sum of retracts of pure
tensors `m ⊠ n`, so by associativity the identity of `M` splits through finitely many copies of
`D`. Hence `M` has enough simple objects, these may serve as the `m`, and `M` is finite semisimple.

* `BraidedDualizability.FFT.exists_pure_hom_ne_zero`: pure tensors see simple objects.
* `BraidedDualizability.FFT.isFiniteSemisimple_of_invertible`: the theorem.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.21.
-/

universe u

namespace BraidedDualizability.FFT

open CategoryTheory Limits MonoidalCategory PrTensor

variable {k : Type u} [Field k] {C D : TensCat k} {M : BimodCatB C D} {N : BimodCatB D C}
  (cMN : BimodCatB.Composite M N (BimodCatB.regular C))

include cMN in
/-- A simple object of the unit bimodule category maps nonzero into a pure tensor. -/
theorem exists_pure_hom_ne_zero (hC : IsPrMultifusion k C.carrier) {c : C.carrier}
    (hc : 𝟙 c ≠ 0) (hcp : IsFinitelyPresentable.{u} c) :
    ∃ (m : M.carrier) (n : N.carrier) (h : c ⟶ (cMN.functor.functor.obj m).obj n), h ≠ 0 := by
  obtain ⟨hA, hI⟩ := Closure.exists_isIndMultifusionCategory C hC
  let _ := hA.abelian
  have := hI.toIsIndFiniteSemisimple
  by_contra hall
  push Not at hall
  let H : C.carrier ⥤ ModuleCat.{u} k := (linearCoyoneda k C.carrier).obj (Opposite.op c)
  have := (PrTensorLemmas.isCpRigid_moduleCat k).toIsPrTensor.locallyPresentable
  have hH : IsCocontinuousLinear k H :=
    ⟨inferInstance, ⟨fun g r => ModuleCat.hom_ext (LinearMap.ext fun h =>
      Linear.comp_smul _ _ _ h r g)⟩, Closure.isCompactProjective_of_isFinitelyPresentable hcp⟩
  have e : (𝟙 H : H ⟶ H) = 0 :=
    cMN.isRelativeDeligneKellyProduct.natTrans_ext_balanced hH hH fun m n =>
      ModuleCat.hom_ext (LinearMap.ext fun h => hall m n h)
  exact hc (congrArg (fun t : H ⟶ H => (t.app c).hom (𝟙 c)) e)

variable (cNM : BimodCatB.Composite N M (BimodCatB.regular D))
  (hD : IsPrMultifusion k D.carrier) {J : Type} [Fintype J] (m : J → M.carrier)
  (n : J → N.carrier) (u : ∀ j, 𝟙_ C.carrier ⟶ (cMN.functor.functor.obj (m j)).obj (n j))
  (v : ∀ j, (cMN.functor.functor.obj (m j)).obj (n j) ⟶ 𝟙_ C.carrier)
  (huv : ∑ j, u j ≫ v j = 𝟙 (𝟙_ C.carrier))

include cNM hD huv in
/-- When the unit is a finite sum of retracts of pure tensors, every morphism of `M` has a
generalised inverse, and `M` is finite semisimple if the left factors are compact. -/
theorem splitting_of_unit :
    (∀ {x y : M.carrier} (t : x ⟶ y), ∃ s, t ≫ s ≫ t = t) ∧
      ((∀ j, IsFinitelyPresentable.{u} (m j)) → IsFiniteSemisimple k M.carrier) := by
  obtain ⟨hA, hI⟩ := Closure.exists_isIndMultifusionCategory D hD
  let _ := hA.abelian
  have := hI.toIsIndFiniteSemisimple
  let cX := BimodCatB.Composite.ofLeftAction M
  let cY := BimodCatB.Composite.ofRightAction M
  let : ∀ n' : N.carrier, Functor.LeftLinear (cMN.functor.functor.flip.obj n') C.carrier :=
    cMN.leftLinear
  let : ∀ m' : M.carrier, Functor.RightLinear (cMN.functor.functor.obj m') C.carrier :=
    cMN.rightLinear
  let : ∀ m' : M.carrier, Functor.LeftLinear (cNM.functor.functor.flip.obj m') D.carrier :=
    cNM.leftLinear
  let : ∀ n' : N.carrier, Functor.RightLinear (cNM.functor.functor.obj n') D.carrier :=
    cNM.rightLinear
  obtain ⟨a, ha, hassoc, heq⟩ := Associator.exists_isAssociator_isEquivalence
    cMN.isRelativeDeligneKellyProduct cX.isRelativeDeligneKellyProduct
    cNM.isRelativeDeligneKellyProduct cY.isRelativeDeligneKellyProduct
    cMN.bimoduleStructure.2 cX.bimoduleStructure.2 cNM.bimoduleStructure.2 cY.bimoduleStructure.2
    (BimodCatB.regular C).leftAction_bilinear.1 (BimodCatB.regular C).rightAction_bilinear.1
    (BimodCatB.regular D).leftAction_bilinear.1
    M.leftAction_bilinear.1 M.rightAction_bilinear.1
    M.leftAction_bilinear.1 M.rightAction_bilinear.1
  obtain ⟨-, -, -, -, e, hnat, -⟩ := hassoc
  let E := a.toFunctor.asEquivalence
  let L : C.carrier → M.carrier ⥤ M.carrier := cX.functor.functor.obj
  let f : J → M.carrier ⥤ D.carrier := fun j => cNM.functor.functor.obj (n j)
  let g : J → D.carrier ⥤ M.carrier := fun j => cY.functor.functor.obj (m j) ⋙ E.inverse
  let T : ∀ j, L ((cMN.functor.functor.obj (m j)).obj (n j)) ⋙ a.toFunctor ≅
      f j ⋙ cY.functor.functor.obj (m j) := fun j =>
    NatIso.ofComponents (fun x => e (m j) (n j) x) fun {x y} t => by
      have h := hnat (𝟙 (m j)) (𝟙 (n j)) t
      simpa using h
  let Θ : ∀ j, L ((cMN.functor.functor.obj (m j)).obj (n j)) ≅ f j ⋙ g j := fun j =>
    (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ E.unitIso ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (T j) E.inverse ≪≫
        Functor.associator _ _ _
  let Λ : L (𝟙_ C.carrier) ≅ 𝟭 M.carrier :=
    NatIso.ofComponents (fun x => MonoidalLeftAction.actionUnitIso x)
      fun {x y} t => by
      change MonoidalLeftActionStruct.actionHomRight (𝟙_ C.carrier) t ≫ _ = _
      simp
      rfl
  let α : ∀ j, 𝟭 M.carrier ⟶ f j ⋙ g j := fun j =>
    Λ.inv ≫ cX.functor.functor.map (u j) ≫ (Θ j).hom
  let β : ∀ j, f j ⋙ g j ⟶ 𝟭 M.carrier := fun j =>
    (Θ j).inv ≫ cX.functor.functor.map (v j) ≫ Λ.hom
  have hab : ∀ x, ∑ j, (α j).app x ≫ (β j).app x = 𝟙 x := fun x => by
    have hadd : (cX.functor.functor.flip.obj x).Additive :=
      (cX.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2 x).1
    have h : ∀ j, (α j).app x ≫ (β j).app x =
        Λ.inv.app x ≫ (cX.functor.functor.flip.obj x).map (u j ≫ v j) ≫ Λ.hom.app x := fun j => by
      simp [α, β]
    rw [Finset.sum_congr rfl fun j _ => h j, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      ← Functor.map_sum, huv, CategoryTheory.Functor.map_id]
    exact (congrArg (Λ.inv.app x ≫ ·) (Category.id_comp _)).trans (Λ.inv_hom_id_app x)
  have hlp := M.isLocallyPresentable
  have := PrTensorLemmas.hasColimits_of_isLocallyPresentable hlp
  have hY := cY.isRelativeDeligneKellyProduct.isCocontinuousBilinear.1
  have : a.toFunctor.Additive := ha.1
  have : a.toFunctor.Linear k := ha.2.1
  have : E.functor.Additive := ha.1
  have : ∀ j, (g j).Additive := fun j =>
    have := (hY (m j)).1
    inferInstance
  refine ⟨fun t => exists_generalisedInverse_of_splitting k f g α β hab t, fun hm => ?_⟩
  have : E.functor.Linear k := ha.2.1
  have : ∀ j, (g j).Linear k := fun j =>
    have := (hY (m j)).1
    have := (hY (m j)).2.1
    inferInstance
  have : ∀ j, PreservesColimitsOfSize.{u, u} (g j) := fun j =>
    have := (hY (m j)).2.2
    inferInstance
  refine isFiniteSemisimple_of_splitting k f g α β hab fun j d hd => ?_
  let _ := (isAbelianCategory_of_splitting k f g α β hab).abelian
  have : MonoidalPreadditive D.carrier := D.isPrTensor.monoidalPreadditiveB
  have : MonoidalLinear k D.carrier := D.isPrTensor.monoidalLinear
  have := hd
  have hc : IsFinitelyPresentable.{u} ((cY.functor.functor.obj (m j)).obj d) :=
    Canon.isCompactPreserving_actionRight (k := k)
      (fun d' => isCocontinuousLinear_iff.1 (M.rightAction_bilinear.1 d')) d (m j) (hm j)
  have : Fact (Cardinal.aleph0.{u}).IsRegular := Cardinal.fact_isRegular_aleph0
  have : E.symm.inverse.IsCardinalAccessible Cardinal.aleph0.{u} := ⟨fun _ _ _ => inferInstance⟩
  exact E.symm.toAdjunction.isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0 _

omit hD huv J m n u v in
include cMN cNM in
/-- An invertible bimodule category between multifusion categories is finite semisimple. -/
theorem isFiniteSemisimple_of_invertible (hC : IsPrMultifusion k C.carrier)
    (hD : IsPrMultifusion k D.carrier) : IsFiniteSemisimple k M.carrier := by
  classical
  obtain ⟨hA, hI⟩ := Closure.exists_isIndMultifusionCategory C hC
  let _ := hA.abelian
  have := hI.toIsIndFiniteSemisimple
  have := Canon.IsIndFiniteSemisimple.hasCoproducts (k := k) (M := C.carrier)
  have := Canon.IsIndFiniteSemisimple.hasColimits k (M := C.carrier)
  have h1 : IsFinitelyPresentable.{u} (𝟙_ C.carrier) :=
    Canon.IsIndFiniteSemisimple.isFinitelyPresentable_unit k
      (Canon.IsIndMultifusionCategory.preservesColimits_tensorLeft (k := k))
      fun X hX => (Canon.IsIndMultifusionCategory.hasDuals_of_compact (k := k) X hX).2
  obtain ⟨ι, hι, c, cc, hsimp, ⟨hcc⟩, ⟨i⟩⟩ :=
    (Canon.IsIndFiniteSemisimple.isFinitelyPresentable_iff_exists_cofan k _).1 h1
  have hcp := fun j => Canon.IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _ (hsimp j)
  have : IsFinitelyPresentable.{u} cc.pt := Canon.isFinitelyPresentable_of_cofan hcc hcp
  obtain ⟨s, hs⟩ := Canon.exists_finset_eq_sum_cofanProj hcc (𝟙 cc.pt)
  let σ := s.equivFin.symm
  -- the unit is a sum of retracts of the pure tensors that simple summands map into
  have pairs : ∀ (m : Fin s.card → M.carrier) (n : Fin s.card → N.carrier)
      (h : ∀ j, c (σ j).1 ⟶ (cMN.functor.functor.obj (m j)).obj (n j)), (∀ j, h j ≠ 0) →
      (∀ {x y : M.carrier} (t : x ⟶ y), ∃ s, t ≫ s ≫ t = t) ∧
        ((∀ j, IsFinitelyPresentable.{u} (m j)) → IsFiniteSemisimple k M.carrier) := by
    intro m n h hh
    choose r hr using fun j =>
      have := hsimp (σ j).1
      have := mono_of_nonzero_from_simple (hh j)
      Canon.IsIndFiniteSemisimple.exists_retraction_of_mono k (h j)
    refine splitting_of_unit cMN cNM hD m n
      (fun j => i.inv ≫ Canon.cofanProj hcc (σ j).1 ≫ h j)
      (fun j => r j ≫ cc.inj (σ j).1 ≫ i.hom) ?_
    have hterm : ∀ j, (i.inv ≫ Canon.cofanProj hcc (σ j).1 ≫ h j) ≫ r j ≫ cc.inj (σ j).1 ≫ i.hom =
        i.inv ≫ (Canon.cofanProj hcc (σ j).1 ≫ cc.inj (σ j).1) ≫ i.hom := fun j => by
      simp [reassoc_of% hr j]
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      Equiv.sum_comp σ (fun j : s => Canon.cofanProj hcc j.1 ≫ cc.inj j.1),
      Finset.sum_coe_sort s fun j => Canon.cofanProj hcc j ≫ cc.inj j,
      show ∑ j ∈ s, Canon.cofanProj hcc j ≫ cc.inj j = 𝟙 cc.pt by simpa using hs.symm]
    simp
  have hne := fun j => exists_pure_hom_ne_zero cMN hC
    (have := hsimp (σ j).1; id_nonzero (c (σ j).1)) (hcp _)
  choose m n h hh using hne
  have hinv : ∀ {x y : M.carrier} (t : x ⟶ y), ∃ s, t ≫ s ≫ t = t := (pairs m n h hh).1
  have := PrTensorLemmas.hasColimits_of_isLocallyPresentable M.isLocallyPresentable
  have : IsIdempotentComplete M.carrier := PrTensorLemmas.isIdempotentComplete_of_hasColimits
  have hs' : ∀ j, ∃ (z : M.carrier)
      (h' : c (σ j).1 ⟶ (cMN.functor.functor.obj z).obj (n j)),
      h' ≠ 0 ∧ IsFinitelyPresentable.{u} z := fun j => by
    let F : M.carrier ⥤ C.carrier := cMN.functor.functor.flip.obj (n j)
    have hF := cMN.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2 (n j)
    have : F.Additive := hF.1
    have : PreservesColimitsOfSize.{u, u} F := hF.2.2
    have : PreservesFilteredColimitsOfSize.{u, u} F := ⟨fun J _ _ => inferInstance⟩
    have := hcp (σ j).1
    obtain ⟨z, hz, h', hh'⟩ := exists_simple_hom_ne_zero (fun t => hinv t) F
      (t := c (σ j).1) (h j) (hh j)
    exact ⟨z, h', hh', isFinitelyPresentable_simple_of_hom_ne_zero (fun t => hinv t) F h' hh'⟩
  choose z h' hh' hz using hs'
  exact (pairs z n h' hh').2 hz

end BraidedDualizability.FFT
