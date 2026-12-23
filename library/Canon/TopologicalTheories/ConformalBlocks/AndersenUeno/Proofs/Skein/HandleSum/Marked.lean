/-
The handle cobordisms of all labels give a glueing isomorphism.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Dictionary.Gluing
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Existence
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.HandleSum.Parametrized
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Transfer

/-!
# The glueing isomorphism of the handles

For colours which list the simple objects, handle cobordisms of all labels between marked
surfaces, read between the models of a fitting pair of families of discs, are bijective together.
So their sum has an inverse, which is a glueing isomorphism of the handles.

## Main results

* `FarTopology.ConformalBlocks.Skein.bijective_sum_map_cylinders`: the maps are bijective together.
* `FarTopology.ConformalBlocks.Skein.exists_isHandleGlueing_of_isHandle`: the glueing isomorphism.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory MonoidalCategory DGGPR
open BordismPresentation.ModularFunctor Set
open scoped Manifold ContDiff DirectSum TensorProduct

noncomputable section

namespace FarTopology.ConformalBlocks.Skein

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] {Λ : Type} [ModularFunctor.LabelSet Λ]
  [Fintype Λ]
  {col : Λ → C} {r : ℂ} {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {η : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}
  {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q c S'} {D : DiscFamily S} {D' : DiscFamily S'}

/-- The coupon of a label on the arc of the handle. -/
abbrev arcCoupon (φ : ∀ a : Λ, col a ≅ (col (ModularFunctor.LabelSet.dual a))ᘁ)
    (G : S.Glueing p q c S')
    (l : S'.points → Λ) (a : Λ) :
    RibbonDiagramB C (.of (col (G.label l a p), true)) (.of (col (G.label l a q), false)) :=
  RibbonDiagramB.coupon _ _ (eqToHom (congrArg col (G.label_left l a)) ≫ (φ a).hom ≫
    eqToHom (congrArg (fun b => (col b)ᘁ) (G.label_right l a).symm))

/-- **The maps of the handles of all labels are bijective together**, conjugated by cylinders
between the marked surfaces and the models. -/
theorem bijective_sum_map_cylinders (hθ : TensorCat.IsModular ℂ θ)
    (hr : r ^ 2 = TensorCat.premodularDim ℂ θ)
    (hZ : ReshetikhinTuraev.IsGraphTQFT ℂ θ r obj map μ η) (σ : Λ ≃ TensorCat.SimpleClass C)
    (ψ : ∀ a, col a ≅ (σ a).out) (φ : ∀ a, col a ≅ (col (ModularFunctor.LabelSet.dual a))ᘁ)
    {δ : ∀ S, SurfaceDecoration S} (hD : IsGlueingFamily G D D') (l : S'.points → Λ)
    (A : ∀ a, DecoratedCobordism (decorationOf δ col (Labeled.mk S (G.label l a)))
      (D.model.decorate fun x => col (G.label l a x)))
    (hA : ∀ a, (A a).IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞))
    (W : ∀ a, DecoratedCobordism (D.model.decorate fun x => col (G.label l a x))
      (D'.model.decorate fun y => col (l y)))
    (hW : ∀ a, IsHandle hD.gluing D.model D'.model (arcCoupon φ G l a) (W a))
    (B : DecoratedCobordism (D'.model.decorate fun y => col (l y))
      (decorationOf δ col (Labeled.mk S' l)))
    (hB : B.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S'.surface.carrier ∞)) :
    Function.Bijective fun x : ∀ a, obj (decorationOf δ col (Labeled.mk S (G.label l a))) =>
      ∑ a, (map B).hom ((map (W a)).hom ((map (A a)).hom (x a))) := by
  obtain ⟨Th, I, e, hT, he, -, -⟩ := exists_graphTheory_of_isGraphTQFT hθ hr hZ
  have key := SkeinHandle.bijective_handle_sum (G := hD.gluing) (X := D.model) (Y := D'.model)
    (l := fun y => col (l y)) (lS := fun a x => col (G.label l a x))
    (V := fun a => col (G.label l a p)) (V' := fun a => col (G.label l a q))
    (σ' := fun a => σ (ModularFunctor.LabelSet.dual a)) hθ hr hT σ (fun y => σ (l y))
    (fun y => ψ (l y))
    (fun a => eqToIso (congrArg col (G.label_left l a)) ≪≫ ψ a)
    (fun a => eqToIso (congrArg col (G.label_right l a)) ≪≫ ψ (ModularFunctor.LabelSet.dual a))
    (fun a => eqToIso (congrArg col (G.label_left l a)) ≪≫ φ a ≪≫
      eqToIso (congrArg (fun b => (col b)ᘁ) (G.label_right l a).symm))
    (fun _ => rfl) (fun _ => rfl)
    (fun a y => congrArg col (G.label_collapse l a y (G.keep y) rfl)) W hW
  obtain ⟨B', hB'⟩ := D'.exists_cylinder (δ S') fun y => col (l y)
  choose A' hA' using fun a => D.exists_cylinder_symm (δ S) fun x => col (G.label l a x)
  -- the cylinders act by bijections
  have hbA : ∀ a, Function.Bijective (map (A a)).hom := fun a => by
    obtain ⟨h1, h2⟩ := D.map_comp_cylinders hZ.1 (δ S) (fun x => col (G.label l a x)) (hA a) (hA' a)
    exact Function.bijective_iff_has_inverse.2 ⟨(map (A' a)).hom,
      fun v => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h1) v,
      fun v => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h2) v⟩
  have hbB : Function.Bijective (map B).hom := by
    obtain ⟨h1, h2⟩ := D'.map_comp_cylinders hZ.1 (δ S') (fun y => col (l y)) hB' hB
    exact Function.bijective_iff_has_inverse.2 ⟨(map B').hom,
      fun v => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h2) v,
      fun v => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h1) v⟩
  have hfun : (fun x : ∀ a, obj (decorationOf δ col (Labeled.mk S (G.label l a))) =>
      ∑ a, (map B).hom ((map (W a)).hom ((map (A a)).hom (x a)))) =
      (map B).hom ∘ e _ ∘ (fun y : ∀ a, Th.functor.obj
          (⟨D.model.decorate fun x => col (G.label l a x)⟩ : Cob (cobordismLaws C)) =>
        ∑ a, Th.functor.map (Cob.homMk
          (S := (⟨D.model.decorate fun x => col (G.label l a x)⟩ : Cob (cobordismLaws C)))
          (T := ⟨D'.model.decorate fun y => col (l y)⟩) (W a) (hW a).isAdmissible) (y a)) ∘
        Pi.map fun a v => (e _).symm ((map (A a)).hom v) := by
    funext x
    simp only [Function.comp_apply, Pi.map_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [he (W a) (hW a).isAdmissible, LinearEquiv.apply_symm_apply]
  rw [hfun]
  exact hbB.comp ((e _).bijective.comp (key.comp
    (Function.Bijective.piMap fun a => (e _).symm.bijective.comp (hbA a))))

/-- **The handles give a glueing isomorphism.**  Handle cobordisms of all labels whose maps are
those of handles between the models of one pair of families of discs, through cylinders, include
the summands of an isomorphism of the glueing. -/
theorem exists_isHandleGlueing_of_isHandle (hθ : TensorCat.IsModular ℂ θ)
    (hr : r ^ 2 = TensorCat.premodularDim ℂ θ)
    (hZ : ReshetikhinTuraev.IsGraphTQFT ℂ θ r obj map μ η) (σ : Λ ≃ TensorCat.SimpleClass C)
    (ψ : ∀ a, col a ≅ (σ a).out) (φ : ∀ a, col a ≅ (col (ModularFunctor.LabelSet.dual a))ᘁ)
    {δ : ∀ S, SurfaceDecoration S}
    (hfin : ∀ X : Labeled Λ, Module.Finite ℂ (obj (decorationOf δ col X)))
    (hD : IsGlueingFamily G D D') (l : S'.points → Λ)
    (A : ∀ a, DecoratedCobordism (decorationOf δ col (Labeled.mk S (G.label l a)))
      (D.model.decorate fun x => col (G.label l a x)))
    (hA : ∀ a, (A a).IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞))
    (B : DecoratedCobordism (D'.model.decorate fun y => col (l y))
      (decorationOf δ col (Labeled.mk S' l)))
    (hB : B.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S'.surface.carrier ∞))
    (hM : ∀ a, ∃ (M : DecoratedCobordism (decorationOf δ col (Labeled.mk S (G.label l a)))
        (decorationOf δ col (Labeled.mk S' l)))
      (W : DecoratedCobordism (D.model.decorate fun x => col (G.label l a x))
        (D'.model.decorate fun y => col (l y))),
      IsHandleCobordism G (δ := δ S) (δ' := δ S') (col := fun x => col (G.label l a x))
        (col' := fun y => col (l y))
        (eqToHom (congrArg col (G.label_left l a)) ≫ (φ a).hom ≫
          eqToHom (congrArg (fun b => (col b)ᘁ) (G.label_right l a).symm)) M ∧
      IsHandle hD.gluing D.model D'.model (arcCoupon φ G l a) W ∧
      map M = map (A a) ≫ map W ≫ map B) :
    ∃ e, IsHandleGlueing φ hZ.1 hfin G l e := by
  classical
  choose M W hMc hW hMW using hM
  have key := bijective_sum_map_cylinders hθ hr hZ σ ψ φ hD l A hA W hW B hB
  let N : Λ → Type := fun a => (morphismFunctor hZ.1 hfin).obj (Labeled.mk S (G.label l a))
  let F : (⨁ a, N a) →ₗ[ℂ] (morphismFunctor hZ.1 hfin).obj (Labeled.mk S' l) :=
    DirectSum.toModule ℂ Λ _ fun a => (map (M a)).hom
  have hF : Function.Bijective F := by
    let g : ∀ a, N a →ₗ[ℂ] (morphismFunctor hZ.1 hfin).obj (Labeled.mk S' l) := fun a =>
      (map B).hom ∘ₗ (map (W a)).hom ∘ₗ (map (A a)).hom
    let Φ : (∀ a, N a) →ₗ[ℂ] (morphismFunctor hZ.1 hfin).obj (Labeled.mk S' l) :=
      ∑ a, g a ∘ₗ LinearMap.proj a
    have hΦ : F = Φ ∘ₗ (DirectSum.linearEquivFunOnFintype ℂ Λ N).toLinearMap := by
      refine DirectSum.linearMap_ext ℂ fun a => LinearMap.ext fun y => ?_
      refine (DirectSum.toModule_lof ℂ (M := N) (φ := fun b => (map (M b)).hom) a y).trans ?_
      refine Eq.symm ?_
      show Φ (DirectSum.linearEquivFunOnFintype ℂ Λ N (DirectSum.lof ℂ Λ N a y)) =
        (map (M a)).hom y
      rw [DirectSum.linearEquivFunOnFintype_lof]
      refine ((LinearMap.sum_apply _ _ _).trans (Finset.sum_eq_single a
        (fun b _ hb => (congrArg (g b) (Pi.single_eq_of_ne hb y)).trans (map_zero _))
        fun h => absurd (Finset.mem_univ a) h)).trans ?_
      refine (congrArg (g a) (Pi.single_eq_same (M := N) a y)).trans ?_
      rw [hMW a]
      rfl
    rw [hΦ, LinearMap.coe_comp]
    refine Function.Bijective.comp ?_ (LinearEquiv.bijective _)
    refine (congrArg Function.Bijective (funext fun x => ?_)).mp key
    simp only [Φ, LinearMap.sum_apply]
    rfl
  exact ⟨(LinearEquiv.ofBijective F hF).symm, fun a => ⟨M a, hMc a, fun y =>
    DirectSum.toModule_lof ℂ (M := N) (φ := fun b => (map (M b)).hom) a y⟩⟩

end FarTopology.ConformalBlocks.Skein

end
