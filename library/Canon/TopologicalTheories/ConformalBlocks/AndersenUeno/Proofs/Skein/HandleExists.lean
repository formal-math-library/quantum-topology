/-
Every glueing has handle cobordisms and a glueing isomorphism of them.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Comm.Existence
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Dictionary.HandleClass
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.HandleSum.Marked

/-!
# Existence of handle cobordisms

For families of discs which fit a glueing around the discs of a handle space there is a handle
cobordism of the glueing along these discs, which cylinders over the identities carry to a handle
cobordism between the models.  So the handles of all labels give a glueing isomorphism.

## Main results

* `FarTopology.ConformalBlocks.IsHandleMap.exists_isHandleCobordism`: the handle cobordism, with
  the one between the models.
* `FarTopology.ConformalBlocks.Skein.exists_isHandleGlueing`: every glueing has a glueing
  isomorphism given by handles.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory Set
open BordismPresentation.ModularFunctor DefectTQFT.MappingCylinder
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FarTopology.ConformalBlocks

open FarTopology.ConformalBlocks.Skein

section Cobordism

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q c S'} {W₀ : BordismB S.surface S'.surface} {D : DiscFamily S}
  {D' : DiscFamily S'} {j : ℝ → S.surface.carrier → W₀.carrier}

/-- **A handle cobordism in a handle space** around discs of fitting families, for all colours
and morphisms; in a graph functor its map is that of a handle between the models up to the
cylinders over the identities. -/
theorem IsHandleMap.exists_isHandleCobordism
    (hj : ConformalBlocks.IsHandleMap G W₀ (D.disc p) (D.disc q) j)
    (hD : IsGlueingFamily G D D') (δ : SurfaceDecoration S) (δ' : SurfaceDecoration S')
    (col : S.points → C) (col' : S'.points → C) (hl : ∀ y, col (G.keep y) = col' y)
    (φ : col p ⟶ (col q)ᘁ) :
    ∃ (M : DecoratedCobordism (δ.decorate col univ) (δ'.decorate col' univ))
      (W : DecoratedCobordism (D.model.decorate col) (D'.model.decorate col')),
      IsHandleCobordism G φ M ∧
      IsHandle hD.gluing D.model D'.model
        (RibbonDiagramB.coupon (.of (col p, true)) (.of (col q, false)) φ) W ∧
      ∀ {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
        {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
        {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
        {ε : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty},
        IsGraphFunctor obj map μ ε →
        ∀ (A : DecoratedCobordism (δ.decorate col univ) (D.model.decorate col))
          (B : DecoratedCobordism (δ'.decorate col' univ) (D'.model.decorate col')),
          A.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) →
          B.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S'.surface.carrier ∞) →
            map M ≫ map B = map A ≫ map W := by
  obtain ⟨M, hw, j', hj', hfig⟩ := hD.exists_handleCobordism (δ := δ) (δ' := δ') hl φ hj
  obtain ⟨W, hW, hsq⟩ := hD.exists_isHandle hl φ hw hj' hfig
  exact ⟨M, W, ⟨hw, D.disc p, D.disc q, j', hj', hfig⟩, hW,
    fun {obj map μ ε} hZ A B hA hB => (hsq hZ hA hB).symm⟩

end Cobordism

namespace Skein

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] {Λ : Type} [ModularFunctor.LabelSet Λ]
  [Finite Λ] {col : Λ → C} {r : ℂ} {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {η : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}

/-- **Every glueing has a glueing isomorphism given by handles**, for colours which list the
simple objects once. -/
theorem exists_isHandleGlueing (hθ : TensorCat.IsModular ℂ θ)
    (hr : r ^ 2 = TensorCat.premodularDim ℂ θ)
    (hZ : ReshetikhinTuraev.IsGraphTQFT ℂ θ r obj map μ η) (σ : Λ ≃ TensorCat.SimpleClass C)
    (ψ : ∀ a, col a ≅ (σ a).out) (φ : ∀ a, col a ≅ (col (ModularFunctor.LabelSet.dual a))ᘁ)
    {δ : ∀ S, SurfaceDecoration S}
    (hfin : ∀ X : Labeled Λ, Module.Finite ℂ (obj (decorationOf δ col X))) {S S' : MarkedSurface}
    {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l : S'.points → Λ) : ∃ e, IsHandleGlueing φ hZ.1 hfin G l e := by
  have := Fintype.ofFinite Λ
  obtain ⟨W₀, P, Q, j, hj⟩ := ConformalBlocks.exists_isHandleMap G
  obtain ⟨D, D', hD, rfl, rfl, -⟩ := exists_isGlueingFamily G hj.1 isClosed_empty
    fun _ _ _ => notMem_empty _
  choose A hA using fun a => D.exists_cylinder (δ S) fun x => col (G.label l a x)
  obtain ⟨B', hB'⟩ := D'.exists_cylinder (δ S') fun y => col (l y)
  obtain ⟨B, hB⟩ := D'.exists_cylinder_symm (δ S') fun y => col (l y)
  refine exists_isHandleGlueing_of_isHandle hθ hr hZ σ ψ φ hfin hD l A hA B hB fun a => ?_
  obtain ⟨M, W, hM, hW, hsq⟩ := hj.exists_isHandleCobordism hD (δ S) (δ S')
    (fun x => col (G.label l a x)) (fun y => col (l y))
    (fun y => congrArg col (G.label_collapse l a y (G.keep y) rfl))
    (eqToHom (congrArg col (G.label_left l a)) ≫ (φ a).hom ≫
      eqToHom (congrArg (fun b => (col b)ᘁ) (G.label_right l a).symm))
  refine ⟨M, W, hM, hW, ?_⟩
  have hBB := (D'.map_comp_cylinders hZ.1 (δ S') (fun y => col (l y)) hB' hB).1
  exact Eq.symm ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ map B) (hsq hZ.1 (A a) B' (hA a) hB').symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (map M ≫ ·) hBB).trans (Category.comp_id _)))))

end Skein

end FarTopology.ConformalBlocks

end
