/-
Handle cobordisms of a glueing as handle cobordisms of parametrised surfaces.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Dictionary.HandleArc
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.CylinderSquare
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Lagrangian
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Swap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Recognition.Square

/-!
# Handle cobordisms in the models

A handle cobordism of a glueing with discs of a family which fits it becomes a handle cobordism
of the gluing of the parametrised surfaces between the models, with the same bordism and figure:
only the lengths of the framings change, so in a graph functor the two differ by the cylinders
over the identity.

## Main results

* `FarTopology.ConformalBlocks.Skein.IsGlueingFamily.exists_isHandle`.
-/

open BordismB BordismB.MarkedSurface BordismB.ParametrizedSurface BordismPresentation.ModularFunctor
  CategoryTheory DGGPR
open DefectTQFT.MappingCylinder
open MonoidalCategory RibbonGraphB
open Function Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FarTopology.ConformalBlocks.Skein.IsGlueingFamily

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q c S'} {D : DiscFamily S} {D' : DiscFamily S'}
  {δ : SurfaceDecoration S} {δ' : SurfaceDecoration S'} {col : S.points → C}
  {col' : S'.points → C}

/-- **A handle cobordism in the models.**  It has the same bordism and figure as the handle
cobordism `M` of the glueing, and in a graph functor makes a square with it and the cylinders
over the identities. -/
theorem exists_isHandle (hD : IsGlueingFamily G D D') (hcol : ∀ y, col (G.keep y) = col' y)
    (f : col p ⟶ (col q)ᘁ) {M : DecoratedCobordism (δ.decorate col univ) (δ'.decorate col' univ)}
    (hw : M.weight = 0) {j : ℝ → S.surface.carrier → M.toBordismB.carrier}
    (hj : IsHandleMap G M.toBordismB (D.disc p) (D.disc q) j)
    (hfig : M.graph.figure =
      ConformalBlocks.handleFigure (δ.decorate col {p, q}ᶜ) j (D.disc p) (D.disc q) f) :
    ∃ W : DecoratedCobordism (D.model.decorate col) (D'.model.decorate col'),
      IsHandle hD.gluing D.model D'.model
          (RibbonDiagramB.coupon (.of (col p, true)) (.of (col q, false)) f) W ∧
        ∀ {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
          {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
          {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
          {ε : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty},
          IsGraphFunctor obj map μ ε →
          ∀ {A : DecoratedCobordism (δ.decorate col univ) (D.model.decorate col)}
            {B : DecoratedCobordism (δ'.decorate col' univ) (D'.model.decorate col')},
            A.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) →
            B.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S'.surface.carrier ∞) →
              map A ≫ map W = map M ≫ map B := by
  obtain ⟨K, hK⟩ := exists_carriedGraph (R := δ.decorate col univ) (S := δ'.decorate col' univ)
    (R' := D.model.decorate col) (S' := D'.model.decorate col')
    (f := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
    (g := Diffeomorph.refl (𝓡 2) S'.surface.carrier ∞) M.graph
    (Manifold.Orientation.Preserves.id _) (Manifold.Orientation.Preserves.id _)
    (D.sameRays_model δ col).symm.map_refl (D'.sameRays_model δ' col').symm.map_refl
  let W : DecoratedCobordism (D.model.decorate col) (D'.model.decorate col') :=
    ⟨M.toBordismB, K, 0⟩
  obtain ⟨H, hH, hHfig⟩ := hD.exists_arcMotion hj
  have hq := hD.isHandleMap_model hj
  have hq' := hq.comp_bordismEquiv H.symm hH.symm
  have hW : IsHandle hD.gluing D.model D'.model
      (RibbonDiagramB.coupon (.of (col p, true)) (.of (col q, false)) f) W := by
    refine ⟨rfl, rfl, hcol, rfl, _, hq', ?_⟩
    show K.figure = _
    rw [hK, hfig]
    refine Eq.trans ?_ (hq.map_handleFigure (F := H.symm) (σ := _root_.Equiv.refl _)
      (h := ⟨Homeomorph.refl _, isDiscHomeo_refl⟩) (fun x t _ => rfl) hq' rfl rfl
      (image_id' _) (fun i => rfl) rfl rfl _)
    rw [← hHfig δ col f]
    rw [BordismFigure.map_map_of_mem H H.symm _ (fun _ _ => H.mdifferentiable (by simp) _)
      (fun _ _ => H.symm.mdifferentiable (by simp) _),
      show ⇑H.symm ∘ ⇑H = id from funext H.symm_apply_apply, BordismFigure.map_id_eq]
  refine ⟨W, hW, fun {obj map μ ε} hZ {A B} hA hB => ?_⟩
  have hWL := hW.carriesLagrangians
  have hML : CarriesLagrangians M := by
    obtain ⟨h₁, h₂⟩ := hWL
    simp only [SmoothModel.decorate, DiscFamily.lagrangian_model] at h₁ h₂
    exact ⟨h₁, h₂⟩
  have hA' := IsWeightedCylinder.of_isMappingCylinder hA
  have hB' := IsWeightedCylinder.of_isMappingCylinder hB
  refine map_square_of_diffeomorph hZ (M' := W) (Manifold.Orientation.Preserves.id _)
    (Manifold.Orientation.Preserves.id _) (D.sameRays_model δ col).symm.map_refl
    (D'.sameRays_model δ' col').symm.map_refl
    (Diffeomorph.refl (𝓡∂ (2 + 1)) M.toBordismB.carrier ∞)
    (Manifold.Orientation.Preserves.id _) ⟨1, one_pos, fun _ _ => rfl⟩
    ⟨1, one_pos, fun _ _ => rfl⟩ ?_ (A := A) (B := B) hA'.1 hB'.1 fun X Y hX hY => ?_
  · rw [Diffeomorph.coe_refl, BordismFigure.map_id_eq]
    exact hK.symm
  · rw [hML.weight_isGluing_left hX, hWL.weight_isGluing_right hY, hA'.2, hB'.2, hw]

end FarTopology.ConformalBlocks.Skein.IsGlueingFamily

end
