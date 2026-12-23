import Canon.PrTensor.Presentation.Proofs.TensPort.AnchoredCells
import Canon.PrTensor.Presentation.Proofs.Model.Replacement

/-!
# Composites and products of cells of `Tens` under anchoring and maps of diagrams

Cells that exhibit composites and products with the prescribed faces do so still after anchoring
and after a map of diagrams is applied, as both preserve faces and identities exactly.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe BrTensModel.Universe.MultiSimplicialSpace BrTensModel.Universe.GammaSpace

open Canon Canon.MultiSimplicialSpace Canon.GammaSpace PrTensor

namespace TensCells

variable {k : Type u} [Field k] {X Z : GammaSpace.{u + 1} 3} {A : TensCells k X}

variable (A) in
/-- The anchored cells of an assignment. -/
def anchor : TensCells k (anchored X) where
  obj C := anchorObj (A.obj C)
  bimodule M := anchorMorphism (A.bimodule M)
  functor F := anchorHom₂ (A.functor F)
  transformation t := anchorHom₃ (A.transformation t)

/-- Anchoring keeps composites of bimodule functors. -/
def FunctorComposites.anchor (c : A.FunctorComposites) : A.anchor.FunctorComposites where
  identity_functor F :=
    (anchorHom₃_identity _).symm.trans (congrArg anchorHom₃ (c.identity_functor F))
  exists_comp_transformation η θ := by
    obtain ⟨σ, hσ⟩ := c.exists_comp_transformation η θ
    exact exists_isComposite_anchorHom₃ hσ
  comp F G := anchorHom (c.comp F G)
  isComposite_comp F G := isComposite_anchorHom (c.isComposite_comp F G)
  exists_whisker η θ := by
    obtain ⟨z, f₂, f₀, f₁⟩ := c.exists_whisker η θ
    exact exists_anchor_whisker f₂ f₀ f₁

/-- Anchoring keeps composites along objects. -/
def BimoduleComposites.anchor (c : A.BimoduleComposites) : A.anchor.BimoduleComposites where
  comp Q := anchorSimplex (c.comp Q)
  isComposite_comp Q := isComposite_anchorSimplex (c.isComposite_comp Q)
  square e he := anchorSquare (c.square e he) (c.faces_square e he).1 (c.faces_square e he).2.1
  faces_square e he := faces_anchorSquare (c.square e he) (c.faces_square e he).1
    (c.faces_square e he).2.1 (c.faces_square e he).2.2
  exists_cube e he e' he' η θ ζ hζ := by
    obtain ⟨z, f₂, f₀, f₁⟩ := c.exists_cube e he e' he' η θ ζ hζ
    exact exists_anchor_cube f₂ f₀ f₁

/-- Anchoring keeps products. -/
def ProductCells.anchor (c : A.ProductCells) : A.anchor.ProductCells where
  objProd T := anchorObj (c.objProd T)
  faces_objProd T :=
    ⟨(map_anchorObj _ _).trans (congrArg anchorObj (c.faces_objProd T).1),
      (map_anchorObj _ _).trans (congrArg anchorObj (c.faces_objProd T).2.1),
      (map_anchorObj _ _).trans (congrArg anchorObj (c.faces_objProd T).2.2)⟩
  bimoduleProd E := anchorMorphism (c.bimoduleProd E)
  faces_bimoduleProd E :=
    ⟨mapCell₁_anchorMorphism _ _ _ (c.faces_bimoduleProd E).1,
      mapCell₁_anchorMorphism _ _ _ (c.faces_bimoduleProd E).2.1,
      mapCell₁_anchorMorphism _ _ _ (c.faces_bimoduleProd E).2.2⟩
  functorProd e he := anchorHom₂ (c.functorProd e he)
  faces_functorProd e he :=
    ⟨mapCell₂_anchorHom₂ _ _ _ (c.faces_functorProd e he).1,
      mapCell₂_anchorHom₂ _ _ _ (c.faces_functorProd e he).2.1,
      mapCell₂_anchorHom₂ _ _ _ (c.faces_functorProd e he).2.2⟩
  exists_productTransformation e e' η η' ζ h := by
    obtain ⟨z, e₁, e₂, e₃⟩ := c.exists_productTransformation e e' η η' ζ h
    exact ⟨anchorHom₃ z, mapCell₃_anchorHom₃ _ _ _ e₁, mapCell₃_anchorHom₃ _ _ _ e₂,
      mapCell₃_anchorHom₃ _ _ _ e₃⟩

variable (ψ : X ⟶ Z)

/-- A map of diagrams keeps composites of bimodule functors. -/
def FunctorComposites.map (c : A.FunctorComposites) : (A.map ψ).FunctorComposites where
  identity_functor F :=
    (map_identity _ _).symm.trans (congrArg _ (c.identity_functor F))
  exists_comp_transformation η θ := by
    obtain ⟨σ, hσ⟩ := c.exists_comp_transformation η θ
    exact ⟨_, hσ.map _⟩
  comp F G := Object.map (sliceMap (mapHom (mapLevel ψ 1) _ _) _) (c.comp F G)
  isComposite_comp F G := (c.isComposite_comp F G).map _
  exists_whisker {C D M N R F F' G G'} η θ := by
    obtain ⟨ω, e₂, e₀, e₁⟩ := c.exists_whisker η θ
    let F₁ := mapHom (mapLevel ψ 1) (A.obj C) (A.obj D)
    exact ⟨Object.map (mapHom (sliceMap F₁ _) _ _) ω, mapCell₁_faceMap_map F₁ 2 e₂,
      mapCell₁_faceMap_map F₁ 0 e₀, mapCell₁_faceMap_map F₁ 1 e₁⟩

/-- A map of diagrams keeps composites along objects. -/
def BimoduleComposites.map (c : A.BimoduleComposites) : (A.map ψ).BimoduleComposites where
  comp Q := Object.map (sliceMap (mapLevel ψ 1) _) (c.comp Q)
  isComposite_comp Q := (c.isComposite_comp Q).map _
  square e he := Object.map (mapHom (sliceMap (mapLevel ψ 1) _) _ _) (c.square e he)
  faces_square e he :=
    ⟨mapCell₁_faceMap_map (mapLevel ψ 1) 2 (c.faces_square e he).1,
      mapCell₁_faceMap_map (mapLevel ψ 1) 0 (c.faces_square e he).2.1,
      mapCell₁_faceMap_map (mapLevel ψ 1) 1 (c.faces_square e he).2.2⟩
  exists_cube e he e' he' η θ ζ hζ := by
    obtain ⟨ω, e₂, e₀, e₁⟩ := c.exists_cube e he e' he' η θ ζ hζ
    exact ⟨Object.map (mapHom (mapHom (sliceMap (mapLevel ψ 1) _) _ _) _ _) ω,
      mapCell₂_faceMap_map (mapLevel ψ 1) 2 e₂, mapCell₂_faceMap_map (mapLevel ψ 1) 0 e₀,
      mapCell₂_faceMap_map (mapLevel ψ 1) 1 e₁⟩

/-- A map of diagrams commutes with the action of a map of pointed sets. -/
theorem mapLevel_comp_levelMap {m l : ℕ} (f : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk l) :
    mapLevel ψ m ≫ Z.levelMap f = X.levelMap f ≫ mapLevel ψ l :=
  ((Functor.curry.map ψ).naturality f).symm

/-- A map of diagrams keeps products. -/
def ProductCells.map (c : A.ProductCells) : (A.map ψ).ProductCells where
  objProd T := Object.map (mapLevel ψ 2) (c.objProd T)
  faces_objProd T :=
    ⟨(congrArg (fun G ↦ Object.map G (c.objProd T)) (mapLevel_comp_levelMap ψ _)).trans
        (congrArg (Object.map (mapLevel ψ 1)) (c.faces_objProd T).1),
      (congrArg (fun G ↦ Object.map G (c.objProd T)) (mapLevel_comp_levelMap ψ _)).trans
        (congrArg (Object.map (mapLevel ψ 1)) (c.faces_objProd T).2.1),
      (congrArg (fun G ↦ Object.map G (c.objProd T)) (mapLevel_comp_levelMap ψ _)).trans
        (congrArg (Object.map (mapLevel ψ 1)) (c.faces_objProd T).2.2)⟩
  bimoduleProd E := Object.map (mapHom (mapLevel ψ 2) _ _) (c.bimoduleProd E)
  faces_bimoduleProd E :=
    ⟨(congrArg (fun G ↦ mapCell₁ G (c.bimoduleProd E).1) (mapLevel_comp_levelMap ψ _)).trans
        (congrArg (mapCell₁ (mapLevel ψ 1)) (c.faces_bimoduleProd E).1),
      (congrArg (fun G ↦ mapCell₁ G (c.bimoduleProd E).1) (mapLevel_comp_levelMap ψ _)).trans
        (congrArg (mapCell₁ (mapLevel ψ 1)) (c.faces_bimoduleProd E).2.1),
      (congrArg (fun G ↦ mapCell₁ G (c.bimoduleProd E).1) (mapLevel_comp_levelMap ψ _)).trans
        (congrArg (mapCell₁ (mapLevel ψ 1)) (c.faces_bimoduleProd E).2.2)⟩
  functorProd e he := Object.map (mapHom (mapHom (mapLevel ψ 2) _ _) _ _) (c.functorProd e he)
  faces_functorProd e he :=
    ⟨(congrArg (fun G ↦ mapCell₂ G (cell (c.functorProd e he)))
          (mapLevel_comp_levelMap ψ _)).trans
        (congrArg (mapCell₂ (mapLevel ψ 1)) (c.faces_functorProd e he).1),
      (congrArg (fun G ↦ mapCell₂ G (cell (c.functorProd e he)))
          (mapLevel_comp_levelMap ψ _)).trans
        (congrArg (mapCell₂ (mapLevel ψ 1)) (c.faces_functorProd e he).2.1),
      (congrArg (fun G ↦ mapCell₂ G (cell (c.functorProd e he)))
          (mapLevel_comp_levelMap ψ _)).trans
        (congrArg (mapCell₂ (mapLevel ψ 1)) (c.faces_functorProd e he).2.2)⟩
  exists_productTransformation e e' η η' ζ h := by
    obtain ⟨ω, e₁, e₂, e₃⟩ := c.exists_productTransformation e e' η η' ζ h
    exact ⟨Object.map (mapHom (mapHom (mapHom (mapLevel ψ 2) _ _) _ _) _ _) ω,
      (congrArg (fun G ↦ mapCell₃ G (cell₃ ω)) (mapLevel_comp_levelMap ψ _)).trans
        (congrArg (mapCell₃ (mapLevel ψ 1)) e₁),
      (congrArg (fun G ↦ mapCell₃ G (cell₃ ω)) (mapLevel_comp_levelMap ψ _)).trans
        (congrArg (mapCell₃ (mapLevel ψ 1)) e₂),
      (congrArg (fun G ↦ mapCell₃ G (cell₃ ω)) (mapLevel_comp_levelMap ψ _)).trans
        (congrArg (mapCell₃ (mapLevel ψ 1)) e₃)⟩

end TensCells

end BraidedDualizability.TensModel

end
