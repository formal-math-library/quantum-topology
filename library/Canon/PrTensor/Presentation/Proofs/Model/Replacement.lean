import Canon.PrTensor.Presentation.Proofs.TensPort.AnchoredCells
import Canon.PrTensor.Presentation.Proofs.Model.TensCells

/-!
# Cells of `Tens` along a map of diagrams

Cells of presentable tensor categories may be pushed along a map of diagrams. If the map induces
weak equivalences on the spaces of 2- and 3-morphisms, whose ends are fibrant, exhaustion in
these dimensions is inherited by the images.
-/

universe u

noncomputable section

open CategoryTheory Limits Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe BrTensModel.Universe.MultiSimplicialSpace

open Canon Canon.MultiSimplicialSpace PrTensor

namespace TensCells

variable {k : Type u} [Field k] {Y Z : GammaSpace.{u + 1} 3} (η : Y ⟶ Z)

/-- The image of an assignment of cells along a map of diagrams. -/
def map (A : TensCells k Y) : TensCells k Z where
  obj C := (A.obj C).map (mapLevel η 1)
  bimodule M := Object.map (mapHom (mapLevel η 1) _ _) (A.bimodule M)
  functor F := Object.map (mapHom (mapHom (mapLevel η 1) _ _) _ _) (A.functor F)
  transformation t :=
    Object.map (mapHom (mapHom (mapHom (mapLevel η 1) _ _) _ _) _ _) (A.transformation t)

variable {η} {A : TensCells k Y}

/-- Exhaustion of the morphisms of dimensions two and three between two bimodule categories
passes to the images along a map inducing weak equivalences on these spaces of morphisms. -/
theorem exhausts_hom_map {C D : TensCat k} (M N : BimodCatB C D)
    (hF₃ : ∀ x y f g, IsLevelwiseWeakEquivalence (mapHom (mapHom (mapLevel η 1) x y) f g))
    (hF₄ : ∀ x y f g v w,
      IsLevelwiseWeakEquivalence (mapHom (mapHom (mapHom (mapLevel η 1) x y) f g) v w))
    (hY : ∀ (x y : (Y.level 1).Object) (f g : (Hom x y).Object), HasFibrantEnds (Hom f g))
    (hZ : ∀ (x y : (Z.level 1).Object) (f g : (Hom x y).Object), HasFibrantEnds (Hom f g))
    (h₃ : Function.Surjective fun F : M ⟶ N ↦ SSet.π₀.mk (A.functor F))
    (h₄ : ∀ F G : M ⟶ N, Function.Bijective fun t : F ⟶ G ↦ SSet.π₀.mk (A.transformation t))
    (h₅ : ∀ {F G : M ⟶ N} (t : F ⟶ G), Canon.IsWeakEquivalence
      (terminal.from (componentsSubcomplex _ {SSet.π₀.mk (A.transformation t)} : SSet))) :
    (Function.Surjective fun F : M ⟶ N ↦ SSet.π₀.mk ((A.map η).functor F)) ∧
      (∀ F G : M ⟶ N,
        Function.Bijective fun t : F ⟶ G ↦ SSet.π₀.mk ((A.map η).transformation t)) ∧
      ∀ {F G : M ⟶ N} (t : F ⟶ G), Canon.IsWeakEquivalence
        (terminal.from (componentsSubcomplex _
          {SSet.π₀.mk ((A.map η).transformation t)} : SSet)) := by
  refine ⟨fun c ↦ ?_, fun F G ↦ ⟨fun s t hst ↦ (h₄ F G).1 ((π₀_mk_map_iff
    (hF₄ _ _ _ _ _ _)).1 hst), fun c ↦ ?_⟩, fun {F G} t ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := c.mk_surjective
    obtain ⟨x, hx⟩ := exists_π₀_mk_map (hF₃ _ _ (A.bimodule M) (A.bimodule N)) z
    obtain ⟨F, hF⟩ := h₃ (SSet.π₀.mk x)
    exact ⟨F, (π₀_mk_map _ hF).trans hx⟩
  · obtain ⟨z, rfl⟩ := c.mk_surjective
    obtain ⟨x, hx⟩ := exists_π₀_mk_map (hF₄ _ _ _ _ (A.functor F) (A.functor G)) z
    obtain ⟨s, hs⟩ := (h₄ F G).2 (SSet.π₀.mk x)
    exact ⟨s, (π₀_mk_map _ hs).trans hx⟩
  · have := kanComplex_hom (hY (A.obj C) (A.obj D) (A.bimodule M) (A.bimodule N)) (A.functor F)
      (A.functor G) (op (MultiSimplex.zero 0))
    exact @BrTensModel.Universe.isWeakEquivalence_terminal_componentsSubcomplex _ _ (by assumption)
      (kanComplex_hom (hZ _ _ ((A.map η).bimodule M) ((A.map η).bimodule N))
        ((A.map η).functor F) ((A.map η).functor G) (op (MultiSimplex.zero 0)))
      ( (mapHom (mapHom (mapHom (mapLevel η 1) (A.obj C) (A.obj D)) (A.bimodule M)
        (A.bimodule N)) (A.functor F) (A.functor G)).app (op (MultiSimplex.zero 0)))
      (hF₄ _ _ _ _ _ _ _) (A.transformation t) (h₅ t)

end TensCells

end BraidedDualizability.TensModel

end
