import Canon.PrTensor.Presentation.Proofs.Model.MoritaCondition
import Canon.PrTensor.Presentation.Proofs.Model.StringCells
import Canon.PrTensor.Presentation.Proofs.Model.StringColumn
import Canon.PrTensor.Presentation.Proofs.Model.UnitEquivalence

/-!
# The edge of a string of length one

The edge at the point of a string of length `1` between Morita diagrams on one point is a morphism
of their collages. Taking it is faithful, essentially surjective and compatible with restriction.
Its image on morphisms consists of the icons with invertible components at the diagonal cells, so
it is full on isomorphisms.

## Main definitions

* `BraidedDualizability.TensModel.moritaCondition.edgeFunctor`: the edge of a string of length one
  on one point.
-/

universe u

noncomputable section

open CategoryTheory

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q]

namespace moritaCondition

/-- The collage at the point of a diagram on one point. -/
abbrev collage (x : (moritaCondition k).Obj 1 P) : Collage k P :=
  x.1.collage (fullColour 1)

/-- The collage at the point is a diagram of the Morita 3-category. -/
theorem isMoritaDiagram_collage (x : (moritaCondition k).Obj 1 P) : (collage x).IsMoritaDiagram :=
  x.2.1.isMoritaDiagram _

variable (V : Fin 2 → (moritaCondition k).Obj 1 P)

/-- The edge at the point of a string of length `1`. -/
def edgeFunctor : (moritaCondition k).StringsWith V ⥤
    CollageHom (collage (V 0)) (collage (V 1)) where
  obj x := (x.map (Fin.zero_le (1 : Fin 2))).hom (fullColour 1)
  map η := (η.app (Fin.zero_le (1 : Fin 2))).app (fullColour 1)

/-- A diagram on one point is that of its collage. -/
theorem exists_eq_ofCollage :
    ∃ (B : Fin 2 → Collage k P) (hB : ∀ β, (B β).IsMoritaDiagram),
      V = fun β ↦ ofCollage (B β) (hB β) :=
  ⟨_, _, funext fun β ↦ eq_ofCollage (V β)⟩

instance : (edgeFunctor V).Faithful where
  map_injective {x y} η θ e := by
    obtain ⟨B, hB, rfl⟩ := exists_eq_ofCollage V
    exact LevelString.hom_ext_edge ((LevelHom.atPoint (B 0) (B 1)).map_injective e)

/-- An icon between morphisms of canonical diagrams on one point is invertible when its component
at the point is. -/
theorem isIso_of_component {L L' : (moritaCondition k).Obj 1 P} {F G : LevelHom L.1 L'.1}
    (v : F ⟶ G) [IsIso (v.app (fullColour 1))] : IsIso v := by
  obtain ⟨B, hB, rfl⟩ : ∃ B hB, L = ofCollage B hB := ⟨_, _, eq_ofCollage L⟩
  obtain ⟨B', hB', rfl⟩ : ∃ B hB, L' = ofCollage B hB := ⟨_, _, eq_ofCollage L'⟩
  have : IsIso ((LevelHom.atPoint B B').map v) := ‹IsIso (v.app (fullColour 1))›
  exact isIso_of_fully_faithful (LevelHom.atPoint B B') v

/-- An icon between morphisms of canonical diagrams on one point has invertible diagonal
components at every colour when it has them at the point. -/
theorem isIsoDiag_of_component {L L' : (moritaCondition k).Obj 1 P} {F G : LevelHom L.1 L'.1}
    (v : F ⟶ G) (hv : ∀ i X, IsIso (((v.app (fullColour 1)).app i i le_rfl).app X)) :
    LevelHom.IsIsoDiag v := fun S i X ↦ by
  let f : Fin 1 →o P := OrderHom.const (Fin 1) i
  let u := (LevelHom.pullbackFunctor (ColourMap.id 1) f).map v
  have h : ∀ a b (h : a ≤ b), IsIso ((u.app (fullColour 1)).app a b h) := fun a b h ↦ by
    have : ∀ X, IsIso (((u.app (fullColour 1)).app a b h).app X) := fun X ↦ hv i X
    exact NatIso.isIso_of_isIso_app _
  have : IsIso (u.app (fullColour 1)) :=
    (CollageHom.isoMk (u.app (fullColour 1))
      (fun a b e ↦ have := h a b e; inv ((u.app (fullColour 1)).app a b e))
      (fun a b e ↦ have := h a b e; IsIso.hom_inv_id _)
      fun a b e ↦ have := h a b e; IsIso.inv_hom_id _).isIso_hom
  have : IsIso u := @isIso_of_component k _ _ _ (L.pullback (ColourMap.id 1) f)
    (L'.pullback (ColourMap.id 1) f) _ _ u this
  exact LevelHom.isIsoDiag_of_isIso u S 0 X

/-- The image of a morphism of strings has invertible diagonal components. -/
theorem isIso_edgeFunctor_map {x y : (moritaCondition k).StringsWith V} (η : x ⟶ y) (i : P)
    (X : (collage (V 0)).Cell i i le_rfl) :
    IsIso ((((edgeFunctor V).map η).app i i le_rfl).app X) :=
  η.isIso_diag _ (fullColour 1) i X

/-- An icon of the edges with invertible diagonal components comes from a morphism of strings. -/
theorem exists_edgeFunctor_map_eq {x y : (moritaCondition k).StringsWith V}
    (f : (edgeFunctor V).obj x ⟶ (edgeFunctor V).obj y)
    (hf : ∀ i X, IsIso ((f.app i i le_rfl).app X)) : ∃ η, (edgeFunctor V).map η = f := by
  obtain ⟨B, hB, rfl⟩ := exists_eq_ofCollage V
  have i₁ : (LevelHom.atPoint (B 0) (B 1)).Full := inferInstance
  obtain ⟨v, hv⟩ := i₁.map_surjective
    (X := x.map (Fin.zero_le (1 : Fin 2))) (Y := y.map (Fin.zero_le (1 : Fin 2))) f
  have hv' : v.app (fullColour 1) = f := hv
  obtain ⟨η, hη⟩ := LevelString.exists_hom_edge v
    (isIsoDiag_of_component (L := ofCollage (B 0) (hB 0)) (L' := ofCollage (B 1) (hB 1)) v
      (hv' ▸ hf))
  exact ⟨η, (congrArg (LevelHom.atPoint (B 0) (B 1)).map hη).trans hv⟩

/-- An isomorphism of the edges comes from an isomorphism of strings. -/
theorem exists_edgeFunctor_mapIso_eq {x y : (moritaCondition k).StringsWith V}
    (e : (edgeFunctor V).obj x ≅ (edgeFunctor V).obj y) :
    ∃ i : x ≅ y, (edgeFunctor V).mapIso i = e := by
  obtain ⟨η, hη⟩ := exists_edgeFunctor_map_eq V e.hom fun i X ↦
    ⟨(e.inv.app i i le_rfl).app X,
      congrArg (fun t : CollageHom.Icon _ _ ↦ (t.app i i le_rfl).app X) e.hom_inv_id,
      congrArg (fun t : CollageHom.Icon _ _ ↦ (t.app i i le_rfl).app X) e.inv_hom_id⟩
  obtain ⟨θ, hθ⟩ := exists_edgeFunctor_map_eq V e.inv fun i X ↦
    ⟨(e.hom.app i i le_rfl).app X,
      congrArg (fun t : CollageHom.Icon _ _ ↦ (t.app i i le_rfl).app X) e.inv_hom_id,
      congrArg (fun t : CollageHom.Icon _ _ ↦ (t.app i i le_rfl).app X) e.hom_inv_id⟩
  refine ⟨⟨η, θ, (edgeFunctor V).map_injective ?_, (edgeFunctor V).map_injective ?_⟩,
    Iso.ext hη⟩
  · rw [Functor.map_comp, hη, hθ, e.hom_inv_id, CategoryTheory.Functor.map_id]
  · rw [Functor.map_comp, hη, hθ, e.inv_hom_id, CategoryTheory.Functor.map_id]

instance : (edgeFunctor V).EssSurj where
  mem_essImage F := by
    obtain ⟨B, hB, rfl⟩ := exists_eq_ofCollage V
    exact ⟨LevelString.ofHom
      (W := fun β ↦ LevelData.ofCollage (B β)) (LevelHom.ofCollageHom F), ⟨Iso.refl _⟩⟩

end moritaCondition

end BraidedDualizability.TensModel

end
