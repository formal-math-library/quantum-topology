import Canon.PrTensor.Presentation.Proofs.Model.SingleColour
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.IconExtension
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.MoritaGrid
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.UnitHom
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringCells
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringEdge

/-!
# The edge of a string of length one of grids on one colour

Between Morita grids on one colour with canonical units, the edge at the colour of a string of
length one is a morphism of planes. Taking it is faithful and essentially surjective, and the
icons it reaches are those that are invertible on degenerate boxes.

## Main definitions

* `BraidedDualizability.BrTensModel.moritaGridCondition.edgeFunctor`: the edge at the colour.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q]

namespace moritaGridCondition

/-- The plane at the colour of a grid on one colour. -/
abbrev plane (x : (moritaGridCondition k).Obj 1 P Q) : Plane k P Q :=
  x.1.plane (fullColour 1)

/-- The rows of the plane at the colour are diagrams of the Morita 3-category. -/
theorem isMoritaDiagram_row (x : (moritaGridCondition k).Obj 1 P Q) (p q : Q) (g : p ≤ q) :
    ((plane x).row p q g).IsMoritaDiagram :=
  (x.2.1.plane _).row p q g

variable (V : Fin 2 → (moritaGridCondition k).Obj 1 P Q)

/-- The edge at the colour of a string of length one. -/
def edgeFunctor : (moritaGridCondition k).StringsWith V ⥤
    PlaneHom (plane (V 0)) (plane (V 1)) where
  obj x := (x.map (Fin.zero_le (1 : Fin 2))).hom (fullColour 1)
  map η := (η.app (Fin.zero_le (1 : Fin 2))).app (fullColour 1)

instance : (edgeFunctor V).Faithful where
  map_injective {_ _} _ _ e := GridString.hom_ext_edge
    (GridHom.icon_ext_single isSingleColour_one (V 0).2.1 fun _ ↦ e)

/-- The edge of a morphism of strings is invertible on degenerate boxes. -/
theorem isIsoDiag_edgeFunctor_map {x y : (moritaGridCondition k).StringsWith V} (η : x ⟶ y) :
    PlaneHom.IsIsoDiag ((edgeFunctor V).map η) :=
  η.isIso_diag _ (fullColour 1)

/-- An icon of the edges which is invertible on degenerate boxes comes from a morphism of
strings. -/
theorem exists_edgeFunctor_map_eq {x y : (moritaGridCondition k).StringsWith V}
    (f : (edgeFunctor V).obj x ⟶ (edgeFunctor V).obj y) (hf : PlaneHom.IsIsoDiag f) :
    ∃ η, (edgeFunctor V).map η = f := by
  obtain ⟨v, hv⟩ := GridHom.exists_icon_single isSingleColour_one (V 0).2.1
    (F := x.map (Fin.zero_le (1 : Fin 2))) (G := y.map (Fin.zero_le (1 : Fin 2))) fun _ ↦ f
  obtain ⟨η, rfl⟩ := GridString.exists_hom_edge v
    (GridHom.isIsoDiag_of_single isSingleColour_one (V 0).2.1 v fun a ↦ by rw [hv a]; exact hf)
  exact ⟨η, hv 0⟩

/-- An isomorphism of the edges comes from an isomorphism of strings. -/
theorem exists_edgeFunctor_mapIso_eq {x y : (moritaGridCondition k).StringsWith V}
    (e : (edgeFunctor V).obj x ≅ (edgeFunctor V).obj y) :
    ∃ i : x ≅ y, (edgeFunctor V).mapIso i = e := by
  obtain ⟨η, hη⟩ := exists_edgeFunctor_map_eq V e.hom (PlaneHom.isIsoDiag_of_isIso _)
  obtain ⟨θ, hθ⟩ := exists_edgeFunctor_map_eq V e.inv (PlaneHom.isIsoDiag_of_isIso _)
  refine ⟨⟨η, θ, (edgeFunctor V).map_injective ?_, (edgeFunctor V).map_injective ?_⟩, Iso.ext hη⟩
  · rw [Functor.map_comp, hη, hθ, e.hom_inv_id, CategoryTheory.Functor.map_id]
  · rw [Functor.map_comp, hη, hθ, e.inv_hom_id, CategoryTheory.Functor.map_id]

/-- Every morphism of the planes at the colour is that of a morphism of the grids. -/
theorem exists_hom_eq {x y : (moritaGridCondition k).Obj 1 P Q}
    (F : PlaneHom (plane x) (plane y)) : ∃ G : GridHom x.1 y.1, G.hom (fullColour 1) = F := by
  have key : ∀ {L M : GridData k 1 P Q}, (∃ A, L = GridData.ofPlane A) →
      (∃ B, M = GridData.ofPlane B) → ∀ F : PlaneHom (L.plane (fullColour 1))
        (M.plane (fullColour 1)), ∃ G : GridHom L M, G.hom (fullColour 1) = F := by
    rintro L M ⟨A, rfl⟩ ⟨B, rfl⟩ F
    exact ⟨GridHom.ofPlaneHom F, rfl⟩
  exact key ⟨_, x.2.2.eq_ofPlane⟩ ⟨_, y.2.2.eq_ofPlane⟩ F

instance : (edgeFunctor V).EssSurj where
  mem_essImage F := by
    obtain ⟨G, hG⟩ := exists_hom_eq F
    exact ⟨GridString.ofHom (W := fun β ↦ (V β).1) G, ⟨eqToIso hG⟩⟩

end moritaGridCondition

end BraidedDualizability.BrTensModel

end
