import Canon.PrTensor.Presentation.Proofs.Model4.Glue.GridEdge
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.GlueJunction

/-!
# Gluing strings of length one of grids on one colour

Strings of length one of Morita grids on one colour with canonical units, and their morphisms, are
glued from their restrictions to the front `[a]` and to the last edge of the first direction of the
grids, the second direction being any preorder.

## Main results

* `moritaGridCondition.glue_hom_ext_strings`, `moritaGridCondition.exists_glue_hom_strings`: the
  glued morphism, unique.
* `moritaGridCondition.exists_glue_edge_strings`: the glued string, with its ends given.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P P₁ P₂ P' Q R : Type} [Preorder P] [Preorder P₁] [Preorder P₂]
  [Preorder P'] [Preorder Q] [Preorder R]

namespace moritaGridCondition

/-- Strings of grids on one colour restricted along a monotone map of the first direction. -/
abbrev gridRestr (f : P' →o P) :
    (moritaGridCondition k).StringCat 1 P Q R ⥤ (moritaGridCondition k).StringCat 1 P' Q R :=
  GridCondition.restrictStrings (ColourMap.id 1) f OrderHom.id OrderHom.id

section Congr

variable {V W : Fin 2 → (moritaGridCondition k).Obj 1 P Q}
  {X Y : (moritaGridCondition k).StringsWith V} {X' Y' : (moritaGridCondition k).StringsWith W}

/-- The edges of equal strings are equal. -/
theorem heq_edgeFunctor_obj (h : ((moritaGridCondition k).stringIncl V).obj X =
      ((moritaGridCondition k).stringIncl W).obj X') :
    HEq ((edgeFunctor V).obj X) ((edgeFunctor W).obj X') := by
  obtain rfl : V = W := congrArg Sigma.fst h
  rw [eq_of_heq (Sigma.mk.inj h).2]

/-- Morphisms between equal strings are equal if and only if their edges are. -/
theorem heq_stringIncl_map_iff
    (hX : ((moritaGridCondition k).stringIncl V).obj X =
      ((moritaGridCondition k).stringIncl W).obj X')
    (hY : ((moritaGridCondition k).stringIncl V).obj Y =
      ((moritaGridCondition k).stringIncl W).obj Y')
    {η : X ⟶ Y} {θ : X' ⟶ Y'} :
    HEq (((moritaGridCondition k).stringIncl V).map η)
        (((moritaGridCondition k).stringIncl W).map θ) ↔
      HEq ((edgeFunctor V).map η) ((edgeFunctor W).map θ) := by
  obtain rfl : V = W := congrArg Sigma.fst hX
  obtain rfl := eq_of_heq (Sigma.mk.inj hX).2
  obtain rfl := eq_of_heq (Sigma.mk.inj hY).2
  exact ⟨fun h ↦ heq_of_eq
      (congrArg _ (((moritaGridCondition k).stringIncl V).map_injective (eq_of_heq h))),
    fun h ↦ heq_of_eq (congrArg _ ((edgeFunctor V).map_injective (eq_of_heq h)))⟩

end Congr

section Junction

variable {f : P₁ →o P} {f' : P' →o P₁} {g : P₂ →o P} {g' : P' →o P₂}
  (e : f.comp f' = g.comp g')

include e

/-- Both ways of restricting a string to the shared points agree. -/
theorem gridRestr_gridRestr (X : (moritaGridCondition k).StringCat 1 P Q R) :
    (gridRestr f').obj ((gridRestr f).obj X) = (gridRestr g').obj ((gridRestr g).obj X) :=
  ((Functor.congr_obj (GridCondition.restrictStrings_comp (C := moritaGridCondition k)
      (R := R) (ColourMap.id 1) f OrderHom.id OrderHom.id (ColourMap.id 1) f' OrderHom.id
      OrderHom.id) X).symm.trans
    (congrArg (fun φ ↦ (gridRestr φ).obj X) e)).trans
      (Functor.congr_obj (GridCondition.restrictStrings_comp (C := moritaGridCondition k)
        (R := R) (ColourMap.id 1) g OrderHom.id OrderHom.id (ColourMap.id 1) g' OrderHom.id
        OrderHom.id) X)

variable {V : Fin 2 → (moritaGridCondition k).Obj 1 P Q}
  {x y : (moritaGridCondition k).StringsWith V}

/-- Morphisms of restricted strings agreeing at the shared points have edges agreeing there. -/
theorem heq_restrict_edge_map
    {η : x.pullback (ColourMap.id 1) f OrderHom.id OrderHom.id ⟶
      y.pullback (ColourMap.id 1) f OrderHom.id OrderHom.id}
    {θ : x.pullback (ColourMap.id 1) g OrderHom.id OrderHom.id ⟶
      y.pullback (ColourMap.id 1) g OrderHom.id OrderHom.id}
    (h : HEq ((gridRestr f').map (((moritaGridCondition k).stringIncl
        fun β ↦ (V β).pullback (ColourMap.id 1) f OrderHom.id).map η))
      ((gridRestr g').map (((moritaGridCondition k).stringIncl
        fun β ↦ (V β).pullback (ColourMap.id 1) g OrderHom.id).map θ))) :
    HEq ((PlaneHom.restrictFunctor f' OrderHom.id).map
        ((edgeFunctor fun β ↦ (V β).pullback (ColourMap.id 1) f OrderHom.id).map η))
      ((PlaneHom.restrictFunctor g' OrderHom.id).map
        ((edgeFunctor fun β ↦ (V β).pullback (ColourMap.id 1) g OrderHom.id).map θ)) :=
  (heq_stringIncl_map_iff (gridRestr_gridRestr e ⟨V, x⟩) (gridRestr_gridRestr e ⟨V, y⟩)
    (η := (GridString.pullbackFunctor (ColourMap.id 1) f' OrderHom.id OrderHom.id).map η)
    (θ := (GridString.pullbackFunctor (ColourMap.id 1) g' OrderHom.id OrderHom.id).map θ)).1 h

/-- If the edges of morphisms agree at the shared points, so do the morphisms of strings. -/
theorem heq_gridRestr_map
    {s : (moritaGridCondition k).StringsWith
      fun β ↦ (V β).pullback (ColourMap.id 1) f OrderHom.id}
    {t : (moritaGridCondition k).StringsWith
      fun β ↦ (V β).pullback (ColourMap.id 1) g OrderHom.id}
    (hst : (gridRestr (R := Fin 2) f').obj ⟨_, s⟩ = (gridRestr (R := Fin 2) g').obj ⟨_, t⟩)
    {η : x.pullback (ColourMap.id 1) f OrderHom.id OrderHom.id ⟶ s}
    {θ : x.pullback (ColourMap.id 1) g OrderHom.id OrderHom.id ⟶ t}
    (h : HEq ((PlaneHom.restrictFunctor f' OrderHom.id).map
        ((edgeFunctor fun β ↦ (V β).pullback (ColourMap.id 1) f OrderHom.id).map η))
      ((PlaneHom.restrictFunctor g' OrderHom.id).map
        ((edgeFunctor fun β ↦ (V β).pullback (ColourMap.id 1) g OrderHom.id).map θ))) :
    HEq ((gridRestr f').map (((moritaGridCondition k).stringIncl
        fun β ↦ (V β).pullback (ColourMap.id 1) f OrderHom.id).map η))
      ((gridRestr g').map (((moritaGridCondition k).stringIncl
        fun β ↦ (V β).pullback (ColourMap.id 1) g OrderHom.id).map θ)) :=
  (heq_stringIncl_map_iff (gridRestr_gridRestr e ⟨V, x⟩) hst
    (η := (GridString.pullbackFunctor (ColourMap.id 1) f' OrderHom.id OrderHom.id).map η)
    (θ := (GridString.pullbackFunctor (ColourMap.id 1) g' OrderHom.id OrderHom.id).map θ)).2 h

end Junction

variable {a : ℕ} {V : Fin 2 → (moritaGridCondition k).Obj 1 (Fin (a + 2)) Q}

/-- Morphisms of strings with the same ends are equal if their fronts and last edges are. -/
theorem glue_hom_ext_strings {x y : (moritaGridCondition k).StringsWith V}
    (η θ : x ⟶ y)
    (h₁ : (gridRestr (frontPoints a)).map (((moritaGridCondition k).stringIncl V).map η) =
      (gridRestr (frontPoints a)).map (((moritaGridCondition k).stringIncl V).map θ))
    (h₂ : (gridRestr (backPoints a)).map (((moritaGridCondition k).stringIncl V).map η) =
      (gridRestr (backPoints a)).map (((moritaGridCondition k).stringIncl V).map θ)) : η = θ := by
  refine (edgeFunctor V).map_injective
    (PlaneHom.simplex_glue_hom_ext (isMoritaDiagram_row (V 0)) ?_ ?_)
  · exact congrArg
      (edgeFunctor fun β ↦ (V β).pullback (ColourMap.id 1) (frontPoints a) OrderHom.id).map
      (((moritaGridCondition k).stringIncl _).map_injective h₁)
  · exact congrArg
      (edgeFunctor fun β ↦ (V β).pullback (ColourMap.id 1) (backPoints a) OrderHom.id).map
      (((moritaGridCondition k).stringIncl _).map_injective h₂)

/-- Morphisms of the fronts and of the last edges of strings with the same ends which agree at
vertex `a` come from one. -/
theorem exists_glue_hom_strings (x y : (moritaGridCondition k).StringsWith V)
    (u : (gridRestr (frontPoints a)).obj ⟨V, x⟩ ⟶ (gridRestr (frontPoints a)).obj ⟨V, y⟩)
    (v : (gridRestr (backPoints a)).obj ⟨V, x⟩ ⟶ (gridRestr (backPoints a)).obj ⟨V, y⟩)
    (h : HEq ((gridRestr (lastVertexPoint a)).map u) ((gridRestr firstVertexPoint).map v)) :
    ∃ w : (⟨V, x⟩ : (moritaGridCondition k).StringCat 1 (Fin (a + 2)) Q (Fin 2)) ⟶ ⟨V, y⟩,
      (gridRestr (frontPoints a)).map w = u ∧ (gridRestr (backPoints a)).map w = v := by
  let Vf := fun β ↦ (V β).pullback (ColourMap.id 1) (frontPoints a) OrderHom.id
  let Vb := fun β ↦ (V β).pullback (ColourMap.id 1) (backPoints a) OrderHom.id
  obtain ⟨η, rfl⟩ := ((moritaGridCondition k).stringIncl Vf).map_surjective u
  obtain ⟨θ, rfl⟩ := ((moritaGridCondition k).stringIncl Vb).map_surjective v
  have hmid := heq_restrict_edge_map (frontPoints_lastVertexPoint a) h
  obtain ⟨ω, h₁, h₂⟩ := PlaneHom.exists_simplex_glue_icon (isMoritaDiagram_row (V 0))
    (F := (edgeFunctor V).obj x) (G := (edgeFunctor V).obj y)
    ((edgeFunctor Vf).map η) ((edgeFunctor Vb).map θ) hmid
  obtain ⟨w, rfl⟩ := exists_edgeFunctor_map_eq V ω (PlaneHom.isIsoDiag_of_simplex_sides
    (isMoritaDiagram_row (V 0)) (η := ω) (by rw [h₁]; exact isIsoDiag_edgeFunctor_map Vf η)
    (by rw [h₂]; exact isIsoDiag_edgeFunctor_map Vb θ))
  exact ⟨((moritaGridCondition k).stringIncl V).map w,
    congrArg ((moritaGridCondition k).stringIncl Vf).map ((edgeFunctor Vf).map_injective h₁),
    congrArg ((moritaGridCondition k).stringIncl Vb).map ((edgeFunctor Vb).map_injective h₂)⟩

variable (V) in
/-- Strings of length one on the front and on the last edge which agree at vertex `a` glue between
any ends restricting to theirs. -/
theorem exists_glue_edge_strings
    (x : (moritaGridCondition k).StringsWith
      fun β ↦ (V β).pullback (ColourMap.id 1) (frontPoints a) OrderHom.id)
    (y : (moritaGridCondition k).StringsWith
      fun β ↦ (V β).pullback (ColourMap.id 1) (backPoints a) OrderHom.id)
    (h : (gridRestr (R := Fin 2) (lastVertexPoint a)).obj ⟨_, x⟩ =
      (gridRestr (R := Fin 2) firstVertexPoint).obj ⟨_, y⟩) :
    ∃ (f : (moritaGridCondition k).StringsWith V)
      (u : (gridRestr (frontPoints a)).obj ⟨V, f⟩ ≅ ⟨_, x⟩)
      (v : (gridRestr (backPoints a)).obj ⟨V, f⟩ ≅ ⟨_, y⟩),
      HEq ((gridRestr (lastVertexPoint a)).map u.hom)
        ((gridRestr firstVertexPoint).map v.hom) := by
  let Vf := fun β ↦ (V β).pullback (ColourMap.id 1) (frontPoints a) OrderHom.id
  let Vb := fun β ↦ (V β).pullback (ColourMap.id 1) (backPoints a) OrderHom.id
  obtain ⟨F, hf, hb⟩ := PlaneHom.exists_simplex_glue_planeHom (B := plane (V 1))
    (isMoritaDiagram_row (V 0)) (fun p ↦ isMoritaDiagram_row (V 1) p p le_rfl)
    ((edgeFunctor Vf).obj x) ((edgeFunctor Vb).obj y) (heq_edgeFunctor_obj h)
  let F' := (edgeFunctor V).objPreimage F
  let ε := (edgeFunctor V).objObjPreimageIso F
  obtain ⟨u₁, hu₁⟩ := exists_edgeFunctor_mapIso_eq Vf
    (x := F'.pullback (ColourMap.id 1) (frontPoints a) OrderHom.id OrderHom.id) (y := x)
    ((PlaneHom.restrictFunctor (frontPoints a) OrderHom.id).mapIso ε ≪≫ eqToIso hf)
  obtain ⟨v₁, hv₁⟩ := exists_edgeFunctor_mapIso_eq Vb
    (x := F'.pullback (ColourMap.id 1) (backPoints a) OrderHom.id OrderHom.id) (y := y)
    ((PlaneHom.restrictFunctor (backPoints a) OrderHom.id).mapIso ε ≪≫ eqToIso hb)
  refine ⟨F', ((moritaGridCondition k).stringIncl Vf).mapIso u₁,
    ((moritaGridCondition k).stringIncl Vb).mapIso v₁,
    heq_gridRestr_map (frontPoints_lastVertexPoint a) h ?_⟩
  have hu : (edgeFunctor Vf).map u₁.hom =
      (PlaneHom.restrictFunctor (frontPoints a) OrderHom.id).map ε.hom ≫ eqToHom hf :=
    congrArg Iso.hom hu₁
  have hv : (edgeFunctor Vb).map v₁.hom =
      (PlaneHom.restrictFunctor (backPoints a) OrderHom.id).map ε.hom ≫ eqToHom hb :=
    congrArg Iso.hom hv₁
  refine (heq_of_eq (congrArg
    (PlaneHom.restrictFunctor (lastVertexPoint a) OrderHom.id).map hu)).trans ?_
  exact (PlaneHom.heq_restrict_comp_eqToHom ε.hom (frontPoints_lastVertexPoint a) hf hb).trans
    (heq_of_eq (congrArg (PlaneHom.restrictFunctor firstVertexPoint OrderHom.id).map hv).symm)

end moritaGridCondition

end BraidedDualizability.BrTensModel

end
