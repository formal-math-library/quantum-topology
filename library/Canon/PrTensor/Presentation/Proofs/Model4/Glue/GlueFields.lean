import Canon.PrTensor.Presentation.Proofs.Model4.Glue.GlueGrids
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.GlueStrings
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringInvertible
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringPointIso
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.RestrictLemmas

/-!
# Gluing in the first direction in the diagram of strings of grids

With the second index of the grids fixed, strings of length zero and one over one point on
`[a + 1]`, and morphisms of the latter, are glued from their restrictions to the front and to the
last edge. These are the gluing conditions of a Segal diagram.

## Main results

* `moritaGridCondition.exists_glue_atSecond`, `moritaGridCondition.exists_glue_edge_atSecond`:
  glued strings.
* `moritaGridCondition.glue_hom_ext_atSecond`, `moritaGridCondition.exists_glue_hom_atSecond`:
  glued morphisms.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel GridCondition

universe u

variable {k : Type u} [Field k]

namespace moritaGridCondition

variable (q : SimplexCategory) {a : ℕ}

/-- The vertices of the ends of a string of length one. -/
theorem restrB_vertex (j : Fin 2)
    (s : ((moritaGridCondition k).stringDiagram.atSecond q).cat 1 a 1) :
    ((((moritaGridCondition k).stringDiagram.atSecond q).restrB 1 a (SimplexCategory.δ j)).obj
        s).1 0 = s.1 ((SimplexCategory.δ j).toOrderHom 0) :=
  congrArg
    (fun t : (moritaGridCondition k).StringCat 1 (Fin (a + 1)) (Fin (q.len + 1)) (Fin 1) ↦ t.1 0)
    (Functor.congr_obj ((moritaGridCondition k).restrB_atSecond q 1 a (SimplexCategory.δ j)) s)

/-- A string of length zero on `[a]` and one on `[1]` with isomorphic shared vertex come from one
on `[a + 1]`. -/
theorem exists_glue_atSecond (x : ((moritaGridCondition k).stringDiagram.atSecond q).cat 1 a 0)
    (y : ((moritaGridCondition k).stringDiagram.atSecond q).cat 1 1 0)
    (h : Nonempty ((((moritaGridCondition k).stringDiagram.atSecond q).restrLast 1 a 0).obj x ≅
      (((moritaGridCondition k).stringDiagram.atSecond q).restrFirst 1 0).obj y)) :
    ∃ z, Nonempty ((((moritaGridCondition k).stringDiagram.atSecond q).restrFront 1 a 0).obj z ≅
          x) ∧
      Nonempty ((((moritaGridCondition k).stringDiagram.atSecond q).restrBack 1 a 0).obj z ≅
        y) := by
  have e : ((x.1 0).pullback (ColourMap.id 1) (lastVertexPoint a) OrderHom.id).1 =
      ((y.1 0).pullback (ColourMap.id 1) firstVertexPoint OrderHom.id).1 :=
    congrArg Subtype.val (congrFun (fst_eq h.some.hom) 0)
  obtain ⟨z, hz, uz, hf, hb⟩ := GridData.exists_glue_grid (x.1 0).2.1 (x.1 0).2.2 (y.1 0).2.1
    (y.1 0).2.2 e
  let L : (moritaGridCondition k).Obj 1 (Fin (a + 2)) (Fin (q.len + 1)) := ⟨z, hz, uz⟩
  have hf' : (restrictStrings (C := moritaGridCondition k) (ColourMap.id 1) (frontPoints a)
      OrderHom.id (OrderHom.id : Fin 1 →o Fin 1)).obj (constString L) = constString (x.1 0) :=
    (restrictStrings_constString L _ _ _ _).trans (congrArg constString (Subtype.ext hf :
      L.pullback (ColourMap.id 1) (frontPoints a) OrderHom.id = x.1 0))
  have hb' : (restrictStrings (C := moritaGridCondition k) (ColourMap.id 1) (backPoints a)
      OrderHom.id (OrderHom.id : Fin 1 →o Fin 1)).obj (constString L) = constString (y.1 0) :=
    (restrictStrings_constString L _ _ _ _).trans (congrArg constString (Subtype.ext hb :
      L.pullback (ColourMap.id 1) (backPoints a) OrderHom.id = y.1 0))
  exact ⟨constString (R := Fin 1) L, ⟨eqToIso hf' ≪≫ (nonempty_iso_constString x).some⟩,
    ⟨eqToIso hb' ≪≫ (nonempty_iso_constString y).some⟩⟩

/-- Morphisms of strings of length one are equal if their fronts and last edges are. -/
theorem glue_hom_ext_atSecond
    {f g : ((moritaGridCondition k).stringDiagram.atSecond q).cat 1 (a + 1) 1} (u v : f ⟶ g)
    (h₁ : (((moritaGridCondition k).stringDiagram.atSecond q).restrFront 1 a 1).map u =
      (((moritaGridCondition k).stringDiagram.atSecond q).restrFront 1 a 1).map v)
    (h₂ : (((moritaGridCondition k).stringDiagram.atSecond q).restrBack 1 a 1).map u =
      (((moritaGridCondition k).stringDiagram.atSecond q).restrBack 1 a 1).map v) : u = v := by
  obtain ⟨V, x⟩ := f
  obtain ⟨W, y⟩ := g
  obtain rfl : V = W := fst_eq u
  obtain ⟨η, rfl⟩ := ((moritaGridCondition k).stringIncl V).map_surjective u
  obtain ⟨θ, rfl⟩ := ((moritaGridCondition k).stringIncl V).map_surjective v
  exact congrArg _ (glue_hom_ext_strings η θ h₁ h₂)

/-- Morphisms of fronts and of last edges agreeing at vertex `a` come from one. -/
theorem exists_glue_hom_atSecond
    {f g : ((moritaGridCondition k).stringDiagram.atSecond q).cat 1 (a + 1) 1}
    (hs : ((moritaGridCondition k).stringDiagram.atSecond q).SameEnds f g)
    (u : (((moritaGridCondition k).stringDiagram.atSecond q).restrFront 1 a 1).obj f ⟶
      (((moritaGridCondition k).stringDiagram.atSecond q).restrFront 1 a 1).obj g)
    (v : (((moritaGridCondition k).stringDiagram.atSecond q).restrBack 1 a 1).obj f ⟶
      (((moritaGridCondition k).stringDiagram.atSecond q).restrBack 1 a 1).obj g)
    (h : HEq ((((moritaGridCondition k).stringDiagram.atSecond q).restrLast 1 a 1).map u)
      ((((moritaGridCondition k).stringDiagram.atSecond q).restrFirst 1 1).map v)) :
    ∃ w : f ⟶ g, (((moritaGridCondition k).stringDiagram.atSecond q).restrFront 1 a 1).map w = u ∧
      (((moritaGridCondition k).stringDiagram.atSecond q).restrBack 1 a 1).map w = v := by
  obtain ⟨V, x⟩ := f
  obtain ⟨W, y⟩ := g
  obtain rfl : V = W := funext fun β ↦ by
    fin_cases β
    · exact ((restrB_vertex q 1 ⟨V, x⟩).symm.trans (congrFun (fst_eq (hs 1).some.hom) 0)).trans
        (restrB_vertex q 1 ⟨W, y⟩)
    · exact ((restrB_vertex q 0 ⟨V, x⟩).symm.trans (congrFun (fst_eq (hs 0).some.hom) 0)).trans
        (restrB_vertex q 0 ⟨W, y⟩)
  exact exists_glue_hom_strings x y u v h

/-- Strings of length one on the front and on the last edge with one middle glue between any ends
restricting to theirs. -/
theorem exists_glue_edge_atSecond
    (z : Fin 2 → ((moritaGridCondition k).stringDiagram.atSecond q).cat 1 (a + 1) 0)
    (s : ((moritaGridCondition k).stringDiagram.atSecond q).cat 1 a 1)
    (t : ((moritaGridCondition k).stringDiagram.atSecond q).cat 1 1 1)
    (hst : (((moritaGridCondition k).stringDiagram.atSecond q).restrLast 1 a 1).obj s =
      (((moritaGridCondition k).stringDiagram.atSecond q).restrFirst 1 1).obj t)
    (hz : ∀ i : Fin 2,
      Nonempty ((((moritaGridCondition k).stringDiagram.atSecond q).restrB 1 a
          (SimplexCategory.δ i)).obj s ≅
        (((moritaGridCondition k).stringDiagram.atSecond q).restrFront 1 a 0).obj (z i)) ∧
      Nonempty ((((moritaGridCondition k).stringDiagram.atSecond q).restrB 1 1
          (SimplexCategory.δ i)).obj t ≅
        (((moritaGridCondition k).stringDiagram.atSecond q).restrBack 1 a 0).obj (z i))) :
    ∃ (f : ((moritaGridCondition k).stringDiagram.atSecond q).cat 1 (a + 1) 1)
      (u : (((moritaGridCondition k).stringDiagram.atSecond q).restrFront 1 a 1).obj f ≅ s)
      (v : (((moritaGridCondition k).stringDiagram.atSecond q).restrBack 1 a 1).obj f ≅ t),
      (∀ i : Fin 2, Nonempty ((((moritaGridCondition k).stringDiagram.atSecond q).restrB 1 (a + 1)
          (SimplexCategory.δ i)).obj f ≅ z i)) ∧
        HEq ((((moritaGridCondition k).stringDiagram.atSecond q).restrLast 1 a 1).map u.hom)
          ((((moritaGridCondition k).stringDiagram.atSecond q).restrFirst 1 1).map v.hom) := by
  let V : Fin 2 → (moritaGridCondition k).Obj 1 (Fin (a + 2)) (Fin (q.len + 1)) :=
    ![(z 1).1 0, (z 0).1 0]
  obtain ⟨S, x⟩ := s
  obtain ⟨T, y⟩ := t
  obtain rfl : S = fun β ↦ (V β).pullback (ColourMap.id 1) (frontPoints a) OrderHom.id :=
    funext fun β ↦ by
      fin_cases β
      · exact (restrB_vertex q 1 ⟨S, x⟩).symm.trans (congrFun (fst_eq (hz 1).1.some.hom) 0)
      · exact (restrB_vertex q 0 ⟨S, x⟩).symm.trans (congrFun (fst_eq (hz 0).1.some.hom) 0)
  obtain rfl : T = fun β ↦ (V β).pullback (ColourMap.id 1) (backPoints a) OrderHom.id :=
    funext fun β ↦ by
      fin_cases β
      · exact (restrB_vertex q 1 ⟨T, y⟩).symm.trans (congrFun (fst_eq (hz 1).2.some.hom) 0)
      · exact (restrB_vertex q 0 ⟨T, y⟩).symm.trans (congrFun (fst_eq (hz 0).2.some.hom) 0)
  obtain ⟨f, u, v, huv⟩ := exists_glue_edge_strings V x y hst
  refine ⟨⟨V, f⟩, u, v, fun i ↦ ?_, huv⟩
  have e : ((((moritaGridCondition k).stringDiagram.atSecond q).restrB 1 (a + 1)
      (SimplexCategory.δ i)).obj ⟨V, f⟩).1 0 = (z i).1 0 :=
    (restrB_vertex q i ⟨V, f⟩).trans (by fin_cases i <;> rfl)
  exact ⟨(nonempty_iso_constString _).some.symm ≪≫ eqToIso (congrArg constString e) ≪≫
    (nonempty_iso_constString (z i)).some⟩

end moritaGridCondition

end BraidedDualizability.BrTensModel

end
