import Canon.PrTensor.Presentation.Proofs.Model4.Labels.CellData
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ChainPoints
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StrictCells

/-!
# The cells of cell data among the constant vertices of strings of grids

The labels of cell data in a diagram of categories of strings become strict cells in the vertices
of the spaces of strings of grids: objects, 1-, 2- and 3-morphisms are chains of length zero and
transformations chains of length one, with all ends prescribed on the nose. These vertices are
constant along the lengths of strings, so they are points of the replaced grids.

## Main definitions

* `BraidedDualizability.BrTensModel.CellLabels4.cells`: the strict cells.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Canon Canon.MultiSimplicialSpace PrTensor GridDiagram

variable {k : Type u} [Field k] {S : SubBrTens k} {G : GridDiagram.{u + 1}}

namespace CellLabels4

variable (L : CellLabels4 S G)

/-- The vertex of a braided tensor category. -/
abbrev objCell (X : S.Obj) : (G.constantPoints.level 1).Object :=
  ⟨objChain (L.obj X), isConstantAlong_length_zero _ rfl⟩

/-- The 1-morphism of a central algebra among the vertices of strings of grids. -/
def oneCell {X Y : S.Obj} (C : S.One X Y) : (Hom (L.objCell X) (L.objCell Y)).Object :=
  ⟨⟨objChain (L.one C), isConstantAlong_length_zero _ rfl⟩, (mem_homSubcomplex_vertex_iff _ _ _ _).2
    ⟨Subtype.ext ((coreNerve_map_objChain _ _ _).trans ((congrArg objChain (L.one_faces C).1).trans
        (Eq.symm ((coreNerve_map_objChain _ _ _).trans (congrArg objChain
          (restr_self_obj (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
            _)))))),
      Subtype.ext ((coreNerve_map_objChain _ _ _).trans ((congrArg objChain (L.one_faces C).2).trans
        (Eq.symm ((coreNerve_map_objChain _ _ _).trans (congrArg objChain
          (restr_self_obj (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
            _))))))⟩⟩

/-- The 2-morphism of a centered bimodule category among the vertices of strings of grids. -/
def twoCell {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D) :
    (Hom (L.oneCell C) (L.oneCell D)).Object :=
  ⟨⟨⟨objChain (L.two M), isConstantAlong_length_zero _ rfl⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext ((coreNerve_map_objChain _ _ _).trans
        ((congrArg objChain (L.two_faces M).2.2.1).trans
          (Eq.symm ((coreNerve_map_objChain _ _ _).trans (congrArg objChain
            (restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
              (Subsingleton.elim _ _) _)))))),
        Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain (L.two_faces M).2.2.2).trans
          (Eq.symm ((coreNerve_map_objChain _ _ _).trans (congrArg objChain
            (restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
              (Subsingleton.elim _ _) _))))))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain (L.two_faces M).1).trans
          (Eq.symm ((coreNerve_map_objChain _ _ _).trans (congrArg objChain
            (restr_self_obj rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) _))))))),
        Subtype.ext (Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain (L.two_faces M).2.1).trans
          (Eq.symm ((coreNerve_map_objChain _ _ _).trans (congrArg objChain
            (restr_self_obj rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) _)))))))⟩⟩

/-- The 3-morphism of a functor among the vertices of strings of grids. -/
def threeCell {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (F : S.Three M N) :
    (Hom (L.twoCell M) (L.twoCell N)).Object :=
  ⟨⟨⟨⟨objChain (L.three F), isConstantAlong_length_zero _ rfl⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext ((coreNerve_map_objChain _ _ _).trans
        ((congrArg objChain ((L.three_faces F).2.2.2.2.1.trans
            ((restr_restr_obj _ rfl rfl rfl _).trans (restr_obj_congr _ (Subsingleton.elim _ _)
              (Subsingleton.elim _ _) (Subsingleton.elim _ _) _)))).trans
          (Eq.symm (coreNerve_map_objChain _ _ _)))),
        Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain ((L.three_faces F).2.2.2.2.2.trans
            ((restr_restr_obj _ rfl rfl rfl _).trans (restr_obj_congr _ (Subsingleton.elim _ _)
              (Subsingleton.elim _ _) (Subsingleton.elim _ _) _)))).trans
          (Eq.symm (coreNerve_map_objChain _ _ _))))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain ((L.three_faces F).2.2.1.trans (restr_obj_congr _ rfl
            (Subsingleton.elim _ _) (Subsingleton.elim _ _) _))).trans
          (Eq.symm (coreNerve_map_objChain _ _ _))))),
        Subtype.ext (Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain ((L.three_faces F).2.2.2.1.trans (restr_obj_congr _ rfl
            (Subsingleton.elim _ _) (Subsingleton.elim _ _) _))).trans
          (Eq.symm (coreNerve_map_objChain _ _ _)))))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext (Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain (L.three_faces F).1).trans
          (Eq.symm ((coreNerve_map_objChain _ _ _).trans (congrArg objChain
            (restr_self_obj rfl rfl (Subsingleton.elim _ _) _)))))))),
        Subtype.ext (Subtype.ext (Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain (L.three_faces F).2.1).trans
          (Eq.symm ((coreNerve_map_objChain _ _ _).trans (congrArg objChain
            (restr_self_obj rfl rfl (Subsingleton.elim _ _) _))))))))⟩⟩

/-- The 4-morphism of a transformation among the vertices of strings of grids. -/
def fourCell {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {F F' : S.Three M N}
    (η : F.1 ⟶ F'.1) : (Hom (L.threeCell F) (L.threeCell F')).Object :=
  ⟨⟨⟨⟨⟨arrowChain (L.four η), isConstantAlong_chainVertex _ fun θ {_ _} f ↦
          mk₁_map_eqToHom _ _ ((L.four_fixesEnds η).2.2.exists_eqToHom θ) f⟩,
            (mem_homSubcomplex_vertex_iff _ _ _ _).2
        ⟨Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
            ((arrowChain_eq_id
              ((L.three_faces F).2.2.2.2.1.trans ((restr_restr_obj _ rfl rfl rfl _).trans
                (restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
                  (Subsingleton.elim _ _) _)))
              ((L.three_faces F').2.2.2.2.1.trans ((restr_restr_obj _ rfl rfl rfl _).trans
                (restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
                  (Subsingleton.elim _ _) _)))
              ((L.four_fixesEnds η).1 1)).trans
                (coreNerve_map_objChain_degenerate _ _ _).symm)),
          Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
            ((arrowChain_eq_id
              ((L.three_faces F).2.2.2.2.2.trans ((restr_restr_obj _ rfl rfl rfl _).trans
                (restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
                  (Subsingleton.elim _ _) _)))
              ((L.three_faces F').2.2.2.2.2.trans ((restr_restr_obj _ rfl rfl rfl _).trans
                (restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
                  (Subsingleton.elim _ _) _)))
              ((L.four_fixesEnds η).1 0)).trans
                (coreNerve_map_objChain_degenerate _ _ _).symm))⟩⟩,
      (mem_homSubcomplex_vertex_iff _ _ _ _).2
        ⟨Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
            ((arrowChain_eq_id
              ((L.three_faces F).2.2.1.trans (restr_obj_congr _ rfl (Subsingleton.elim _ _)
                (Subsingleton.elim _ _) _))
              ((L.three_faces F').2.2.1.trans (restr_obj_congr _ rfl (Subsingleton.elim _ _)
                (Subsingleton.elim _ _) _))
              ((L.four_fixesEnds η).2.1 1)).trans
                (coreNerve_map_objChain_degenerate _ _ _).symm))),
          Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
            ((arrowChain_eq_id
              ((L.three_faces F).2.2.2.1.trans (restr_obj_congr _ rfl (Subsingleton.elim _ _)
                (Subsingleton.elim _ _) _))
              ((L.three_faces F').2.2.2.1.trans (restr_obj_congr _ rfl (Subsingleton.elim _ _)
                (Subsingleton.elim _ _) _))
              ((L.four_fixesEnds η).2.1 0)).trans
                (coreNerve_map_objChain_degenerate _ _ _).symm)))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
          ((arrowChain_eq_id
            ((L.three_faces F).1.trans (restr_self_obj rfl rfl (Subsingleton.elim _ _) _).symm)
            ((L.three_faces F').1.trans (restr_self_obj rfl rfl (Subsingleton.elim _ _) _).symm)
            ((L.four_fixesEnds η).2.2 1)).trans
              (coreNerve_map_objChain_degenerate _ _ _).symm)))),
        Subtype.ext (Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
          ((arrowChain_eq_id
            ((L.three_faces F).2.1.trans (restr_self_obj rfl rfl (Subsingleton.elim _ _) _).symm)
            ((L.three_faces F').2.1.trans (restr_self_obj rfl rfl (Subsingleton.elim _ _) _).symm)
            ((L.four_fixesEnds η).2.2 0)).trans
              (coreNerve_map_objChain_degenerate _ _ _).symm))))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext
        ((coreNerve_map_arrowChain_end _ 1 _).trans
          (Eq.symm ((coreNerve_map_objChain _ _ _).trans
            (congrArg objChain
              ((restr_self_obj rfl rfl rfl _).trans (restr_self_obj rfl rfl rfl _).symm)))))))),
        Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext
          ((coreNerve_map_arrowChain_end _ 0 _).trans
          (Eq.symm ((coreNerve_map_objChain _ _ _).trans
            (congrArg objChain
              ((restr_self_obj rfl rfl rfl _).trans (restr_self_obj rfl rfl rfl _).symm))))))))⟩⟩

/-- The strict cells of cell data among the vertices of strings of grids. -/
def cells : StrictCells4 S G.constantPoints :=
  ⟨L.objCell, L.oneCell, L.twoCell, L.threeCell, L.fourCell⟩

end CellLabels4

end BraidedDualizability.BrTensModel

end
