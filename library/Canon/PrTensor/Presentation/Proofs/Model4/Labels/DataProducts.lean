import Canon.PrTensor.Presentation.Proofs.Model4.Labels.DataCells

/-!
# Products of the cells of cell data among the constant vertices of strings of grids

The products of cell data, objects and morphisms of strings over two points, become strict pairs
among the constant vertices of strings of grids, with the cells of the factors and of the product
as their images under the two projections and the product.

## Main definitions

* `CellLabels4.Products.objPoint`, `onePoint`, `twoPoint`, `threePoint`: the pairs.
* `CellLabels4.Products.cells`: they are products of the strict cells.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Canon Canon.MultiSimplicialSpace PrTensor GridDiagram

variable {k : Type u} [Field k] {S : SubBrTens k} {G : GridDiagram.{u + 1}}

namespace CellLabels4.Products

variable {L : CellLabels4 S G} (d : L.Products)

/-- The pair of a product of braided tensor categories among the vertices of strings of grids. -/
abbrev objPoint {A A' AA : S.Obj} (T : BrTensCat.Product A.1 A'.1 AA.1) :
    (G.constantPoints.level 2).Object :=
  ⟨objChain (d.objProd T), isConstantAlong_length_zero _ rfl⟩

/-- The components and the product of a pair of objects. -/
theorem faces_objPoint {A A' AA : S.Obj} (T : BrTensCat.Product A.1 A'.1 AA.1) :
    Object.map G.constantPoints.pairFst (d.objPoint T) = L.objCell A ∧
      Object.map G.constantPoints.pairSnd (d.objPoint T) = L.objCell A' ∧
      Object.map G.constantPoints.pairMul (d.objPoint T) = L.objCell AA :=
  ⟨Subtype.ext ((coreNerve_map_objChain _ _ _).trans (congrArg objChain (d.objProd_faces T).1)),
    Subtype.ext ((coreNerve_map_objChain _ _ _).trans (congrArg objChain (d.objProd_faces T).2.1)),
    Subtype.ext ((coreNerve_map_objChain _ _ _).trans
      (congrArg objChain (d.objProd_faces T).2.2))⟩

section One

variable {A B A' B' AA BB : S.Obj} {C : S.One A B} {C' : S.One A' B'} {CC : S.One AA BB}
  {PA : BrTensCat.Product A.1 A'.1 AA.1} {PB : BrTensCat.Product B.1 B'.1 BB.1}

/-- The pair of a product of central algebras among the vertices of strings of grids. -/
def onePoint (PC : CentralAlg.Product C.1 C'.1 PA PB CC.1) :
    (Hom (d.objPoint PA) (d.objPoint PB)).Object :=
  ⟨⟨objChain (d.oneProd PC), isConstantAlong_length_zero _ rfl⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
    ⟨Subtype.ext ((coreNerve_map_objChain _ _ _).trans
        ((congrArg objChain (d.oneProd_faces PC).2.2.2.1).trans
        (Eq.symm ((coreNerve_map_objChain _ _ _).trans (congrArg objChain
          (restr_self_obj (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
            _)))))),
      Subtype.ext ((coreNerve_map_objChain _ _ _).trans
        ((congrArg objChain (d.oneProd_faces PC).2.2.2.2).trans
        (Eq.symm ((coreNerve_map_objChain _ _ _).trans (congrArg objChain
          (restr_self_obj (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
            _))))))⟩⟩

/-- The components and the product of a pair of 1-morphisms. -/
theorem faces_onePoint (PC : CentralAlg.Product C.1 C'.1 PA PB CC.1) :
    mapCell₁ G.constantPoints.pairFst (d.onePoint PC).1 = (L.oneCell C).1 ∧
      mapCell₁ G.constantPoints.pairSnd (d.onePoint PC).1 = (L.oneCell C').1 ∧
      mapCell₁ G.constantPoints.pairMul (d.onePoint PC).1 = (L.oneCell CC).1 :=
  ⟨Subtype.ext ((coreNerve_map_objChain _ _ _).trans (congrArg objChain (d.oneProd_faces PC).1)),
    Subtype.ext ((coreNerve_map_objChain _ _ _).trans (congrArg objChain (d.oneProd_faces PC).2.1)),
    Subtype.ext ((coreNerve_map_objChain _ _ _).trans
      (congrArg objChain (d.oneProd_faces PC).2.2.1))⟩

end One

/-- Exchanged products are joined by a pair of regular algebras. -/
theorem exists_flipPoint {A B AB : S.Obj} {P : BrTensCat.Product A.1 B.1 AB.1}
    {P' : BrTensCat.Product B.1 A.1 AB.1} (h : BrTensPresentation.IsFlip P.functor P'.functor) :
    ∃ v : (Hom (Object.map (G.constantPoints.levelMap swapMap) (d.objPoint P))
        (d.objPoint P')).Object,
      mapCell₁ G.constantPoints.pairFst v.1 =
          (L.oneCell ⟨CentralAlg.regular B.1, S.one_regular B.2⟩).1 ∧
        mapCell₁ G.constantPoints.pairSnd v.1 =
          (L.oneCell ⟨CentralAlg.regular A.1, S.one_regular A.2⟩).1 ∧
        mapCell₁ G.constantPoints.pairMul v.1 =
          (L.oneCell ⟨CentralAlg.regular AB.1, S.one_regular AB.2⟩).1 := by
  obtain ⟨x, h₁, h₂, h₃, hs, ht⟩ := d.exists_flip h
  have e : Object.map (G.constantPoints.levelMap swapMap) (d.objPoint P) =
      ⟨objChain ((G.restrG swapMap 0 0 0).obj (d.objProd P)),
        isConstantAlong_length_zero _ rfl⟩ :=
    Subtype.ext (coreNerve_map_objChain _ _ _)
  rw [e]
  exact ⟨⟨⟨objChain x, isConstantAlong_length_zero _ rfl⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
    ⟨Subtype.ext ((coreNerve_map_objChain _ _ _).trans ((congrArg objChain hs).trans
        (Eq.symm ((coreNerve_map_objChain _ _ _).trans (congrArg objChain
          (restr_self_obj (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
            _)))))),
      Subtype.ext ((coreNerve_map_objChain _ _ _).trans ((congrArg objChain ht).trans
        (Eq.symm ((coreNerve_map_objChain _ _ _).trans (congrArg objChain
          (restr_self_obj (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
            _))))))⟩⟩,
    Subtype.ext ((coreNerve_map_objChain _ _ _).trans (congrArg objChain h₁)),
    Subtype.ext ((coreNerve_map_objChain _ _ _).trans (congrArg objChain h₂)),
    Subtype.ext ((coreNerve_map_objChain _ _ _).trans (congrArg objChain h₃))⟩

section Two

variable {A B A' B' AA BB : S.Obj} {C D : S.One A B} {C' D' : S.One A' B'}
  {CC DD : S.One AA BB} {PA : BrTensCat.Product A.1 A'.1 AA.1}
  {PB : BrTensCat.Product B.1 B'.1 BB.1} {PC : CentralAlg.Product C.1 C'.1 PA PB CC.1}
  {PD : CentralAlg.Product D.1 D'.1 PA PB DD.1} {M : S.Two C D} {M' : S.Two C' D'}
  {Q : S.Two CC DD}

/-- The pair of a product of centered bimodule categories among the vertices of strings. -/
def twoPoint (E : CenteredBimod.Product M.1 M'.1 PC PD Q.1) :
    (Hom (d.onePoint PC) (d.onePoint PD)).Object :=
  ⟨⟨⟨objChain (d.twoProd E), isConstantAlong_length_zero _ rfl⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext ((coreNerve_map_objChain _ _ _).trans
        ((congrArg objChain (d.twoProd_faces E).2.2.2.2.2.1).trans
          (Eq.symm ((coreNerve_map_objChain _ _ _).trans (congrArg objChain
            (restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
              (Subsingleton.elim _ _) _)))))),
        Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain (d.twoProd_faces E).2.2.2.2.2.2).trans
          (Eq.symm ((coreNerve_map_objChain _ _ _).trans (congrArg objChain
            (restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
              (Subsingleton.elim _ _) _))))))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain (d.twoProd_faces E).2.2.2.1).trans
          (Eq.symm ((coreNerve_map_objChain _ _ _).trans (congrArg objChain
            (restr_self_obj rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) _))))))),
        Subtype.ext (Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain (d.twoProd_faces E).2.2.2.2.1).trans
          (Eq.symm ((coreNerve_map_objChain _ _ _).trans (congrArg objChain
            (restr_self_obj rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) _)))))))⟩⟩

/-- The components and the product of a pair of 2-morphisms. -/
theorem faces_twoPoint (E : CenteredBimod.Product M.1 M'.1 PC PD Q.1) :
    mapCell₂ G.constantPoints.pairFst (cell (d.twoPoint E)) = cell (L.twoCell M) ∧
      mapCell₂ G.constantPoints.pairSnd (cell (d.twoPoint E)) = cell (L.twoCell M') ∧
      mapCell₂ G.constantPoints.pairMul (cell (d.twoPoint E)) = cell (L.twoCell Q) :=
  ⟨Subtype.ext ((coreNerve_map_objChain _ _ _).trans (congrArg objChain (d.twoProd_faces E).1)),
    Subtype.ext ((coreNerve_map_objChain _ _ _).trans (congrArg objChain (d.twoProd_faces E).2.1)),
    Subtype.ext ((coreNerve_map_objChain _ _ _).trans
      (congrArg objChain (d.twoProd_faces E).2.2.1))⟩

variable {N : S.Two C D} {N' : S.Two C' D'} {R : S.Two CC DD}
  {E : CenteredBimod.Product M.1 M'.1 PC PD Q.1} {E' : CenteredBimod.Product N.1 N'.1 PC PD R.1}
  {F : S.Three M N} {F' : S.Three M' N'} {H : S.Three Q R}

/-- The pair of a product of functors among the vertices of strings of grids. -/
def threePoint (e : BimodCatB.ProductComparison E.toExternalProduct E'.toExternalProduct F.1.toHom
      F'.1.toHom H.1.toHom)
    (he : BimodCatB.IsProductVia E.toExternalProduct E'.toExternalProduct F.1.toHom F'.1.toHom
      H.1.toHom e) : (Hom (d.twoPoint E) (d.twoPoint E')).Object :=
  ⟨⟨⟨⟨objChain (d.threeProd e he), isConstantAlong_length_zero _ rfl⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext ((coreNerve_map_objChain _ _ _).trans
        ((congrArg objChain ((d.threeProd_faces e he).2.2.2.2.2.2.2.1.trans
            ((restr_restr_obj _ rfl rfl rfl _).trans (restr_obj_congr _ (Subsingleton.elim _ _)
              (Subsingleton.elim _ _) (Subsingleton.elim _ _) _)))).trans
          (Eq.symm (coreNerve_map_objChain _ _ _)))),
        Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain ((d.threeProd_faces e he).2.2.2.2.2.2.2.2.trans
            ((restr_restr_obj _ rfl rfl rfl _).trans (restr_obj_congr _ (Subsingleton.elim _ _)
              (Subsingleton.elim _ _) (Subsingleton.elim _ _) _)))).trans
          (Eq.symm (coreNerve_map_objChain _ _ _))))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain ((d.threeProd_faces e he).2.2.2.2.2.1.trans (restr_obj_congr _ rfl
            (Subsingleton.elim _ _) (Subsingleton.elim _ _) _))).trans
          (Eq.symm (coreNerve_map_objChain _ _ _))))),
        Subtype.ext (Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain ((d.threeProd_faces e he).2.2.2.2.2.2.1.trans (restr_obj_congr _ rfl
            (Subsingleton.elim _ _) (Subsingleton.elim _ _) _))).trans
          (Eq.symm (coreNerve_map_objChain _ _ _)))))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext (Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain (d.threeProd_faces e he).2.2.2.1).trans
          (Eq.symm ((coreNerve_map_objChain _ _ _).trans (congrArg objChain
            (restr_self_obj rfl rfl (Subsingleton.elim _ _) _)))))))),
        Subtype.ext (Subtype.ext (Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain (d.threeProd_faces e he).2.2.2.2.1).trans
          (Eq.symm ((coreNerve_map_objChain _ _ _).trans (congrArg objChain
            (restr_self_obj rfl rfl (Subsingleton.elim _ _) _))))))))⟩⟩

/-- The components and the product of a pair of 3-morphisms. -/
theorem faces_threePoint (e : BimodCatB.ProductComparison E.toExternalProduct E'.toExternalProduct
      F.1.toHom F'.1.toHom H.1.toHom)
    (he : BimodCatB.IsProductVia E.toExternalProduct E'.toExternalProduct F.1.toHom F'.1.toHom
      H.1.toHom e) :
    mapCell₃ G.constantPoints.pairFst (cell₃ (d.threePoint e he)) = cell₃ (L.threeCell F) ∧
      mapCell₃ G.constantPoints.pairSnd (cell₃ (d.threePoint e he)) = cell₃ (L.threeCell F') ∧
      mapCell₃ G.constantPoints.pairMul (cell₃ (d.threePoint e he)) = cell₃ (L.threeCell H) :=
  ⟨Subtype.ext ((coreNerve_map_objChain _ _ _).trans
      (congrArg objChain (d.threeProd_faces e he).1)),
    Subtype.ext ((coreNerve_map_objChain _ _ _).trans
      (congrArg objChain (d.threeProd_faces e he).2.1)),
    Subtype.ext ((coreNerve_map_objChain _ _ _).trans
      (congrArg objChain (d.threeProd_faces e he).2.2.1))⟩

variable {F₁ : S.Three M N} {F'₁ : S.Three M' N'} {H₁ : S.Three Q R}

-- Four nested spaces of morphisms make the unifications long.
set_option maxHeartbeats 800000 in
/-- A product of transformations among the vertices of strings of grids. -/
theorem exists_fourPoint (e : BimodCatB.ProductComparison E.toExternalProduct E'.toExternalProduct
      F.1.toHom F'.1.toHom H.1.toHom)
    (e₁ : BimodCatB.ProductComparison E.toExternalProduct E'.toExternalProduct F₁.1.toHom
      F'₁.1.toHom H₁.1.toHom)
    (η : F.1 ⟶ F₁.1) (η' : F'.1 ⟶ F'₁.1) (ζ : H.1 ⟶ H₁.1)
    (hζ : BimodCatB.IsProductTransformation E.toExternalProduct E'.toExternalProduct
      (F := F.1.toHom) (F' := F₁.1.toHom) (G := F'.1.toHom) (G' := F'₁.1.toHom)
      (H := H.1.toHom) (H' := H₁.1.toHom) e e₁ η η' ζ) :
    ∃ ω : (Hom (d.threePoint e hζ.1) (d.threePoint e₁ hζ.2.1)).Object,
      mapCell₄ G.constantPoints.pairFst (cell₄ ω) = cell₄ (L.fourCell η) ∧
        mapCell₄ G.constantPoints.pairSnd (cell₄ ω) = cell₄ (L.fourCell η') ∧
        mapCell₄ G.constantPoints.pairMul (cell₄ ω) = cell₄ (L.fourCell ζ) := by
  obtain ⟨v, hv, hv₁, hv₂, hv₃⟩ := d.exists_fourProd e e₁ η η' ζ hζ
  have f := d.threeProd_faces e hζ.1
  have f' := d.threeProd_faces e₁ hζ.2.1
  refine ⟨⟨⟨⟨⟨⟨arrowChain v, isConstantAlong_chainVertex _ fun θ {_ _} a ↦
          mk₁_map_eqToHom _ _ (hv.2.2.exists_eqToHom θ) a⟩,
            (mem_homSubcomplex_vertex_iff _ _ _ _).2
        ⟨Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
            ((arrowChain_eq_id
              (f.2.2.2.2.2.2.2.1.trans ((restr_restr_obj _ rfl rfl rfl _).trans
                (restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
                  (Subsingleton.elim _ _) _)))
              (f'.2.2.2.2.2.2.2.1.trans ((restr_restr_obj _ rfl rfl rfl _).trans
                (restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
                  (Subsingleton.elim _ _) _)))
              (hv.1 1)).trans (coreNerve_map_objChain_degenerate _ _ _).symm)),
          Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
            ((arrowChain_eq_id
              (f.2.2.2.2.2.2.2.2.trans ((restr_restr_obj _ rfl rfl rfl _).trans
                (restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
                  (Subsingleton.elim _ _) _)))
              (f'.2.2.2.2.2.2.2.2.trans ((restr_restr_obj _ rfl rfl rfl _).trans
                (restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
                  (Subsingleton.elim _ _) _)))
              (hv.1 0)).trans (coreNerve_map_objChain_degenerate _ _ _).symm))⟩⟩,
      (mem_homSubcomplex_vertex_iff _ _ _ _).2
        ⟨Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
            ((arrowChain_eq_id
              (f.2.2.2.2.2.1.trans (restr_obj_congr _ rfl (Subsingleton.elim _ _)
                (Subsingleton.elim _ _) _))
              (f'.2.2.2.2.2.1.trans (restr_obj_congr _ rfl (Subsingleton.elim _ _)
                (Subsingleton.elim _ _) _))
              (hv.2.1 1)).trans (coreNerve_map_objChain_degenerate _ _ _).symm))),
          Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
            ((arrowChain_eq_id
              (f.2.2.2.2.2.2.1.trans (restr_obj_congr _ rfl (Subsingleton.elim _ _)
                (Subsingleton.elim _ _) _))
              (f'.2.2.2.2.2.2.1.trans (restr_obj_congr _ rfl (Subsingleton.elim _ _)
                (Subsingleton.elim _ _) _))
              (hv.2.1 0)).trans (coreNerve_map_objChain_degenerate _ _ _).symm)))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
          ((arrowChain_eq_id
            (f.2.2.2.1.trans (restr_self_obj rfl rfl (Subsingleton.elim _ _) _).symm)
            (f'.2.2.2.1.trans (restr_self_obj rfl rfl (Subsingleton.elim _ _) _).symm)
            (hv.2.2 1)).trans (coreNerve_map_objChain_degenerate _ _ _).symm)))),
        Subtype.ext (Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
          ((arrowChain_eq_id
            (f.2.2.2.2.1.trans (restr_self_obj rfl rfl (Subsingleton.elim _ _) _).symm)
            (f'.2.2.2.2.1.trans (restr_self_obj rfl rfl (Subsingleton.elim _ _) _).symm)
            (hv.2.2 0)).trans (coreNerve_map_objChain_degenerate _ _ _).symm))))⟩⟩,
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
              ((restr_self_obj rfl rfl rfl _).trans (restr_self_obj rfl rfl rfl _).symm))))))))⟩⟩,
    ?_, ?_, ?_⟩
  · exact Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans (arrowChain_congr f.1 f'.1 hv₁))
  · exact Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
      (arrowChain_congr f.2.1 f'.2.1 hv₂))
  · exact Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
      (arrowChain_congr f.2.2.1 f'.2.2.1 hv₃))

end Two

/-- The products of cell data are products of their strict cells. -/
def cells : L.cells.Products where
  objProd := d.objPoint
  faces_objProd := d.faces_objPoint
  oneProd := d.onePoint
  faces_oneProd := d.faces_onePoint
  exists_flip := d.exists_flipPoint
  twoProd := d.twoPoint
  faces_twoProd := d.faces_twoPoint
  threeProd := d.threePoint
  faces_threeProd := d.faces_threePoint
  exists_fourProd := d.exists_fourPoint

end CellLabels4.Products

end BraidedDualizability.BrTensModel

end
