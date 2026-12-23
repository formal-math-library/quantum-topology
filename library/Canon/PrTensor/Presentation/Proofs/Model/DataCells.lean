import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.LabelledNerve
import Canon.PrTensor.Presentation.Proofs.TensPort.DataPoints
import Canon.PrTensor.Presentation.Proofs.Model.CellData

/-!
# The cells of cell data of `Tens` in the space of strings

Cell data give cells, composites and products in the space of strings whose faces are the
prescribed ones on the nose. The identifications that hold only up to a path, of identities and
of the unit, belong to the classified spaces.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon Canon.MultiSimplicialSpace BrTensModel.Universe.TensorMoritaDiagram PrTensor

namespace CellData

variable {k : Type u} [Field k] {P : BrTensModel.Universe.TensorMoritaDiagram.{u + 1}}
  (d : CellData k P)


/-- The object of a tensor category in the space of strings. -/
abbrev objCell (C : TensCat k) : (P.stringSpace.level 1).Object :=
  objPoint (d.obj C)

/-- The 1-morphism of a bimodule category in the space of strings. -/
def bimoduleCell {C D : TensCat k}
    (M : BimodCatB C D) :
    (Hom (d.objCell C) (d.objCell D)).Object :=
  ⟨objPoint (d.bimodule M), (mem_homSubcomplex_vertex_iff _ _ _ _).2
    ⟨(coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint (d.bimodule_source M)).trans
        (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
          (restr_zero_obj _ _ _))))),
      (coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint (d.bimodule_target M)).trans
        (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
          (restr_zero_obj _ _ _)))))⟩⟩

/-- The 2-morphism of a bimodule functor in the space of strings. -/
def functorCell {C D : TensCat k}
    {M N : BimodCatB C D}
    (F : M ⟶ N) :
    (Hom (d.bimoduleCell M) (d.bimoduleCell N)).Object :=
  ⟨⟨objPoint ((d.functor M N).obj F), (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨(coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint (d.functor_left F)).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
            (restr_point_obj _ _ _ _ _))))),
        (coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint (d.functor_right F)).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
            (restr_point_obj _ _ _ _ _)))))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext ((coreNerve_map_objPoint _ _ _).trans
          ((congrArg objPoint (d.functor_source F)).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
            (restr_edge_obj _ rfl _ _)))))),
        Subtype.ext ((coreNerve_map_objPoint _ _ _).trans
            ((congrArg objPoint (d.functor_target F)).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
            (restr_edge_obj _ rfl _ _))))))⟩⟩

/-- The 3-morphism of a bimodule transformation in the space of strings. -/
def transformationCell {C D : TensCat k}
    {M N : BimodCatB C D}
    {F G : M ⟶ N} (η : F ⟶ G) :
    (Hom (d.functorCell F) (d.functorCell G)).Object :=
  ⟨⟨⟨arrowPoint ((d.functor M N).map η), (mem_homSubcomplex_vertex_iff _ _ _ _).2
        ⟨(coreNerve_map_arrowPoint _ _ rfl _).trans
            ((arrowPoint_eq_id ((d.functor_left F).trans (restr_point_obj _ _ _ _ _))
              ((d.functor_left G).trans (restr_point_obj _ _ _ _ _))
              (d.functor_fixesEnds η 1).1).trans
                (coreNerve_map_objPoint_degenerate _ _ _).symm),
          (coreNerve_map_arrowPoint _ _ rfl _).trans
            ((arrowPoint_eq_id ((d.functor_right F).trans (restr_point_obj _ _ _ _ _))
              ((d.functor_right G).trans (restr_point_obj _ _ _ _ _))
              (d.functor_fixesEnds η 0).1).trans
                (coreNerve_map_objPoint_degenerate _ _ _).symm)⟩⟩,
      (mem_homSubcomplex_vertex_iff _ _ _ _).2
        ⟨Subtype.ext ((coreNerve_map_arrowPoint _ _ rfl _).trans
            ((arrowPoint_eq_id ((d.functor_source F).trans (restr_edge_obj _ rfl _ _).symm)
              ((d.functor_source G).trans (restr_edge_obj _ rfl _ _).symm)
              (d.functor_fixesEnds η 1).2).trans
                (coreNerve_map_objPoint_degenerate _ _ _).symm)),
          Subtype.ext ((coreNerve_map_arrowPoint _ _ rfl _).trans
            ((arrowPoint_eq_id ((d.functor_target F).trans (restr_edge_obj _ rfl _ _).symm)
              ((d.functor_target G).trans (restr_edge_obj _ rfl _ _).symm)
              (d.functor_fixesEnds η 0).2).trans
                (coreNerve_map_objPoint_degenerate _ _ _).symm))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext ((coreNerve_map_arrowPoint_end _ 1 _).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint rfl))))),
        Subtype.ext (Subtype.ext ((coreNerve_map_arrowPoint_end _ 0 _).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint rfl)))))⟩⟩

/-- The cells of the data in the space of strings. -/
def cells : TensCells k P.stringSpace :=
  ⟨d.objCell, d.bimoduleCell, d.functorCell, d.transformationCell⟩

/-- The triangle of a composite of two bimodule functors in the space of strings. -/
def compCell {C D : TensCat k}
    {M N R : BimodCatB C D}
    (F : M ⟶ N)
    (G : N ⟶ R) :
    (Hom (d.objCell C) (d.objCell D)).Simplices 2 :=
  ⟨objPoint (d.comp F G), (mem_homSubcomplex_vertex_iff _ _ _ _).2
    ⟨(coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint (d.comp_faces F G).2.2.2.1).trans
        (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
          (restr_point_obj _ _ _ _ _))))),
      (coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint (d.comp_faces F G).2.2.2.2).trans
        (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
          (restr_point_obj _ _ _ _ _)))))⟩⟩

theorem isComposite_compCell {C D : TensCat k}
    {M N R : BimodCatB C D}
    (F : M ⟶ N)
    (G : N ⟶ R) :
    IsComposite (d.functorCell F) (d.functorCell G) (d.functorCell ((F ≫ G)))
      (d.compCell F G) :=
  ⟨Subtype.ext ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.comp_faces F G).1)),
    Subtype.ext ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.comp_faces F G).2.1)),
    Subtype.ext ((coreNerve_map_objPoint _ _ _).trans
      (congrArg objPoint (d.comp_faces F G).2.2.1))⟩

/-- A transformation of composites fixes the ends. -/
theorem heq_id_comp (h : P.IsStringDiagram) {C D : TensCat k}
    {M N R : BimodCatB C D}
    {F F' : M ⟶ N}
    {G G' : N ⟶ R} {η : F ⟶ F'} {θ : G ⟶ G'}
    {u : d.comp F G ⟶ d.comp F' G'}
    (h₂ : HEq ((P.restrB 1 1 (SimplexCategory.δ 2)).map u) ((d.functor M N).map η))
    (h₀ : HEq ((P.restrB 1 1 (SimplexCategory.δ 0)).map u) ((d.functor N R).map θ)) (i : Fin 2) :
    HEq ((P.restrA 1 (SimplexCategory.δ i) 2).map u)
      (𝟙 ((P.restrA 1 (SimplexCategory.δ i) 2).obj (d.comp F G))) := by
  have key : ∀ {A B : BimodCatB C D}
      {f f' : A ⟶ B} (ε : f ⟶ f') (j : Fin 3)
      (_ : (P.restrB 1 1 (SimplexCategory.δ j)).obj (d.comp F G) = (d.functor A B).obj f)
      (_ : (P.restrB 1 1 (SimplexCategory.δ j)).obj (d.comp F' G') = (d.functor A B).obj f')
      (_ : HEq ((P.restrB 1 1 (SimplexCategory.δ j)).map u) ((d.functor A B).map ε)),
      HEq ((P.restrB 1 0 (SimplexCategory.δ j)).map
          ((P.restrA 1 (SimplexCategory.δ i) 2).map u))
        (𝟙 ((P.restrB 1 0 (SimplexCategory.δ j)).obj
          ((P.restrA 1 (SimplexCategory.δ i) 2).obj (d.comp F G)))) := by
    intro A B f f' ε j hf hf' hu
    have e := restrA_restrB (P := P) (m := 1) (SimplexCategory.δ i) (SimplexCategory.δ j)
    refine (Functor.hcongr_hom e u).trans ((map_heq (P.restrA 1 (SimplexCategory.δ i) 1) hf hf'
      hu).trans ((d.functor_fixesEnds ε i).1.trans ?_))
    exact id_heq ((congrArg _ hf).symm.trans (Functor.congr_obj e _).symm)
  refine heq_id_of_edges (h.isStringColumn _ _) ?_ _ (key η 2 (d.comp_faces F G).1
    (d.comp_faces F' G').1 h₂) (key θ 0 (d.comp_faces F G).2.1 (d.comp_faces F' G').2.1 h₀)
  fin_cases i
  · exact (d.comp_faces F G).2.2.2.2.trans (d.comp_faces F' G').2.2.2.2.symm
  · exact (d.comp_faces F G).2.2.2.1.trans (d.comp_faces F' G').2.2.2.1.symm

/-- Horizontal composites of transformations are exhibited in the space of strings. -/
theorem exists_whiskerCell (h : P.IsStringDiagram) {C D : TensCat k}
    {M N R : BimodCatB C D} {F F' : M ⟶ N} {G G' : N ⟶ R} (η : F ⟶ F') (θ : G ⟶ G') :
    ∃ (ω : (Hom (d.compCell F G) (d.compCell F' G')).Object),
      mapCell₁ (faceMap _ 2) ω.1 = cell (d.transformationCell η) ∧
        mapCell₁ (faceMap _ 0) ω.1 = cell (d.transformationCell θ) ∧
        mapCell₁ (faceMap _ 1) ω.1 = cell (d.transformationCell
          (Bicategory.whiskerRight η G ≫ Bicategory.whiskerLeft F' θ)) := by
  obtain ⟨u, h₂, h₀, h₁⟩ := d.exists_whisker η θ
  refine ⟨⟨⟨arrowPoint u, (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨(coreNerve_map_arrowPoint _ _ rfl _).trans
          ((arrowPoint_eq_id ((d.comp_faces F G).2.2.2.1.trans (restr_point_obj _ _ _ _ _))
            ((d.comp_faces F' G').2.2.2.1.trans (restr_point_obj _ _ _ _ _))
            (d.heq_id_comp h h₂ h₀ 1)).trans (coreNerve_map_objPoint_degenerate _ _ _).symm),
        (coreNerve_map_arrowPoint _ _ rfl _).trans
          ((arrowPoint_eq_id ((d.comp_faces F G).2.2.2.2.trans (restr_point_obj _ _ _ _ _))
            ((d.comp_faces F' G').2.2.2.2.trans (restr_point_obj _ _ _ _ _))
            (d.heq_id_comp h h₂ h₀ 0)).trans (coreNerve_map_objPoint_degenerate _ _ _).symm)⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext ((coreNerve_map_arrowPoint_end _ 1 _).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint rfl)))),
        Subtype.ext ((coreNerve_map_arrowPoint_end _ 0 _).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint rfl))))⟩⟩, ?_, ?_, ?_⟩
  · exact Subtype.ext ((coreNerve_map_arrowPoint _ _ rfl _).trans
      (arrowPoint_congr (d.comp_faces F G).1 (d.comp_faces F' G').1 h₂))
  · exact Subtype.ext ((coreNerve_map_arrowPoint _ _ rfl _).trans
      (arrowPoint_congr (d.comp_faces F G).2.1 (d.comp_faces F' G').2.1 h₀))
  · exact Subtype.ext ((coreNerve_map_arrowPoint _ _ rfl _).trans
      (arrowPoint_congr (d.comp_faces F G).2.2.1 (d.comp_faces F' G').2.2.1 h₁))

/-- The identity transformation is the identity 3-morphism. -/
theorem transformationCell_id {C D : TensCat k}
    {M N : BimodCatB C D}
    (F : M ⟶ N) :
    d.transformationCell (𝟙 F) = MultiSimplicialSpace.identity (d.functorCell F) :=
  Subtype.ext (Subtype.ext (Subtype.ext ((arrowPoint_congr rfl rfl
    (heq_of_eq ((d.functor M N).map_id F))).trans
      (((coreNerve_map_objPoint_degenerate _ _ _).trans (congrArg (fun x ↦ arrowPoint (𝟙 x))
        (Functor.congr_obj restr_id _))).symm))))

/-- The chain of two composable transformations in the space of strings. -/
def transformationPairCell {C D : TensCat k}
    {M N : BimodCatB C D}
    {F G H : M ⟶ N} (η : F ⟶ G) (θ : G ⟶ H) :
    (Hom (d.bimoduleCell M) (d.bimoduleCell N)).Simplices 2 :=
  let u := (d.functor M N).map η
  let v := (d.functor M N).map θ
  ⟨⟨pairPoint u v, (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨(coreNerve_map_pairPoint _ u v).trans
          ((pairPoint_eq_id ((d.functor_left F).trans (restr_point_obj _ _ _ _ _))
            ((d.functor_left G).trans (restr_point_obj _ _ _ _ _))
            ((d.functor_left H).trans (restr_point_obj _ _ _ _ _))
            (d.functor_fixesEnds η 1).1 (d.functor_fixesEnds θ 1).1).trans
              (coreNerve_map_objPoint_pair _ _ _).symm),
        (coreNerve_map_pairPoint _ u v).trans
          ((pairPoint_eq_id ((d.functor_right F).trans (restr_point_obj _ _ _ _ _))
            ((d.functor_right G).trans (restr_point_obj _ _ _ _ _))
            ((d.functor_right H).trans (restr_point_obj _ _ _ _ _))
            (d.functor_fixesEnds η 0).1 (d.functor_fixesEnds θ 0).1).trans
              (coreNerve_map_objPoint_pair _ _ _).symm)⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext ((coreNerve_map_pairPoint _ u v).trans
          ((pairPoint_eq_id ((d.functor_source F).trans (restr_edge_obj _ rfl _ _).symm)
            ((d.functor_source G).trans (restr_edge_obj _ rfl _ _).symm)
            ((d.functor_source H).trans (restr_edge_obj _ rfl _ _).symm)
            (d.functor_fixesEnds η 1).2 (d.functor_fixesEnds θ 1).2).trans
              (coreNerve_map_objPoint_pair _ _ _).symm)),
        Subtype.ext ((coreNerve_map_pairPoint _ u v).trans
          ((pairPoint_eq_id ((d.functor_target F).trans (restr_edge_obj _ rfl _ _).symm)
            ((d.functor_target G).trans (restr_edge_obj _ rfl _ _).symm)
            ((d.functor_target H).trans (restr_edge_obj _ rfl _ _).symm)
            (d.functor_fixesEnds η 0).2 (d.functor_fixesEnds θ 0).2).trans
              (coreNerve_map_objPoint_pair _ _ _).symm))⟩⟩

/-- Composites of transformations are composites of 3-morphisms. -/
theorem isComposite_transformationPairCell {C D : TensCat k}
    {M N : BimodCatB C D}
    {F G H : M ⟶ N} (η : F ⟶ G) (θ : G ⟶ H) :
    IsComposite (d.transformationCell η) (d.transformationCell θ) (d.transformationCell (η ≫ θ))
      (d.transformationPairCell η θ) := by
  let u := (d.functor M N).map η
  let v := (d.functor M N).map θ
  refine ⟨?_, ?_, ?_⟩
  · exact Subtype.ext (Subtype.ext ((coreNerve_map_pairPoint_face _ u v).1.trans
      (arrowPoint_congr (Functor.congr_obj restr_id _) (Functor.congr_obj restr_id _)
        (Functor.hcongr_hom restr_id u))))
  · exact Subtype.ext (Subtype.ext ((coreNerve_map_pairPoint_face _ u v).2.1.trans
      (arrowPoint_congr (Functor.congr_obj restr_id _) (Functor.congr_obj restr_id _)
        (Functor.hcongr_hom restr_id v))))
  · exact Subtype.ext (Subtype.ext ((coreNerve_map_pairPoint_face _ u v).2.2.trans
      ((arrowPoint_congr (Functor.congr_obj restr_id _) (Functor.congr_obj restr_id _)
        (Functor.hcongr_hom restr_id (u ≫ v))).trans
          (congrArg arrowPoint ((d.functor M N).map_comp η θ).symm))))

/-- The triangle of a relative tensor product in the space of strings. -/
def bimoduleCompCell {C D E : TensCat k}
    {M : BimodCatB C D}
    {N : BimodCatB D E}
    {R : BimodCatB C E}
    (c : BimodCatB.Composite M N R) : (P.stringSpace.level 1).Simplices 2 :=
  objPoint (d.bimoduleComp c)

theorem isComposite_bimoduleCompCell {C D E : TensCat k}
    {M : BimodCatB C D}
    {N : BimodCatB D E}
    {R : BimodCatB C E}
    (c : BimodCatB.Composite M N R) :
    IsComposite (d.bimoduleCell M) (d.bimoduleCell N) (d.bimoduleCell R)
      (d.bimoduleCompCell c) :=
  ⟨(coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.bimoduleComp_faces c).1),
    (coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.bimoduleComp_faces c).2.1),
    (coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.bimoduleComp_faces c).2.2)⟩

section Horizontal

variable {C D E : TensCat k}
  {M M' : BimodCatB C D}
  {N N' : BimodCatB D E}
  {R R' : BimodCatB C E}
  {c : BimodCatB.Composite M N R} {c' : BimodCatB.Composite M' N' R'}

/-- The square of a horizontal composite of bimodule functors in the space of strings. -/
def horizontalCell {F : M ⟶ M'}
    {G : N ⟶ N'}
    {H : R ⟶ R'}
    (e : InducedComparison c c' F G H) (he : e.IsInduced) :
    (Hom (d.bimoduleCompCell c) (d.bimoduleCompCell c')).Object :=
  ⟨objPoint (d.horizontal e he), (mem_homSubcomplex_vertex_iff _ _ _ _).2
    ⟨(coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint (d.horizontal_faces e he).1).trans
        (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
          (restr_edge_obj _ rfl _ _))))),
      (coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint (d.horizontal_faces e he).2.1).trans
        (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
          (restr_edge_obj _ rfl _ _)))))⟩⟩

theorem faces_horizontalCell {F : M ⟶ M'}
    {G : N ⟶ N'}
    {H : R ⟶ R'}
    (e : InducedComparison c c' F G H) (he : e.IsInduced) :
    mapCell₁ (faceMap _ 2) (d.horizontalCell e he).1 = cell (d.functorCell F) ∧
      mapCell₁ (faceMap _ 0) (d.horizontalCell e he).1 = cell (d.functorCell G) ∧
      mapCell₁ (faceMap _ 1) (d.horizontalCell e he).1 = cell (d.functorCell H) :=
  ⟨(coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.horizontal_faces e he).2.2.1),
    (coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.horizontal_faces e he).2.2.2.1),
    (coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.horizontal_faces e he).2.2.2.2)⟩

/-- Transformations compose along objects in the space of strings. -/
theorem exists_horizontalTransformationCell
    {F F₁ : M ⟶ M'}
    {G G₁ : N ⟶ N'}
    {H H₁ : R ⟶ R'}
    (e : InducedComparison c c' F G H) (he : e.IsInduced)
    (f : InducedComparison c c' F₁ G₁ H₁) (hf : f.IsInduced)
    (η : F ⟶ F₁) (θ : G ⟶ G₁) (ζ : H ⟶ H₁) (hζ : e.IsInducedTransformation f η θ ζ) :
    ∃ ω : (Hom (d.horizontalCell e he) (d.horizontalCell f hf)).Object,
      mapCell₂ (faceMap _ 2) (cell ω) = cell₃ (d.transformationCell η) ∧
        mapCell₂ (faceMap _ 0) (cell ω) = cell₃ (d.transformationCell θ) ∧
        mapCell₂ (faceMap _ 1) (cell ω) = cell₃ (d.transformationCell ζ) := by
  obtain ⟨u, e₂, e₀, e₁, hu⟩ := d.exists_horizontal_hom e he f hf η θ ζ hζ
  refine ⟨⟨⟨arrowPoint u, (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨(coreNerve_map_arrowPoint _ _ rfl _).trans
          ((arrowPoint_eq_id ((d.horizontal_faces e he).1.trans (restr_edge_obj _ rfl _ _).symm)
            ((d.horizontal_faces f hf).1.trans (restr_edge_obj _ rfl _ _).symm) (hu 1)).trans
              (coreNerve_map_objPoint_degenerate _ _ _).symm),
        (coreNerve_map_arrowPoint _ _ rfl _).trans
          ((arrowPoint_eq_id ((d.horizontal_faces e he).2.1.trans (restr_edge_obj _ rfl _ _).symm)
            ((d.horizontal_faces f hf).2.1.trans (restr_edge_obj _ rfl _ _).symm) (hu 0)).trans
              (coreNerve_map_objPoint_degenerate _ _ _).symm)⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext ((coreNerve_map_arrowPoint_end _ 1 _).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint rfl)))),
        Subtype.ext ((coreNerve_map_arrowPoint_end _ 0 _).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint rfl))))⟩⟩, ?_, ?_, ?_⟩
  · exact (coreNerve_map_arrowPoint _ _ rfl _).trans
      (arrowPoint_congr (d.horizontal_faces e he).2.2.1 (d.horizontal_faces f hf).2.2.1 e₂)
  · exact (coreNerve_map_arrowPoint _ _ rfl _).trans
      (arrowPoint_congr (d.horizontal_faces e he).2.2.2.1 (d.horizontal_faces f hf).2.2.2.1 e₀)
  · exact (coreNerve_map_arrowPoint _ _ rfl _).trans
      (arrowPoint_congr (d.horizontal_faces e he).2.2.2.2 (d.horizontal_faces f hf).2.2.2.2 e₁)

end Horizontal

section Product

/-- The pair of a Deligne–Kelly product of tensor categories in the space of strings. -/
def objProdCell {C C' Q : TensCat k}
    (T : TensCat.Product C C' Q) : (P.stringSpace.level 2).Object :=
  objPoint (d.objProd T)

theorem faces_objProdCell {C C' Q : TensCat k}
    (T : TensCat.Product C C' Q) :
    Object.map P.stringSpace.pairFst (d.objProdCell T) = d.objCell C ∧
      Object.map P.stringSpace.pairSnd (d.objProdCell T) = d.objCell C' ∧
      Object.map P.stringSpace.pairMul (d.objProdCell T) = d.objCell Q :=
  ⟨(coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.objProd_faces T).1),
    (coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.objProd_faces T).2.1),
    (coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.objProd_faces T).2.2)⟩

variable {C C' Q D D' Q' : TensCat k}
  {TC : TensCat.Product C C' Q} {TD : TensCat.Product D D' Q'}
  {M N : BimodCatB C D}
  {M' N' : BimodCatB C' D'}
  {R S : BimodCatB Q Q'}
  {X : BimodCatB.ExternalProduct M M' TC TD R}
  {Y : BimodCatB.ExternalProduct N N' TC TD S}

/-- The pair of a Deligne–Kelly product of bimodule categories in the space of strings. -/
def bimoduleProdCell (E : BimodCatB.ExternalProduct M M' TC TD R) :
    (Hom (d.objProdCell TC) (d.objProdCell TD)).Object :=
  ⟨objPoint (d.bimoduleProd E), (mem_homSubcomplex_vertex_iff _ _ _ _).2
    ⟨(coreNerve_map_objPoint _ _ _).trans
        ((congrArg objPoint (d.bimoduleProd_faces E).2.2.2.1).trans
        (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
          (restr_zero_obj _ _ _))))),
      (coreNerve_map_objPoint _ _ _).trans
          ((congrArg objPoint (d.bimoduleProd_faces E).2.2.2.2).trans
        (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
          (restr_zero_obj _ _ _)))))⟩⟩

theorem faces_bimoduleProdCell (E : BimodCatB.ExternalProduct M M' TC TD R) :
    mapCell₁ P.stringSpace.pairFst (d.bimoduleProdCell E).1 = (d.bimoduleCell M).1 ∧
      mapCell₁ P.stringSpace.pairSnd (d.bimoduleProdCell E).1 = (d.bimoduleCell M').1 ∧
      mapCell₁ P.stringSpace.pairMul (d.bimoduleProdCell E).1 = (d.bimoduleCell R).1 :=
  ⟨(coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.bimoduleProd_faces E).1),
    (coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.bimoduleProd_faces E).2.1),
    (coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.bimoduleProd_faces E).2.2.1)⟩

variable {F G : M ⟶ N}
  {F' G' : M' ⟶ N'}
  {H K : R ⟶ S}

/-- The pair of a Deligne–Kelly product of bimodule functors in the space of strings. -/
def functorProdCell (e : BimodCatB.ProductComparison X Y F F' H)
    (he : BimodCatB.IsProductVia X Y F F' H e) :
    (Hom (d.bimoduleProdCell X) (d.bimoduleProdCell Y)).Object :=
  ⟨⟨objPoint (d.functorProd e he), (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨(coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint
            (d.functorProd_faces e he).2.2.2.2.2.1).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
            (restr_point_obj _ _ _ _ _))))),
        (coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint
            (d.functorProd_faces e he).2.2.2.2.2.2).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
            (restr_point_obj _ _ _ _ _)))))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext ((coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint
            (d.functorProd_faces e he).2.2.2.1).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
            (restr_edge_obj _ rfl _ _)))))),
        Subtype.ext ((coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint
            (d.functorProd_faces e he).2.2.2.2.1).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint
            (restr_edge_obj _ rfl _ _))))))⟩⟩

theorem faces_functorProdCell (e : BimodCatB.ProductComparison X Y F F' H)
    (he : BimodCatB.IsProductVia X Y F F' H e) :
    mapCell₂ P.stringSpace.pairFst (cell (d.functorProdCell e he)) = cell (d.functorCell F) ∧
      mapCell₂ P.stringSpace.pairSnd (cell (d.functorProdCell e he)) = cell (d.functorCell F') ∧
      mapCell₂ P.stringSpace.pairMul (cell (d.functorProdCell e he)) = cell (d.functorCell H) :=
  ⟨(coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.functorProd_faces e he).1),
    (coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.functorProd_faces e he).2.1),
    (coreNerve_map_objPoint _ _ _).trans (congrArg objPoint (d.functorProd_faces e he).2.2.1)⟩

/-- The 3-morphism between two products given by a morphism of strings fixing all ends. -/
def prodTransformationCell (e : BimodCatB.ProductComparison X Y F F' H)
    (he : BimodCatB.IsProductVia X Y F F' H e)
    (f : BimodCatB.ProductComparison X Y G G' K) (hf : BimodCatB.IsProductVia X Y G G' K f)
    (u : d.functorProd e he ⟶ d.functorProd f hf)
    (hu : ∀ i : Fin 2,
      HEq ((P.restrA 2 (SimplexCategory.δ i) 1).map u)
        (𝟙 ((P.restrA 2 (SimplexCategory.δ i) 1).obj (d.functorProd e he))) ∧
      HEq ((P.restrB 2 1 (SimplexCategory.δ i)).map u)
        (𝟙 ((P.restrB 2 1 (SimplexCategory.δ i)).obj (d.functorProd e he)))) :
    (Hom (d.functorProdCell e he) (d.functorProdCell f hf)).Object :=
  ⟨⟨⟨arrowPoint u, (mem_homSubcomplex_vertex_iff _ _ _ _).2
        ⟨(coreNerve_map_arrowPoint _ _ rfl _).trans
            ((arrowPoint_eq_id
              ((d.functorProd_faces e he).2.2.2.2.2.1.trans (restr_point_obj _ _ _ _ _))
              ((d.functorProd_faces f hf).2.2.2.2.2.1.trans (restr_point_obj _ _ _ _ _))
              (hu 1).1).trans (coreNerve_map_objPoint_degenerate _ _ _).symm),
          (coreNerve_map_arrowPoint _ _ rfl _).trans
            ((arrowPoint_eq_id
              ((d.functorProd_faces e he).2.2.2.2.2.2.trans (restr_point_obj _ _ _ _ _))
              ((d.functorProd_faces f hf).2.2.2.2.2.2.trans (restr_point_obj _ _ _ _ _))
              (hu 0).1).trans (coreNerve_map_objPoint_degenerate _ _ _).symm)⟩⟩,
      (mem_homSubcomplex_vertex_iff _ _ _ _).2
        ⟨Subtype.ext ((coreNerve_map_arrowPoint _ _ rfl _).trans
            ((arrowPoint_eq_id
              ((d.functorProd_faces e he).2.2.2.1.trans (restr_edge_obj _ rfl _ _).symm)
              ((d.functorProd_faces f hf).2.2.2.1.trans (restr_edge_obj _ rfl _ _).symm)
              (hu 1).2).trans (coreNerve_map_objPoint_degenerate _ _ _).symm)),
          Subtype.ext ((coreNerve_map_arrowPoint _ _ rfl _).trans
            ((arrowPoint_eq_id
              ((d.functorProd_faces e he).2.2.2.2.1.trans (restr_edge_obj _ rfl _ _).symm)
              ((d.functorProd_faces f hf).2.2.2.2.1.trans (restr_edge_obj _ rfl _ _).symm)
              (hu 0).2).trans (coreNerve_map_objPoint_degenerate _ _ _).symm))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext ((coreNerve_map_arrowPoint_end _ 1 _).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint rfl))))),
        Subtype.ext (Subtype.ext ((coreNerve_map_arrowPoint_end _ 0 _).trans
          (Eq.symm ((coreNerve_map_objPoint _ _ _).trans (congrArg objPoint rfl)))))⟩⟩

/-- Products of transformations in the space of strings. -/
theorem exists_externalTransformationCell (e : BimodCatB.ProductComparison X Y F F' H)
    (he : BimodCatB.IsProductVia X Y F F' H e)
    (f : BimodCatB.ProductComparison X Y G G' K) (hf : BimodCatB.IsProductVia X Y G G' K f)
    (η : F ⟶ G) (η' : F' ⟶ G') (ζ : H ⟶ K)
    (hζ : BimodCatB.IsProductTransformation X Y e f η η' ζ) :
    ∃ ω : (Hom (d.functorProdCell e he) (d.functorProdCell f hf)).Object,
      mapCell₃ P.stringSpace.pairFst (cell₃ ω) = cell₃ (d.transformationCell η) ∧
        mapCell₃ P.stringSpace.pairSnd (cell₃ ω) = cell₃ (d.transformationCell η') ∧
        mapCell₃ P.stringSpace.pairMul (cell₃ ω) = cell₃ (d.transformationCell ζ) := by
  obtain ⟨u, e₁, e₂, e₃, hu⟩ := d.exists_prod_hom e f η η' ζ hζ
  refine ⟨d.prodTransformationCell e he f hf u hu, ?_, ?_, ?_⟩
  · exact (coreNerve_map_arrowPoint _ _ rfl _).trans
      (arrowPoint_congr (d.functorProd_faces e he).1 (d.functorProd_faces f hf).1 e₁)
  · exact (coreNerve_map_arrowPoint _ _ rfl _).trans
      (arrowPoint_congr (d.functorProd_faces e he).2.1 (d.functorProd_faces f hf).2.1 e₂)
  · exact (coreNerve_map_arrowPoint _ _ rfl _).trans
      (arrowPoint_congr (d.functorProd_faces e he).2.2.1 (d.functorProd_faces f hf).2.2.1 e₃)

end Product

end CellData

end BraidedDualizability.TensModel

end
