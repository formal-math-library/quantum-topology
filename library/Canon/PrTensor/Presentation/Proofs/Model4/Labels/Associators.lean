import Canon.PrTensor.Presentation.Proofs.Model4.Labels.DataComposites
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.GlobularComposites
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.GlobularTetrahedra
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StrictMapComposites

/-!
# Associativity of composites of functors among the cells

The composites of functors are associative when every three composable functors have a
3-simplex whose faces are the four triangles of their composites. Such 3-simplices pass from
strings of grids to strict cells, along maps of diagrams of spaces and to the globular part.

## Main definitions

* `BraidedDualizability.BrTensModel.CellLabels4.Composites.HasAssociators`: for strings of grids.
* `BraidedDualizability.BrTensModel.StrictCells4.Composites.HasAssociators`: for strict cells.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Canon Canon.MultiSimplicialSpace PrTensor GridDiagram

variable {k : Type u} [Field k] {S : SubBrTens k}

namespace StrictCells4.Composites

variable {X Y : GammaSpace.{u + 1} 4} {K : StrictCells4 S X}

/-- Every three composable functors have a 3-simplex with the triangles of their composites as
faces. -/
def HasAssociators (H : K.Composites) : Prop :=
  ∀ ⦃A B : S.Obj⦄ ⦃C D : S.One A B⦄ ⦃M N Q R : S.Two C D⦄ (F : S.Three M N) (F' : S.Three N Q)
    (F'' : S.Three Q R), ∃ σ : (Hom (K.one C) (K.one D)).Simplices 3,
    face 3 σ = H.threeCompose F F' ∧ face 0 σ = H.threeCompose F' F'' ∧
      face 2 σ = H.threeCompose F ⟨F'.1 ≫ F''.1, S.three_comp F'.2 F''.2⟩ ∧
      face 1 σ = H.threeCompose ⟨F.1 ≫ F'.1, S.three_comp F.2 F'.2⟩ F''

/-- Associative composites have associative images along a map of diagrams. -/
theorem HasAssociators.map {H : K.Composites} (hH : H.HasAssociators) (η : X ⟶ Y) :
    (H.map η).HasAssociators := fun _ _ _ _ _ _ _ _ F F' F'' ↦ by
  obtain ⟨σ, h₃, h₀, h₂, h₁⟩ := hH F F' F''
  exact ⟨Object.map (sliceMap (mapHom (mapHom ((Functor.curry.map η).app (Canon.SegalGamma.mk 1))
      _ _) _ _) (op ⦋3⦌)) σ, (face_map _ 3 σ).trans (congrArg _ h₃),
    (face_map _ 0 σ).trans (congrArg _ h₀), (face_map _ 2 σ).trans (congrArg _ h₂),
    (face_map _ 1 σ).trans (congrArg _ h₁)⟩

/-- The triangle of a composite of functors is globular. -/
theorem threeCompose_mem_globular (P : K.Composites) {A B : S.Obj} {C D : S.One A B}
    {M N Q : S.Two C D} (F : S.Three M N) (F' : S.Three N Q) :
    (P.threeCompose F F' : ((Hom (K.one C) (K.one D)).slice.obj (op ⦋2⦌)).Object) ∈
      (globularSubcomplex (Hom (K.one C) (K.one D))
        (op ((MultiSimplex.cons 1).obj (⦋2⦌, HigherCat.zeroIndex 1)))).obj (op ⦋0⦌) :=
  mem_globular_triangle
    ((congrArg (· ∈ _) (P.isComposite_threeCompose F F').1).mpr (K.three F).2)
    ((congrArg (· ∈ _) (P.isComposite_threeCompose F F').2.1).mpr (K.three F').2)
    ((congrArg (· ∈ _) (P.isComposite_threeCompose F F').2.2).mpr
      (K.three ⟨F.1 ≫ F'.1, S.three_comp F.2 F'.2⟩).2)
    (mem_globular_zeroIndex (P.threeCompose F F'))

/-- Associative composites are associative in the globular part. -/
theorem HasAssociators.globular {P : K.Composites} (hP : P.HasAssociators) :
    P.globular.HasAssociators := fun A B _ _ _ _ _ _ F F' F'' ↦ by
  obtain ⟨σ, h₃, h₀, h₂, h₁⟩ := hP F F' F''
  have hσ := mem_globular_tetrahedron (σ := σ)
    ((congrArg (· ∈ _) h₃).mpr (P.threeCompose_mem_globular F F'))
    ((congrArg (· ∈ _) h₀).mpr (P.threeCompose_mem_globular F' F'')) (mem_globular_zeroIndex σ)
  exact ⟨((isDegreewiseInjective_globularLevelι X 1).mapHom
      (K.globular.obj A) (K.globular.obj B)).liftMor σ
    ((isDegreewiseInjective_globularLevelι X 1).liftMor σ.1
      ⟨σ.1.1, mem_globular_hom _ (mem_globular_hom _ hσ)⟩ rfl) rfl,
    Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun w => w.1.1) h₃))),
    Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun w => w.1.1) h₀))),
    Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun w => w.1.1) h₂))),
    Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun w => w.1.1) h₁)))⟩

end StrictCells4.Composites

variable {G : GridDiagram.{u + 1}} {L : CellLabels4 S G}

namespace CellLabels4.Composites

/-- Every three composable functors have a string of length three with degenerate sides and with
the triangles of their composites as faces. -/
def HasAssociators (K : L.Composites) : Prop :=
  ∀ ⦃X Y : S.Obj⦄ ⦃C D : S.One X Y⦄ ⦃M N Q R : S.Two C D⦄ (F : S.Three M N) (F' : S.Three N Q)
    (F'' : S.Three Q R), ∃ x : G.cat 1 1 1 3,
    ((G.restrS 1 1 1 (SimplexCategory.δ 3)).obj x = K.threeCompose F F' ∧
      (G.restrS 1 1 1 (SimplexCategory.δ 0)).obj x = K.threeCompose F' F'' ∧
      (G.restrS 1 1 1 (SimplexCategory.δ 2)).obj x =
        K.threeCompose F ⟨F'.1 ≫ F''.1, S.three_comp F'.2 F''.2⟩ ∧
      (G.restrS 1 1 1 (SimplexCategory.δ 1)).obj x =
        K.threeCompose ⟨F.1 ≫ F'.1, S.three_comp F.2 F'.2⟩ F'') ∧
      (G.restrQ 1 1 (SimplexCategory.δ 1) 3).obj x =
        (G.restrS 1 1 0 (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0)).obj (L.one C) ∧
      (G.restrQ 1 1 (SimplexCategory.δ 0) 3).obj x =
        (G.restrS 1 1 0 (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0)).obj (L.one D) ∧
      (G.restrP 1 (SimplexCategory.δ 1) 1 3).obj x =
        (G.restrS 1 0 1 (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0)).obj
          ((G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj (L.obj X)) ∧
      (G.restrP 1 (SimplexCategory.δ 0) 1 3).obj x =
        (G.restrS 1 0 1 (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0)).obj
          ((G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj (L.obj Y))

/-- The composites of the strict cells of associative composites are associative. -/
theorem HasAssociators.cells {K : L.Composites} (hK : K.HasAssociators) :
    K.cells.HasAssociators := fun _ _ _ _ _ _ _ _ F F' F'' ↦ by
  obtain ⟨x, ⟨h₃, h₀, h₂, h₁⟩, hs, ht, hl, hr⟩ := hK F F' F''
  refine ⟨⟨⟨⟨objChain x, isConstantAlong_length_zero _ rfl⟩,
      (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain (hl.trans
            ((restr_restr_obj _ rfl rfl rfl _).trans (restr_obj_congr _ (Subsingleton.elim _ _)
              (Subsingleton.elim _ _) (Subsingleton.elim _ _) _)))).trans
          (coreNerve_map_objChain _ _ _).symm)),
        Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain (hr.trans
            ((restr_restr_obj _ rfl rfl rfl _).trans (restr_obj_congr _ (Subsingleton.elim _ _)
              (Subsingleton.elim _ _) (Subsingleton.elim _ _) _)))).trans
          (coreNerve_map_objChain _ _ _).symm))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain (hs.trans
            (restr_obj_congr _ rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) _))).trans
          (coreNerve_map_objChain _ _ _).symm))),
        Subtype.ext (Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain (ht.trans
            (restr_obj_congr _ rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) _))).trans
          (coreNerve_map_objChain _ _ _).symm)))⟩⟩, ?_, ?_, ?_, ?_⟩
  · exact Subtype.ext (Subtype.ext (Subtype.ext
      ((coreNerve_map_objChain _ _ _).trans (congrArg objChain h₃))))
  · exact Subtype.ext (Subtype.ext (Subtype.ext
      ((coreNerve_map_objChain _ _ _).trans (congrArg objChain h₀))))
  · exact Subtype.ext (Subtype.ext (Subtype.ext
      ((coreNerve_map_objChain _ _ _).trans (congrArg objChain h₂))))
  · exact Subtype.ext (Subtype.ext (Subtype.ext
      ((coreNerve_map_objChain _ _ _).trans (congrArg objChain h₁))))

end CellLabels4.Composites

end BraidedDualizability.BrTensModel

end
