import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.TangleGeneral.Values.Proofs.Bridge.Extension
import Canon.TangleGeneral.Values.Proofs.Plane
import Canon.TangleGeneral.Values.Proofs.Seam.Basic
import Canon.TangleGeneral.Values.Proofs.Seam.BaseChange.Square
import Canon.TangleGeneral.Values.Proofs.Shape

/-!
# Restrictions of shapes along a seam

When two shapes have the same faces with one vertex in the first direction, restriction from the
larger to the smaller is, for the source of a seam, the homotopy base change of the same
restriction for the target.

## Main results

* `TangleGeneral.Values.IsSeam.isHomotopyPullback_precomp`: maps of diagrams invertible on the
  line.
* `TangleGeneral.Values.IsSeam.isHomotopyPullback_shapeMap`: inclusions of shapes.
* `TangleGeneral.Values.IsSeam.extendsOver_shapeMap`: extensions pass back along the seam.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {Y Z : Local.Diagram 2} {c : Y ⟶ Z}

/-- Behind a zero of the first direction the first vertex of the second is a weak equivalence. -/
theorem isWeakEquivalence_map_vertexAt_line (hY : IsNFoldSegal Y) (b : SimplexCategory) :
    HigherCat.IsWeakEquivalence (Y.map (vertexAt (lineIndex.obj b) 0).op) := by
  have h := hY.2 0 (lineIndex.obj b) (lineIndex.obj b)
  have e : (freezeFunctor 0 (lineIndex.obj b)).obj (lineIndex.obj b) = lineIndex.obj b :=
    funext fun i ↦ by fin_cases i <;> rfl
  have e₀ : (freezeFunctor 0 (lineIndex.obj b)).obj (zeroIndex 2) = zeroIndex 2 :=
    funext fun i ↦ by fin_cases i <;> rfl
  have ht : toZero (lineIndex.obj b) = eqToHom e.symm ≫
      (freezeFunctor 0 (lineIndex.obj b)).map (toZero (lineIndex.obj b)) ≫ eqToHom e₀ :=
    hom_zeroIndex_ext _ _
  have hz : HigherCat.IsWeakEquivalence (Y.map (toZero (lineIndex.obj b)).op) := by
    rw [ht, op_comp, op_comp, Y.map_comp, Y.map_comp, eqToHom_op, eqToHom_op, eqToHom_map,
      eqToHom_map]
    exact ((isWeakEquivalence_of_isIso _).comp h).comp (isWeakEquivalence_of_isIso _)
  refine hz.of_comp_left ?_
  rw [← Y.map_comp, ← op_comp, hom_zeroIndex_ext (vertexAt (lineIndex.obj b) 0 ≫ toZero _) (𝟙 _),
    op_id, Y.map_id]
  exact isWeakEquivalence_id _

/-- The objects at the vertices of a level are those of the vertices on the line. -/
theorem vertices_eq_lineUnit (Y : Local.Diagram 2) (K : Fin 2 → SimplexCategory) :
    vertices Y K = (lineUnit.app Y).app (op K) ≫
      (vertexPower.obj (op (K 0))).map (Y.map (vertexAt (lineIndex.obj (K 1)) 0).op) := by
  refine vertexPower.hom_ext fun v ↦ ?_
  change Y.map (vertexAt K v).op =
    Y.map (lineVertex K v).op ≫ Y.map (vertexAt (lineIndex.obj (K 1)) 0).op
  rw [← Y.map_comp]
  refine congrArg Y.map (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  fin_cases i
  · exact (SimplexCategory.const_comp ⦋0⦌ (SimplexCategory.const ⦋0⦌ (K 0) v) 0).symm
  · exact (Category.comp_id _).symm

namespace IsSeam

/-- Along a seam every level is the homotopy base change over the line. -/
theorem isHomotopyPullback_lineUnit (hc : IsSeam c) (hY : Canon.IsInjectivelyFibrant Y)
    (hYs : IsNFoldSegal Y) (hZ : Canon.IsInjectivelyFibrant Z) (hZs : IsNFoldSegal Z)
    (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    HigherCat.IsHomotopyPullback (c.app K) ((lineUnit.app Y).app K) ((lineUnit.app Z).app K)
      ((linePowers.map (lineRestriction.map c)).app K) := by
  obtain ⟨K⟩ := K
  have := hY.kanComplex_obj (op (lineIndex.obj (K 1)))
  have := hY.kanComplex_obj (op (zeroIndex 2))
  have := hZ.kanComplex_obj (op (lineIndex.obj (K 1)))
  have := hZ.kanComplex_obj (op (zeroIndex 2))
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) ((isWeakEquivalence_map_vertexAt_line hYs _).vertexPower_map _)
    ((isWeakEquivalence_map_vertexAt_line hZs _).vertexPower_map _) ?_ ?_ ?_ ?_
    (NatTrans.congr_app (lineUnit.naturality c) _) (vertices_naturality c K)).2
    (hc.isHomotopyPullback K)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact ((Category.id_comp _).trans (vertices_eq_lineUnit Y K)).symm
  · exact ((Category.id_comp _).trans (vertices_eq_lineUnit Z K)).symm
  · exact (((vertexPower.obj (op (K 0))).map_comp _ _).symm.trans
      ((congrArg _ (c.naturality _).symm).trans ((vertexPower.obj (op (K 0))).map_comp _ _)))

/-- Along a seam, restriction along a map of diagrams invertible on the line is a homotopy base
change. -/
theorem isHomotopyPullback_precomp (hc : IsSeam c) (hY : IsPlane Y)
    (hZ : Canon.IsInjectivelyFibrant Z) (hZs : IsNFoldSegal Z) {W W' : Local.Diagram 2}
    (i : W' ⟶ W) [IsIso (lineRestriction.map i)] :
    HigherCat.IsHomotopyPullback (mapSpace.postcomp W c) (mapSpace.precomp i Y)
      (mapSpace.precomp i Z) (mapSpace.postcomp W' c) :=
  isHomotopyPullback_precomp_of_line hY.fibrant hZ
    (hc.isHomotopyPullback_lineUnit hY.fibrant hY.segal hZ hZs) i

end IsSeam

/-- Shapes with the same faces of one vertex in the first direction agree on the line. -/
theorem isIso_lineRestriction_shapeMap {K : Fin 2 → SimplexCategory} {s t : Faces K} (h : s ≤ t)
    (hv : ∀ G ∈ t, (G.1 0).card = 1 → G ∈ s) : IsIso (lineRestriction.map (shapeMap h)) := by
  have : ∀ b, IsIso ((lineRestriction.map (shapeMap h)).app b) := fun b ↦
    have : ∀ l, IsIso (((lineRestriction.map (shapeMap h)).app b).app l) := fun l ↦
      (isIso_iff_bijective _).2 ⟨fun _ _ e ↦ Subtype.ext (congrArg Subtype.val e :),
        fun z ↦ ⟨⟨z.1, hv _ z.2 (by
          change (Finset.univ.image _).card = 1
          rw [Finset.card_eq_one]
          exact ⟨_, Finset.image_singleton _ (0 : Fin 1)⟩)⟩, rfl⟩⟩
    NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- Along a seam, restriction between shapes with the same faces of one vertex in the first
direction is a homotopy base change. -/
theorem IsSeam.isHomotopyPullback_shapeMap (hc : IsSeam c) (hY : IsPlane Y)
    (hZ : Canon.IsInjectivelyFibrant Z) (hZs : IsNFoldSegal Z) {K : Fin 2 → SimplexCategory}
    {s t : Faces K} (h : s ≤ t) (hv : ∀ G ∈ t, (G.1 0).card = 1 → G ∈ s) :
    HigherCat.IsHomotopyPullback (mapSpace.postcomp (shape t).toDiagram c)
      (mapSpace.precomp (shapeMap h) Y) (mapSpace.precomp (shapeMap h) Z)
      (mapSpace.postcomp (shape s).toDiagram c) :=
  have := isIso_lineRestriction_shapeMap h hv
  hc.isHomotopyPullback_precomp hY hZ hZs _

/-- Along a seam, maps out of the larger shape into the source are, up to weak equivalence, the
strict fibre product of those into the target and of maps out of the smaller shape. -/
theorem IsSeam.isWeakEquivalence_lift_shapeMap (hc : IsSeam c) (hY : IsPlane Y)
    (hZ : Canon.IsInjectivelyFibrant Z) (hZs : IsNFoldSegal Z) {K : Fin 2 → SimplexCategory}
    {s t : Faces K} (h : s ≤ t) (hv : ∀ G ∈ t, (G.1 0).card = 1 → G ∈ s) :
    Canon.IsWeakEquivalence (pullback.lift (mapSpace.postcomp (shape t).toDiagram c)
      (mapSpace.precomp (shapeMap h) Y) (mapSpace_precomp_postcomp (shapeMap h) c).symm) := by
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).2 ?_
  have hsq := hc.isHomotopyPullback_shapeMap hY hZ hZs h hv
  have := Canon.mapSpace.fibration_precomp (shapeMap h) hZ
  have := mapSpace.kanComplex (X := (shape s).toDiagram) hY.fibrant
  have := mapSpace.kanComplex (X := (shape s).toDiagram) hZ
  have := mapSpace.kanComplex (X := (shape t).toDiagram) hZ
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst (IsPullback.of_hasPullback
      (mapSpace.precomp (shapeMap h) Z) (mapSpace.postcomp (shape s).toDiagram c))) ?_
  rw [hoPullback.comp_lift]
  convert (isHomotopyPullback_iff hsq.w).1 hsq using 1
  exact hoPullback.lift_congr _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

/-- Along a seam, extensions from a shape to a larger one with the same faces of one vertex in
the first direction pass back to the source. -/
theorem IsSeam.extendsOver_shapeMap (hc : IsSeam c) (hY : IsPlane Y)
    (hZ : Canon.IsInjectivelyFibrant Z) (hZs : IsNFoldSegal Z) {K : Fin 2 → SimplexCategory}
    {s t : Faces K} (h : s ≤ t) (hv : ∀ G ∈ t, (G.1 0).card = 1 → G ∈ s)
    {T : Set (SSet.π₀ (mapSpace (shape s).toDiagram Z))}
    (hT : Local.ExtendsOver Z T (shapeMap h)) :
    Local.ExtendsOver Y (SSet.mapπ₀ (mapSpace.postcomp (shape s).toDiagram c) ⁻¹' T)
      (shapeMap h) :=
  extendsOver_of_cartesian hY.fibrant hZ _ (hc.isWeakEquivalence_lift_shapeMap hY hZ hZs h hv) hT

end TangleGeneral.Values
