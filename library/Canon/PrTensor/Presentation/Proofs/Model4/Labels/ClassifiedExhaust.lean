import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ClassifiedEdges
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ReplacedExhaustive
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StringCells

/-!
# Algebras and bimodule categories exhaust the classified morphisms of strings of grids

In a replacement of the spaces of strings of grids, classified along the lengths of strings,
central algebras reach every component of morphisms between two braided tensor categories and
centered bimodule categories every component of 2-morphisms between two central algebras.

## Main results

* `CellLabels4.surjective_π₀_classifiedOne`, `CellLabels4.surjective_π₀_classifiedTwo`
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Canon Canon.MultiSimplicialSpace PrTensor GridDiagram

/-- A strict morphism over one point has its two points as ends. -/
theorem GridDiagram.restrP_hom {G : GridDiagram.{u}} {x y : (G.stringSpace.level 1).Object}
    (v : (Hom x y).Object) (j : Fin 2) :
    (G.restrP 1 (SimplexCategory.δ j) 0 0).obj (chainObj (A := G.cat 1 1 0 0) v.1) =
      chainObj (A := G.cat 1 0 0 0) (![y, x] j) := by
  have h := (mem_homSubcomplex_vertex_iff _ _ _ _).1 v.2
  have key : ∀ (j : Fin 2) (z : (G.stringSpace.level 1).Object),
      (((G.stringSpace.level 1).slice.map (SimplexCategory.δ j).op).app
        (op (MultiSimplex.zero 3))).app (op ⦋0⦌) v.1 = objectSimplex z (MultiSimplex.zero 3) →
      (G.restrP 1 (SimplexCategory.δ j) 0 0).obj (chainObj (A := G.cat 1 1 0 0) v.1) =
        chainObj (A := G.cat 1 0 0 0) z := by
    intro j z hz
    have h₁ := congrArg (chainObj (A := G.cat 1 0 0 0)) hz
    refine Eq.trans (Eq.trans ?_ h₁) ?_
    · exact ((chainObj_map (A := G.cat 1 1 0 0) (B := G.cat 1 0 0 0) _ _ v.1).trans
        (restr_obj_congr _ rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) _)).symm
    · exact (chainObj_map (A := G.cat 1 0 0 0) (B := G.cat 1 0 0 0) _ _ z).trans
        (restr_self_obj (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _) _)
  fin_cases j
  exacts [key 0 y h.2, key 1 x h.1]

/-- A strict 2-morphism over one point has its two morphisms as sides of the second direction. -/
theorem GridDiagram.restrQ_hom₂ {G : GridDiagram.{u}} {x y : (G.stringSpace.level 1).Object}
    {M N : (Hom x y).Object} (v : (Hom M N).Object) (j : Fin 2) :
    (G.restrQ 1 1 (SimplexCategory.δ j) 0).obj (chainObj (A := G.cat 1 1 1 0) v.1.1) =
      chainObj (A := G.cat 1 1 0 0) (![N, M] j).1 := by
  have h := (mem_homSubcomplex_vertex_iff _ _ _ _).1 v.2
  have key : ∀ (j : Fin 2) (z : (Hom x y).Object),
      (((Hom x y).slice.map (SimplexCategory.δ j).op).app
        (op (MultiSimplex.zero 2))).app (op ⦋0⦌) v.1 = objectSimplex z (MultiSimplex.zero 2) →
      (G.restrQ 1 1 (SimplexCategory.δ j) 0).obj (chainObj (A := G.cat 1 1 1 0) v.1.1) =
        chainObj (A := G.cat 1 1 0 0) z.1 := by
    intro j z hz
    have h₁ := congrArg (chainObj (A := G.cat 1 1 0 0)) (congrArg Subtype.val hz)
    refine Eq.trans (Eq.trans ?_ h₁) ?_
    · exact ((chainObj_map (A := G.cat 1 1 1 0) (B := G.cat 1 1 0 0) _ _ v.1.1).trans
        (restr_obj_congr _ rfl rfl (Subsingleton.elim _ _) _)).symm
    · exact (chainObj_map (A := G.cat 1 1 0 0) (B := G.cat 1 1 0 0) _ _ z.1).trans
        (restr_self_obj rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) _)
  fin_cases j
  exacts [key 0 N h.2, key 1 M h.1]

/-- A strict 2-morphism over one point has its two points as ends of the first direction. -/
theorem GridDiagram.restrP_hom₂ {G : GridDiagram.{u}} {x y : (G.stringSpace.level 1).Object}
    {M N : (Hom x y).Object} (v : (Hom M N).Object) (j : Fin 2) :
    (G.restrP 1 (SimplexCategory.δ j) 1 0).obj (chainObj (A := G.cat 1 1 1 0) v.1.1) =
      (G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj (chainObj (A := G.cat 1 0 0 0) (![y, x] j)) := by
  have h := (mem_homSubcomplex_vertex_iff _ _ _ _).1 v.1.2
  have key : ∀ (j : Fin 2) (z : (G.stringSpace.level 1).Object),
      (((G.stringSpace.level 1).slice.map (SimplexCategory.δ j).op).app
        (op ((MultiSimplex.cons 2).obj (⦋1⦌, MultiSimplex.zero 2)))).app (op ⦋0⦌) v.1.1 =
        objectSimplex z ((MultiSimplex.cons 2).obj (⦋1⦌, MultiSimplex.zero 2)) →
      (G.restrP 1 (SimplexCategory.δ j) 1 0).obj (chainObj (A := G.cat 1 1 1 0) v.1.1) =
        (G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj (chainObj (A := G.cat 1 0 0 0) z) := by
    intro j z hz
    have h₁ := congrArg (chainObj (A := G.cat 1 0 1 0)) hz
    refine Eq.trans (Eq.trans ?_ h₁) ?_
    · exact ((chainObj_map (A := G.cat 1 1 1 0) (B := G.cat 1 0 1 0) _ _ v.1.1).trans
        (restr_obj_congr _ rfl rfl (Subsingleton.elim _ _) _)).symm
    · exact (chainObj_map (A := G.cat 1 0 0 0) (B := G.cat 1 0 1 0) _ _ z).trans
        (restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
          (Subsingleton.elim _ _) _)
  fin_cases j
  exacts [key 0 y h.2, key 1 x h.1]

namespace CellLabels4

variable {k : Type u} [Field k] {S : SubBrTens k} {G : GridDiagram.{u + 1}} {L : CellLabels4 S G}
  {X : GammaSpace.{u + 1} 4} {η : G.stringSpace ⟶ X}

/-- The grid of the vertex of a braided tensor category. -/
theorem chainObj_stringObj (L : CellLabels4 S G) (A : S.Obj) :
    chainObj (A := G.cat 1 0 0 0) (L.stringObj A) = L.obj A :=
  congrArg (chainObj (A := G.cat 1 0 0 0)) (L.stringObj_eq A)

/-- The grid of the vertex of a central algebra. -/
theorem chainObj_stringOne (L : CellLabels4 S G) {A B : S.Obj} (C : S.One A B) :
    chainObj (A := G.cat 1 1 0 0) (L.stringOne C).1 = L.one C :=
  congrArg (chainObj (A := G.cat 1 1 0 0)) (L.stringOne_val C)

variable (hG : G.IsSegalGrid) (hX : IsInjectivelyFibrant X) (hη : IsLevelwiseWeakEquivalence η)

include hG hX hη in
/-- Central algebras reach every component of the classified morphisms between two braided tensor
categories. -/
theorem surjective_π₀_classifiedOne (hL : L.IsExhaustive) (A B : S.Obj)
    [∀ (a b : (X.level 1).Object) l,
      SSet.Quasicategory ((directionVertices 1 (Hom a b)).obj l)] :
    Function.Surjective fun C : S.One A B ↦ SSet.π₀.mk (classifyObject 1
      (Object.map (mapHom (pointComparison η) _ _) (L.stringOne C))) := fun c ↦ by
  have hX₁ : IsInjectivelyFibrant (X.level 1) := hX.gammaLevel _
  obtain ⟨z, rfl⟩ := c.mk_surjective
  obtain ⟨m, rfl⟩ := exists_classifyObject (i := 1) (X := Hom _ _) z
  obtain ⟨v, hv⟩ := exists_π₀_mk_map (isLevelwiseWeakEquivalence_mapHom_of_fibrant
    (isLevelwiseWeakEquivalence_pointComparison hη) (fun _ ↦ G.kanComplex_stringSpace _)
    (hasFibrantEnds_stringSpace hG) hX₁ (L.stringObj A) (L.stringObj B)) m
  obtain ⟨C, f, hf, hf₁, hf₀, hl, hr⟩ := hL.exists_one (chainObj (A := G.cat 1 1 0 0) v.1)
    ((GridDiagram.restrP_hom v 1).trans (L.chainObj_stringObj A))
    ((GridDiagram.restrP_hom v 0).trans (L.chainObj_stringObj B))
  refine ⟨C, (π₀_mk_classifyObject_hom_of_isInvertibleString hG hX hη hf ?_ (v := v)
    (w := L.stringOne C) hf₁.symm ((L.chainObj_stringOne C).trans hf₀.symm)).symm.trans
      (π₀_mk_classifyObject_of_π₀ (i := 1) (isInjectivelyFibrant_hom _ _ hX₁)
        (isSegalAlong_hom hX₁ (j := 1)
          (isSegalAlong_level hG.isStringDiagram_atSecond hX hη 1) _ _) hv)⟩
  intro j
  fin_cases j
  exacts [hr.trans (congrArg _ (L.chainObj_stringObj B).symm),
    hl.trans (congrArg _ (L.chainObj_stringObj A).symm)]

include hG hX hη in
/-- Centered bimodule categories reach every component of the classified 2-morphisms between two
central algebras. -/
theorem surjective_π₀_classifiedTwo (hL : L.IsExhaustive) (hB : G.HasBoundaryLifts)
    {A B : S.Obj} (C D : S.One A B)
    [∀ (a b : (X.level 1).Object) (f g : (Hom a b).Object) l,
      SSet.Quasicategory ((directionVertices 0 (Hom f g)).obj l)] :
    Function.Surjective fun M : S.Two C D ↦ SSet.π₀.mk (classifyObject 0
      (Object.map (mapHom (mapHom (pointComparison η) _ _) _ _) (L.stringTwo M))) := fun c ↦ by
  have hX₁ := isInjectivelyFibrant_hom (Object.map (pointComparison η) (L.stringObj A))
    (Object.map (pointComparison η) (L.stringObj B)) (hX.gammaLevel _)
  obtain ⟨z, rfl⟩ := c.mk_surjective
  obtain ⟨m, rfl⟩ := exists_classifyObject (i := 0) (X := Hom _ _) z
  obtain ⟨v, hv⟩ := exists_π₀_mk_map (isLevelwiseWeakEquivalence_mapHom_of_fibrant
    (isLevelwiseWeakEquivalence_mapHom_of_fibrant
      (isLevelwiseWeakEquivalence_pointComparison hη) (fun _ ↦ G.kanComplex_stringSpace _)
      (hasFibrantEnds_stringSpace hG) (hX.gammaLevel _) (L.stringObj A) (L.stringObj B))
    (kanComplex_hom (hasFibrantEnds_stringSpace hG) _ _) (hasFibrantEnds_hom hG hB) hX₁
    (L.stringOne C) (L.stringOne D)) m
  obtain ⟨M, f, hf, hf₁, hf₀, hs, ht, hl, hr⟩ :=
    hL.exists_two (chainObj (A := G.cat 1 1 1 0) v.1.1)
      ((GridDiagram.restrQ_hom₂ v 1).trans (L.chainObj_stringOne C))
      ((GridDiagram.restrQ_hom₂ v 0).trans (L.chainObj_stringOne D))
      ((GridDiagram.restrP_hom₂ v 1).trans (congrArg _ (L.chainObj_stringObj A)))
      ((GridDiagram.restrP_hom₂ v 0).trans (congrArg _ (L.chainObj_stringObj B)))
  refine ⟨M, (π₀_mk_classifyObject_hom₂_of_isInvertibleString hG hX hη hf ?_ ?_ (v := v)
    (w := L.stringTwo M) hf₁.symm
    ((congrArg (chainObj (A := G.cat 1 1 1 0)) (L.stringTwo_val M)).trans hf₀.symm)).symm.trans
      (π₀_mk_classifyObject_of_π₀ (i := 0) (isInjectivelyFibrant_hom _ _ hX₁)
        (isSegalAlong_hom hX₁ (j := 0) (isSegalAlong_hom (hX.gammaLevel _) (j := 1)
          (isSegalAlong_level hG.isStringDiagram_atSecond hX hη 1) _ _) _ _) hv)⟩
  · refine Fin.forall_fin_two.2 ⟨hr.trans ?_, hl.trans ?_⟩
    exacts [congrArg (fun t ↦ (G.restrS 1 0 1 (SimplexCategory.σ 0)).obj
        ((G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj t)) (L.chainObj_stringObj B).symm,
      congrArg (fun t ↦ (G.restrS 1 0 1 (SimplexCategory.σ 0)).obj
        ((G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj t)) (L.chainObj_stringObj A).symm]
  · exact Fin.forall_fin_two.2 ⟨ht.trans (congrArg _ (L.chainObj_stringOne D).symm),
      hs.trans (congrArg _ (L.chainObj_stringOne C).symm)⟩

end CellLabels4

end BraidedDualizability.BrTensModel

end
