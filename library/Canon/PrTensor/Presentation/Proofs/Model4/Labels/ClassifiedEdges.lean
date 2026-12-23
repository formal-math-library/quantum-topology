import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ObjectComponents
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.HomEnds

/-!
# Components of classified morphisms and 2-morphisms of grids

An invertible string of edges or of squares which fixes their sides joins the classified images of
the morphisms or 2-morphisms at its ends in a replacement of the spaces of strings of grids.

## Main results

* `GridDiagram.π₀_mk_classifyObject_hom_of_isInvertibleString`
* `GridDiagram.π₀_mk_classifyObject_hom₂_of_isInvertibleString`
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Canon Canon.MultiSimplicialSpace Canon.MultiSimplex

/-- Objects joined by an equivalence along a direction, at an index equal to that of objects,
give objects in one component of the classification. -/
theorem π₀_mk_classifyObject_eq_of_eq_zero {n : ℕ} {i : Fin n} {X : MultiSimplicialSpace.{w} n}
    [∀ k, SSet.Quasicategory ((directionVertices i X).obj k)] {k : MultiSimplex n}
    (hk : k = MultiSimplex.zero n) {x y : X.Object}
    (g : ((directionVertices i X).obj (op k)) _⦋1⦌)
    (hg : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' g))
    (h₁ : ((directionVertices i X).obj (op k)).δ 1 g = objectVertex i x (op k))
    (h₀ : ((directionVertices i X).obj (op k)).δ 0 g = objectVertex i y (op k)) :
    SSet.π₀.mk (classifyObject i x) = SSet.π₀.mk (classifyObject i y) := by
  subst hk
  exact π₀_mk_classifyObject_eq g hg h₁ h₀

/-- The end of the image of an edge along a direction is the image of its end. -/
theorem δ_app_eq_objectVertex {n : ℕ} {i : Fin n} {W W' : MultiSimplicialSpace.{w} n}
    (T : W ⟶ W') {k : MultiSimplex n}
    (a : (W.obj (op ((directionFunctor i k).obj ⦋1⦌))) _⦋0⦌) (j : Fin 2) (u : W.Object)
    (h : (W.map ((directionFunctor i k).map (SimplexCategory.δ j)).op).app (op ⦋0⦌) a =
      degenerate u ((directionFunctor i k).obj ⦋0⦌)) :
    ((directionVertices i W').obj (op k)).δ j ((T.app _).app (op ⦋0⦌) a) =
      objectVertex i (Object.map T u) (op k) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (T.naturality
    ((directionFunctor i k).map (SimplexCategory.δ j)).op) (op ⦋0⦌)) a).symm.trans
      ((congrArg ((T.app _).app (op ⦋0⦌)) h).trans
        (map_degenerate T u ((directionFunctor i k).obj ⦋0⦌)))

namespace GridDiagram

variable {G : GridDiagram.{w}} {X : GammaSpace.{w} 4} {η : G.stringSpace ⟶ X}
  (hG : G.IsSegalGrid) (hX : IsInjectivelyFibrant X) (hη : IsLevelwiseWeakEquivalence η)
  {x y : (G.stringSpace.level 1).Object}

/-- A string constant on the two ends of the first direction lies between the points at them. -/
theorem objChain_mem_homSubcomplex (q : ℕ) {f : G.cat 1 1 q 1}
    (hf : ∀ j : Fin 2, (G.restrP 1 (SimplexCategory.δ j) q 1).obj f =
      (G.restrS 1 0 q (SimplexCategory.σ 0)).obj
        ((G.restrQ 1 0 (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0) 0).obj
          (chainObj (A := G.cat 1 0 0 0) (![y, x] j)))) :
    objChain (A := G.cat 1 1 q 1) f ∈
      (homSubcomplex x y (sideLine ⦋0⦌ q 1)).obj (op ⦋0⦌) := by
  have key : ∀ j : Fin 2, (((G.stringSpace.level 1).slice.map (SimplexCategory.δ j).op).app
      (op (sideLine ⦋0⦌ q 1))).app (op ⦋0⦌) (objChain (A := G.cat 1 1 q 1) f) =
      objectSimplex (![y, x] j) (sideLine ⦋0⦌ q 1) := fun j ↦ by
    refine (restrP_eq_iff_ends ⦋0⦌ q 1 _ j _).1 ((hf j).trans ?_)
    rw [show SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 from
      Subsingleton.elim _ _]
  exact (mem_homSubcomplex_vertex_iff _ _ _ _).2 ⟨key 1, key 0⟩

-- Unfolding the nested spaces of morphisms is slow.
set_option maxHeartbeats 1000000 in
include hG hX hη in
/-- An invertible string of edges constant on their ends joins the classified images of the
morphisms at its ends. -/
theorem π₀_mk_classifyObject_hom_of_isInvertibleString
    [∀ l, SSet.Quasicategory ((directionVertices 1 (Hom (Object.map (pointComparison η) x)
      (Object.map (pointComparison η) y))).obj l)]
    {f : G.cat 1 1 0 1}
    (hf : Universe.IsInvertibleString (G.column (Canon.SegalGamma.mk 1) (op ⦋1⦌) (op ⦋0⦌)) f)
    (hfP : ∀ j : Fin 2, (G.restrP 1 (SimplexCategory.δ j) 0 1).obj f =
      (G.restrS 1 0 0 (SimplexCategory.σ 0)).obj (chainObj (A := G.cat 1 0 0 0) (![y, x] j)))
    {v w : (Hom x y).Object}
    (hv : chainObj (A := G.cat 1 1 0 0) v.1 = (G.restrS 1 1 0 (SimplexCategory.δ 1)).obj f)
    (hw : chainObj (A := G.cat 1 1 0 0) w.1 = (G.restrS 1 1 0 (SimplexCategory.δ 0)).obj f) :
    SSet.π₀.mk (classifyObject 1 (Object.map (mapHom (pointComparison η) x y) v)) =
      SSet.π₀.mk (classifyObject 1 (Object.map (mapHom (pointComparison η) x y) w)) := by
  let k : MultiSimplex 3 := (cons 2).obj (⦋0⦌, ![⦋0⦌, ⦋0⦌])
  have hk : k = MultiSimplex.zero 3 := funext fun j ↦ by fin_cases j <;> rfl
  have hmem := objChain_mem_homSubcomplex (x := x) (y := y) 0 (f := f) fun j ↦ by
    refine (hfP j).trans (congrArg ((G.restrS 1 0 0 (SimplexCategory.σ 0)).obj) ?_)
    exact (restr_self_obj (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) _).symm
  let T := mapHom (pointComparison η) x y
  let g : ((directionVertices 1 (Hom (Object.map (pointComparison η) x)
      (Object.map (pointComparison η) y))).obj (op k)) _⦋1⦌ :=
    (T.app (op (sideLine ⦋0⦌ 0 1))).app (op ⦋0⦌) ⟨_, hmem⟩
  have hend : ∀ (j : Fin 2) (u : (Hom x y).Object),
      chainObj (A := G.cat 1 1 0 0) u.1 = (G.restrS 1 1 0 (SimplexCategory.δ j)).obj f →
      ((directionVertices 1 _).obj (op k)).δ j g = objectVertex 1 (Object.map T u) (op k) := by
    intro j u hu
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (T.naturality
      ((directionFunctor 1 k).map (SimplexCategory.δ j)).op) (op ⦋0⦌)) ⟨_, hmem⟩).symm.trans ?_
    refine Eq.trans ?_ (map_degenerate T u ((directionFunctor 1 k).obj ⦋0⦌))
    refine congrArg ((T.app _).app (op ⦋0⦌)) (Subtype.ext (chainObj_ext (A := G.cat 1 1 0 0) ?_))
    refine (chainObj_map (A := G.cat 1 1 0 1) (B := G.cat 1 1 0 0) _ _ _).trans ?_
    refine (restr_obj_congr _ rfl (Subsingleton.elim _ _) rfl _).trans (hu.symm.trans ?_)
    exact ((chainObj_map (A := G.cat 1 1 0 0) (B := G.cat 1 1 0 0) _ _ u.1).trans
      (restr_self_obj rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) _)).symm
  exact π₀_mk_classifyObject_eq_of_eq_zero hk g
    (isEquivalenceEdge_squareString hG hX hη x y ⦋0⦌ hf hmem) (hend 1 v hv) (hend 0 w hw)

-- Unfolding the nested spaces of morphisms is slow.
set_option maxHeartbeats 1000000 in
/-- A string of squares constant on its sides is a line of 2-morphisms between them. -/
theorem exists_squareMember {M N : (Hom x y).Object} {f : G.cat 1 1 1 1}
    (hfP : ∀ j : Fin 2, (G.restrP 1 (SimplexCategory.δ j) 1 1).obj f =
      (G.restrS 1 0 1 (SimplexCategory.σ 0)).obj
        ((G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj (chainObj (A := G.cat 1 0 0 0) (![y, x] j))))
    (hfQ : ∀ j : Fin 2, (G.restrQ 1 1 (SimplexCategory.δ j) 1).obj f =
      (G.restrS 1 1 0 (SimplexCategory.σ 0)).obj (chainObj (A := G.cat 1 1 0 0) (![N, M] j).1))
    :
    ∃ a : ((Hom M N).obj (op ((directionFunctor 0 (![⦋0⦌, ⦋0⦌] : MultiSimplex 2)).obj ⦋1⦌))) _⦋0⦌,
      a.1.1 = objChain (A := G.cat 1 1 1 1) f := by
  let k : MultiSimplex 2 := ![⦋0⦌, ⦋0⦌]
  let idx : MultiSimplex 3 := (cons 2).obj (⦋1⦌, (directionFunctor 0 k).obj ⦋1⦌)
  have hmem₁ : objChain (A := G.cat 1 1 1 1) f ∈ (homSubcomplex x y idx).obj (op ⦋0⦌) := by
    have key : ∀ j : Fin 2, (((G.stringSpace.level 1).slice.map (SimplexCategory.δ j).op).app
        (op idx)).app (op ⦋0⦌) (objChain (A := G.cat 1 1 1 1) f) =
        objectSimplex (![y, x] j) idx := fun j ↦ by
      refine chainObj_ext (A := G.cat 1 0 1 1) ?_
      refine (chainObj_map (A := G.cat 1 1 1 1) (B := G.cat 1 0 1 1) _ _ _).trans ?_
      refine ((restr_obj_congr _ rfl rfl rfl _).trans (hfP j)).trans ?_
      refine Eq.symm ((chainObj_map (A := G.cat 1 0 0 0) (B := G.cat 1 0 1 1) _ _ _).trans ?_)
      refine Eq.trans ?_ (restr_restr_obj (G := G) (𝟙 _) rfl rfl rfl _).symm
      exact restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        (Subsingleton.elim _ _) _
    exact (mem_homSubcomplex_vertex_iff _ _ _ _).2 ⟨key 1, key 0⟩
  let a : ((Hom x y).slice.obj (op ⦋1⦌)).obj (op ((directionFunctor 0 k).obj ⦋1⦌)) _⦋0⦌ :=
    ⟨objChain (A := G.cat 1 1 1 1) f, hmem₁⟩
  have hmem₂ : a ∈ (homSubcomplex M N ((directionFunctor 0 k).obj ⦋1⦌)).obj (op ⦋0⦌) := by
    have key : ∀ j : Fin 2, (((Hom x y).slice.map (SimplexCategory.δ j).op).app
        (op ((directionFunctor 0 k).obj ⦋1⦌))).app (op ⦋0⦌) a =
        objectSimplex (![N, M] j) ((directionFunctor 0 k).obj ⦋1⦌) := fun j ↦ by
      refine Subtype.ext (chainObj_ext (A := G.cat 1 1 0 1) ?_)
      refine (chainObj_map (A := G.cat 1 1 1 1) (B := G.cat 1 1 0 1) _ _ _).trans ?_
      refine ((restr_obj_congr _ rfl rfl rfl _).trans (hfQ j)).trans ?_
      refine Eq.symm ((chainObj_map (A := G.cat 1 1 0 0) (B := G.cat 1 1 0 1) _ _ _).trans ?_)
      exact restr_obj_congr _ rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) _
    exact (mem_homSubcomplex_vertex_iff _ _ _ _).2 ⟨key 1, key 0⟩
  exact ⟨⟨a, hmem₂⟩, rfl⟩

-- Unfolding the nested spaces of morphisms is slow.
set_option maxHeartbeats 1000000 in
include hG hX hη in
/-- An invertible string of squares between two morphisms is an equivalence among the vertices of
their 2-morphisms. -/
theorem isEquivalenceEdge_squareMember {M N : (Hom x y).Object}
    {f : G.cat 1 1 1 1}
    (hf : Universe.IsInvertibleString (G.column (Canon.SegalGamma.mk 1) (op ⦋1⦌) (op ⦋1⦌)) f)
    (hmem : objChain (A := G.cat 1 1 1 1) f ∈
      (homSubcomplex x y (sideLine ⦋0⦌ 1 1)).obj (op ⦋0⦌))
    (a : ((Hom M N).obj (op ((directionFunctor 0 (![⦋0⦌, ⦋0⦌] : MultiSimplex 2)).obj ⦋1⦌))) _⦋0⦌)
    (ha : a.1.1 = objChain (A := G.cat 1 1 1 1) f) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (X := (directionVertices 0
      (Hom (Object.map (mapHom (pointComparison η) x y) M)
        (Object.map (mapHom (pointComparison η) x y) N))).obj
          (op (![⦋0⦌, ⦋0⦌] : MultiSimplex 2)))
      (((mapHom (mapHom (pointComparison η) x y) M N).app
        (op ((directionFunctor 0 (![⦋0⦌, ⦋0⦌] : MultiSimplex 2)).obj ⦋1⦌))).app (op ⦋0⦌) a)) := by
  let k : MultiSimplex 2 := ![⦋0⦌, ⦋0⦌]
  let g : ((directionVertices 0 (Hom (Object.map (mapHom (pointComparison η) x y) M)
      (Object.map (mapHom (pointComparison η) x y) N))).obj (op k)) _⦋1⦌ :=
    ((mapHom (mapHom (pointComparison η) x y) M N).app
      (op ((directionFunctor 0 k).obj ⦋1⦌))).app (op ⦋0⦌) a
  have hXl : IsInjectivelyFibrant (X.level 1) := hX.gammaLevel _
  have hS₁ : IsSegalAlong 1 (Hom (Object.map (pointComparison η) x)
      (Object.map (pointComparison η) y)) :=
    isSegalAlong_hom hXl (j := 1) (isSegalAlong_level hG.isStringDiagram_atSecond hX hη 1) _ _
  have : SSet.Quasicategory ((((Functor.curry.obj (cons 2)).obj ⦋1⦌).op ⋙
      directionVertices (0 : Fin 2).succ (Hom (Object.map (pointComparison η) x)
        (Object.map (pointComparison η) y))).obj (op k)) :=
    quasicategory_directionVertices hS₁ (op ((cons 2).obj (⦋1⦌, k)))
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
    (ConcreteCategory.congr_hom (((directionVertices 0 _).obj (op k)).map_id (op ⦋1⦌)) g)
    (preimage_core_homVertices_le (i := (0 : Fin 2)) (isInjectivelyFibrant_hom _ _ hXl) hS₁
      (op k) (op ⦋1⦌) (show ((homVertices (0 : Fin 2) _ _).app (op k)).app (op ⦋1⦌) g ∈ _ from
        Set.mem_of_eq_of_mem ?_
          (SSet.edge_mem_core (isEquivalenceEdge_squareString hG hX hη x y ⦋0⦌ hf hmem))) (𝟙 _))
  let u := eqToHom (cons_directionFunctor_obj (0 : Fin 2) k ⦋1⦌ ⦋1⦌).symm
  refine ((ConcreteCategory.congr_hom (NatTrans.congr_app
    ((mapHom (pointComparison η) x y).naturality u.op) (op ⦋0⦌)) a.1).symm).trans ?_
  refine congrArg (((mapHom (pointComparison η) x y).app _).app (op ⦋0⦌))
    (Subtype.ext (chainObj_ext (A := G.cat 1 1 1 1) ?_))
  refine (chainObj_map (A := G.cat 1 1 1 1) (B := G.cat 1 1 1 1) _ _ a.1.1).trans ?_
  rw [ha]
  have hL : ∀ l : Fin 3, u l =
      eqToHom (congrFun (cons_directionFunctor_obj (0 : Fin 2) k ⦋1⦌ ⦋1⦌).symm l) := fun l ↦
    Functor.eqToHom_proj _ _
  exact restr_self_obj rfl (hL 0) (hL 1) _

-- Unfolding the nested spaces of morphisms is slow.
set_option maxHeartbeats 1000000 in
include hG hX hη in
/-- An invertible string of squares constant on its sides joins the classified images of the
2-morphisms at its ends. -/
theorem π₀_mk_classifyObject_hom₂_of_isInvertibleString {M N : (Hom x y).Object}
    [∀ l, SSet.Quasicategory ((directionVertices 0
      (Hom (Object.map (mapHom (pointComparison η) x y) M)
        (Object.map (mapHom (pointComparison η) x y) N))).obj l)]
    {f : G.cat 1 1 1 1}
    (hf : Universe.IsInvertibleString (G.column (Canon.SegalGamma.mk 1) (op ⦋1⦌) (op ⦋1⦌)) f)
    (hfP : ∀ j : Fin 2, (G.restrP 1 (SimplexCategory.δ j) 1 1).obj f =
      (G.restrS 1 0 1 (SimplexCategory.σ 0)).obj
        ((G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj (chainObj (A := G.cat 1 0 0 0) (![y, x] j))))
    (hfQ : ∀ j : Fin 2, (G.restrQ 1 1 (SimplexCategory.δ j) 1).obj f =
      (G.restrS 1 1 0 (SimplexCategory.σ 0)).obj (chainObj (A := G.cat 1 1 0 0) (![N, M] j).1))
    {v w : (Hom M N).Object}
    (hv : chainObj (A := G.cat 1 1 1 0) v.1.1 = (G.restrS 1 1 1 (SimplexCategory.δ 1)).obj f)
    (hw : chainObj (A := G.cat 1 1 1 0) w.1.1 = (G.restrS 1 1 1 (SimplexCategory.δ 0)).obj f) :
    SSet.π₀.mk (classifyObject 0
        (Object.map (mapHom (mapHom (pointComparison η) x y) M N) v)) =
      SSet.π₀.mk (classifyObject 0
        (Object.map (mapHom (mapHom (pointComparison η) x y) M N) w)) := by
  obtain ⟨a, ha⟩ := exists_squareMember hfP hfQ
  have hmem := objChain_mem_homSubcomplex (x := x) (y := y) 1 (f := f) fun j ↦ by
    refine (hfP j).trans ?_
    rw [show SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 from
      Subsingleton.elim _ _]
  have hg := isEquivalenceEdge_squareMember hG hX hη hf hmem a ha
  have hend : ∀ (j : Fin 2) (u : (Hom M N).Object),
      chainObj (A := G.cat 1 1 1 0) u.1.1 = (G.restrS 1 1 1 (SimplexCategory.δ j)).obj f →
      ((Hom M N).map ((directionFunctor 0 (![⦋0⦌, ⦋0⦌] : MultiSimplex 2)).map
        (SimplexCategory.δ j)).op).app (op ⦋0⦌) a =
        degenerate u ((directionFunctor 0 (![⦋0⦌, ⦋0⦌] : MultiSimplex 2)).obj ⦋0⦌) := by
    intro j u hu
    refine Subtype.ext (Subtype.ext (chainObj_ext (A := G.cat 1 1 1 0) ?_))
    refine (chainObj_map (A := G.cat 1 1 1 1) (B := G.cat 1 1 1 0) _ _ a.1.1).trans ?_
    rw [ha]
    refine (restr_obj_congr _ rfl rfl rfl _).trans (hu.symm.trans ?_)
    exact ((chainObj_map (A := G.cat 1 1 1 0) (B := G.cat 1 1 1 0) _ _ u.1.1).trans
      (restr_self_obj rfl rfl (Subsingleton.elim _ _) _)).symm
  have h₁ := δ_app_eq_objectVertex (i := (0 : Fin 2))
    (mapHom (mapHom (pointComparison η) x y) M N) a 1 v (hend 1 v hv)
  have h₀ := δ_app_eq_objectVertex (i := (0 : Fin 2))
    (mapHom (mapHom (pointComparison η) x y) M N) a 0 w (hend 0 w hw)
  exact π₀_mk_classifyObject_eq_of_eq_zero (i := (0 : Fin 2))
    (k := (![⦋0⦌, ⦋0⦌] : MultiSimplex 2)) (funext fun j ↦ by fin_cases j <;> rfl)
    (((mapHom (mapHom (pointComparison η) x y) M N).app
      (op ((directionFunctor 0 (![⦋0⦌, ⦋0⦌] : MultiSimplex 2)).obj ⦋1⦌))).app (op ⦋0⦌) a) hg h₁ h₀

end GridDiagram

end BraidedDualizability.BrTensModel
