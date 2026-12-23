import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ChainPoints
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.EndsMaps
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StrictLifts
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StringEnds
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StringFibrations

/-!
# Sources and targets of the classified morphisms of strings of grids

Over one point, strings on two opposite sides of a square with constant ends lift to invertible
strings on the square.  So, between two strict points, the classification along the lengths of
strings of the morphisms of a replacement has Kan fibrations as sources and targets.

## Main results

* `GridDiagram.hasFibrantEnds_classify_hom`
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace BraidedDualizability.BrTensModel.GridDiagram

open Canon Canon.MultiSimplicialSpace Canon.MultiSimplex Universe

variable {G : GridDiagram.{w}} {X : GammaSpace.{w} 4} (η : G.stringSpace ⟶ X)

/-- A comparison of strings of grids over one point. -/
abbrev pointComparison : G.stringSpace.level 1 ⟶ X.level 1 :=
  (Functor.curry.map η).app (Canon.SegalGamma.mk 1)

/-- The object of a chain of length zero. -/
abbrev chainObj {A : Cat.{w, w}} (v : (coreNerve.{w}.obj (A, op ⦋0⦌)) _⦋0⦌) : A :=
  ((v : ComposableArrows (Core (ComposableArrows A 0)) 0).obj 0).of.obj 0

theorem objChain_chainObj {A : Cat.{w, w}} (v : (coreNerve.{w}.obj (A, op ⦋0⦌)) _⦋0⦌) :
    objChain (chainObj v) = v :=
  ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ rfl))

/-- The object of the image of a chain of length zero. -/
theorem chainObj_map {A B : Cat.{w, w}} (F : A ⟶ B) (θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌)
    (v : (coreNerve.{w}.obj (A, op ⦋0⦌)) _⦋0⦌) :
    chainObj ((coreNerve.{w}.map (X := (A, op ⦋0⦌)) (Y := (B, op ⦋0⦌)) (F, θ.op)).app (op ⦋0⦌) v) =
      F.toFunctor.obj (chainObj v) :=
  congrArg chainObj ((congrArg _ (objChain_chainObj v).symm).trans (coreNerve_map_objChain F θ _))

variable {η} (hG : G.IsSegalGrid) (hB : G.HasBoundaryLifts) (hX : IsInjectivelyFibrant X)
  (hη : IsLevelwiseWeakEquivalence η) (x y : (G.stringSpace.level 1).Object) (l : SimplexCategory)

/-- Chains of length zero with one object are equal. -/
theorem chainObj_ext {A : Cat.{w, w}} {v v' : (coreNerve.{w}.obj (A, op ⦋0⦌)) _⦋0⦌}
    (h : chainObj v = chainObj v') : v = v' :=
  (objChain_chainObj v).symm.trans ((congrArg objChain h).trans (objChain_chainObj v'))

/-- The indices of lengths of strings of squares or of their sides, with chains of length zero. -/
abbrev sideLine (q b : ℕ) : MultiSimplex 3 :=
  (directionFunctor (0 : Fin 2).succ ((cons 2).obj (⦋q⦌, ![l, ⦋0⦌]))).obj ⦋b⦌

/-- The ends in the first direction of a string of grids, and those of a string constant at a
point. -/
theorem restrP_eq_iff_ends (q b : ℕ)
    (v : ((G.stringSpace.level 1).slice.obj (op ⦋1⦌)).obj (op (sideLine l q b)) _⦋0⦌) (j : Fin 2)
    (z : (G.stringSpace.level 1).Object) :
    (G.restrP 1 (SimplexCategory.δ j) q b).obj (chainObj (A := G.cat 1 1 q b) v) =
        (G.restrS 1 0 q (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0)).obj
          ((G.restrQ 1 0 (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0) 0).obj
            (chainObj (A := G.cat 1 0 0 0) z)) ↔
      (((G.stringSpace.level 1).slice.map (SimplexCategory.δ j).op).app
        (op (sideLine l q b))).app (op ⦋0⦌) v = objectSimplex z (sideLine l q b) := by
  have h₁ : chainObj (A := G.cat 1 0 q b)
      ((((G.stringSpace.level 1).slice.map (SimplexCategory.δ j).op).app
        (op (sideLine l q b))).app (op ⦋0⦌) v) =
      (G.restrP 1 (SimplexCategory.δ j) q b).obj (chainObj (A := G.cat 1 1 q b) v) :=
    (chainObj_map (A := G.cat 1 1 q b) (B := G.cat 1 0 q b) _ _ v).trans
      (Functor.congr_obj (restr_congr (𝟙 _) rfl rfl rfl) _)
  have h₀ : chainObj (A := G.cat 1 0 q b) (objectSimplex z (sideLine l q b)) =
      (G.restrS 1 0 q (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0)).obj
        ((G.restrQ 1 0 (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0) 0).obj
          (chainObj (A := G.cat 1 0 0 0) z)) := by
    refine (chainObj_map (A := G.cat 1 0 0 0) (B := G.cat 1 0 q b) _ _ z).trans ?_
    refine Eq.trans ?_ (restr_restr_obj (G := G) (𝟙 _) rfl rfl rfl _).symm
    exact restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) _
  exact ⟨fun h ↦ chainObj_ext (A := G.cat 1 0 q b) (h₁.trans (h.trans h₀.symm)),
    fun h ↦ h₁.symm.trans ((congrArg (chainObj (A := G.cat 1 0 q b)) h).trans h₀)⟩

/-- A string of grids between two points has their degenerations as ends in the first
direction. -/
theorem restrP_sideLine (q b : ℕ) (v : ((Hom x y).obj (op (sideLine l q b))) _⦋0⦌) (j : Fin 2) :
    (G.restrP 1 (SimplexCategory.δ j) q b).obj (chainObj (A := G.cat 1 1 q b) v.1) =
      (G.restrS 1 0 q (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0)).obj
        ((G.restrQ 1 0 (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0) 0).obj
          (chainObj (A := G.cat 1 0 0 0) (![y, x] j))) := by
  have h := (mem_homSubcomplex_vertex_iff _ _ _ _).1 v.2
  refine (restrP_eq_iff_ends l q b v.1 j _).2 ?_
  fin_cases j
  exacts [h.2, h.1]

include hη in
/-- The comparison over one point is a levelwise weak equivalence. -/
theorem isLevelwiseWeakEquivalence_pointComparison :
    IsLevelwiseWeakEquivalence (pointComparison η) := fun k ↦ hη (Canon.SegalGamma.mk 1, k)

include hG hX hη in
/-- An invertible string between two points is an equivalence among the vertices of
the morphisms along the lengths of strings. -/
theorem isEquivalenceEdge_squareString {q : ℕ} {f : G.cat 1 1 q 1}
    (hf : Universe.IsInvertibleString (G.column (Canon.SegalGamma.mk 1) (op ⦋1⦌) (op ⦋q⦌)) f)
    (hmem : objChain (A := G.cat 1 1 q 1) f ∈
      (homSubcomplex x y (sideLine l q 1)).obj (op ⦋0⦌)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      (X := (laterLine (0 : Fin 2) ![l, ⦋0⦌] (Hom (Object.map (pointComparison η) x)
        (Object.map (pointComparison η) y)) ⦋q⦌).levelVertices)
      (((mapHom (pointComparison η) x y).app (op (sideLine l q 1))).app (op ⦋0⦌) ⟨_, hmem⟩)) := by
  have hXl : IsInjectivelyFibrant (X.level 1) := hX.gammaLevel _
  have hS : IsSegalAlong 2 (X.level 1) := isSegalAlong_level hG.isStringDiagram_atSecond hX hη 1
  let H := Hom (Object.map (pointComparison η) x) (Object.map (pointComparison η) y)
  let k : (MultiSimplex 3)ᵒᵖ := op ((cons 2).obj (⦋q⦌, ![l, ⦋0⦌]))
  have := quasicategory_directionVertices (isSegalAlong_hom hXl (j := 1) hS
    (Object.map (pointComparison η) x) (Object.map (pointComparison η) y)) k
  let g : ((directionVertices 1 H).obj k) _⦋1⦌ :=
    ((mapHom (pointComparison η) x y).app (op (sideLine l q 1))).app (op ⦋0⦌) ⟨_, hmem⟩
  -- it is an equivalence among all vertices along the lengths of strings
  have hX' := isInjectivelyFibrant_restrictIndices_insertSecond hX ⦋q⦌
  have hη' := isLevelwiseWeakEquivalence_restrictUnit hη ⦋q⦌
  have he := SimplicialSpace.IsDiscretelyFibrant.isEquivalenceEdge_of_isInvertibleEdge
    (isDiscretelyFibrant_direction (hX'.gammaLevel (Canon.SegalGamma.mk 1)) 1
      (![⦋1⦌, ⦋0⦌, ⦋0⦌] : MultiSimplex 3))
    (Universe.TensorMoritaDiagram.isSegalSpace_cell (hG.isStringDiagram_atSecond ⦋q⦌) hX' hη'
      1 1 ⦋0⦌)
    (Universe.TensorMoritaDiagram.isInvertibleEdge_columnUnit (η := restrictUnit η ⦋q⦌) (m := 1)
      (a := 1) ⦋0⦌ hf)
  have := quasicategory_directionVertices hS (headIndex ⦋1⦌ (op ![⦋q⦌, l, ⦋0⦌]))
  have hu := SSet.edge_mem_core
    (SSet.isEquivalenceEdge_mk'_app he (fixedSecondVertices X ⦋q⦌ l ⦋1⦌).hom)
  have hcore : ((homVertices (1 : Fin 3) (Object.map (pointComparison η) x)
      (Object.map (pointComparison η) y)).app k).app (op ⦋1⦌) g ∈
      (SSet.core ((directionVertices 2 (X.level 1)).obj (headIndex ⦋1⦌ k))).obj (op ⦋1⦌) := by
    refine Set.mem_of_eq_of_mem ?_ hu
    let T := pointComparison η
    let v := objChain (A := G.cat 1 1 q 1) f
    have nat : ∀ {j j' : MultiSimplex 4} (q : j' ⟶ j)
        (s : ((G.stringSpace.level 1).obj (op j)) _⦋0⦌),
        ((X.level 1).map q.op).app (op ⦋0⦌) ((T.app (op j)).app (op ⦋0⦌) s) =
          (T.app (op j')).app (op ⦋0⦌) (((G.stringSpace.level 1).map q.op).app (op ⦋0⦌) s) :=
      fun q s ↦
        (ConcreteCategory.congr_hom (NatTrans.congr_app (T.naturality q.op) (op ⦋0⦌)) s).symm
    refine (nat (j := (cons 3).obj (⦋1⦌, sideLine l q 1)) _ v).trans (Eq.trans ?_
      (nat (j := (insertSecond ⦋q⦌).obj ((directionFunctor 1 ((cons 2).obj
        (⦋1⦌, (![⦋0⦌, ⦋0⦌] : MultiSimplex 2)))).obj ⦋1⦌)) _ v).symm)
    refine congrArg ((T.app _).app (op ⦋0⦌)) (chainObj_ext (A := G.cat 1 1 q 1) ?_)
    refine ((chainObj_map (A := G.cat 1 1 q 1) (B := G.cat 1 1 q 1) _ _ v).trans ?_).trans
      (chainObj_map (A := G.cat 1 1 q 1) (B := G.cat 1 1 q 1) _ _ v).symm
    have hL : ∀ j : Fin 4,
        (eqToHom (cons_directionFunctor_obj (1 : Fin 3) k.unop ⦋1⦌ ⦋1⦌).symm : _ ⟶ _) j =
          eqToHom (congrFun (cons_directionFunctor_obj (1 : Fin 3) k.unop ⦋1⦌ ⦋1⦌).symm j) :=
      fun j ↦ Functor.eqToHom_proj _ _
    exact restr_obj_congr _ (hL 0) (hL 1) (hL 2) _
  exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
    (ConcreteCategory.congr_hom (((directionVertices 1 H).obj k).map_id (op ⦋1⦌)) g)
    (preimage_core_homVertices_le (i := (1 : Fin 3)) hXl hS k (op ⦋1⦌) hcore (𝟙 _))

/-- A vertex of a space of morphisms. -/
abbrev homVertex {n : ℕ} {X : MultiSimplicialSpace.{w} (n + 1)} (x y : X.Object)
    (k : MultiSimplex n) (s : ((X.slice.obj (op ⦋1⦌)).obj (op k)) _⦋0⦌)
    (hs : s ∈ (homSubcomplex x y k).obj (op ⦋0⦌)) : ((Hom x y).obj (op k)) _⦋0⦌ :=
  ⟨s, hs⟩

/-- A string of squares between two points as a vertex of the lines of their morphisms. -/
abbrev squareVertex {q b : ℕ} {f : G.cat 1 1 q b}
    (hf : objChain (A := G.cat 1 1 q b) f ∈ (homSubcomplex x y (sideLine l q b)).obj (op ⦋0⦌)) :
    laterLineVertices (0 : Fin 2) ![l, ⦋0⦌] (Hom x y) ⦋q⦌ ⦋b⦌ :=
  homVertex x y (sideLine l q b) (objChain (A := G.cat 1 1 q b) f) hf

include hB in
/-- Strings on two opposite sides of a square between two points, starting at its ends, are the
sides of an invertible string starting at it. -/
theorem exists_squareString
    (v : laterLineVertices (0 : Fin 2) ![l, ⦋0⦌] (Hom x y) ⦋1⦌ ⦋0⦌)
    (w : Fin 2 → laterLineVertices (0 : Fin 2) ![l, ⦋0⦌] (Hom x y) ⦋0⦌ ⦋1⦌)
    (h : ∀ i, laterLineStart (0 : Fin 2) ![l, ⦋0⦌] (Hom x y) (w i) =
      laterLineEnd (0 : Fin 2) ![l, ⦋0⦌] (Hom x y) i v) :
    ∃ f : G.cat 1 1 1 1,
      Universe.IsInvertibleString (G.column (Canon.SegalGamma.mk 1) (op ⦋1⦌) (op ⦋1⦌)) f ∧
      ∃ hmem : objChain (A := G.cat 1 1 1 1) f ∈
        (homSubcomplex x y (sideLine l 1 1)).obj (op ⦋0⦌),
        laterLineStart (0 : Fin 2) ![l, ⦋0⦌] (Hom x y) (squareVertex x y l hmem) = v ∧
        ∀ i, laterLineEnd (0 : Fin 2) ![l, ⦋0⦌] (Hom x y) i (squareVertex x y l hmem) = w i := by
  let xo : G.cat 1 1 1 0 := chainObj (A := G.cat 1 1 1 0) v.1
  let eo : Fin 2 → G.cat 1 1 0 1 := fun i ↦ chainObj (A := G.cat 1 1 0 1) (w i).1
  let z : Fin 2 → G.cat 1 0 0 0 := fun j ↦ chainObj (A := G.cat 1 0 0 0) (![y, x] j)
  have hxP : ∀ j : Fin 2, (G.restrP 1 (SimplexCategory.δ j) 1 0).obj xo =
      (G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj (z j) := fun j ↦ by
    refine (restrP_sideLine x y l 1 0 v j).trans ?_
    refine (restr_restr_obj (G := G) (𝟙 _) rfl rfl rfl _).trans ?_
    exact restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) _
  have heP : ∀ i j : Fin 2, (G.restrP 1 (SimplexCategory.δ j) 0 1).obj (eo i) =
      (G.restrS 1 0 0 (SimplexCategory.σ 0)).obj (z j) := fun i j ↦ by
    refine (restrP_sideLine x y l 0 1 (w i) j).trans ?_
    refine (restr_restr_obj (G := G) (𝟙 _) rfl rfl rfl _).trans ?_
    exact restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) _
  have hstart : ∀ i : Fin 2, (G.restrS 1 1 0 (SimplexCategory.δ 1)).obj (eo i) =
      (G.restrQ 1 1 (SimplexCategory.δ i) 0).obj xo := fun i ↦ by
    refine Eq.trans ?_ ((congrArg (fun t ↦ chainObj (A := G.cat 1 1 0 0) t.1) (h i)).trans ?_)
    · exact ((chainObj_map (A := G.cat 1 1 0 1) (B := G.cat 1 1 0 0) _ _ (w i).1).trans
        (restr_obj_congr _ rfl rfl rfl _)).symm
    · refine (chainObj_map (A := G.cat 1 1 1 0) (B := G.cat 1 1 0 0) _ _ v.1).trans ?_
      exact restr_obj_congr _ rfl rfl (Subsingleton.elim _ _) _
  obtain ⟨f, hf, hfS, hfQ, hfP⟩ := hB.exists_lift_invertible_sides xo eo z hxP heP hstart
  have key : ∀ j : Fin 2, (((G.stringSpace.level 1).slice.map (SimplexCategory.δ j).op).app
      (op (sideLine l 1 1))).app (op ⦋0⦌) (objChain (A := G.cat 1 1 1 1) f) =
      objectSimplex (![y, x] j) (sideLine l 1 1) := fun j ↦ by
    refine (restrP_eq_iff_ends l 1 1 _ j _).1 ((hfP j).trans ?_)
    refine (restr_restr_obj (G := G) (𝟙 _) rfl rfl rfl _).trans ?_
    refine Eq.trans ?_ (restr_restr_obj (G := G) (𝟙 _) rfl rfl rfl _).symm
    exact restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) _
  refine ⟨f, hf, (mem_homSubcomplex_vertex_iff _ _ _ _).2 ⟨key 1, key 0⟩,
    Subtype.ext (chainObj_ext (A := G.cat 1 1 1 0) ?_),
    fun i ↦ Subtype.ext (chainObj_ext (A := G.cat 1 1 0 1) ?_)⟩
  · exact (chainObj_map (A := G.cat 1 1 1 1) (B := G.cat 1 1 1 0) _ _ _).trans
      ((restr_obj_congr _ rfl rfl rfl _).trans hfS)
  · exact (chainObj_map (A := G.cat 1 1 1 1) (B := G.cat 1 1 0 1) _ _ _).trans
      ((restr_obj_congr _ rfl rfl rfl _).trans (hfQ i))

include hG hB hX hη in
/-- Invertible strings on a square lift those on two opposite sides. -/
theorem hasLiftingProperty_invertibleArrowsOver_sides :
    HasLiftingProperty (∂Δ[0] : (Δ[0] : SSet.{w}).Subcomplex).ι
      (SSet.invertibleArrowsOver (SimplicialSpace.levelVerticesMap
        (endsMap (0 : Fin 2) ![l, ⦋0⦌] (Hom (Object.map (pointComparison η) x)
          (Object.map (pointComparison η) y))))) := by
  refine hasLiftingProperty_invertibleArrowsOver_endsMap (0 : Fin 2) ![l, ⦋0⦌]
    (isLevelwiseWeakEquivalence_mapHom_of_fibrant (F := pointComparison η)
      (isLevelwiseWeakEquivalence_pointComparison hη)
      (fun _ ↦ G.kanComplex_stringSpace _) (hasFibrantEnds_stringSpace hG) (hX.gammaLevel _) x y)
    (kanComplex_hom (hasFibrantEnds_stringSpace hG) x y) (hasFibrantEnds_hom hG hB)
    (isInjectivelyFibrant_hom _ _ (hX.gammaLevel _))
    (isSegalAlong_hom (hX.gammaLevel _) (j := 1)
      (isSegalAlong_level hG.isStringDiagram_atSecond hX hη 1) _ _) fun v w h ↦ ?_
  obtain ⟨f, hf, hmem, hfv, hfw⟩ := exists_squareString hB x y l v w h
  exact ⟨squareVertex x y l hmem, hfv, hfw, isEquivalenceEdge_squareString hG hX hη x y l hf hmem⟩

/-- A classification along the second of three directions has fibrant ends if equivalences of
edges of the first direction are fibred over pairs of equivalences of their ends. -/
theorem hasFibrantEnds_classify_one {X : MultiSimplicialSpace.{w} 3} (hX : IsInjectivelyFibrant X)
    (hS : IsSegalAlong 1 X) (h₀ : ∀ k : MultiSimplex 2, Fibration (CartesianMonoidalCategory.lift
      (SSet.coreMap (succEnd (0 : Fin 2) X 1 (op (zeroAbove (0 : Fin 2) k))))
      (SSet.coreMap (succEnd (0 : Fin 2) X 0 (op (zeroAbove (0 : Fin 2) k)))))) :
    HasFibrantEnds (MultiSimplicialSpace.classify 1 X) :=
  hasFibrantEnds_classify_succ (0 : Fin 2) hX hS h₀

include hG hB hX hη in
/-- Between strict points the classified morphisms along the lengths of strings have Kan
fibrations as sources and targets. -/
theorem hasFibrantEnds_classify_hom :
    HasFibrantEnds (MultiSimplicialSpace.classify 1
      (Hom (Object.map (pointComparison η) x) (Object.map (pointComparison η) y))) := by
  have hXH := isInjectivelyFibrant_hom (Object.map (pointComparison η) x)
    (Object.map (pointComparison η) y) (hX.gammaLevel _)
  have hS := isSegalAlong_hom (hX.gammaLevel _) (j := 1)
    (isSegalAlong_level hG.isStringDiagram_atSecond hX hη 1) (Object.map (pointComparison η) x)
    (Object.map (pointComparison η) y)
  refine hasFibrantEnds_classify_one hXH hS fun k ↦ ?_
  have e : zeroAbove (0 : Fin 2) k = ![k 0, ⦋0⦌] := funext fun j ↦ by fin_cases j <;> rfl
  rw [e]
  exact fibration_lift_coreMap_succEnd (i := (0 : Fin 2)) hXH hS _
    (hasLiftingProperty_invertibleArrowsOver_sides hG hB hX hη x y (k 0))

end BraidedDualizability.BrTensModel.GridDiagram

end
