/-
Adjoints of 3-cells of a part of a space that maps to a complete one.
-/
import Canon.CobordismGeneral.DualPart.Proofs.Completion
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.ThreeCells.SecondAdjoints
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.TopLifts
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.TopThreeCells

/-!
# Adjoints of 3-cells of a part over a complete space

Let `φ : X' ⟶ X` be levelwise inclusions of path components and `ρ : X ⟶ X₀` a map to a complete
4-fold Segal space that is an equivalence on spaces of arrows, as a change of objects is. Suppose
that the part contains a 3-cell when it contains its ends and the image in `X₀` has an adjointable
lift, that all its 3-cells have such images, and that these have second adjoints. Then the
1-cells of the spaces of arrows between arrows of `X'` have adjoints in it.

* `BraidedDualizability.FramedPart.arrowsOver_nestedMap`, `arrowsOver_vertex`: underlying cells.
* `BraidedDualizability.FramedPart.admitsAdjointCells_homSpace_homSpace_of_map`: the theorem.
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open TensorCat.TCPresentation (homSpaceArrow)
open PrTensor.BrTensPresentation (arrowsOver)
open BraidedDualizability.Reading

namespace BraidedDualizability.FramedPart

/-- Nested maps commute with the underlying cells. -/
theorem arrowsOver_nestedMap {X X' : NUpleSimplicialSpace.{v} 4} (φ : X' ⟶ X) (x y : X'.Obj)
    (c d : (X'.homSpace x y).Obj) (K : (Fin 2 → SimplexCategory)ᵒᵖ) (z) :
    ((arrowsOver (homSpaceArrow X (objMap φ x) (objMap φ y)) _ _).app K).app (op ⦋0⦌)
        (((nestedMap φ x y c d).app K).app (op ⦋0⦌) z) =
      (φ.app (op ((consFunctor 3).obj (⦋1⦌, (consFunctor 2).obj (⦋1⦌, K.unop))))).app (op ⦋0⦌)
        (((arrowsOver (homSpaceArrow X' x y) c d).app K).app (op ⦋0⦌) z) := by
  have e₁ : ((homSpaceArrow (X.homSpace (objMap φ x) (objMap φ y)) (objMap (homSpaceMap φ x y) c)
        (objMap (homSpaceMap φ x y) d)).app K).app (op ⦋0⦌)
        (((nestedMap φ x y c d).app K).app (op ⦋0⦌) z) =
      ((homSpaceMap φ x y).app (op ((consFunctor 2).obj (⦋1⦌, K.unop)))).app (op ⦋0⦌)
        (((homSpaceArrow (X'.homSpace x y) c d).app K).app (op ⦋0⦌) z) :=
    congrArg (fun t => t.app (op ⦋0⦌) z) (homSpaceMap_app_comp_fst (homSpaceMap φ x y) c d K)
  generalize hg : ((nestedMap φ x y c d).app K).app (op ⦋0⦌) z = g at e₁
  show (((homSpaceArrow X (objMap φ x) (objMap φ y)).app
    (op ((consFunctor 2).obj (⦋1⦌, K.unop))))).app (op ⦋0⦌)
      (((homSpaceArrow _ _ _).app K).app (op ⦋0⦌) g) = _
  rw [e₁]
  exact congrArg (fun t => t.app (op ⦋0⦌)
    (((homSpaceArrow (X'.homSpace x y) c d).app K).app (op ⦋0⦌) z))
      (homSpaceMap_app_comp_fst φ x y (op ((consFunctor 2).obj (⦋1⦌, K.unop))))

/-- Underlying cells commute with the vertices in the third direction. -/
theorem arrowsOver_vertex {X : NUpleSimplicialSpace.{v} 4} {x y : X.Obj}
    (c d : (X.homSpace x y).Obj) (i : Fin 2)
    (z : levelPoint (((X.homSpace x y).homSpace c d).cells 1) 1) :
    (X.map (((consFunctor 3).map ((𝟙 ⦋1⦌, (consFunctor 2).map ((𝟙 ⦋1⦌,
        (cellIndexFunctor 1 2).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 ⦋0⦌) :
          ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))) :
        ((⦋1⦌, _) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋1⦌, _))) :
      ((⦋1⦌, _) : SimplexCategory × (Fin 3 → SimplexCategory)) ⟶ (⦋1⦌, _)) :
        flatShape ⟶ threeShape)).op).app (op ⦋0⦌)
      (((arrowsOver (homSpaceArrow X x y) c d).app (op cellShape)).app (op ⦋0⦌) z) =
    ((arrowsOver (homSpaceArrow X x y) c d).app _).app (op ⦋0⦌)
      ((((((X.homSpace x y).homSpace c d).cells 1).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)).app (op ⦋0⦌) z) :=
  (congrArg (fun t => t.app (op ⦋0⦌) z) ((arrowsOver (homSpaceArrow X x y) c d).naturality
    ((cellIndexFunctor 1 2).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 ⦋0⦌) :
      ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))).op)).symm

/-- The vertex of index `(1, 1, 0, 0)` of a 3-cell. -/
abbrev threeEnd (i : Fin 2) : flatShape ⟶ threeShape :=
  (consFunctor 3).map ((𝟙 ⦋1⦌, (consFunctor 2).map ((𝟙 ⦋1⦌,
      (cellIndexFunctor 1 2).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 ⦋0⦌) :
        ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))) :
      ((⦋1⦌, _) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋1⦌, _))) :
    ((⦋1⦌, _) : SimplexCategory × (Fin 3 → SimplexCategory)) ⟶ (⦋1⦌, _))

/-- In an adjunction cell on a cell of a part with second adjoints the other cell is in the part
when cells with adjoints and with their ends in the part are. -/
theorem otherEdge_mem_range {Y Y' : SimplicialObject (SimplicialObject SSet.{v})} {ψ : Y' ⟶ Y}
    (hψ : ∀ a b, IsComponentInclusion ((ψ.app a).app b)) (hc : IsCompleteSegalSpace (Y _⦋1⦌))
    (c : levelPoint Y' 1) (hsec : FFT.HasSecondAdjoints Y (mapPoint ψ c))
    (hmem : ∀ t : levelPoint Y 1,
      (∀ i : Fin 2, ((Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)).app (op ⦋0⦌) t ∈
        Set.range (((ψ.app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))) →
      HasAdjointCells Y t → t ∈ Set.range (((ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)))
    {ω : levelPoint Y 4} (hω : AdmitsAdjoints.IsAdjunctionCell Y ω) :
    (SSet.π₀.mk (edgeOf Y ω 1 2) = SSet.π₀.mk (mapPoint ψ c) →
      edgeOf Y ω 2 3 ∈ Set.range (((ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))) ∧
    (SSet.π₀.mk (edgeOf Y ω 2 3) = SSet.π₀.mk (mapPoint ψ c) →
      edgeOf Y ω 1 2 ∈ Set.range (((ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))) := by
  let vert := fun (i : Fin 2) (t : levelPoint Y 1) =>
    ((Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)).app (op ⦋0⦌) t
  have inW : ∀ i t, SSet.π₀.mk t = SSet.π₀.mk (mapPoint ψ c) →
      vert i t ∈ Set.range (((ψ.app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) := fun i t e => by
    refine ((hψ _ _).mem_range_of_π₀_eq (π₀_mk_app_eq
      ((Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)) e)).2 ?_
    exact ⟨_, congrArg (fun s => (s.app (op ⦋0⦌)).app (op ⦋0⦌) c)
      (ψ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)⟩
  obtain ⟨e₀, e₃⟩ := π₀_mk_edgeOf_eq_of_isAdjunctionCell hc hω
  have vv : ∀ (a b : Fin 5) (i : Fin 2), vert i (edgeOf Y ω a b) =
      ((Y.map (SimplexCategory.const ⦋0⦌ ⦋4⦌ ((SimplexCategory.mkOfLe a (a ⊔ b)
        le_sup_left).toOrderHom i)).op).app (op ⦋0⦌)).app (op ⦋0⦌) ω := fun a b i => by
    let f := (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left).op
    let g := (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
    refine (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌) ω) (Y.map_comp f g).symm).trans ?_
    rw [← op_comp, SimplexCategory.const_comp]
  constructor
  · intro e₁
    refine hmem _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩) ((hsec ω hω).1 e₁)
    · have := inW 1 _ e₁
      rw [vv] at this
      show vert 0 (edgeOf Y ω 2 3) ∈ _
      rw [vv]
      exact this
    · have := inW 0 _ (e₃.symm.trans e₁)
      rw [vv] at this
      show vert 1 (edgeOf Y ω 2 3) ∈ _
      rw [vv]
      exact this
  · intro e₂
    refine hmem _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩) ((hsec ω hω).2 e₂)
    · have := inW 1 _ (e₀.trans e₂)
      rw [vv] at this
      show vert 0 (edgeOf Y ω 1 2) ∈ _
      rw [vv]
      exact this
    · have := inW 0 _ e₂
      rw [vv] at this
      show vert 1 (edgeOf Y ω 1 2) ∈ _
      rw [vv]
      exact this

variable {X X' X₀ : NUpleSimplicialSpace.{v} 4} {φ : X' ⟶ X} {ρ : X ⟶ X₀}

/-- A map that is an equivalence on spaces of arrows is one on those between arrows, whose
source is then complete when the target is. -/
theorem isCompleteNFoldSegal_nested (hX₀ : IsCompleteNFoldSegal X₀)
    (kX : ∀ M, SSet.KanComplex (X.obj M)) {x y : X.Obj}
    (hρ : ∀ M, IsWeakEquivalence ((homSpaceMap ρ x y).app M)) (c d : (X.homSpace x y).Obj) :
    (∀ M, IsWeakEquivalence ((nestedMap ρ x y c d).app M)) ∧
      IsCompleteNFoldSegal ((X.homSpace x y).homSpace c d) := by
  have kH := kanComplex_homSpace_obj kX x y
  have c₁ := isCompleteNFoldSegal_homSpace hX₀ (objMap ρ x) (objMap ρ y)
  have hw : ∀ M, IsWeakEquivalence ((nestedMap ρ x y c d).app M) := fun M =>
    isWeakEquivalence_homSpaceMapOfEq_app (homSpaceMap ρ x y) rfl rfl kH
      (fun N => c₁.2.1 N.unop) hρ M
  exact ⟨hw, isCompleteNFoldSegal_of_canon ((canon_isCompleteNFoldSegalSpace
    (isCompleteNFoldSegal_homSpace c₁ _ _)).of_levelwise_target (F := nestedMap ρ x y c d)
      (fun M => (isWeakEquivalence_iff _).2 (hw M)) (kanComplex_homSpace_obj kH c d))⟩

/-- An adjointable lift of the image of a cell is read at the image of the cell. -/
theorem hasAdjointLift_nested_iff (hX₀ : IsCompleteNFoldSegal X₀) {x y : X.Obj}
    (c d : (X.homSpace x y).Obj) (t : levelPoint (((X.homSpace x y).homSpace c d).cells 1) 1) :
    HasAdjointLift X₀ ((ρ.app (op threeShape)).app (op ⦋0⦌)
        (((arrowsOver (homSpaceArrow X x y) c d).app (op cellShape)).app (op ⦋0⦌) t)) ↔
      HasAdjointCells _ (mapPoint (Bridge.cellsMap 1 (nestedMap ρ x y c d)) t) := by
  rw [show (ρ.app (op threeShape)).app (op ⦋0⦌)
      (((arrowsOver (homSpaceArrow X x y) c d).app (op cellShape)).app (op ⦋0⦌) t) = _ from
    (arrowsOver_nestedMap ρ x y c d (op cellShape) t).symm]
  exact hasAdjointLift_iff hX₀ (mapPoint (Bridge.cellsMap 1 (nestedMap ρ x y c d)) t)

variable (hφ : ∀ K, IsComponentInclusion (φ.app K))
  (htop : ∀ K (z : (X.obj K) _⦋0⦌),
    (∀ (K' : Fin 4 → SimplexCategory) (v : K' ⟶ K.unop), K' 3 = ⦋0⦌ →
      (X.map v.op).app (op ⦋0⦌) z ∈ Set.range ((φ.app (op K')).app (op ⦋0⦌))) →
    z ∈ Set.range ((φ.app K).app (op ⦋0⦌)))
  (hX' : IsNFoldSegal X') (hX₀ : IsCompleteNFoldSegal X₀)
  (kX : ∀ M, SSet.KanComplex (X.obj M))
  (hρ : ∀ x y M, IsWeakEquivalence ((homSpaceMap ρ x y).app M))
  (hmem : ∀ z : (X.obj (op threeShape)) _⦋0⦌,
    (∀ i, (X.map (threeEnd i).op).app (op ⦋0⦌) z ∈
      Set.range ((φ.app (op flatShape)).app (op ⦋0⦌))) →
    HasAdjointLift X₀ ((ρ.app (op threeShape)).app (op ⦋0⦌) z) →
    z ∈ Set.range ((φ.app (op threeShape)).app (op ⦋0⦌)))
  (hlift : ∀ w : (X'.obj (op threeShape)) _⦋0⦌,
    HasAdjointLift X₀ ((ρ.app (op threeShape)).app (op ⦋0⦌)
      ((φ.app (op threeShape)).app (op ⦋0⦌) w)))
  (hsecond : ∀ (x y : X₀.Obj) (c d : (X₀.homSpace x y).Obj)
    (z : levelPoint (((X₀.homSpace x y).homSpace c d).cells 1) 1)
    (w : (X'.obj (op threeShape)) _⦋0⦌),
    ((arrowsOver (homSpaceArrow X₀ x y) c d).app (op cellShape)).app (op ⦋0⦌) z =
      (ρ.app (op threeShape)).app (op ⦋0⦌) ((φ.app (op threeShape)).app (op ⦋0⦌) w) →
    FFT.HasSecondAdjoints (((X₀.homSpace x y).homSpace c d).cells 1) z)

include hφ htop hX' hX₀ kX hρ hmem hlift hsecond

/-- **Adjoints of the 3-cells of the part**, in one space of arrows between arrows. -/
theorem admitsAdjointCells_homSpace_homSpace_of_map (x y : X'.Obj)
    (c d : (X'.homSpace x y).Obj) :
    AdmitsAdjointCells (((X'.homSpace x y).homSpace c d).cells 1) := by
  let c' := objMap (homSpaceMap φ x y) c
  let d' := objMap (homSpaceMap φ x y) d
  obtain ⟨hw, hH⟩ := isCompleteNFoldSegal_nested hX₀ kX (hρ (objMap φ x) (objMap φ y)) c' d'
  refine admitsAdjointCells_homSpace_homSpace_of_componentInclusion x y c d hφ htop hX' hH
    fun z => ?_
  let ν := Bridge.cellsMap 1 (nestedMap ρ (objMap φ x) (objMap φ y) c' d')
  let ψ := Bridge.cellsMap 1 (nestedMap φ x y c d)
  let Y := ((X.homSpace (objMap φ x) (objMap φ y)).homSpace c' d').cells 1
  let G := arrowsOver (homSpaceArrow X (objMap φ x) (objMap φ y)) c' d'
  have c₁ := isCompleteNFoldSegal_homSpace hX₀ (objMap ρ (objMap φ x)) (objMap ρ (objMap φ y))
  have c₂ := isCompleteNFoldSegal_homSpace c₁ (objMap (homSpaceMap ρ _ _) c')
    (objMap (homSpaceMap ρ _ _) d')
  have kY : ∀ a b, SSet.KanComplex ((Y.obj a).obj b) := fun _ _ => hH.2.1 _
  have hν : ∀ a b, IsWeakEquivalence ((ν.app a).app b) := fun _ _ => hw _
  have lift := fun t : levelPoint Y 1 =>
    hasAdjointLift_nested_iff (ρ := ρ) hX₀ c' d' t
  let w := mapPoint ψ z
  have hwz : (G.app (op cellShape)).app (op ⦋0⦌) w = (φ.app (op threeShape)).app (op ⦋0⦌)
      (((arrowsOver (homSpaceArrow X' x y) c d).app (op cellShape)).app (op ⦋0⦌) z) :=
    arrowsOver_nestedMap φ x y c d (op cellShape) z
  refine ⟨HasAdjointCells.of_map ν kY (fun _ _ => c₂.2.1 _) hν
    ((lift w).1 (by rw [hwz]; exact hlift _)), ?_⟩
  have hsec : FFT.HasSecondAdjoints Y w :=
    FFT.HasSecondAdjoints.of_map ν kY (fun _ _ => c₂.2.1 _) hν
      (hsecond _ _ _ _ _ _ ((arrowsOver_nestedMap ρ _ _ c' d' (op cellShape) w).trans
        (congrArg ((ρ.app (op threeShape)).app (op ⦋0⦌)) hwz)))
  have hc : IsCompleteSegalSpace (Y _⦋1⦌) :=
    CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega) (hH.2.2 _) _
  have hψ : ∀ a b, IsComponentInclusion ((ψ.app a).app b) := fun a b =>
    isComponentInclusion_nestedMap x y c d hφ
      (op ((cellIndexFunctor 1 2).obj (a.unop, b.unop)))
  intro ω hω
  refine otherEdge_mem_range hψ hc z hsec (fun t ht hadj => ?_) hω
  refine (mem_range_nestedMap x y c d hφ (op cellShape) t).2
    (hmem _ (fun i => ?_) ((lift t).2 (hadj.map ν)))
  rw [threeEnd, arrowsOver_vertex]
  exact (mem_range_nestedMap x y c d hφ _ _).1 (ht i)

end BraidedDualizability.FramedPart

end
