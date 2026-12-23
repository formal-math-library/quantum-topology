/-
Adjoints of arrows between arrows of a part from good pairs below.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ArrowImages
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ArrowAdjoints
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ArrowCells
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCellValues
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.GoodPairs
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedFullness
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PartChain
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.TopAdjoints

/-!
# Adjoints of arrows between arrows of a part

Let a part lie by a component inclusion in a 4-fold space that maps to a complete one by
equivalences of spaces of arrows, and let it contain the 3-cells with ends in it whose images
have adjointable lifts. An adjunction below whose unit and counit have adjointable lifts then
comes from one in the part. So the arrows between arrows of a space of arrows of the part have
adjoints as soon as their images are in good pairs with images.

* `BraidedDualizability.FramedPart.admitsAdjointCells_homSpace_of_π₀_eq`: other pairs of objects.
* `BraidedDualizability.FramedPart.admitsAdjointCells_homSpace_of_goodPairs`: the criterion.
* `BraidedDualizability.FramedPart.admitsAdjointCells_homSpace_of_goodCells`: the criterion read
  on good cells.
-/

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink CobordismGeneral.Algebras
open TensorCat.TCPresentation (homSpaceArrow)
open BraidedDualizability.Reading
open MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory

noncomputable section

namespace BraidedDualizability.FramedPart

/-- Restrictions of cells in the image of a map are in it. -/
theorem map_mem_range {N : ℕ} {X X' : NUpleSimplicialSpace.{v} N} (φ : X' ⟶ X)
    {K K' : (Fin N → SimplexCategory)ᵒᵖ} (f : K ⟶ K') {z : (X.obj K) _⦋0⦌}
    (h : z ∈ Set.range ((φ.app K).app (op ⦋0⦌))) :
    (X.map f).app (op ⦋0⦌) z ∈ Set.range ((φ.app K').app (op ⦋0⦌)) := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨(X'.map f).app (op ⦋0⦌) w, congrArg (fun t => t.app (op ⦋0⦌) w) (φ.naturality f)⟩

section Cells

variable {n : ℕ} {X X' : NUpleSimplicialSpace.{v} (n + 2)}

/-- The cell under the image of a point of a space of arrows is the image of the cell under it. -/
theorem cellUnder_homSpaceMap (φ : X' ⟶ X) {x y : X'.Obj} {b : SimplexCategoryᵒᵖ}
    (w : ((X'.homSpace x y).zeroSlice.obj b) _⦋0⦌) :
    cellUnder (((zeroSliceMap' (homSpaceMap φ x y)).app b).app (op ⦋0⦌) w) =
      (((Bridge.cellsMap 1 φ).app (op ⦋1⦌)).app b).app (op ⦋0⦌) (cellUnder w) := by
  refine (congrArg (((cellsLevel X (op ⦋1⦌)).app b).app (op ⦋0⦌))
    (congrArg (fun t => t.app (op ⦋0⦌) w)
      (homSpaceMap_app_comp_fst φ x y (placeIndex n b)))).trans ?_
  exact congrArg (fun t => t.app (op ⦋0⦌)
    (((homSpaceArrow X' x y).app (placeIndex n b)).app (op ⦋0⦌) w))
      (φ.naturality (cellPlaceIso (n := n) ⦋1⦌ b.unop).inv.op).symm

/-- The faces of the cell under a point of a space of arrows. -/
theorem map_cellUnder {x y : X.Obj} {b b' : SimplexCategoryᵒᵖ} (θ : b ⟶ b')
    (w : ((X.homSpace x y).zeroSlice.obj b) _⦋0⦌) :
    (((X.cells 1).obj (op ⦋1⦌)).map θ).app (op ⦋0⦌) (cellUnder w) =
      cellUnder (((X.homSpace x y).zeroSlice.map θ).app (op ⦋0⦌) w) := by
  refine (congrArg (fun t => t.app (op ⦋0⦌)
    (((homSpaceArrow X x y).app (placeIndex n b)).app (op ⦋0⦌) w))
      ((cellsLevel X (op ⦋1⦌)).naturality θ)).symm.trans ?_
  exact congrArg (((cellsLevel X (op ⦋1⦌)).app b').app (op ⦋0⦌))
    (congrArg (fun t => t.app (op ⦋0⦌) w)
      ((homSpaceArrow X x y).naturality ((onePlace n).op.map θ))).symm

end Cells

/-- The vertices of an arrow are in the components of its two objects. -/
theorem π₀_vertex_arrowVertex {n : ℕ} {H : NUpleSimplicialSpace.{v} (n + 1)} {c c' : H.Obj}
    (s : (H.homSpace c c').Obj) (i : Fin 2) :
    SSet.π₀.mk ((H.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
      (arrowVertex s)) = SSet.π₀.mk (H.objZero (![c, c'] i)) := by
  have e := hoPullback.π₀_mk_app_fst_eq
    ((lift (H.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (H.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex n)))
    ((lift (H.objPoint c) (H.objPoint c')).app (op (zeroIndex n))) s
  have h₀ := π₀_mk_app_eq (fst ((H.curry _⦋0⦌).obj (op (zeroIndex n)))
    ((H.curry _⦋0⦌).obj (op (zeroIndex n)))) e
  have h₁ := π₀_mk_app_eq (snd ((H.curry _⦋0⦌).obj (op (zeroIndex n)))
    ((H.curry _⦋0⦌).obj (op (zeroIndex n)))) e
  fin_cases i
  · exact h₀.trans (congrArg SSet.π₀.mk (const_app_vertex (H.objZero c)
      ((hoPullback.snd _ _).app (op ⦋0⦌) s)))
  · exact h₁.trans (congrArg SSet.π₀.mk (const_app_vertex (H.objZero c')
      ((hoPullback.snd _ _).app (op ⦋0⦌) s)))

section ArrowPoint

variable {n : ℕ} {H : NUpleSimplicialSpace.{v} (n + 1)}

/-- The edge under an arrow, as a point of the space of objects and edges. -/
abbrev arrowPoint {a b : H.Obj} (s : (H.homSpace a b).Obj) :
    (H.zeroSlice.obj (op ⦋1⦌)) _⦋0⦌ :=
  arrowVertex s

end ArrowPoint

section ArrowCell

variable {n : ℕ} {X X' : NUpleSimplicialSpace.{v} (n + 2)}

/-- The 2-cell under an arrow between arrows. -/
abbrev arrowCell {x y : X.Obj} {c c' : (X.homSpace x y).Obj}
    (s : ((X.homSpace x y).homSpace c c').Obj) :
    (((X.cells 1).obj (op ⦋1⦌)).obj (op ⦋1⦌)) _⦋0⦌ :=
  cellUnder (b := op ⦋1⦌) (arrowPoint s)

variable (φ : X' ⟶ X) {x y : X'.Obj} {c c' : (X'.homSpace x y).Obj}

/-- The cell under the image of an arrow between arrows is the image of the cell under it. -/
theorem arrowCell_homSpaceMap (d : ((X'.homSpace x y).homSpace c c').Obj) :
    arrowCell (objMap (homSpaceMap (homSpaceMap φ x y) c c') d) =
      (((Bridge.cellsMap 1 φ).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) (arrowCell d) :=
  (congrArg (cellUnder (b := op ⦋1⦌)) (FFT.arrowVertex_homSpaceMap (homSpaceMap φ x y) d)).trans
    (cellUnder_homSpaceMap φ (b := op ⦋1⦌) (arrowVertex d))

variable {φ} (hφ : ∀ K, IsComponentInclusion (φ.app K))
  (s : ((X.homSpace (objMap φ x) (objMap φ y)).homSpace (objMap (homSpaceMap φ x y) c)
    (objMap (homSpaceMap φ x y) c')).Obj)

include hφ

/-- The sides of the cell under an arrow between images of arrows are images. -/
theorem face_arrowCell_mem_range (v : Fin 2) :
    (((X.cells 1).obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌)
        (arrowCell s) ∈
      Set.range ((((Bridge.cellsMap 1 φ).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) := by
  have e : SSet.π₀.mk ((((X.cells 1).obj (op ⦋1⦌)).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) (arrowCell s)) =
      SSet.π₀.mk (cellUnder (b := op ⦋0⦌) ((X.homSpace (objMap φ x) (objMap φ y)).objZero
        (![objMap (homSpaceMap φ x y) c, objMap (homSpaceMap φ x y) c'] v))) :=
    (congrArg SSet.π₀.mk (map_cellUnder _ _)).trans
      (π₀_mk_app_eq ((cellsLevel X (op ⦋1⦌)).app (op ⦋0⦌))
        (π₀_mk_app_eq ((homSpaceArrow X _ _).app (placeIndex n (op ⦋0⦌)))
          (π₀_vertex_arrowVertex s v)))
  refine ((hφ _).mem_range_of_π₀_eq e).2
    ⟨cellUnder (b := op ⦋0⦌) ((X'.homSpace x y).objZero (![c, c'] v)), ?_⟩
  refine (cellUnder_homSpaceMap φ (b := op ⦋0⦌) _).symm.trans ?_
  refine congrArg (cellUnder (b := op ⦋0⦌)) ?_
  let θ := (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op
  fin_cases v
  · exact congrArg (fun t => t.app (op ⦋0⦌) c) ((homSpaceMap φ x y).naturality θ)
  · exact congrArg (fun t => t.app (op ⦋0⦌) c') ((homSpaceMap φ x y).naturality θ)

/-- An arrow between images of arrows whose cell is an image is one. -/
theorem exists_eq_of_arrowCell_mem_range
    (h : arrowCell s ∈
      Set.range ((((Bridge.cellsMap 1 φ).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌))) :
    ∃ d, objMap (homSpaceMap (homSpaceMap φ x y) c c') d = s := by
  have hz : ((homSpaceArrow X _ _).app (placeIndex n (op ⦋1⦌))).app (op ⦋0⦌) (arrowVertex s) ∈
      Set.range ((φ.app (op ((consFunctor (n + 1)).obj
        (⦋1⦌, (placeIndex n (op ⦋1⦌)).unop)))).app (op ⦋0⦌)) := by
    obtain ⟨a, ha⟩ := map_mem_range φ (cellPlaceIso (n := n) ⦋1⦌ ⦋1⦌).hom.op h
    refine ⟨a, ha.trans ?_⟩
    exact congrArg (fun t => t.app (op ⦋0⦌)
      (((homSpaceArrow X _ _).app (placeIndex n (op ⦋1⦌))).app (op ⦋0⦌) (arrowVertex s)))
        (X.mapIso (cellPlaceIso (n := n) ⦋1⦌ ⦋1⦌).op).inv_hom_id
  exact (mem_range_homSpaceMap (isComponentInclusion_homSpaceMap hφ x y) c c' _ s).2
    ((mem_range_homSpaceMap hφ x y (placeIndex n (op ⦋1⦌)) (arrowVertex s)).2 hz)

omit s in
/-- Let `Good` hold of every image, and let a good cell lie in the part once both its sides do.
If the image of an arrow between arrows of the part, being good, yields good arrows back with `P`
and with `P'`, then arrows of the part have `P` and `P'`. -/
theorem exists_of_good_twoUnder (Good : (X.obj (op (cellIndex n ⦋1⦌ ⦋1⦌))) _⦋0⦌ → Prop)
    (hgood : ∀ w, Good ((φ.app (op (cellIndex n ⦋1⦌ ⦋1⦌))).app (op ⦋0⦌) w))
    (hrange : ∀ w, Good w → (∀ l : Fin 2,
      (((X.cells 1).obj (op ⦋1⦌)).map (SimplexCategory.δ l).op).app (op ⦋0⦌) w ∈
        Set.range ((((Bridge.cellsMap 1 φ).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))) →
      w ∈ Set.range ((φ.app (op (cellIndex n ⦋1⦌ ⦋1⦌))).app (op ⦋0⦌)))
    (d : ((X'.homSpace x y).homSpace c c').Obj)
    (P P' : TwoBetween (objMap (homSpaceMap φ x y) c') (objMap (homSpaceMap φ x y) c) → Prop)
    (h : Good (twoUnder (objMap (homSpaceMap (homSpaceMap φ x y) c c') d)) →
      (∃ s, Good (twoUnder s) ∧ P s) ∧ ∃ s, Good (twoUnder s) ∧ P' s) :
    (∃ d', P (objMap (homSpaceMap (homSpaceMap φ x y) c' c) d')) ∧
      ∃ d', P' (objMap (homSpaceMap (homSpaceMap φ x y) c' c) d') := by
  have key : ∀ Q : TwoBetween (objMap (homSpaceMap φ x y) c') (objMap (homSpaceMap φ x y) c) → Prop,
      (∃ s, Good (twoUnder s) ∧ Q s) →
        ∃ d', Q (objMap (homSpaceMap (homSpaceMap φ x y) c' c) d') := fun Q hQ => by
    obtain ⟨s, hs, hQs⟩ := hQ
    obtain ⟨d', rfl⟩ := exists_eq_of_arrowCell_mem_range hφ s (hrange _ hs fun l => by
      rw [SimplexCategory.eq_const_of_zero (SimplexCategory.δ l)]
      exact face_arrowCell_mem_range hφ s _)
    exact ⟨d', hQs⟩
  have hd := h (cast (congrArg Good (arrowCell_homSpaceMap φ d).symm) (hgood (twoUnder d)))
  exact ⟨key P hd.1, key P' hd.2⟩

end ArrowCell

/-- Spaces of arrows between connected pairs of objects have adjoints together. -/
theorem admitsAdjointCells_homSpace_of_π₀_eq {n j : ℕ} {X : NUpleSimplicialSpace.{v} (n + 1)}
    (hX : IsNFoldSegal X) {x y x' y' : X.Obj} (hx : SSet.π₀.mk x' = SSet.π₀.mk x)
    (hy : SSet.π₀.mk y' = SSet.π₀.mk y) (h : AdmitsAdjointCells ((X.homSpace x' y').cells j)) :
    AdmitsAdjointCells ((X.homSpace x y).cells j) := by
  intro c
  let k := (cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌)
  have kX : ∀ M, SSet.KanComplex (X.obj M) := fun M => hX.1.kanComplex_obj 0 M.unop
  have hdeg : ∀ k, IsWeakEquivalence (X.map (toZero ((consFunctor n).obj (⦋0⦌, k))).op) :=
    fun k => CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular (i := (0 : Fin (n + 1)))
      (hX.2 0) _ (fun m hm => absurd hm (Fin.not_lt_zero m)) rfl rfl
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj (op k)) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj (op k)) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj (op k)) ((X.curry _⦋0⦌).obj (op k))
  have point : ∀ w : X.Obj, ∀ e : (Δ[0] : SSet.{v}) _⦋0⦌,
      ((X.objPoint w).app (op k)).app (op ⦋0⦌) e =
        (X.map (toZero ((consFunctor n).obj (⦋0⦌, k))).op).app (op ⦋0⦌) w := fun w e =>
    const_app_vertex _ e
  have moved : ∀ {w w' : X.Obj}, SSet.π₀.mk w' = SSet.π₀.mk w →
      ∀ e e' : (Δ[0] : SSet.{v}) _⦋0⦌,
        SSet.π₀.mk (((X.objPoint w).app (op k)).app (op ⦋0⦌) e) =
          SSet.π₀.mk (((X.objPoint w').app (op k)).app (op ⦋0⦌) e') := fun h e e' => by
    rw [point, point]
    exact π₀_mk_app_eq _ h.symm
  have he := hoPullback.π₀_mk_app_fst_eq
    ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op k))
    ((lift (X.objPoint x) (X.objPoint y)).app (op k)) c
  obtain ⟨z, hz⟩ := exists_hoPullback_point
    ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op k))
    ((lift (X.objPoint x') (X.objPoint y')).app (op k))
    (a := ((homSpaceArrow X x y).app (op k)).app (op ⦋0⦌) c)
    (b := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v})))
    (he.trans (π₀_mk_prod_eq (A := (X.curry _⦋0⦌).obj (op k)) (B := (X.curry _⦋0⦌).obj (op k))
      (moved hx _ _) (moved hy _ _)))
  obtain ⟨W, u, u', kW, -, hu', e⟩ := FFT.exists_cospan_of_lifts kX hdeg (K := op k) z c
    (congrArg SSet.π₀.mk hz)
  exact HasAdjointCells.of_map (Bridge.cellsMap j u') (fun _ _ => kanComplex_homSpace_obj kX x y _)
    (fun _ _ => kW _) (fun _ _ => hu' _)
    (((h z).map (Bridge.cellsMap j u)).congr e)

/-- The image of the pinned edge of an arrow along a composite. -/
theorem mapPoint_edge_pinnedArrow_comp {n : ℕ} {V W Z : NUpleSimplicialSpace.{v} (n + 2)}
    (hZ : IsCompleteNFoldSegal Z) (hV : IsNUpleSegal V) (i : V ⟶ W) (r : W ⟶ Z) {x y : V.Obj}
    (d : (V.homSpace x y).Obj) :
    mapPoint (pinnedMap (Bridge.cellsMap 1 (i ≫ r))) (pinnedArrow hV d).edge =
      ((markedHom hZ _ _).obj (hoCat.mk (objMap (homSpaceMap r (objMap i x) (objMap i y))
        (objMap (homSpaceMap i x y) d)))).edge := by
  refine (mapPoint_edge_pinnedArrow hZ hV (i ≫ r) d).trans ?_
  rw [homSpaceMap_comp]
  rfl

section Three

variable {V W Z : NUpleSimplicialSpace.{v} 3} {i : V ⟶ W} {r : W ⟶ Z}
  (hi : ∀ K, IsComponentInclusion (i.app K)) (hr : BijectiveOnCells (Bridge.cellsMap 1 r))
  (hV : IsNFoldSegal V) (hW : IsNUpleSegal W) (hZ : IsCompleteNFoldSegal Z)
  (hmem : ∀ c : SSet.π₀ (((W.cells 1).obj (op ⦋1⦌)).obj (op ⦋1⦌)),
    (∀ l : Fin 2, ∃ s : levelPoint (V.cells 1) 1,
      SSet.mapπ₀ (((W.cells 1).obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ l).op) c =
        SSet.π₀.mk (mapPoint (Bridge.cellsMap 1 i) s)) →
    FFT.HasAdjointCellLift
      (SSet.mapπ₀ (((Bridge.cellsMap 1 r).app (op ⦋1⦌)).app (op ⦋1⦌)) c) →
    c ∈ Set.range (SSet.mapπ₀ (((Bridge.cellsMap 1 i).app (op ⦋1⦌)).app (op ⦋1⦌))))

include hi hr hV hW hmem

/-- An adjunction below whose unit and counit have adjointable lifts lifts to a part which holds
the cells with sides in it whose images have adjointable lifts. -/
theorem nonempty_adjunction_pinnedArrow_of_isGoodPair {c c' : V.Obj} (u : (V.homSpace c c').Obj)
    (w : (V.homSpace c' c).Obj)
    (h : FFT.IsGoodPair hZ
      (hoCat.homMk (objMap (homSpaceMap r _ _) (objMap (homSpaceMap i c c') u)))
      (hoCat.homMk (objMap (homSpaceMap r _ _) (objMap (homSpaceMap i c' c) w)))) :
    Nonempty (pinnedArrow (n := 1) hV.1 u ⊣ pinnedArrow (n := 1) hV.1 w) := by
  have hinj : InjectiveOnCells (Bridge.cellsMap 1 (i ≫ r)) := injectiveOnCells_cellsMap_comp
    (injectiveOnCells_of_componentInclusion (fun _ _ => hi _) (isSegalSpace_oneCells_row hW))
    hr.injectiveOnCells
  have := hinj.faithful (hr' := isSegalSpace_oneCells_row hV.1)
    (hc' := isSegalSpace_oneCells_column hV.1) (hr := isSegalSpace_oneCells_row hZ.1.1)
    (hc := isSegalSpace_oneCells_column hZ.1.1)
  let G := (pinnedMarkMap (Bridge.cellsMap 1 (i ≫ r)) (isSegalSpace_oneCells_row hV.1)
    (isSegalSpace_oneCells_column hV.1) (isSegalSpace_oneCells_row hZ.1.1)
    (isSegalSpace_oneCells_column hZ.1.1)).pseudofunctor
  have hc := FFT.isCompleteSegalSpace_oneCells_one hZ
  obtain ⟨adj, hη, hε⟩ := h.exists_adjunction
  obtain ⟨adj', eη, eε⟩ := FFT.exists_adjunction_of_π₀_eq (isSegalSpace_oneCells_row hZ.1.1)
    (isSegalSpace_oneCells_column hZ.1.1) hc (f' := G.map (pinnedArrow (n := 1) hV.1 u))
    (g' := G.map (pinnedArrow (n := 1) hV.1 w)) adj
    (congrArg SSet.π₀.mk (mapPoint_edge_pinnedArrow_comp (n := 1) hZ hV.1 i r u).symm)
    (congrArg SSet.π₀.mk (mapPoint_edge_pinnedArrow_comp (n := 1) hZ hV.1 i r w).symm)
  refine (liftsAdjunction_of_componentInclusion_comp (cellsMap_comp i r).symm (fun _ _ => hi _) hr
    adj' (fun d hd hs₀ hs₁ => hmem d (Fin.forall_fin_two.2 ⟨⟨_, hs₀⟩, ⟨_, hs₁⟩⟩) (hd ▸ ?_))
    (fun d hd hs₀ hs₁ => hmem d (Fin.forall_fin_two.2 ⟨⟨_, hs₀⟩, ⟨_, hs₁⟩⟩) (hd ▸ ?_))
    ).nonempty_adjunction G
  · have e := FFT.underlyingCell_conj (hr := isSegalSpace_oneCells_row hZ.1.1)
      (hc := isSegalSpace_oneCells_column hZ.1.1) hc (G.mapId _) adj'.unit
      (G.mapComp (pinnedArrow (n := 1) hV.1 u) (pinnedArrow (n := 1) hV.1 w)).symm
    exact (e.trans eη).symm ▸ hη
  · have e := FFT.underlyingCell_conj (hr := isSegalSpace_oneCells_row hZ.1.1)
      (hc := isSegalSpace_oneCells_column hZ.1.1) hc
      (G.mapComp (pinnedArrow (n := 1) hV.1 w) (pinnedArrow (n := 1) hV.1 u)) adj'.counit
      (G.mapId _).symm
    exact (e.trans eε).symm ▸ hε

/-- The 1-cells of such a part have adjoints as soon as all images of arrows are in good pairs on
both sides with images. -/
theorem admitsAdjointCells_of_isGoodPair (h : ∀ (c c' : V.Obj) (d : (V.homSpace c c').Obj),
      (∃ d' : (V.homSpace c' c).Obj, FFT.IsGoodPair hZ
        (hoCat.homMk (objMap (homSpaceMap r _ _) (objMap (homSpaceMap i c c') d)))
        (hoCat.homMk (objMap (homSpaceMap r _ _) (objMap (homSpaceMap i c' c) d')))) ∧
      ∃ d' : (V.homSpace c' c).Obj, FFT.IsGoodPair hZ
        (hoCat.homMk (objMap (homSpaceMap r _ _) (objMap (homSpaceMap i c' c) d')))
        (hoCat.homMk (objMap (homSpaceMap r _ _) (objMap (homSpaceMap i c c') d)))) :
    AdmitsAdjointCells (V.cells 1) := by
  intro w
  obtain ⟨c, c', d, hd⟩ := exists_pinHom_edge (n := 1) hV w
  obtain ⟨⟨d₁, h₁⟩, ⟨d₂, h₂⟩⟩ := h c c' d
  exact hasAdjointCells_pinnedι_of_adjunctions (hrows := isSegalSpace_oneCells_row hV.1)
    (hcols := isSegalSpace_oneCells_column hV.1) (f := pinnedArrow (n := 1) hV.1 d) hd
    ⟨_, nonempty_adjunction_pinnedArrow_of_isGoodPair hi hr hV hW hZ hmem d d₁ h₁⟩
    ⟨_, nonempty_adjunction_pinnedArrow_of_isGoodPair hi hr hV hW hZ hmem d₂ d h₂⟩

/-- The same criterion, with the images read in spaces equal to the three spaces, as for a space
of dimension `3` given in dimension `2 + 1`. -/
theorem admitsAdjointCells_of_isGoodPair_of_eq {V' W' Z' : NUpleSimplicialSpace.{v} (2 + 1)}
    {i' : V' ⟶ W'} {r' : W' ⟶ Z'} (eV : V = V') (eW : W = W') (eZ : Z = Z')
    (ei : HEq i' i) (er : HEq r' r) (hZ' : IsCompleteNFoldSegal Z')
    (h : ∀ (c c' : V'.Obj) (d : (V'.homSpace c c').Obj),
      (∃ d' : (V'.homSpace c' c).Obj, FFT.IsGoodPair hZ'
        (hoCat.homMk (objMap (homSpaceMap r' _ _) (objMap (homSpaceMap i' c c') d)))
        (hoCat.homMk (objMap (homSpaceMap r' _ _) (objMap (homSpaceMap i' c' c) d')))) ∧
      ∃ d' : (V'.homSpace c' c).Obj, FFT.IsGoodPair hZ'
        (hoCat.homMk (objMap (homSpaceMap r' _ _) (objMap (homSpaceMap i' c' c) d')))
        (hoCat.homMk (objMap (homSpaceMap r' _ _) (objMap (homSpaceMap i' c c') d)))) :
    AdmitsAdjointCells (V.cells 1) := by
  subst eV eW eZ
  obtain rfl := eq_of_heq ei
  obtain rfl := eq_of_heq er
  exact admitsAdjointCells_of_isGoodPair hi hr hV hW hZ' hmem h

end Three

/-- The cell of the image of a point of a space of arrows is the image of its cell. -/
theorem homSpaceArrow_app_homSpaceMap {n : ℕ} {X X' : NUpleSimplicialSpace.{v} (n + 1)}
    (φ : X' ⟶ X) {x y : X'.Obj} (K : Fin n → SimplexCategory)
    (z : ((X'.homSpace x y).obj (op K)) _⦋0⦌) :
    ((homSpaceArrow X _ _).app (op K)).app (op ⦋0⦌)
        (((homSpaceMap φ x y).app (op K)).app (op ⦋0⦌) z) =
      (φ.app (op ((consFunctor n).obj (⦋1⦌, K)))).app (op ⦋0⦌)
        (((homSpaceArrow X' x y).app (op K)).app (op ⦋0⦌) z) :=
  congrArg (fun k => k.app (op ⦋0⦌) z) (homSpaceMap_app_comp_fst φ x y (op K))

variable {X X' X₀ : NUpleSimplicialSpace.{v} 4} {φ : X' ⟶ X} {ρ : X ⟶ X₀}
  (hφ : ∀ K, IsComponentInclusion (φ.app K))
  (hmem : ∀ z : (X.obj (op threeShape)) _⦋0⦌,
    (∀ i, (X.map (threeEnd i).op).app (op ⦋0⦌) z ∈
      Set.range ((φ.app (op flatShape)).app (op ⦋0⦌))) →
    HasAdjointLift X₀ ((ρ.app (op threeShape)).app (op ⦋0⦌) z) →
    z ∈ Set.range ((φ.app (op threeShape)).app (op ⦋0⦌)))
  (x y : X'.Obj)

include hφ hmem

/-- A cell of a space of arrows with sides in the part whose image has an adjointable lift is in
the part. -/
theorem mem_range_homSpaceMap_of_hasAdjointCellLift
    (c : SSet.π₀ ((((X.homSpace (objMap φ x) (objMap φ y)).cells 1).obj (op ⦋1⦌)).obj (op ⦋1⦌)))
    (hside : ∀ i : Fin 2, ∃ s : levelPoint ((X'.homSpace x y).cells 1) 1,
      SSet.mapπ₀ ((((X.homSpace (objMap φ x) (objMap φ y)).cells 1).obj (op ⦋1⦌)).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) c =
        SSet.π₀.mk (mapPoint (Bridge.cellsMap 1 (homSpaceMap φ x y)) s))
    (h : FFT.HasAdjointCellLift (SSet.mapπ₀
      (((Bridge.cellsMap 1 (homSpaceMap ρ (objMap φ x) (objMap φ y))).app (op ⦋1⦌)).app
        (op ⦋1⦌)) c)) :
    c ∈ Set.range (SSet.mapπ₀
      (((Bridge.cellsMap 1 (homSpaceMap φ x y)).app (op ⦋1⦌)).app (op ⦋1⦌))) := by
  let H := X.homSpace (objMap φ x) (objMap φ y)
  let i := homSpaceMap φ x y
  let r := homSpaceMap ρ (objMap φ x) (objMap φ y)
  obtain ⟨t, rfl⟩ := c.mk_surjective
  let t₀ : (H.obj (op ((cellIndexFunctor 1 3).obj (⦋1⦌, ⦋1⦌)))) _⦋0⦌ := t
  let t' := (FFT.arrowLevel H).app (op ⦋0⦌) t₀
  let z := ((homSpaceArrow X _ _).app (op arrowShape)).app (op ⦋0⦌) t'
  have hz : z ∈ Set.range ((φ.app (op threeShape)).app (op ⦋0⦌)) := by
    refine hmem z (fun e => ?_) ?_
    · let f : (consFunctor 2).obj (⦋1⦌, (cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌)) ⟶ arrowShape :=
        (consFunctor 2).map ((𝟙 ⦋1⦌, (cellIndexFunctor 1 2).map
          ((SimplexCategory.const ⦋0⦌ ⦋1⦌ e, 𝟙 ⦋0⦌) :
            ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))) :
          ((⦋1⦌, _) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋1⦌, _))
      let m : (cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌) ⟶ (cellIndexFunctor 1 3).obj (⦋1⦌, ⦋1⦌) :=
        (cellIndexFunctor 1 3).map (Prod.mkHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ e))
      let l : (consFunctor 2).obj (⦋1⦌, (cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌)) ⟶
          (cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌) :=
        fun j => eqToHom (by fin_cases j <;> rfl)
      have hl : f ≫ FFT.arrowShapeIso.hom = l ≫ m := funext fun j => by fin_cases j <;> rfl
      obtain ⟨s, hs⟩ := hside e
      rw [SSet.mapπ₀_mk] at hs
      have hm : (H.map m.op).app (op ⦋0⦌) t₀ ∈ Set.range ((i.app _).app (op ⦋0⦌)) :=
        ((isComponentInclusion_homSpaceMap hφ x y _).mem_range_of_π₀_eq hs).2 ⟨s, rfl⟩
      have hf : (H.map f.op).app (op ⦋0⦌) t' ∈ Set.range ((i.app _).app (op ⦋0⦌)) := by
        have e' : (H.map f.op).app (op ⦋0⦌) t' =
            (H.map l.op).app (op ⦋0⦌) ((H.map m.op).app (op ⦋0⦌) t₀) :=
          (map_map_point H f _ t₀).trans ((congrArg
            (fun u => (H.map (Quiver.Hom.op u)).app (op ⦋0⦌) t₀) hl).trans
              (map_map_point H l m t₀).symm)
        exact e'.symm ▸ map_mem_range i l.op hm
      have := (mem_range_homSpaceMap hφ x y _ _).1 hf
      exact (FFT.homSpaceArrow_app_map (n := 3) (X := X) f t') ▸ this
    · obtain ⟨w, hw, hadj⟩ := h
      have e : ((homSpaceArrow X₀ _ _).app (op arrowShape)).app (op ⦋0⦌)
          ((r.app (op arrowShape)).app (op ⦋0⦌) t') =
          (ρ.app (op threeShape)).app (op ⦋0⦌) z :=
        homSpaceArrow_app_homSpaceMap ρ arrowShape t'
      rw [← e]
      refine ⟨_, _, _, rfl, hadj.congr (hw.trans ?_)⟩
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
      exact congrArg SSet.π₀.mk
        (congrArg (fun k => k.app (op ⦋0⦌) t) (r.naturality FFT.arrowShapeIso.hom.op)).symm
  have ht' := map_mem_range i FFT.arrowShapeIso.inv.op
    ((mem_range_homSpaceMap hφ x y (op arrowShape) t').2 hz)
  obtain ⟨a, ha⟩ := ht'
  have e : (H.map FFT.arrowShapeIso.inv.op).app (op ⦋0⦌) t' = t₀ :=
    ((map_map_point H _ _ t₀).trans ((congrArg
      (fun u => (H.map (Quiver.Hom.op u)).app (op ⦋0⦌) t₀) FFT.arrowShapeIso.inv_hom_id).trans
        (congrArg (fun k => k.app (op ⦋0⦌) t₀) (H.map_id _))))
  replace ha := ha.trans e
  exact ⟨SSet.π₀.mk a, (SSet.mapπ₀_mk _ a).trans (congrArg SSet.π₀.mk ha)⟩

variable (hX' : IsNFoldSegal X') (hX : IsNFoldSegal X) (hX₀ : IsCompleteNFoldSegal X₀)
  (hρ : ∀ x y M, IsWeakEquivalence ((homSpaceMap ρ x y).app M))

include hX' hX hX₀ hρ

omit hφ hmem hX' hX hρ in
/-- The images of two arrows between arrows are a good pair. -/
abbrev IsGoodImagePair (ρ : X ⟶ X₀) {a b : X.Obj} {c c' : ArrowsBetween a b} (s : TwoBetween c c')
    (s' : TwoBetween c' c) : Prop :=
  FFT.IsGoodPair (isCompleteNFoldSegal_homSpace hX₀ _ _)
    (hoCat.homMk (objMap (homSpaceMap (n := 2) (homSpaceMap (n := 2 + 1) ρ a b) c c') s))
    (hoCat.homMk (objMap (homSpaceMap (n := 2) (homSpaceMap (n := 2 + 1) ρ a b) c' c) s'))

/-- **Adjoints from good pairs below.** The arrows between arrows of a space of arrows of the
part have adjoints when their images are in good pairs on both sides with images. -/
theorem admitsAdjointCells_homSpace_of_goodPairs
    (h : ∀ (c c' : ArrowsBetween (n := 2) x y) (d : TwoBetween c c'),
      (∃ d' : TwoBetween c' c, IsGoodImagePair hX₀ ρ
        (objMap (homSpaceMap (n := 2) (homSpaceMap (n := 2 + 1) φ x y) c c') d)
        (objMap (homSpaceMap (n := 2) (homSpaceMap (n := 2 + 1) φ x y) c' c) d')) ∧
      ∃ d' : TwoBetween c' c, IsGoodImagePair hX₀ ρ
        (objMap (homSpaceMap (n := 2) (homSpaceMap (n := 2 + 1) φ x y) c' c) d')
        (objMap (homSpaceMap (n := 2) (homSpaceMap (n := 2 + 1) φ x y) c c') d)) :
    AdmitsAdjointCells ((X'.homSpace x y).cells 1) := by
  have hH₀ := isCompleteNFoldSegal_homSpace hX₀ (objMap ρ (objMap φ x)) (objMap ρ (objMap φ y))
  have hH := (hX.homSpace (objMap φ x) (objMap φ y)).1
  refine admitsAdjointCells_of_isGoodPair_of_eq (isComponentInclusion_homSpaceMap hφ x y)
    (bijectiveOnCells_of_isWeakEquivalence
      (ψ := Bridge.cellsMap 1 (homSpaceMap ρ (objMap φ x) (objMap φ y)))
      (isSegalSpace_oneCells_row hH₀.1.1) (isSegalSpace_oneCells_row hH) (fun _ _ => hρ _ _ _))
    (hX'.homSpace x y) hH (mem_range_homSpaceMap_of_hasAdjointCellLift hφ hmem x y)
    (V' := homSpace (n := 2 + 1) (X := X') x y)
    (W' := homSpace (n := 2 + 1) (X := X) (objMap φ x) (objMap φ y))
    (Z' := homSpace (n := 2 + 1) (X := X₀) (objMap ρ (objMap φ x)) (objMap ρ (objMap φ y)))
    (i' := homSpaceMap (n := 2 + 1) φ x y)
    (r' := homSpaceMap (n := 2 + 1) ρ (objMap φ x) (objMap φ y))
    rfl rfl rfl HEq.rfl HEq.rfl (isCompleteNFoldSegal_homSpace hX₀ _ _) ?_
  exact h

/-- **Adjoints from good cells.** Let the arrows between arrows of the part lie over good cells,
and let the good cells with sides in the part be in it. If a good cell between two given objects
is in good pairs on both sides with good cells, the arrows between arrows of the part over these
objects have adjoints. -/
theorem admitsAdjointCells_homSpace_of_goodCells {a b : X.Obj} (ha : objMap φ x = a)
    (hb : objMap φ y = b) (Good : (X.obj (op (cellIndex 2 ⦋1⦌ ⦋1⦌))) _⦋0⦌ → Prop)
    (hgood : ∀ w, Good ((φ.app (op (cellIndex 2 ⦋1⦌ ⦋1⦌))).app (op ⦋0⦌) w))
    (hrange : ∀ w, Good w → (∀ l : Fin 2,
      (((X.cells 1).obj (op ⦋1⦌)).map (SimplexCategory.δ l).op).app (op ⦋0⦌) w ∈
        Set.range ((((Bridge.cellsMap 1 φ).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))) →
      w ∈ Set.range ((φ.app (op (cellIndex 2 ⦋1⦌ ⦋1⦌))).app (op ⦋0⦌)))
    (hpairs : ∀ {c c' : ArrowsBetween a b} (s : TwoBetween c c'), Good (twoUnder s) →
      (∃ s' : TwoBetween c' c, Good (twoUnder s') ∧ IsGoodImagePair hX₀ ρ s s') ∧
      ∃ s' : TwoBetween c' c, Good (twoUnder s') ∧ IsGoodImagePair hX₀ ρ s' s) :
    AdmitsAdjointCells ((X'.homSpace x y).cells 1) := by
  subst ha hb
  refine admitsAdjointCells_homSpace_of_goodPairs hφ hmem x y hX' hX hX₀ hρ fun c c' d => ?_
  exact exists_of_good_twoUnder (n := 2) hφ Good hgood hrange d _ _
    (hpairs (c := objMap (homSpaceMap (n := 2 + 1) φ x y) c)
      (c' := objMap (homSpaceMap (n := 2 + 1) φ x y) c') _)

end BraidedDualizability.FramedPart

end
