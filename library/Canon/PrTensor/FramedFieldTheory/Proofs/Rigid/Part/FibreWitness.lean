/-
The marked rows of the points over pins with marks at the new objects.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.FibreMarks
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkValue
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedFaces
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PinnedAlong
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.Predicates
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.WitnessLaws

/-!
# The witness marking of the marked homotopy fibre product

Let `θ` read pins with labels in the space of points as cells of the pointed space, with these
pins and new objects. The points of the homotopy fibre product of `θ` and of the projection of
the marked space are marked by the labels, map to the pinned cells, and carry naturally marked
rows over their images: the markings of their second points moved along their paths.

## Main definitions and results

* `BraidedDualizability.RigidField.fibreRow`: the marked rows.
* `BraidedDualizability.RigidField.isWitnessMarking_fibre`, `markOf_fibrePinned`
* `BraidedDualizability.RigidField.IsWitnessMarking.precomp`: restriction along maps over marks.
* `BraidedDualizability.RigidField.exists_edge_fibreRow`: rows along an edge.
* `BraidedDualizability.RigidField.exists_underCell_fibre`: the marked cell of a 2-morphism.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismProgram.Noncompact

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {J : Type*} [Category J] {A : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {Q : J ⥤ SSet.{u}} {g : Q ⟶ A ⋙ objectSpace (n + 1)} {j : J} {a : ℕ}

/-- At level `(a, 0)` the face at the one vertex, relabelled as a cell, is the cell. -/
theorem map_rowIndexHom_markFace
    (z : (((repointed A g).obj j).obj (op (cellIndex n ⦋a⦌ ⦋0⦌))) _⦋0⦌) :
    (((repointed A g).obj j).map (rowIndexHom n ⦋a⦌).op).app (op ⦋0⦌)
      ((((repointed A g).obj j).map (markFace (cellIndex n ⦋a⦌ ⦋0⦌) (0 : Fin 1)).op).app (op ⦋0⦌)
        z) = z := by
  have e : rowIndexHom n ⦋a⦌ ≫ markFace (cellIndex n ⦋a⦌ ⦋0⦌) (0 : Fin 1) = 𝟙 _ :=
    (rowIndexHom_comp_markFace a 0 (0 : Fin 1)).trans ((congrArg (cellIndexMap n (𝟙 ⦋a⦌))
      (SimplexCategory.const_eq_id)).trans ((cellIndexFunctor 1 (n + 2)).map_id (⦋a⦌, ⦋0⦌)))
  refine (restrict_face ((repointed A g).obj j) _ _ _ e (𝟙 _) z).trans ?_
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

end BraidedDualizability.FramedPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k}

section Precomp

variable {hA : IsSymmetricMonoidal A} {W W' : SimplicialObject (SimplicialObject SSet.{u + 1})}
  {σ : W _⦋0⦌ ⟶ discreteSpace (((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌)}
  {σ' : W' _⦋0⦌ ⟶ discreteSpace (((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌)}
  {Φ : W ⟶ pinned ((A.obj (1 : ℕ)).cells 1)}
  {mark : ∀ a : ℕ, levelPoint W a → markedRow P hP R hA a}

/-- A witness marking restricts along a map over the marks. -/
theorem IsWitnessMarking.precomp (H : IsWitnessMarking hA σ Φ mark) (incl : W' ⟶ W)
    (hσ : ∀ x : levelPoint W' 0, markOf σ (mapPoint incl x) = markOf σ' x) :
    IsWitnessMarking hA σ' (incl ≫ Φ) fun a w => mark a (mapPoint incl w) where
  pin w := H.pin (mapPoint incl w)
  obj w v := (H.obj (mapPoint incl w) v).trans
    ((congrArg (markOf σ) (levelMap_mapPoint incl _ w)).trans (hσ _))
  natural θ w := (congrArg (mark _) (levelMap_mapPoint incl θ w)).symm.trans
    (H.natural θ (mapPoint incl w))

end Precomp

variable (P hP R) in
/-- The projection of the marked space on 1- and 2-cells at `⟨1⟩`. -/
abbrev markedCellsMap (hA : IsSymmetricMonoidal A) :=
  Bridge.cellsMap 1 ((markedPartι (repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R)))
    (markingsProj (readingMarks (τ := pointSpaceι P hP R) fun m => (hA.1 m).1))).app (1 : ℕ))

variable (hA : IsSymmetricMonoidal A)
  (θ : labelledPins (endMark P hP R) ⟶
    ((repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R))).obj (1 : ℕ)).cells 1)

/-- The points over the pins: a labelled pin, a marked cell and a path between their cells. -/
abbrev pinFibre : SimplicialObject (SimplicialObject SSet.{u + 1}) :=
  markedFibre (B := repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R))) θ
    (markingsProj (readingMarks (τ := pointSpaceι P hP R) fun m => (hA.1 m).1))

/-- The pin of a point over the pins. -/
abbrev pinFibrePin : pinFibre hA θ ⟶ labelledPins (endMark P hP R) :=
  hoPullbackRows.fst θ (markedCellsMap P hP R hA)

/-- The map to the pinned cells. -/
abbrev fibrePinned : pinFibre hA θ ⟶ pinned ((A.obj (1 : ℕ)).cells 1) :=
  pinFibrePin hA θ ≫ labelsToMarks (endMark P hP R)

/-- The marks of the points over the pins: the labels. -/
abbrev pinFibreMark :
    (pinFibre hA θ) _⦋0⦌ ⟶ discreteSpace (((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌) :=
  fibreMark (labelMark (endMark P hP R)) θ (markedCellsMap P hP R hA)

/-- The marked row of a point over the pins. -/
def fibreRow (a : ℕ) (w : levelPoint (pinFibre hA θ) a) : markedRow P hP R hA a :=
  fibreVertexMark (isCovering_pointedMarks P hP R hA) w 0

/-- The marked row lies over the cell of the pin. -/
theorem rowCell_fibreRow {a : ℕ} (w : levelPoint (pinFibre hA θ) a) :
    rowCell (fibreRow hA θ a w).1 = mapPoint θ (mapPoint (pinFibrePin hA θ) w) := by
  refine (congrArg _ (app_fibreVertexMark (isCovering_pointedMarks P hP R hA) w 0)).trans ?_
  exact map_rowIndexHom_markFace (A := A) (g := pointingTarget (pointSpaceι P hP R)) _

/-- The marks go to the ends. -/
theorem markOf_fibrePinned (x : levelPoint (pinFibre hA θ) 0) :
    markOf (pinnedMark _) (mapPoint (fibrePinned hA θ) x) =
      endMark P hP R (markOf (pinFibreMark hA θ) x) :=
  (labelsMarkMap (endMark P hP R) (FramedPart.cellsRows (fun m => (hA.1 m).1) _)
    (FramedPart.cellsColumns (fun m => (hA.1 m).1) _)).markOf_mapPoint
      (mapPoint (pinFibrePin hA θ) x)

/-- The mark at a vertex is the label there. -/
theorem markAt_pinFibre {a : ℕ} (w : levelPoint (pinFibre hA θ) a) (v : Fin (a + 1)) :
    markAt (pinFibreMark hA θ) w v = labelsOf (mapPoint (pinFibrePin hA θ) w) v :=
  (congrArg (markOf (labelMark (endMark P hP R)))
    (levelMap_mapPoint (pinFibrePin hA θ) _ w).symm).trans
    (congrFun (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌) (mapPoint (pinFibrePin hA θ) w))
      ((labelsLeg (endMark P hP R)).naturality (SimplexCategory.const ⦋0⦌ ⦋a⦌ v).op)) (0 : Fin 1))

/-- **Along an edge of points the marked rows are the ends of a marked edge.** -/
theorem exists_edge_fibreRow {a : ℕ}
    (g : (((pinFibre hA θ).obj (op ⦋a⦌)).obj (op ⦋0⦌)) _⦋1⦌) :
    ∃ s : ((markings (readingMarks (τ := pointSpaceι P hP R) fun m => (hA.1 m).1)).obj
        ((((1 : ℕ) : SegalGamma), op ⦋a⦌))) _⦋1⦌,
      ((markingsProj (readingMarks (τ := pointSpaceι P hP R) fun m => (hA.1 m).1)).app
          (((1 : ℕ) : SegalGamma), op ⦋a⦌)).app (op ⦋1⦌) s =
        (((repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R))).obj (1 : ℕ)).map
          (markFace (cellIndex 2 ⦋a⦌ ⦋0⦌) (0 : Fin 1)).op).app (op ⦋1⦌)
            (((θ.app (op ⦋a⦌)).app (op ⦋0⦌)).app (op ⦋1⦌)
              ((((pinFibrePin hA θ).app (op ⦋a⦌)).app (op ⦋0⦌)).app (op ⦋1⦌) g)) ∧
      ∀ i : Fin 2,
        ((markings (readingMarks (τ := pointSpaceι P hP R) fun m => (hA.1 m).1)).obj
          ((((1 : ℕ) : SegalGamma), op ⦋a⦌))).δ i s =
          fibreRow hA θ a ((((pinFibre hA θ).obj (op ⦋a⦌)).obj (op ⦋0⦌)).δ i g) :=
  exists_edge_fibreVertexMark (isCovering_pointedMarks P hP R hA) g 0

/-- A face in the second direction of a 2-morphism over the pins. -/
abbrev pinFibreFace {a b : ℕ} (w : (((pinFibre hA θ).obj (op ⦋a⦌)).obj (op ⦋b⦌)) _⦋0⦌)
    (v : Fin (b + 1)) : levelPoint (pinFibre hA θ) a :=
  (((pinFibre hA θ).obj (op ⦋a⦌)).map (SimplexCategory.const ⦋0⦌ ⦋b⦌ v).op).app (op ⦋0⦌) w

/-- The marked row of a face is the marking at its vertex. -/
theorem fibreRow_face {a b : ℕ} (w : (((pinFibre hA θ).obj (op ⦋a⦌)).obj (op ⦋b⦌)) _⦋0⦌)
    (v : Fin (b + 1)) :
    fibreRow hA θ a (pinFibreFace hA θ w v) =
      fibreVertexMark (isCovering_pointedMarks P hP R hA) w v :=
  fibreVertexMark_map_second (isCovering_pointedMarks P hP R hA)
    (SimplexCategory.const ⦋0⦌ ⦋b⦌ v) w (0 : Fin 1)

include hA in
/-- The levels of the pointed space at `⟨1⟩` are Kan complexes. -/
theorem kanComplex_pointedLevel (L : (Fin 4 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex
      (((repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R))).obj (1 : ℕ)).obj L) :=
  have := kanComplex_pointSpace P hP R hA (1 : ℕ)
  kanComplex_repointed (fun K => (hA.1 (1 : ℕ)).1.kanComplex_obj 0 K.unop) L

/-- A cell at `⟨1⟩` moved to an equal space, as between the marked space in dimension `2 + 2` and
in dimension `4`. -/
abbrev cellOfEq {X : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (2 + 2)}
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} (h : X = Y) {a b : ℕ}
    (y : ((X.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌) :
    ((Y.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌ :=
  h ▸ y

/-- Cells moved to an equal space have the components of the cells. -/
theorem π₀_mk_cellOfEq {X : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (2 + 2)}
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} (h : X = Y) {a b : ℕ}
    {y y' : ((X.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌}
    (e : SSet.π₀.mk y = SSet.π₀.mk y') :
    SSet.π₀.mk (cellOfEq h y) = SSet.π₀.mk (cellOfEq h y') := by
  subst h
  exact e

/-- Equal maps of equal spaces have equal values at cells. -/
theorem app_cellOfEq {X B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (2 + 2)}
    {Y C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} (h : X = Y) (hB : B = C)
    {f : X ⟶ B} {f' : Y ⟶ C} (hf : HEq f f') {a b : ℕ}
    (y : ((X.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌) :
    ((f'.app (1 : ℕ)).app (op (cellIndex 2 ⦋a⦌ ⦋b⦌))).app (op ⦋0⦌) (cellOfEq h y) =
      cellOfEq hB (((f.app (1 : ℕ)).app (op (cellIndex 2 ⦋a⦌ ⦋b⦌))).app (op ⦋0⦌) y) := by
  subst h hB
  cases hf
  rfl

/-- The marked cell of a point over the pins. -/
abbrev pinFibrePart {a b : ℕ} (w : (((pinFibre hA θ).obj (op ⦋a⦌)).obj (op ⦋b⦌)) _⦋0⦌) :
    (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌ :=
  by with_reducible exact cellOfEq (Y := markedSpace P hP R hA) rfl (fibrePart w)

/-- **A 2-morphism over the pins has a marked cell exactly over its pin**, in the component of its
marked cell, with the pointings of the rows of its faces. -/
theorem exists_underCell_fibre
    (w : (((pinFibre hA θ).obj (op ⦋1⦌)).obj (op ⦋1⦌)) _⦋0⦌) :
    ∃ c : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋1⦌))) _⦋0⦌,
      underCell P hP R hA (K := cellIndex 2 ⦋1⦌ ⦋1⦌) c =
        ((θ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
          ((((pinFibrePin hA θ).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) w) ∧
      SSet.π₀.mk c = SSet.π₀.mk (pinFibrePart hA θ w) ∧
      ∀ v : Fin 2,
        markClassAt P hP R hA (K := cellIndex 2 ⦋1⦌ ⦋1⦌) c v (0 : Fin 2) 1 (Fin.zero_le _) =
          HoPoint.arrow ((witnessChainMarking (fibreRow hA θ) (pinFibreFace hA θ w v)).pointing
            0 1 (Fin.zero_le _)) := by
  obtain ⟨c, h, h₀, hc⟩ := exists_cellMark_fibreVertexMark (isCovering_pointedMarks P hP R hA)
    (kanComplex_pointedLevel hA) w
  refine ⟨by with_reducible exact cellOfEq (Y := markedSpace P hP R hA) rfl c, ?_, ?_, fun v => ?_⟩
  · unfold underCell
    exact (app_cellOfEq (f' := markedSpaceι P hP R hA) rfl rfl HEq.rfl c).trans h
  · exact π₀_mk_cellOfEq rfl h₀
  · unfold markClassAt
    refine (congrArg
      (fun s => markArrow (x := ((((1 : ℕ) : SegalGamma), op ⦋1⦌), op ⦋0⦌)) (fun m => (hA.1 m).1) s
        FFT.pointVertexZero (0 : Fin 2) 1 (Fin.zero_le _))
      ((hc v).trans (fibreRow_face hA θ w v).symm)).trans ?_
    exact markArrow_eq_valueMarking (fun m => (hA.1 m).1) _ _ 0 1 _

variable (hpin : ∀ (a : ℕ) (y : levelPoint (labelledPins (endMark P hP R)) a),
    repointedPin (mapPoint θ y) = mapPoint (labelsToMarks (endMark P hP R)) y)
  (hobj : ∀ (a : ℕ) (y : levelPoint (labelledPins (endMark P hP R)) a) (v : Fin (a + 1)),
    repointedObject (mapPoint θ y) v = labelsOf y v)

include hpin hobj

/-- **The marked rows are a witness marking.** -/
theorem isWitnessMarking_fibre :
    IsWitnessMarking hA (pinFibreMark hA θ) (fibrePinned hA θ) (fibreRow hA θ) where
  pin w := (congrArg repointedPin (rowCell_fibreRow hA θ w)).trans (hpin _ _)
  obj w v := ((congrArg (fun z => repointedObject z v) (rowCell_fibreRow hA θ w)).trans
    (hobj _ _ v)).trans (markAt_pinFibre hA θ w v).symm
  natural φ w := fibreVertexMark_map_first (isCovering_pointedMarks P hP R hA) φ w 0

end BraidedDualizability.RigidField
