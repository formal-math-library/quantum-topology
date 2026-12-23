import Canon.TangleGeneral.DimensionOne.Proofs.Halves.LowerRowMotion
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.PinnedUpper
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ReadingOverTurns

/-!
# The two moving rows of a configuration read the fillers

The rows of a configuration of chirality `r` move to standard extrema: the lower one, `b = true`,
to the cap, the upper one to the centred maximum.  Their parts off these boxes move in the faces
of the halves, and with the boxes at the start they generate both rows locally.  So values on the
lower row and values on the upper one at the end with constant sides are fillers of the maximum,
and the reading there of the boundary of a birth is computed from their long faces at the end.

## Main definitions

* `TangleGeneral.DimensionOne.rowsGenerators`: the moving parts and the boxes at the start.
* `TangleGeneral.DimensionOne.rowsMotion`: the two moving rows in the shifted source.

## Main results

* `TangleGeneral.DimensionOne.const_outerReading_rowsLongEnd`: **the overlap agrees.**
* `TangleGeneral.DimensionOne.exists_upper_of_twoRows`: **the fillers and their reading.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
  HigherBord HigherTangle
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (lift)
open CobordismLow.Local (Face hullBoundary topFace embFace)
open CobordismGeneral.Generation (cubeIndex)
open TangleGeneral.Local (Sub Diagram IsLocal insertAt sigmaDiagram sigmaι sigmaDesc sigmaMap)
open TangleGeneral.Generation (IsAligned axisStart signedTurnsVal forgetSign)
open TangleGeneral.Values (Faces shape fillersAt)
open Canon (mapSpace IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.DimensionOne

section Sigma

variable {N : ℕ} {ι : Type} {X Y : ι → Diagram N}

/-- A disjoint union of monomorphisms is one. -/
theorem mono_sigmaMap (f : ∀ i, X i ⟶ Y i) [∀ i, Mono (f i)] : Mono (sigmaMap f) :=
  (NatTrans.mono_iff_mono_app _).2 fun K ↦ (NatTrans.mono_iff_mono_app _).2 fun L ↦
    (mono_iff_injective _).2 (by
      rintro ⟨i, z⟩ ⟨i', z'⟩ e
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 e
      exact congrArg (Sigma.mk i) (Local.injective_app_of_mono (f i) K L (eq_of_heq h)))

/-- A map out of a disjoint union on a summand. -/
theorem sigmaι_sigmaDesc {A : Diagram N} (f : ∀ i, X i ⟶ A) (i : ι) :
    sigmaι i ≫ sigmaDesc f = f i :=
  rfl

/-- A disjoint union of maps on a summand. -/
theorem sigmaι_sigmaMap (f : ∀ i, X i ⟶ Y i) (i : ι) :
    sigmaι i ≫ sigmaMap f = f i ≫ sigmaι i :=
  rfl

/-- Maps into the values of a disjoint union are families of maps. -/
theorem exists_lift_sigma {Z : Diagram N} {L : SSet.{0}} (f : ∀ i, L ⟶ mapSpace (X i) Z) :
    ∃ g : L ⟶ mapSpace (sigmaDiagram X) Z, ∀ i, g ≫ mapSpace.precomp (sigmaι i) Z = f i :=
  ⟨(mapSpace.cotensorEquiv L).symm (sigmaDesc fun i ↦ mapSpace.cotensorEquiv L (f i)),
    fun i ↦ (mapSpace.cotensorEquiv L).injective (by
      rw [Canon.mapSpace.cotensorEquiv_precomp, Equiv.apply_symm_apply]
      rfl)⟩

/-- They are determined by the summands. -/
theorem sigma_mapSpace_hom_ext {Z : Diagram N} {L : SSet.{0}}
    {g g' : L ⟶ mapSpace (sigmaDiagram X) Z}
    (h : ∀ i, g ≫ mapSpace.precomp (sigmaι i) Z = g' ≫ mapSpace.precomp (sigmaι i) Z) : g = g' :=
  (mapSpace.cotensorEquiv L).injective (Local.sigma_hom_ext fun i ↦ by
    rw [← Canon.mapSpace.cotensorEquiv_precomp, ← Canon.mapSpace.cotensorEquiv_precomp, h])

end Sigma

variable {j : ℕ} (r sgn : Bool)

/-- The two moving rows. -/
abbrev rowsShape (j : ℕ) : Diagram (j + 2) :=
  sigmaDiagram fun _ : Bool ↦ mapSpace.corep (op (rowIndex j)) ⋙ tensorRight (Δ[1] : SSet.{0})

variable (j) in
/-- **The two moving rows in the shifted source.** -/
abbrev rowsMotion : rowsShape j ⟶ halfSource (j + 1) ⋙ tensorRight (Δ[1] : SSet.{0}) :=
  sigmaDesc fun b ↦ rowMotion j (b == r) b sgn

variable {r} {w : Bool → ∀ i, Fin ((cubeIndex (j + 2) i).len + 1) ↪o Fin ((rowIndex j i).len + 1)}
  (hw : ∀ b, IsExtremumBox (b == r) (w b)) {s : Bool → Faces (rowIndex j)}
  (hs : ∀ b, s b ≤ hullBoundary 1 (rowIndex j))
  (hmeet : ∀ b G, embFace (q := cubeIndex (j + 2)) (w b) (Function.Embedding.refl (Fin 1)) G ∈
    s b ↔ G ∈ hullBoundary 1 (cubeIndex (j + 2)))

/-- A moving part with its box at the start. -/
abbrev rowPart (b : Bool) : Diagram (j + 2) :=
  pushout (extremumBoxBoundary (hmeet b) ≫ insertAt _ (edgeVertex 0)) (cellEdgeι (j + 1))

/-- It lies in its moving row. -/
abbrev rowPartι (b : Bool) :
    rowPart hmeet b ⟶ mapSpace.corep (op (rowIndex j)) ⋙ tensorRight (Δ[1] : SSet.{0}) :=
  pushout.desc (Functor.whiskerRight (shape (s b)).ι (tensorRight Δ[1]))
    (extremumBox (w b) ≫ insertAt _ (edgeVertex 0))
    (sides_cellAt_comm (extremumBoxBoundary_ι (hmeet b)) 0)

/-- **The moving parts and the boxes at the start.** -/
abbrev rowsGenerators : Diagram (j + 2) :=
  sigmaDiagram (rowPart hmeet)

/-- They lie in the moving rows. -/
abbrev rowsGeneratorsι : rowsGenerators hmeet ⟶ rowsShape j :=
  sigmaMap (rowPartι hmeet)

include hs in
/-- They generate the moving rows. -/
theorem isLocal_rowsGeneratorsι
    (hbox : ∀ b, embFace (q := cubeIndex (j + 2)) (w b) (Function.Embedding.refl (Fin 1))
      (topFace 1 _) ∈ hullBoundary 1 (rowIndex j))
    (hcover : ∀ b, ∀ G ∈ hullBoundary 1 (rowIndex j), G ∈ s b ∨
      G ≤ embFace (q := cubeIndex (j + 2)) (w b) (Function.Embedding.refl (Fin 1))
        (topFace 1 _)) :
    Mono (rowsGeneratorsι hmeet) ∧ IsLocal (rowsGeneratorsι hmeet) := by
  have : ∀ b, Mono (rowPartι hmeet b) := fun b ↦ by
    have := mono_extremumBox (w b)
    exact mono_sides_cellAt (extremumBoxBoundary_ι (hmeet b))
      (fun q hq ↦ mem_range_of_extremumBox_mem (hmeet b) q hq) 0
  exact ⟨mono_sigmaMap _, Local.isLocal_sigmaMap _ fun b ↦ isLocal_sides_cellAt _
    (isLocal_part_extremumBox (hs b) (hmeet b) (hbox b) (hcover b)) 0⟩

/-- A moving part off its box, in the faces of the halves. -/
abbrev rowSides (b : Bool) : (shape (s b)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    (lowerFaces (j + 1)).toDiagram :=
  partMotion (hw b) sgn (hs b) (hmeet b) b

/-- The box of an extremum at the start, among the faces with the minimum and the maximum. -/
abbrev boxAtStart (b : Bool) :
    topCell (j + 1) ⟶ pushout (lowerFacesBoundary (j + 1)) (cellEdgeι (j + 1)) :=
  if b then lowerMinimum (j + 1) ≫ pushout.inl _ _ else pushout.inr _ _

/-- The two are the centred extrema at the start. -/
theorem boxAtStart_desc (b : Bool) :
    boxAtStart (j := j) b ≫ pushout.desc (lowerFaces (j + 1)).ι
        (halfCell (j + 1) false ≫ shiftStart _) (shifted_comm (halfLowerBoundary_ι (j + 1))) =
      halfCell (j + 1) b ≫ shiftStart _ := by
  cases b
  · exact pushout.inr_desc _ _ _
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pushout.inl_desc _ _ _))

/-- **The parts and the boxes in the faces with both extrema.** -/
theorem exists_rowsToFaces :
    ∃ χ : rowsGenerators hmeet ⟶ pushout (lowerFacesBoundary (j + 1)) (cellEdgeι (j + 1)),
      χ ≫ pushout.desc (lowerFaces (j + 1)).ι (halfCell (j + 1) false ≫ shiftStart _)
          (shifted_comm (halfLowerBoundary_ι (j + 1))) =
        rowsGeneratorsι hmeet ≫ rowsMotion j r sgn ∧
      ∀ b, pushout.inl _ _ ≫ sigmaι (X := rowPart hmeet) b ≫ χ =
          rowSides sgn hw hs hmeet b ≫ pushout.inl _ _ ∧
        pushout.inr _ _ ≫ sigmaι (X := rowPart hmeet) b ≫ χ = boxAtStart b := by
  have := mono_halfLower_desc (j + 1)
  have := mono_shifted (halfLowerBoundary_ι (j + 1)) (V := halfFaces (j + 1))
    fun z hz ↦ ⟨⟨z, halfFaces_le_halfLower (j + 1) z hz⟩, rfl⟩
  have hd : ∀ b, (extremumBoxBoundary (hmeet b) ≫ insertAt _ (edgeVertex 0)) ≫
      rowSides sgn hw hs hmeet b ≫ pushout.inl _ _ = cellEdgeι (j + 1) ≫ boxAtStart b :=
    fun b ↦ by
    refine (cancel_mono (pushout.desc (lowerFaces (j + 1)).ι
      (halfCell (j + 1) false ≫ shiftStart _) (shifted_comm (halfLowerBoundary_ι (j + 1))))).1 ?_
    simp only [Category.assoc, pushout.inl_desc]
    rw [boxAtStart_desc, ← extremumBox_rowMotion_eq (hw b) sgn b, partMotion_ι,
      reassoc_of% Local.whiskerRight_insertAt, reassoc_of% extremumBoxBoundary_ι (hmeet b)]
    simp only [Category.assoc]
  let d := fun b ↦
    pushout.desc (rowSides sgn hw hs hmeet b ≫ pushout.inl _ _) (boxAtStart b) (hd b)
  refine ⟨sigmaDesc d, Local.sigma_hom_ext fun b ↦ pushout.hom_ext ?_ ?_, fun b ↦ ⟨?_, ?_⟩⟩
  · rw [reassoc_of% sigmaι_sigmaDesc d b, show sigmaι b ≫ rowsGeneratorsι hmeet ≫
        rowsMotion j r sgn = rowPartι hmeet b ≫ rowMotion j (b == r) b sgn from rfl]
    rw [pushout.inl_desc_assoc, pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc]
    rfl
  · rw [reassoc_of% sigmaι_sigmaDesc d b, show sigmaι b ≫ rowsGeneratorsι hmeet ≫
        rowsMotion j r sgn = rowPartι hmeet b ≫ rowMotion j (b == r) b sgn from rfl]
    rw [pushout.inr_desc_assoc, pushout.inr_desc_assoc, boxAtStart_desc, Category.assoc,
      extremumBox_rowMotion_eq (hw b) sgn b]
  · rw [sigmaι_sigmaDesc d b]
    exact pushout.inl_desc _ _ _
  · rw [sigmaι_sigmaDesc d b]
    exact pushout.inr_desc _ _ _

/-! ### The long faces at the end -/

variable (j) in
/-- The long face of a row, from the cell. -/
abbrev rowLong : topCell (j + 1) ⟶ mapSpace.corep (op (rowIndex j)) :=
  cutLongFace j ≫ cutToRow j

variable (j) in
/-- The long faces of both rows at the end. -/
abbrev rowsLongEnd : halfPieces (j + 1) ⟶ rowsShape j :=
  sigmaMap fun _ ↦ rowLong j ≫ insertAt _ (edgeVertex 1)

/-- **They are the halves of the zigzag.** -/
theorem rowsLongEnd_rowsMotion (a : (signedTurns (j + 1)) _⦋0⦌)
    (ha : IsAligned (signedTurnsVal a (ExtSimplex.vertex 0)).1)
    (hsgn : sgn = (signedTurnsVal a (ExtSimplex.vertex 0)).2)
    (hr : signOf sgn * axisStart (signedTurnsVal a (ExtSimplex.vertex 0)).1 = signOf r) :
    rowsLongEnd j ≫ rowsMotion j r sgn =
      insertAt _ a ≫ halfConfigurations (j + 1) := by
  refine Local.sigma_hom_ext fun b ↦ Eq.trans ?_ (cutLongFace_rowMotion j (b == r) b sgn a ha hsgn
    (by rw [mul_assoc, hr]; cases b <;> cases r <;> simp [signOf]))
  rfl

/-! ### The fillers and the reading -/

variable {Z : Diagram (j + 2)}

/-! ### The overlap of the halves -/

variable (hlong : ∀ b {K : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {M : SimplexCategoryᵒᵖ}
  (x : ((topCell (j + 1)).obj K).obj M),
  (halfOverlap (j + 1)).Mem (K := K) (l := M) ⟨b, x⟩ →
    (shape (s b)).Mem (((rowLong j).app K).app M x))

/-- The overlap of the halves on the long faces lies in the parts. -/
abbrev overlapInParts :
    (halfOverlap (j + 1)).toDiagram ⟶ sigmaDiagram fun b ↦ (shape (s b)).toDiagram :=
  { app := fun K ↦
      { app := fun M ↦ ↾fun z ↦
          ⟨z.1.1, ((rowLong j).app K).app M z.1.2, hlong z.1.1 z.1.2 z.2⟩
        naturality := fun _ _ _ ↦ rfl }
    naturality := fun _ _ _ ↦ rfl }

/-- The overlap at the end among the moving parts. -/
abbrev overlapToParts : (halfOverlap (j + 1)).toDiagram ⟶ rowsGenerators hmeet :=
  overlapInParts hlong ≫ sigmaMap fun b ↦ insertAt _ (edgeVertex 1) ≫ pushout.inl
    (extremumBoxBoundary (hmeet b) ≫ insertAt _ (edgeVertex 0)) (cellEdgeι (j + 1))

/-- It is the overlap on the long faces at the end. -/
theorem overlapToParts_ι :
    (halfOverlap (j + 1)).ι ≫ rowsLongEnd j =
      overlapToParts hmeet hlong ≫ rowsGeneratorsι hmeet := by
  have e : sigmaMap (X := fun b ↦ (shape (s b)).toDiagram) (fun b ↦ insertAt _ (edgeVertex 1) ≫
        pushout.inl (extremumBoxBoundary (hmeet b) ≫ insertAt _ (edgeVertex 0))
          (cellEdgeι (j + 1))) ≫ rowsGeneratorsι hmeet =
      sigmaMap fun b ↦ (shape (s b)).ι ≫ insertAt _ (edgeVertex 1) :=
    Local.sigma_hom_ext fun b ↦ by
      rw [reassoc_of% sigmaι_sigmaMap, sigmaι_sigmaMap, sigmaι_sigmaMap]
      simp only [Category.assoc, pushout.inl_desc_assoc]
      rw [reassoc_of% Local.whiskerRight_insertAt]
  simp only [Category.assoc, e]
  rfl

include hlong in
/-- **The boundary reads on the overlap as the long faces of the moving parts.** -/
theorem const_outerReading_rowsLongEnd
    {γ : pullback (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z) ⟶
      mapSpace (lowerFaces (j + 1)).toDiagram Z}
    (hαy : outerReading (j + 1) Z ≫
        mapSpace.precomp (Sub.lift ((halfOverlap (j + 1)).ι ≫ halfPiecesMap (j + 1))
          (birthShapeOuter (j + 1)) fun z ↦ z.2) Z =
      turnsWith (j + 1) γ ≫ valueAt (overlapShifted (j + 1) (halfLower (j + 1)).ι))
    (v : (pullback (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z) : SSet.{0}) _⦋0⦌)
    (ha : IsAligned (signedTurnsVal ((pullback.fst (forgetSign 0 (j + 1))
      (cappedTurn (j + 1) Z)).app _ v) (ExtSimplex.vertex 0)).1)
    (hsgn : sgn = (signedTurnsVal ((pullback.fst (forgetSign 0 (j + 1))
      (cappedTurn (j + 1) Z)).app _ v) (ExtSimplex.vertex 0)).2)
    (hr : signOf sgn * axisStart (signedTurnsVal ((pullback.fst (forgetSign 0 (j + 1))
      (cappedTurn (j + 1) Z)).app _ v) (ExtSimplex.vertex 0)).1 = signOf r)
    {L : SSet.{0}} (ω : L ⟶ mapSpace (rowsShape j) Z)
    (hω : ∀ b, ω ≫ mapSpace.precomp (sigmaι b) Z ≫
        mapSpace.precomp (Functor.whiskerRight (shape (s b)).ι (tensorRight Δ[1])) Z =
      SSet.const ((mapSpace.precomp (rowSides sgn hw hs hmeet b) Z).app _ (γ.app _ v))) :
    SSet.const ((outerReading (j + 1) Z).app _ v) ≫ mapSpace.precomp
      (Sub.lift ((halfOverlap (j + 1)).ι ≫ halfPiecesMap (j + 1)) (birthShapeOuter (j + 1))
        fun z ↦ z.2) Z =
      (ω ≫ mapSpace.precomp (rowsLongEnd j) Z) ≫
        mapSpace.precomp (halfOverlap (j + 1)).ι Z := by
  let a := (pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)).app _ v
  let F := overlapInParts hlong ≫
    sigmaDesc fun b ↦ insertAt _ (edgeVertex 1) ≫ rowSides sgn hw hs hmeet b
  have hF : F = insertAt _ a ≫ overlapShifted (j + 1) (halfLower (j + 1)).ι := by
    refine (cancel_mono (lowerFaces (j + 1)).ι).1 ?_
    rw [Category.assoc (insertAt _ a), ← halfConfigurations_overlap,
      reassoc_of% Local.whiskerRight_insertAt,
      ← rowsLongEnd_rowsMotion sgn a ha hsgn hr]
    refine diagram_hom_ext fun K M z ↦ ?_
    rfl
  have hω₁ : ω ≫ mapSpace.precomp
        (sigmaMap fun b ↦ (shape (s b)).ι ≫ insertAt _ (edgeVertex 1)) Z =
      SSet.const ((mapSpace.precomp
        (sigmaDesc fun b ↦ insertAt _ (edgeVertex 1) ≫ rowSides sgn hw hs hmeet b) Z).app _
          (γ.app _ v)) :=
    sigma_mapSpace_hom_ext fun b ↦ by
      rw [Category.assoc, ← Canon.mapSpace.precomp_comp, sigmaι_sigmaMap, SSet.const_comp,
        ← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp, sigmaι_sigmaDesc,
        ← Local.whiskerRight_insertAt, Canon.mapSpace.precomp_comp, Canon.mapSpace.precomp_comp,
        reassoc_of% hω b, SSet.const_comp, ← NatTrans.comp_app_apply,
        ← Canon.mapSpace.precomp_comp]
  have hα := congrArg (fun F ↦ SSet.const (X := L) v ≫ F) hαy
  simp only [turnsWith, CartesianMonoidalCategory.comp_lift_assoc, SSet.const_comp] at hα
  rw [lift_const_valueAt, SSet.const_comp, ← hF] at hα
  rw [Category.assoc, ← Canon.mapSpace.precomp_comp,
    show (halfOverlap (j + 1)).ι ≫ rowsLongEnd j = overlapInParts hlong ≫
      sigmaMap fun b ↦ (shape (s b)).ι ≫ insertAt _ (edgeVertex 1) from rfl,
    Canon.mapSpace.precomp_comp, reassoc_of% hω₁, SSet.const_comp, SSet.const_comp]
  simp only [NatTrans.comp_app_apply] at hα
  refine hα.trans (congrArg SSet.const ?_)
  rw [show F = overlapInParts hlong ≫ _ from rfl, Canon.mapSpace.precomp_comp,
    NatTrans.comp_app_apply]

omit hw hs hmeet in
/-- **Values on a row with given end and sides.** -/
theorem exists_values_of_end (hZ : Local.IsTarget Z) {t : Faces (rowIndex j)} {L : SSet.{0}}
    (ω₀ : L ⟶ mapSpace (endWithSides (shape t) 1) Z)
    {e : (mapSpace ((shape t).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0})) Z) _⦋0⦌}
    (hω₀ : ω₀ ≫ mapSpace.precomp (pushout.inl _ _) Z = SSet.const e) :
    ∃ u : L ⟶ mapSpace (mapSpace.corep (op (rowIndex j)) ⋙ tensorRight (Δ[1] : SSet.{0})) Z,
      u ≫ mapSpace.precomp (Functor.whiskerRight (shape t).ι (tensorRight Δ[1])) Z = SSet.const e ∧
      u ≫ mapSpace.precomp (insertAt _ (edgeVertex 1)) Z =
        ω₀ ≫ mapSpace.precomp (pushout.inr _ _) Z := by
  have := mono_endWithSidesι (shape t) 1
  have := Canon.mapSpace.fibration_precomp (endWithSidesι (shape t) 1) hZ.fibrant
  have := Canon.mapSpace.kanComplex (X := endWithSides (shape t) 1) hZ.fibrant
  have := (isLocal_endWithSidesι (shape t) 1 Z hZ).rlp_of_fibration (initial.to L)
    (MorphismProperty.monomorphisms.infer_property _)
  have sT : CommSq (initial.to (mapSpace (mapSpace.corep (op (rowIndex j)) ⋙
      tensorRight (Δ[1] : SSet.{0})) Z)) (initial.to L)
      (mapSpace.precomp (endWithSidesι (shape t) 1) Z) ω₀ :=
    ⟨initialIsInitial.hom_ext _ _⟩
  refine ⟨sT.lift, ?_, ?_⟩
  · rw [← pushout.inl_desc (f := insertAt (shape t).toDiagram (edgeVertex 1))
      (g := (shape t).ι) (Functor.whiskerRight (shape t).ι (tensorRight Δ[1]))
      (insertAt _ (edgeVertex 1)) (Local.whiskerRight_insertAt _ _), Canon.mapSpace.precomp_comp]
    exact (sT.fac_right_assoc _).trans hω₀
  · rw [← pushout.inr_desc (f := insertAt (shape t).toDiagram (edgeVertex 1))
      (g := (shape t).ι) (Functor.whiskerRight (shape t).ι (tensorRight Δ[1]))
      (insertAt _ (edgeVertex 1)) (Local.whiskerRight_insertAt _ _), Canon.mapSpace.precomp_comp]
    exact sT.fac_right_assoc _

/-- The boundary of the box of the maximum at the start is that of the faces. -/
theorem extremumBoxBoundary_rowSides :
    extremumBoxBoundary (hmeet false) ≫ insertAt _ (edgeVertex 0) ≫
      rowSides sgn hw hs hmeet false = lowerFacesBoundary (j + 1) := by
  refine (cancel_mono (lowerFaces (j + 1)).ι).1 ?_
  refine Eq.trans ?_ (shifted_comm (halfLowerBoundary_ι (j + 1))).symm
  simp only [Category.assoc]
  rw [← extremumBox_rowMotion_eq (hw false) sgn false, partMotion_ι,
    reassoc_of% Local.whiskerRight_insertAt, reassoc_of% extremumBoxBoundary_ι (hmeet false)]
  simp only [Category.assoc]

/-- **The fillers at the start of the upper row are all of them when those at its end are.** -/
theorem isWeakEquivalence_upper_of_row (hZ : Local.IsTarget Z) {L : SSet.{0}}
    (u : L ⟶ mapSpace (mapSpace.corep (op (rowIndex j)) ⋙ tensorRight (Δ[1] : SSet.{0})) Z)
    {g : (mapSpace (lowerFaces (j + 1)).toDiagram Z) _⦋0⦌}
    (hu : u ≫ mapSpace.precomp (Functor.whiskerRight (shape (s false)).ι (tensorRight Δ[1])) Z =
      SSet.const ((mapSpace.precomp (rowSides sgn hw hs hmeet false) Z).app _ g))
    {y₀ y : (mapSpace (cellEdge (j + 1)) Z) _⦋0⦌}
    (hy₀ : (mapSpace.precomp (lowerFacesBoundary (j + 1)) Z).app _ g = y₀)
    (hy : (mapSpace.precomp (extremumBoxBoundary (hmeet false) ≫ insertAt _ (edgeVertex 1) ≫
      rowSides sgn hw hs hmeet false) Z).app _ g = y)
    {upper : L ⟶ pullback (mapSpace.precomp (cellEdgeι (j + 1)) Z) (SSet.const (X := Δ[0]) y₀)}
    (hupper : upper ≫ pullback.fst _ _ =
      u ≫ mapSpace.precomp (extremumBox (w false) ≫ insertAt _ (edgeVertex 0)) Z)
    {box : L ⟶ pullback (mapSpace.precomp (cellEdgeι (j + 1)) Z) (SSet.const (X := Δ[0]) y)}
    (hbox : box ≫ pullback.fst _ _ =
      u ≫ mapSpace.precomp (extremumBox (w false) ≫ insertAt _ (edgeVertex 1)) Z)
    (h : Canon.IsWeakEquivalence box) : Canon.IsWeakEquivalence upper := by
  subst hy₀ hy
  let d := (mapSpace.precomp
    (Functor.whiskerRight (extremumBoxBoundary (hmeet false)) (tensorRight Δ[1]) ≫
      rowSides sgn hw hs hmeet false) Z).app _ g
  refine isWeakEquivalence_upper_of_motion hZ.fibrant u
    (Functor.whiskerRight (extremumBox (w false)) (tensorRight Δ[1])) (d := d) ?_ ?_ ?_
    (upper := upper) ?_ (box := box) ?_ h
  · rw [show Functor.whiskerRight (cellEdgeι (j + 1)) (tensorRight Δ[1]) ≫
        Functor.whiskerRight (extremumBox (w false)) (tensorRight Δ[1]) =
      Functor.whiskerRight (extremumBoxBoundary (hmeet false)) (tensorRight Δ[1]) ≫
        Functor.whiskerRight (shape (s false)).ι (tensorRight Δ[1]) by
      rw [← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp,
        extremumBoxBoundary_ι (hmeet false)],
      Canon.mapSpace.precomp_comp, reassoc_of% hu, SSet.const_comp,
      show d = _ from rfl, ← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp]
  · rw [← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp,
      reassoc_of% Local.whiskerRight_insertAt, extremumBoxBoundary_rowSides sgn hw hs hmeet]
  · rw [← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp,
      reassoc_of% Local.whiskerRight_insertAt]
  · rw [hupper, Local.whiskerRight_insertAt]
  · rw [hbox, Local.whiskerRight_insertAt]

/-- **Values on both rows are on their parts and boxes those on the faces with both extrema.** -/
theorem precomp_rowsGeneratorsι {L : SSet.{0}}
    {χ : rowsGenerators hmeet ⟶ pushout (lowerFacesBoundary (j + 1)) (cellEdgeι (j + 1))}
    (hχ : ∀ b, pushout.inl _ _ ≫ sigmaι (X := rowPart hmeet) b ≫ χ =
        rowSides sgn hw hs hmeet b ≫ pushout.inl _ _ ∧
      pushout.inr _ _ ≫ sigmaι (X := rowPart hmeet) b ≫ χ = boxAtStart b)
    (ω : L ⟶ mapSpace (rowsShape j) Z)
    {θ : L ⟶ mapSpace (halfSource (j + 1) ⋙ tensorRight (Δ[1] : SSet.{0})) Z}
    {g : (mapSpace (lowerFaces (j + 1)).toDiagram Z) _⦋0⦌}
    (hθ : θ ≫ mapSpace.precomp (lowerFaces (j + 1)).ι Z = SSet.const g)
    (hsides : ∀ b, ω ≫ mapSpace.precomp (sigmaι b) Z ≫
        mapSpace.precomp (Functor.whiskerRight (shape (s b)).ι (tensorRight Δ[1])) Z =
      SSet.const ((mapSpace.precomp (rowSides sgn hw hs hmeet b) Z).app _ g))
    (hupper : ω ≫ mapSpace.precomp (sigmaι false) Z ≫
        mapSpace.precomp (extremumBox (w false) ≫ insertAt _ (edgeVertex 0)) Z =
      θ ≫ mapSpace.precomp (halfCell (j + 1) false ≫ shiftStart _) Z)
    (hlower : ω ≫ mapSpace.precomp (sigmaι true) Z ≫
        mapSpace.precomp (extremumBox (w true) ≫ insertAt _ (edgeVertex 0)) Z =
      SSet.const ((mapSpace.precomp (lowerMinimum (j + 1)) Z).app _ g)) :
    ω ≫ mapSpace.precomp (rowsGeneratorsι hmeet) Z =
      θ ≫ mapSpace.precomp (pushout.desc (lowerFaces (j + 1)).ι
          (halfCell (j + 1) false ≫ shiftStart _) (shifted_comm (halfLowerBoundary_ι (j + 1)))) Z ≫
        mapSpace.precomp χ Z := by
  refine sigma_mapSpace_hom_ext fun b ↦
    (Canon.mapSpace.isPullback_precomp (IsPushout.of_hasPushout _ _) Z).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, ← Canon.mapSpace.precomp_comp,
      ← Canon.mapSpace.precomp_comp, Category.assoc, sigmaι_sigmaMap,
      reassoc_of% pushout.inl_desc, Canon.mapSpace.precomp_comp, hsides b]
    simp only [Category.assoc, ← Canon.mapSpace.precomp_comp]
    rw [reassoc_of% (hχ b).1, pushout.inl_desc, Canon.mapSpace.precomp_comp,
      reassoc_of% hθ, SSet.const_comp]
  · rw [Category.assoc, Category.assoc, ← Canon.mapSpace.precomp_comp,
      ← Canon.mapSpace.precomp_comp, Category.assoc, sigmaι_sigmaMap,
      reassoc_of% pushout.inr_desc, Canon.mapSpace.precomp_comp]
    cases b
    · rw [hupper]
      simp only [Category.assoc, ← Canon.mapSpace.precomp_comp]
      rw [reassoc_of% (hχ false).2, show boxAtStart (j := j) false = pushout.inr _ _ from rfl,
        pushout.inr_desc]
    · rw [hlower]
      simp only [Category.assoc, ← Canon.mapSpace.precomp_comp]
      rw [reassoc_of% (hχ true).2,
        show boxAtStart (j := j) true = lowerMinimum (j + 1) ≫ pushout.inl _ _ from rfl,
        Category.assoc, pushout.inl_desc, Canon.mapSpace.precomp_comp (lowerMinimum (j + 1)),
        reassoc_of% hθ, SSet.const_comp]

include hs hlong in
/-- **The fillers and their reading from values on both rows.**  `g` gives the values on the faces
with the minimum at `v`, `G` those on the lower row, and `ω₀` values on the upper one at its end
with the part along the edge constantly `g`. -/
theorem exists_upper_of_twoRows (hZ : Local.IsTarget Z)
    {γ : pullback (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z) ⟶
      mapSpace (lowerFaces (j + 1)).toDiagram Z}
    (hγa : γ ≫ mapSpace.precomp (lowerFacesBoundary (j + 1)) Z = signedEnds (j + 1) Z)
    {φ : pullback (signedEnds (j + 1) Z) (mapSpace.precomp (cellEdgeι (j + 1)) Z) ⟶
      mapSpace (birthBoundary (j + 1)).toDiagram Z}
    (hφ : ∀ {L : SSet.{0}}
      (ψ : L ⟶ pullback (signedEnds (j + 1) Z) (mapSpace.precomp (cellEdgeι (j + 1)) Z))
      (θ : L ⟶ mapSpace (halfSource (j + 1) ⋙ tensorRight (Δ[1] : SSet.{0})) Z)
      (q : L ⟶ mapSpace (birthShape (j + 1)).toDiagram Z),
      θ ≫ mapSpace.precomp (lowerFaces (j + 1)).ι Z = ψ ≫ pullback.fst _ _ ≫ γ →
      θ ≫ mapSpace.precomp (halfCell (j + 1) false ≫ shiftStart _) Z =
        ψ ≫ pullback.snd _ _ →
      q ≫ mapSpace.precomp
          (Sub.homOfLE ((birthShapeOuter_le (j + 1)).trans (birthShapeSplit_le (j + 1)))) Z =
        ψ ≫ pullback.fst _ _ ≫ outerReading (j + 1) Z →
      q ≫ mapSpace.precomp (Sub.lift (halfPiecesMap (j + 1)) (birthShape (j + 1))
          fun w ↦ birthShapeSplit_le (j + 1) _ (mem_birthShapeSplit_halfPieces w)) Z =
        lift (ψ ≫ pullback.fst _ _ ≫
            pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)) θ ≫
          valueAt (halfConfigurations (j + 1)) →
      Canon.IsHomotopic (ψ ≫ φ) (q ≫ mapSpace.precomp (boundaryToShape (j + 1)) Z))
    (hαy : outerReading (j + 1) Z ≫
        mapSpace.precomp (Sub.lift ((halfOverlap (j + 1)).ι ≫ halfPiecesMap (j + 1))
          (birthShapeOuter (j + 1)) fun z ↦ z.2) Z =
      turnsWith (j + 1) γ ≫ valueAt (overlapShifted (j + 1) (halfLower (j + 1)).ι))
    (v : (pullback (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z) : SSet.{0}) _⦋0⦌)
    (ha : IsAligned (signedTurnsVal ((pullback.fst (forgetSign 0 (j + 1))
      (cappedTurn (j + 1) Z)).app _ v) (ExtSimplex.vertex 0)).1)
    (hsgn : sgn = (signedTurnsVal ((pullback.fst (forgetSign 0 (j + 1))
      (cappedTurn (j + 1) Z)).app _ v) (ExtSimplex.vertex 0)).2)
    (hr : signOf sgn * axisStart (signedTurnsVal ((pullback.fst (forgetSign 0 (j + 1))
      (cappedTurn (j + 1) Z)).app _ v) (ExtSimplex.vertex 0)).1 = signOf r)
    (hbox : ∀ b, embFace (q := cubeIndex (j + 2)) (w b) (Function.Embedding.refl (Fin 1))
      (topFace 1 _) ∈ hullBoundary 1 (rowIndex j))
    (hcover : ∀ b, ∀ G ∈ hullBoundary 1 (rowIndex j), G ∈ s b ∨
      G ≤ embFace (q := cubeIndex (j + 2)) (w b) (Function.Embedding.refl (Fin 1))
        (topFace 1 _))
    (G : (mapSpace (mapSpace.corep (op (rowIndex j)) ⋙ tensorRight (Δ[1] : SSet.{0})) Z) _⦋0⦌)
    (hG₁ : (mapSpace.precomp (Functor.whiskerRight (shape (s true)).ι (tensorRight Δ[1])) Z).app
      _ G = (mapSpace.precomp (rowSides sgn hw hs hmeet true) Z).app _ (γ.app _ v))
    (hG₂ : (mapSpace.precomp (extremumBox (w true) ≫ insertAt _ (edgeVertex 0)) Z).app _ G =
      (mapSpace.precomp (lowerMinimum (j + 1)) Z).app _ (γ.app _ v))
    {L : SSet.{0}} (ω₀ : L ⟶ mapSpace (endWithSides (shape (s false)) 1) Z)
    (hω₀ : ω₀ ≫ mapSpace.precomp (pushout.inl _ _) Z =
      SSet.const ((mapSpace.precomp (rowSides sgn hw hs hmeet false) Z).app _ (γ.app _ v))) :
    ∃ (upper : L ⟶ pullback (mapSpace.precomp (cellEdgeι (j + 1)) Z)
        (SSet.const (X := Δ[0]) ((signedEnds (j + 1) Z).app _ v)))
      (q : L ⟶ mapSpace (birthShape (j + 1)).toDiagram Z),
      q ≫ mapSpace.precomp
          (Sub.homOfLE ((birthShapeOuter_le (j + 1)).trans (birthShapeSplit_le (j + 1)))) Z =
        SSet.const ((outerReading (j + 1) Z).app _ v) ∧
      q ≫ mapSpace.precomp (sigmaι true ≫ Sub.lift (halfPiecesMap (j + 1)) (birthShape (j + 1))
          fun w ↦ birthShapeSplit_le (j + 1) _ (mem_birthShapeSplit_halfPieces w)) Z =
        SSet.const ((mapSpace.precomp (rowLong j ≫ insertAt _ (edgeVertex 1)) Z).app _ G) ∧
      q ≫ mapSpace.precomp (sigmaι false ≫ Sub.lift (halfPiecesMap (j + 1)) (birthShape (j + 1))
          fun w ↦ birthShapeSplit_le (j + 1) _ (mem_birthShapeSplit_halfPieces w)) Z =
        ω₀ ≫ mapSpace.precomp (rowLong j ≫ pushout.inr _ _) Z ∧
      Canon.IsHomotopic (upper ≫ fillersAt (cellEdgeι (j + 1)) (signedEnds (j + 1) Z) v ≫ φ)
        (q ≫ mapSpace.precomp (boundaryToShape (j + 1)) Z) ∧
      ∀ {y : (mapSpace (cellEdge (j + 1)) Z) _⦋0⦌}
        (box : L ⟶ pullback (mapSpace.precomp (cellEdgeι (j + 1)) Z) (SSet.const (X := Δ[0]) y)),
        box ≫ pullback.fst _ _ =
          ω₀ ≫ mapSpace.precomp (extremumBox (w false) ≫ pushout.inr _ _) Z →
        (mapSpace.precomp (extremumBoxBoundary (hmeet false) ≫ insertAt _ (edgeVertex 1) ≫
          rowSides sgn hw hs hmeet false) Z).app _ (γ.app _ v) = y →
        Canon.IsWeakEquivalence box → Canon.IsWeakEquivalence upper := by
  -- values on both moving rows
  obtain ⟨u, hu, hu'⟩ := exists_values_of_end hZ ω₀ hω₀
  let ωb : Bool → (L ⟶ mapSpace (mapSpace.corep (op (rowIndex j)) ⋙
      tensorRight (Δ[1] : SSet.{0})) Z) := fun b ↦ if b then SSet.const G else u
  obtain ⟨ω, hω⟩ := exists_lift_sigma ωb
  have hsides : ∀ b, ωb b ≫
      mapSpace.precomp (Functor.whiskerRight (shape (s b)).ι (tensorRight Δ[1])) Z =
        SSet.const ((mapSpace.precomp (rowSides sgn hw hs hmeet b) Z).app _ (γ.app _ v)) := by
    intro b
    cases b
    · exact hu
    · exact (SSet.const_comp _ _).trans (congrArg SSet.const hG₁)
  -- the fillers of the maximum
  have hβ : (mapSpace.precomp (lowerFacesBoundary (j + 1)) Z).app _ (γ.app _ v) =
      (signedEnds (j + 1) Z).app _ v := by
    rw [← NatTrans.comp_app_apply, hγa]
  obtain ⟨χ, hχ, hχb⟩ := exists_rowsToFaces sgn hw hs hmeet
  have hbd := extremumBoxBoundary_rowSides sgn hw hs hmeet
  let upper : L ⟶ pullback (mapSpace.precomp (cellEdgeι (j + 1)) Z)
      (SSet.const (X := Δ[0]) ((signedEnds (j + 1) Z).app _ v)) :=
    pullback.lift (ωb false ≫ mapSpace.precomp (extremumBox (w false) ≫
      insertAt _ (edgeVertex 0)) Z) (SSet.stdSimplex.isTerminalObj₀.from L) (by
      rw [Category.assoc, ← Canon.mapSpace.precomp_comp, ← Category.assoc,
        ← extremumBoxBoundary_ι (hmeet false), Category.assoc, ← Local.whiskerRight_insertAt,
        ← Category.assoc, Canon.mapSpace.precomp_comp, reassoc_of% hsides false, SSet.const_comp,
        SSet.comp_const, ← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp,
        Category.assoc, hbd, hβ])
  let ψ : L ⟶ pullback (signedEnds (j + 1) Z) (mapSpace.precomp (cellEdgeι (j + 1)) Z) :=
    upper ≫ fillersAt (cellEdgeι (j + 1)) (signedEnds (j + 1) Z) v
  have hψ₁ : ψ ≫ pullback.fst _ _ = SSet.const v := by
    simp only [ψ, fillersAt, Category.assoc, pullback.lift_fst, SSet.comp_const]
  have hψ₂ : ψ ≫ pullback.snd _ _ =
      ωb false ≫ mapSpace.precomp (extremumBox (w false) ≫ insertAt _ (edgeVertex 0)) Z := by
    simp only [ψ, upper, fillersAt, Category.assoc, pullback.lift_snd, pullback.lift_fst]
  have hconst {X : SSet.{0}} (f : pullback (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z) ⟶ X) :
      ψ ≫ pullback.fst _ _ ≫ f = SSet.const (f.app _ v) := by
    rw [reassoc_of% hψ₁, SSet.const_comp]
  let f := overlapToParts hmeet hlong
  have hf := overlapToParts_ι hmeet hlong
  -- values on the shape of the birth
  have := (isLocal_halvesDesc (j + 1) Z hZ)
  have := mono_halvesDesc (j + 1)
  have hcompat : SSet.const ((outerReading (j + 1) Z).app _ v) ≫ mapSpace.precomp
      (Sub.lift ((halfOverlap (j + 1)).ι ≫ halfPiecesMap (j + 1)) (birthShapeOuter (j + 1))
        fun z ↦ z.2) Z =
      (ω ≫ mapSpace.precomp (rowsLongEnd j) Z) ≫
        mapSpace.precomp (halfOverlap (j + 1)).ι Z :=
    const_outerReading_rowsLongEnd sgn hw hs hmeet hlong hαy v ha hsgn hr ω fun b ↦ by
      rw [reassoc_of% hω b, hsides b]
  have hlift := rlp_lift_precomp hZ.fibrant (halves_comm (j + 1))
    (isLocal_halvesDesc (j + 1) Z hZ) (initial.to L)
    (MorphismProperty.monomorphisms.infer_property _)
  have sK : CommSq (initial.to (mapSpace (birthShape (j + 1)).toDiagram Z)) (initial.to L)
      (pullback.lift (mapSpace.precomp _ Z) (mapSpace.precomp _ Z)
        (by rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, halves_comm]))
      (pullback.lift _ _ hcompat) := ⟨initialIsInitial.hom_ext _ _⟩
  have hq₀ := congrArg (· ≫ pullback.fst _ _) sK.fac_right
  have hq₁ := congrArg (· ≫ pullback.snd _ _) sK.fac_right
  simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd] at hq₀ hq₁
  generalize sK.lift = q at hq₀ hq₁
  refine ⟨upper, q, hq₀, ?_, ?_, ?_, ?_⟩
  · rw [Canon.mapSpace.precomp_comp, reassoc_of% hq₁, ← Canon.mapSpace.precomp_comp,
      sigmaι_sigmaMap, Canon.mapSpace.precomp_comp, reassoc_of% hω true]
    exact SSet.const_comp _ _
  · rw [Canon.mapSpace.precomp_comp, reassoc_of% hq₁, ← Canon.mapSpace.precomp_comp,
      sigmaι_sigmaMap, Canon.mapSpace.precomp_comp, reassoc_of% hω false,
      show ωb false = u from rfl, Canon.mapSpace.precomp_comp (rowLong j), reassoc_of% hu',
      ← Canon.mapSpace.precomp_comp]
  · have := mono_halfLower_desc (j + 1)
    have := mono_shifted (halfLowerBoundary_ι (j + 1)) (V := halfFaces (j + 1))
      fun z hz ↦ ⟨⟨z, halfFaces_le_halfLower (j + 1) z hz⟩, rfl⟩
    obtain ⟨_, hgen⟩ := isLocal_rowsGeneratorsι hs hmeet hbox hcover
    have hG' := isLocal_shifted (halfLowerBoundary_ι (j + 1)) (V := halfFaces (j + 1))
      (fun z hz ↦ ⟨⟨z, halfFaces_le_halfLower (j + 1) z hz⟩, rfl⟩)
      (isLocal_halfLower_desc (j + 1))
    have h := isHomotopic_reading_of_shape hZ.fibrant (shifted_comm (halfLowerBoundary_ι (j + 1)))
      (hG' Z hZ) hγa (halves_comm (j + 1)) (isLocal_halvesDesc (j + 1) Z hZ) ψ (hφ ψ)
      _ (hconst (pullback.fst _ _)) (hgen Z hZ) (rowsMotion j r sgn) χ hχ (rowsLongEnd j)
      (rowsLongEnd_rowsMotion sgn _ ha hsgn hr).symm f hf ω (fun θ h₁ h₂ ↦ ?_) q
      (hq₀.trans (hconst (outerReading (j + 1) Z)).symm) hq₁
    · simpa only [ψ, Category.assoc] using h
    refine precomp_rowsGeneratorsι sgn hw hs hmeet hχb ω (h₁.trans (hconst γ))
      (fun b ↦ ?_) ?_ ?_
    · rw [reassoc_of% hω b, hsides b]
    · rw [reassoc_of% hω false, h₂, hψ₂]
    · rw [reassoc_of% hω true]
      exact (SSet.const_comp _ _).trans (congrArg SSet.const hG₂)
  · intro y box hboxfst hy h
    refine isWeakEquivalence_upper_of_row sgn hw hs hmeet hZ u hu hβ hy (upper := upper)
      (pullback.lift_fst _ _ _) (box := box) ?_ h
    rw [hboxfst, Canon.mapSpace.precomp_comp (extremumBox (w false)),
      Canon.mapSpace.precomp_comp (extremumBox (w false)), reassoc_of% hu']

end TangleGeneral.DimensionOne
