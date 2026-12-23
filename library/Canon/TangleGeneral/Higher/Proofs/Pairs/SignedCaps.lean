import Canon.TangleGeneral.Higher.Proofs.Pairs.CappedForced
import Canon.TangleGeneral.Higher.Proofs.Pairs.MirroredSeam
import Canon.TangleGeneral.Higher.Proofs.Pairs.SeamTurns

/-!
# Capped corners of births with either sign

A flat birth over the plane of a graph, or over the reflected one, whose mark reads the negative
squares, as it stands or with the axis of space mirrored, has its corner joined to a capped one:
the corner at the second handle of the values of the exchange with the starting mark of that sign,
read in the solid, or without squares in the solid read backwards for the mirrored sign.

## Main results

* `TangleGeneral.Higher.exists_cappedCubic`: capped corners with the values of the cubic of each
  sign.
* `TangleGeneral.Higher.exists_cappedCorner_of_graph`, `exists_cappedCorner_of_flipped`: **the
  corners of births of either sign are capped.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord
open CobordismLow.Local (pairIndex pairCorner)
open CobordismGeneral.Values (consIndex)
open TangleGeneral.Continuous (constMark)
open TangleGeneral.Generation (pairIntervals)
open TangleGeneral.Values (edgePlane shape plane planeIndex labelledFace faceValue prefixFace
  solidLevel memberStep exchangeMark mirroredMark edgePlane_solidLevel edgePlane_reverse_zero
  cubicCorner cubicGrid cornerCubicHeight ModelTheory IsSolidModel graphDir graphAlong graphTurn
  axisFlip twistSub)
open Canon (mapSpace)
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Higher

/-- The values along equal indices of the plane. -/
theorem faceValue_eqToHom {N : ℕ} {s : Values.Faces pairIndex} {X : Local.Diagram N}
    {F F' : (Fin 2 → SimplexCategory) ⥤ (Fin N → SimplexCategory)} (e : F = F')
    (u : (shape s).toDiagram ⟶ F.op ⋙ X) {J : (Fin 2 → SimplexCategory)ᵒᵖ}
    (f : op pairIndex ⟶ J) (hf : labelledFace f ∈ s) :
    faceValue (mapSpace.ofHom (u ≫ eqToHom (congrArg (fun G ↦ G.op ⋙ X) e))) f hf =
      cast (by rw [e]) (faceValue (mapSpace.ofHom u) f hf) := by
  subst e
  simp

/-- A capped corner along equal indices of the solid. -/
theorem exists_cappedCorner_of_eq {J : Type} [SmallCategory J] {X : Jᵒᵖ ⥤ SSet.{0}}
    {Φ Ψ : (Fin 3 → SimplexCategory) ⥤ J} {P : (Fin 2 → SimplexCategory) ⥤ J}
    {c : (shape pairCorner).toDiagram ⟶ edgePlane (Φ.op ⋙ X)} (hcap : IsCappedCorner c)
    (e : Φ = Ψ) (e₁ : consIndex (.mk 1) 2 ⋙ Φ = P) (e₂ : consIndex (.mk 1) 2 ⋙ Ψ = P)
    {u : (shape pairCorner).toDiagram ⟶ P.op ⋙ X}
    (hu : SSet.π₀.mk (mapSpace.ofHom (c ≫ eqToHom (congrArg (fun F ↦ F.op ⋙ X) e₁))) =
      SSet.π₀.mk (mapSpace.ofHom u)) :
    ∃ c' : (shape pairCorner).toDiagram ⟶ edgePlane (Ψ.op ⋙ X), IsCappedCorner c' ∧
      SSet.π₀.mk (mapSpace.ofHom (c' ≫ eqToHom (congrArg (fun F ↦ F.op ⋙ X) e₂))) =
        SSet.π₀.mk (mapSpace.ofHom u) := by
  subst e
  exact ⟨c, hcap, hu⟩

variable {j m c i : ℕ} {ε : Fin m → ℝ} (h : IsTailSigns ε c)
  {X : Local.Diagram (j + 1 + (m + 2))} (y : (memberStep j m i).toDiagram ⟶ X)
  (hS : memberStep j m (c + 2) ≤ memberStep j m i) {v : Mark (j + 1) (m + 1)}

include hS in
/-- **A capped corner with the values of the cubic of the sign of the mark**, and a seam from the
starting mark of that sign. -/
theorem exists_cappedCubic (hv : ReadsSquares c v ∨ ReadsSquares c v.mirrored) :
    ∃ (w₀ : Mark (j + 1) (m + 1))
      (c₀ u₀ : (shape pairCorner).toDiagram ⟶ edgePlane ((solidLevel j m).op ⋙ X)),
      IsCappedCorner c₀ ∧ AllowsCubic h w₀ ∧ IsSeamPath h w₀ v ∧
      SSet.π₀.mk (mapSpace.ofHom c₀) = SSet.π₀.mk (mapSpace.ofHom u₀) ∧
      ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
        (hf : labelledFace f ∈ pairCorner),
        ∃ (hc : IsSolidModel (cubicGrid.reindex (seamVertices f)) cornerCubicHeight)
          (z : ((memberStep j m i).toDiagram.obj (seamIndex j m J)) _⦋0⦌),
          z.1 = (Values.markedMember ε w₀ hc h.abs_eq).app (op ⦋0⦌) (fun _ ↦ (0 : ℝ)) ∧
          faceValue (mapSpace.ofHom u₀) f hf = (y.app _).app (op ⦋0⦌) z := by
  have hS₀ : memberStep j m 0 ≤ memberStep j m i := (monotone_markedPart (Nat.zero_le _)).trans hS
  have hle : memberStep j m (Values.negativeCount ε + 2) ≤ memberStep j m i := by
    rwa [h.negativeCount_eq]
  rcases hv with hv | hv
  · let τ := ModelTheory.ofTang ε (exchangeMark j ε) (memberStep j m i) y rfl h.abs_eq hS₀
    have hs : τ.AllowsSheared := ModelTheory.allowsSheared_ofTang ε _ _ h.abs_eq _ hle
    have hf₀ : τ.AllowsFolds :=
      fun hm hr ↦ ModelTheory.allowsFolds_ofTang ε _ _ h.abs_eq _ hle hm hr
    have hm : τ.AllowsMorse := ModelTheory.AllowsFolds.allowsMorse hf₀
    exact ⟨_, Values.exchangeCorner hs, cubicCorner hm, isCappedCorner_exchangeCorner hs hf₀,
      allowsCubic_exchangeMark h, isSeamPath_exchangeMark h hv,
      Values.π₀_mk_exchangeCorner_eq_cubicCorner hs hm, fun f hf ↦
        ⟨(Values.isShapeModel_cubic hm f hf).1,
          ⟨_, (Values.isShapeModel_cubic hm f hf).2.2 _ fun _ ↦ (0 : ℝ)⟩, rfl, rfl⟩⟩
  · have hp := isSeamPath_mirroredMark h hv
    cases m with
    | succ m =>
      let τ := ModelTheory.ofTang ε (mirroredMark j ε) (memberStep j (m + 1) i) y rfl h.abs_eq hS₀
      obtain ⟨hs', hf'⟩ := ModelTheory.allows_ofTang_mirroredMark y h.abs_eq hS₀ hle
      have hs : τ.AllowsSheared := hs'
      have hf₀ : τ.AllowsFolds := hf'
      have hm : τ.AllowsMorse := ModelTheory.AllowsFolds.allowsMorse hf₀
      exact ⟨_, Values.exchangeCorner hs, cubicCorner hm, isCappedCorner_exchangeCorner hs hf₀,
        allowsCubic_mirroredMark h, hp,
        Values.π₀_mk_exchangeCorner_eq_cubicCorner hs hm, fun f hf ↦
          ⟨(Values.isShapeModel_cubic hm f hf).1,
            ⟨_, (Values.isShapeModel_cubic hm f hf).2.2 _ fun _ ↦ (0 : ℝ)⟩, rfl, rfl⟩⟩
    | zero =>
      let τ := (ModelTheory.ofTang ε (mirroredMark j ε) (memberStep j 0 i) y rfl h.abs_eq
        hS₀).mirror
      obtain ⟨hs', hf'⟩ := ModelTheory.allows_mirror_ofTang y h.abs_eq hS₀ hle
      have hs : τ.AllowsSheared := hs'
      have hf₀ : τ.AllowsFolds := hf'
      have hm : τ.AllowsMorse := ModelTheory.AllowsFolds.allowsMorse hf₀
      refine ⟨_, Values.exchangeCorner hs ≫ eqToHom (edgePlane_reverse_zero _),
        cubicCorner hm ≫ eqToHom (edgePlane_reverse_zero _), fun hZ hA₁ hA₂ φ ↦ ?_,
        allowsCubic_mirroredMark_zero h, hp,
        mapSpace.π₀_mk_ofHom_comp_right (Values.π₀_mk_exchangeCorner_eq_cubicCorner hs hm) _,
        fun f hf ↦ ?_⟩
      · rw [Category.assoc]
        exact hZ.mk_mirroredCorner_comp_mem_capClasses hs hf₀ hA₁ hA₂ φ
      · obtain ⟨hc', hmem⟩ := (Values.isShapeModel_cubic hm f hf).2.2
        obtain ⟨hc, -, e⟩ := exists_markedMember_mirror h f hc' hmem
        refine ⟨hc, ⟨_, hmem _ fun _ ↦ (0 : ℝ)⟩, e, ?_⟩
        exact faceValue_eqToHom Values.consIndex_comp_revDirections_zero _ f hf

variable {M : Member (j + 1) (m + 1) 0}
  (hM : M.IsFlatBirth h.axis (pairAxisProfile true fun _ ↦ 0))
  (φ : C(I, I)) (hφ₀ : φ 0 = 0) (hφ₁ : φ 1 = 1)
  {w : (shape pairCorner).toDiagram ⟶ plane (j + 1 + m) X}
  (hw : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
    (hf : labelledFace f ∈ pairCorner),
    ∃ (hT : M.sheet.IsPlaced (pairIntervals (prefixFace (j + 1 + m) f).unop 0))
      (z : ((memberStep j m i).toDiagram.obj (planeFaceIndex j m J)) _⦋0⦌),
      z.1 = ((constMark (j + 1) (m + 2) v).app _).app (op ⦋0⦌) (M.sheet.tangle hT) ∧
      faceValue (mapSpace.ofHom w) f hf = (y.app _).app (op ⦋0⦌) z)

include h hS hM hφ₀ hφ₁ hw

/-- **Births at the turn of a graph, of either sign, have capped corners.** -/
theorem exists_cappedCorner_of_graph (hv : ReadsSquares c v ∨ ReadsSquares c v.mirrored)
    (hdir : ∀ s : ExtSimplex 0, M.dir s.1 = graphDir j (m + 1))
    (halong : ∀ s : ExtSimplex 0, M.along s.1 = graphAlong j (m + 1))
    (hturn : ∀ q, M.turn q = graphTurn j (m + 1) (φ q.2)) :
    ∃ c₀ : (shape pairCorner).toDiagram ⟶ edgePlane ((solidLevel j m).op ⋙ X),
      IsCappedCorner c₀ ∧
      SSet.π₀.mk (mapSpace.ofHom (c₀ ≫ eqToHom (edgePlane_solidLevel j m X))) =
        SSet.π₀.mk (mapSpace.ofHom w) := by
  obtain ⟨w₀, c₀, u₀, hcap, hw₀, hp, e, hu₀⟩ := exists_cappedCubic h y hS hv
  exact ⟨c₀, hcap, (mapSpace.π₀_mk_ofHom_comp_right e _).trans
    (π₀_mk_eq_of_graphTurn h y hS v hw₀ hp hM φ hφ₀ hφ₁ hw hu₀ hdir halong hturn)⟩

/-- **Births at the reflected turn, of either sign, have capped corners.** -/
theorem exists_cappedCorner_of_flipped (hv : ReadsSquares c v ∨ ReadsSquares c v.mirrored)
    (hdir : ∀ s : ExtSimplex 0, M.dir s.1 = (axisFlip j).comp (graphDir j (m + 1)))
    (halong : ∀ s : ExtSimplex 0, M.along s.1 = (graphAlong j (m + 1)).comp (axisFlip j))
    (hturn : ∀ q, M.turn q = (axisFlip j).comp (graphTurn j (m + 1) (φ q.2))) :
    ∃ c₀ : (shape pairCorner).toDiagram ⟶ edgePlane ((solidLevel j m).op ⋙ X),
      IsCappedCorner c₀ ∧
      SSet.π₀.mk (mapSpace.ofHom (c₀ ≫ eqToHom (edgePlane_solidLevel j m X))) =
        SSet.π₀.mk (mapSpace.ofHom w) := by
  obtain ⟨w₀, c₀, u₀, hcap, hw₀, hp, e, hu₀⟩ :=
    exists_cappedCubic h (twistSub (filtrationCondition (j + 1) (m + 1) i) ≫ y) hS hv
  exact ⟨c₀, hcap, (mapSpace.π₀_mk_ofHom_comp_right e _).trans
    (π₀_mk_eq_of_flippedTurn h y hS v hw₀ hp hM φ hφ₀ hφ₁ hw hu₀ hdir halong hturn)⟩

end TangleGeneral.Higher
