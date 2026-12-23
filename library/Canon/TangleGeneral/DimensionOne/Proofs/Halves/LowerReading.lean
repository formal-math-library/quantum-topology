import Canon.TangleGeneral.DimensionOne.Proofs.Halves.StandardCells

/-!
# The part read from configurations is drawn with minima alone

A horizontal point of the drawing of a configuration is the centre of an extremum, at height zero.
So the faces, with strands alone or a selection of time away from zero, are drawn without
horizontal points at every shift, and with the centred minimum at the start the drawing has minima
alone.  This is the member over the part from which theories are read from configurations.

## Main definitions

* `TangleGeneral.DimensionOne.lowerReading k`: the drawing of the faces with the minimum.

## Main results

* `TangleGeneral.DimensionOne.mem_regularCurves_halfReading`: faces are drawn regular.
* `TangleGeneral.DimensionOne.lowerReading_comp`: it is the restriction of the drawing.
* `TangleGeneral.DimensionOne.lowerReading_minimum`: its value on the centred minimum.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function HigherBord HigherTangle
  TangleGeneral.Generation
open TangleGeneral.DimensionZero
open TangleGeneral.Labels (LabelledSimplex)
open TangleGeneral.Local (Sub tensorFst)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

section Member

variable {k l : ℕ} {K : Fin (k + 1) → SimplexCategory}

/-- **A horizontal point of a piece is on an extremum, at height zero.** -/
theorem isHorizontal_halfPiece (B : C(ExtSimplex l, Turn 0 k))
    (hB : ExtSimplex.IsSmooth fun s ↦ Generation.startVector (B s)) (col : HalfColour)
    {c : (Fin (l + 1) → ℝ) → Fin k → ℝ} (hc : ContDiff ℝ ∞ c)
    {r : (Fin (l + 1) → ℝ) → ℝ} (hr : ContDiff ℝ ∞ r) (hr₀ : ∀ s : ExtSimplex l, 0 < r s.1)
    {kk : Fin (k + 1) → ℕ} {I : ∀ i, IntSimplex (kk i) l}
    (hI : (halfPiece B hB col c hc r hr hr₀).IsPlaced I) {σ : PBordSimplex 0 1 (k + 1) kk l}
    (hsub : ((halfPiece B hB col c hc r hr hr₀).tangle hI).M ⊆ σ.M) {x : Total 0 (k + 1) l}
    (hx : x ∈ ((halfPiece B hB col c hc r hr hr₀).tangle hI).M) (hh : IsHorizontal σ.M x) :
    col.isRight = true ∧ x.2.1 (Fin.last k) = 0 := by
  set C := halfPiece B hB col c hc r hr hr₀ with hC
  have hc' : IsCurveAt σ.M x (C.parameterAt x) :=
    have h := C.isCurveAt hI hx
    ⟨h.contDiffAt, h.apply_zero, h.deriv_ne_zero, h.eventually_mem.mono fun t ht ↦ hsub ht⟩
  have hd : HasDerivAt (C.parameterAt x) (C.velocity (C.coord (x.2.1, x.2.2.1), x.2.2.1)) 0 := by
    have hg : HasDerivAt (fun t : ℝ ↦ ((C.coord (x.2.1, x.2.2.1) + t, x.2.2.1) :
        ℝ × (Fin (l + 1) → ℝ))) (1, 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add _).prodMk (hasDerivAt_const 0 x.2.2.1)
    rw [← C.fderiv_path _ x.2.2]
    exact (C.smooth_path.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hg
      (by simp)
  have h0 := hh.deriv_height hc'
  rw [((hasDerivAt_pi.1 hd) (Fin.last k)).deriv] at h0
  rcases col with b | up
  · simp [hC, halfPiece, strandCurve, signOf_ne_zero] at h0
  · have hτ : C.coord (x.2.1, x.2.2.1) = 0 := by
      simpa [hC, halfPiece, extremumAt, Generation.Curve.translate, Generation.Curve.rescale,
        extremumCurve, signOf_ne_zero, (hr₀ x.2.2).ne'] using h0
    refine ⟨rfl, ?_⟩
    rw [← hc'.apply_zero]
    show C.path (_ + 0, _) (Fin.last k) = 0
    rw [hτ, add_zero]
    simp [hC, halfPiece, extremumAt_path_last]

variable {σ : LabelledSimplex (withRadius (halfPlanes k))
  (fun i : Fin (k + 0) ↦ (K i.castSucc).len) l}

/-- **With strands alone or intervals of time away from zero there is no horizontal point.** -/
theorem hasPoints_halfMember_noPoint
    (hm : HasMargins (K := fun i ↦ K i.castSucc) σ.I (toColouredSpread σ))
    (B : C(ExtSimplex l, Turn 0 k))
    (hB : ExtSimplex.IsSmooth fun s ↦ Generation.startVector (B s))
    (J : IntSimplex (K (Fin.last k)).len l)
    (hJ : ∀ (s : ExtSimplex l) j, 0 < J.a j s ∨ J.b j s < 0) (sgn : C(ExtSimplex l, Bool))
    (h : HasStrandsAlone σ ∨
      ∀ s, ¬ (J.a 0 s < 0 ∧ 0 < J.b (Fin.last (K (Fin.last k)).len) s)) :
    (halfMember hm B hB J hJ sgn).HasPoints noPoint := by
  intro x hx hh
  obtain ⟨p, hp⟩ := (mem_halfTangle_iff hm B hB J hJ).1 hx
  obtain ⟨hcol, h0⟩ := isHorizontal_halfPiece (σ := (halfMember hm B hB J hJ sgn).toPBordSimplex)
    B hB _ _ _ _ (isPlaced_pointPiece hm B hB J hJ p)
    (fun y hy ↦ (mem_halfTangle_iff hm B hB J hJ).2 ⟨p, hy⟩) hp hh
  rcases h with h | h
  · have hl : (pointColour p).isLeft = true := h _
    cases hpc : pointColour p <;> simp [hpc] at hl hcol
  · have hbox := ((mem_boxFamily_snocFamily (K := fun i ↦ (K i).len) σ.I J x.2).1 hp.1).2
    rw [h0] at hbox
    exact h x.2.2 hbox

end Member

variable {k : ℕ} {K : Fin (k + 1) → SimplexCategory} {l : SimplexCategory}

/-- A selection missing an end of the time avoids zero altogether. -/
theorem halfInterval_avoids_zero {a : SimplexCategory} {ψ : a ⟶ ⦋1⦌}
    (h : ¬ Function.Surjective ψ.toOrderHom) (s : ExtSimplex l.len) :
    ¬ ((halfInterval l.len ψ).a 0 s < 0 ∧ 0 < (halfInterval l.len ψ).b (Fin.last a.len) s) := by
  show ¬ (4 * (((ψ.toOrderHom 0 : Fin 2) : ℕ) : ℝ) - 3 < 0 ∧
    0 < 4 * (((ψ.toOrderHom (Fin.last a.len) : Fin 2) : ℕ) : ℝ) - 1)
  rcases (Sub.not_surjective_edge_iff _).1 h with h | h <;> rw [h, h] <;> norm_num

/-- **The faces are drawn without horizontal points.** -/
theorem hasPoints_shiftedMember_noPoint {σ : LabelledSimplex (withRadius (halfPlanes k))
      (fun i : Fin (k + 0) ↦ (K i.castSucc).len) l.len}
    (hm : HasMargins (K := fun i ↦ K i.castSucc) σ.I (toColouredSpread σ))
    (ψ : K (Fin.last k) ⟶ ⦋1⦌) (φ : l ⟶ ⦋1⦌)
    (u : (smoothSignedTurnSet 0 k : SSet.{0}).obj (op l))
    (h : ¬ Function.Surjective ψ.toOrderHom ∨ HasStrandsAlone σ) :
    (shiftedMember hm ψ φ u).HasPoints noPoint :=
  BoxMove.hasPoints_moveMarked isMovedCondition_noPoint _
    (hasPoints_halfMember_noPoint hm _ _ _ _ _
      (h.symm.imp_right fun h s ↦ halfInterval_avoids_zero h s))

/-- **Over the faces the drawing is among the curves without horizontal points.** -/
theorem mem_regularCurves_halfReading {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (z : (((halfSource k ⋙ tensorRight (Δ[1] : SSet.{0})) ⋙
      tensorRight (signedTurns k)).obj K).obj L)
    (h : (halfFaces k).Mem z.1.1) :
    (regularCurves k).Mem (((halfReading k).app K).app L z).1 :=
  hasPoints_shiftedMember_noPoint (K := K.unop) z.1.1.1.2 z.1.1.2.down
    (SSet.stdSimplex.objEquiv z.1.2) z.2 h

/-- Over the faces and the centred minimum at the start the drawing has minima alone. -/
theorem mem_minimaCurves_halfReading {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (z : (((shiftedHalves (halfLower k).ι).toDiagram ⋙ tensorRight (signedTurns k)).obj K).obj L) :
    (minimaCurves k).Mem (((halfReading k).app K).app L (z.1.1, z.2)).1 := by
  obtain ⟨⟨w, hw⟩, u⟩ := z
  rcases hw with hw | ⟨⟨p, hp | ⟨f, hf⟩⟩, rfl⟩
  · exact regularCurves_le_minimaCurves k _ (mem_regularCurves_halfReading (w, u) hw)
  · exact regularCurves_le_minimaCurves k _
      (mem_regularCurves_halfReading (((shiftStart _).app K).app L p, u) hp)
  · subst hf
    let y : ((topCell k ⋙ tensorRight (signedTurns k)).obj K).obj L := (f, u)
    have e := congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app (shiftStart_halfReading_minimum
        (isStandardCell_halfCell (k := k) true)) K) L) y)
    exact e.symm ▸ (((minimumCell k).app K).app L (f, (forgetSign 0 k).app L u)).2

variable (k)

/-- **The drawing of the faces at every shift with the centred minimum at the start.** -/
def lowerReading : (shiftedHalves (halfLower k).ι).toDiagram ⋙ tensorRight (signedTurns k) ⟶
    (minimaCurves k).toDiagram :=
  Sub.lift ((Functor.whiskerRight (shiftedHalves (halfLower k).ι).ι (tensorRight (signedTurns k)) ≫
    halfReading k) ≫ (maximaCurves k).ι) (minimaCurves k) mem_minimaCurves_halfReading

/-- **It is the restriction of the drawing.** -/
theorem lowerReading_comp :
    lowerReading k ≫ Sub.homOfLE (minimaCurves_le_maximaCurves k) =
      Functor.whiskerRight (shiftedHalves (halfLower k).ι).ι (tensorRight (signedTurns k)) ≫
        halfReading k :=
  rfl

/-- The centred minimum at the start, among the faces with it. -/
abbrev lowerMinimum : topCell k ⟶ (shiftedHalves (halfLower k).ι).toDiagram :=
  Sub.lift (halfCell k true) (halfLower k) (mem_halfLower_halfCell k) ≫
    toShiftedPart (halfFaces k) (halfLower k).ι

/-- **On the centred minimum it is the cell of the minima of the turns.** -/
theorem lowerReading_minimum :
    Functor.whiskerRight (lowerMinimum k) (tensorRight (signedTurns k)) ≫ lowerReading k =
      Functor.whiskerLeft (topCell k) ((tensoringRight SSet.{0}).map (forgetSign 0 k)) ≫
        minimumCell k := by
  rw [← cancel_mono (Sub.homOfLE (minimaCurves_le_maximaCurves k)), Category.assoc,
    lowerReading_comp, Category.assoc,
    ← shiftStart_halfReading_minimum (isStandardCell_halfCell (k := k) true), ← Category.assoc,
    ← Functor.whiskerRight_comp]
  rfl

end TangleGeneral.DimensionOne
