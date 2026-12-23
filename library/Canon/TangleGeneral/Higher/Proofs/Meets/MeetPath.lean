import Canon.TangleGeneral.Higher.Proofs.Meets.OldShear

/-!
# The moved configurations over the parameters of a meet

At each frame of a meet with the identity one map is chosen whose shifted slopes are positive near
the rows, smoothly in the frame.  Over the parameters of the meet the paths to its squeeze move the
configurations of births and their moving long boxes, and carry along the sheared mark with the
weights of the diagonal factors.  The moved members are squeezed births, so they are placed.

## Main definitions

* `TangleGeneral.Higher.meetMap p hone`: **the chosen map at a frame of the meet.**
* `TangleGeneral.Higher.meetValue hone`: the map over the parameters.
* `TangleGeneral.Higher.meetPairFamily`, `meetMovingFamily`: the moved families.
* `TangleGeneral.Higher.meetMarks`: their marks.

## Main results

* `TangleGeneral.Higher.meetMap_spec`: what the map satisfies.
* `TangleGeneral.Higher.meetMarks_apply`: the marks are the squeezed marks.
* `TangleGeneral.Higher.isPlacedOver_meetPairFamily`, `isPlacedOver_meetMovingFamily`: placed.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set
open HigherBord HigherTangle HigherCat
open CobordismGeneral.Generation (cubeIndex cubePairIndex cubeRegion)
open TangleGeneral.Generation (pairIntervals smoothPart edgeTime contDiff_edgeTime)
open TangleGeneral.Values (shape corepToRepresentable)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {ι : Type*} [Finite ι] {p : Fin (n + 2)}
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  (hone : ∃ a, g a = 1)

/-! ### The map -/

/-- The dual framing of the chosen map. -/
def meetFraming : ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) →
    (Fin (rowCount p) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) :=
  (exists_contDiffOn_shiftedSlope hone meetConeBound).choose

variable (p) in
/-- The factor of the chosen map. -/
def meetMapFactor : ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) → ℝ :=
  (exists_contDiffOn_shiftedSlope (p := p) hone meetConeBound).choose_spec.choose

variable (p) in
/-- **The chosen map at a frame of the meet.** -/
def meetMap (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  meetLinear p D (meetFraming hone D) (meetMapFactor p hone D)

/-- **Its framing is dual, its factor positive, and its shifted slopes are positive near the
rows.** -/
theorem meetMap_spec {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hD : D ∈ meetFrames p g) :
    IsMeetDual p g D (meetFraming hone D) ∧ 0 < meetMapFactor p hone D ∧
      ∀ i, IsPositiveNearRows p (shiftedSlope (g i) (meetMap p hone D)) meetConeBound :=
  (exists_contDiffOn_shiftedSlope hone meetConeBound).choose_spec.choose_spec.2.2 D hD

/-- It pairs positively on the rows. -/
theorem exists_isRowPositive_meetMap {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hD : D ∈ meetFrames p g) : ∃ δ, IsRowPositive p (meetMap p hone D) δ := by
  obtain ⟨a, ha⟩ := id hone
  obtain ⟨hL, hδ, -⟩ := meetMap_spec hone hD
  exact ⟨_, isRowPositive_meetLinear (ha ▸ hL a) hδ⟩

/-- It is smooth in the frame. -/
theorem contDiffOn_meetMap : ContDiffOn ℝ ∞ (meetMap p hone) (meetFrames p g) := by
  obtain ⟨hL, hδ, -⟩ :=
    (exists_contDiffOn_shiftedSlope hone meetConeBound).choose_spec.choose_spec
  exact ((contDiff_id.contDiffOn.clm_comp hL).clm_comp contDiffOn_const).add
    (hδ.smul contDiffOn_const)

/-! ### Over the parameters -/

/-- **The chosen map over the parameters.** -/
abbrev meetValue {L : SimplexCategoryᵒᵖ} (z : (meetFrameSet p g : SSet.{0}).obj L)
    (y : Fin (L.unop.len + 1) → ℝ) :
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  startValue (meetMap p hone) z y

variable {L L' : SimplexCategoryᵒᵖ} (z : (meetFrameSet p g : SSet.{0}).obj L)

/-- It is smooth. -/
theorem contDiff_meetValue : ContDiff ℝ ∞ (meetValue hone z) :=
  contDiff_startValue (isOpen_meetFrames p g) (contDiffOn_meetMap hone) z

/-- It pairs positively on the rows. -/
theorem exists_isRowPositive_meetValue (y : Fin (L.unop.len + 1) → ℝ) :
    ∃ δ, IsRowPositive p (meetValue hone z y) δ :=
  exists_isRowPositive_meetMap hone (smoothPoint z (toSimplex y)).2

/-- It is natural. -/
theorem meetValue_map (φ : L ⟶ L') (s : ExtSimplex L'.unop.len) :
    meetValue hone ((meetFrameSet p g : SSet.{0}).map φ z) s.1 =
      meetValue hone z (ExtSimplex.map φ.unop.toOrderHom s).1 :=
  startValue_map _ φ z s

/-- It is the chosen map at the starting frame. -/
theorem meetValue_eq (s : ExtSimplex L.unop.len) :
    meetValue hone z s.1 = meetMap p hone (startDir (smoothPoint z s).1) := by
  rw [meetValue, startValue, toSimplex_val]

/-! ### The families -/

variable (p) in
/-- **The moved configurations.** -/
abbrev meetPairFamily : MemberFamily k (n + 1) (meetFrameSet p g : SSet.{0}) :=
  movedPairFamily (meetInclusion p g) (fun z ↦ meetValue hone z)
    (fun z ↦ contDiff_meetValue hone z) (fun z ↦ exists_isRowPositive_meetValue hone z)
    fun φ z s ↦ meetValue_map hone z φ s

variable (p) in
/-- **The moved long boxes.** -/
abbrev meetMovingFamily : MemberFamily k (n + 1) ((meetFrameSet p g : SSet.{0}) ⊗ Δ[1]) :=
  (movingFamily (meetInclusion p g) true).linearEnd
    (fun z q ↦ squeezePath p (meetValue hone z.1 q.1) q.2)
    (fun z ↦ contDiff_squeezePath (contDiff_meetValue hone z.1)
      (exists_isRowPositive_meetValue hone z.1))
    (fun z w ↦ isUnit_squeezePath (exists_isRowPositive_meetValue hone z.1 w.1).choose_spec w.2)
    (fun φ z s t ↦ congrArg (fun B ↦ squeezePath p B t) (meetValue_map hone z.1 φ s))
    fun _ _ ↦ squeezePath_zero _

/-- The moved configurations are squeezed births. -/
theorem isSqueezedBirth_meetPairFamily :
    ((meetPairFamily p hone).member z).IsSqueezedBirth p (pairAxisProfile true fun _ ↦ 0)
      fun s ↦ ((pairFamily (meetInclusion p g) true).member z).dir s.1 :=
  isSqueezedBirth_movedPair (meetInclusion p g) (fun z ↦ meetValue hone z)
    (fun z ↦ contDiff_meetValue hone z) (fun z ↦ exists_isRowPositive_meetValue hone z) z
    (fun _ ↦ ⟨zero_le_one, le_rfl⟩) contDiff_const

/-- The moved long boxes are squeezed births. -/
theorem isSqueezedBirth_meetMovingFamily
    (y : ((meetFrameSet p g : SSet.{0}) ⊗ Δ[1] : SSet.{0}).obj L) :
    ((meetMovingFamily p hone).member y).IsSqueezedBirth p
      (pairAxisProfile true (edgeTime L.unop (SSet.stdSimplex.objEquiv y.2)))
      fun s ↦ ((movingFamily (meetInclusion p g) true).member y).dir s.1 :=
  (isFlatBirth_movingFamily (meetInclusion p g) true y).isSqueezedBirth_linearImage
    (A := meetValue hone y.1)
    (P := fun q ↦ squeezePath p (meetValue hone y.1 q.1) q.2)
    (fun _ ↦ rfl) (exists_isRowPositive_meetValue hone y.1)
    (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    (contDiff_squeezePath (contDiff_meetValue hone y.1)
      (exists_isRowPositive_meetValue hone y.1))
    (fun w ↦ isUnit_squeezePath (exists_isRowPositive_meetValue hone y.1 w.1).choose_spec w.2)
    (fun _ ↦ squeezePath_zero _) contDiff_const

/-- **The moved configurations are placed.** -/
theorem isPlacedOver_meetPairFamily :
    (meetPairFamily p hone).IsPlacedOver (pairIntervals (𝟙 (cubePairIndex (k + n))))
      ((shape (cubeRegion (k + n))).ι ≫ corepToRepresentable _) :=
  fun x z ↦ (isSqueezedBirth_meetPairFamily hone z).isPlaced_sheet
    (contDiff_pairAxisProfile true contDiff_const) (isPairPlaced_pairIntervals x.1.unop x.2)

/-- **The moved long boxes are placed.** -/
theorem isPlacedOver_meetMovingFamily :
    (meetMovingFamily p hone).IsPlacedOver (fun l ↦ longIntervals (k + n) l) (𝟙 _) :=
  fun x z ↦ (isSqueezedBirth_meetMovingFamily hone z).isPlaced_sheet
    (contDiff_pairAxisProfile true (contDiff_edgeTime _ _))
    (isPairPlaced_longIntervals x.down true fun _ ↦
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)

/-! ### The marks -/

/-- The diagonal factors of the chosen map give continuous weights. -/
theorem continuousOn_squeezeWeights_meetMap :
    ContinuousOn (fun D ↦ squeezeWeights p (meetMap p hone D)) (meetFrames p g) := fun D hD ↦ by
  obtain ⟨δ, h⟩ := exists_isRowPositive_meetMap hone hD
  refine ContinuousAt.comp_continuousWithinAt (g := squeezeWeights p)
    (f := meetMap p hone) ?_ ((contDiffOn_meetMap hone).continuousOn D hD)
  refine continuousAt_pi.2 (Fin.lastCases ?_ fun r ↦ ?_)
  · simp only [squeezeWeights, Fin.snoc_last]
    exact continuousAt_const
  · simp only [squeezeWeights, Fin.snoc_castSucc]
    exact continuousAt_const.mul
      ((contDiffAt_squeezeScale h r).continuousAt.log (h.squeezeScale_pos r).ne')

/-- The weights over the parameters. -/
def meetWeights : (meetFrameSet p g : SSet.{0}) ⟶
    ContinuousMap.yonedaPresheaf extSimplexTop (Fin (k + (n + 2)) → ℝ) :=
  startValues (fun D ↦ squeezeWeights p (meetMap p hone D))
    (continuousOn_squeezeWeights_meetMap hone)

variable (v : Mark k (n + 1))

/-- The sheared marks over the parameters. -/
abbrev meetShearMarks : (meetFrameSet p g : SSet.{0}) ⟶
    ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (n + 1)) :=
  shearMarks (fun z ↦ meetValue hone z) (fun z ↦ contDiff_meetValue hone z)
    (fun z ↦ exists_isRowPositive_meetValue hone z) (fun φ z s ↦ meetValue_map hone z φ s) v

/-- **The marks of the moved families**: the sheared marks carried to the end of the paths. -/
abbrev meetMarks : (meetFrameSet p g : SSet.{0}) ⟶
    ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (n + 1)) :=
  squeezedMarks (fun z ↦ meetValue hone z) (fun z ↦ contDiff_meetValue hone z)
    (fun z ↦ exists_isRowPositive_meetValue hone z) (fun φ z s ↦ meetValue_map hone z φ s)
    (meetWeights hone) (meetShearMarks hone v)

/-- **They are the squeezed marks.** -/
theorem meetMarks_apply (s : ExtSimplex L.unop.len) :
    (show C(ExtSimplex L.unop.len, Mark k (n + 1)) from (meetMarks hone v).app L z) s =
      squeezeMark p (meetMap p hone (startDir (smoothPoint z s).1)) v := by
  let F := fun B A' : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) ↦
    (markTwistAction k (n + 1)).act (timesEuclid (horizontalLift B)) (shearRowMark p A' v)
  show (((F (squeezePath p (meetValue hone z s.1) 1) (meetValue hone z s.1)).1,
    (F (squeezePath p (meetValue hone z s.1) 1) (meetValue hone z s.1)).2.1,
    (F (squeezePath p (meetValue hone z s.1) 1) (meetValue hone z s.1)).2.2 +
        (1 : ℝ) • squeezeWeights p (meetMap p hone (startDir (smoothPoint z s).1))) :
      Mark k (n + 1)) = _
  rw [squeezePath_one, meetValue_eq, one_smul]
  rfl

end TangleGeneral.Higher

end
