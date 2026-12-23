import Canon.TangleGeneral.Higher.Proofs.Charts.Coordinates
import Canon.TangleGeneral.Higher.Proofs.Meets.Instance
import Canon.TangleGeneral.Higher.Proofs.Pairs.CentredPairs
import Canon.TangleGeneral.Higher.Proofs.StepLocal.MiddleOneNew
import Canon.TangleGeneral.Higher.Proofs.StepLocal.MorseLocal

/-!
# The first cells of the step of births at a meet

In the meet of slope classes at an axis below the top, one of them with unchanged coordinates, the
new data of the middle are Morse data which are positive where the rows are stationary.  So on
every axis the tangles with aligned Morse charts include locally in the middle of the step in the
meet, and a cell of such tangles which is read by a weak equivalence attaches the middle when the
slots are read by weak equivalences.  Below the top they are read by the turns scaled by the
weights, in the frames of the meet.

## Main definitions

* `TangleGeneral.Higher.middleMeet`: the meet inside the middle of the step.

## Main results

* `TangleGeneral.Higher.isLocal_morseChartSub_meet`: **Morse charts are local in the middle.**
* `TangleGeneral.Higher.exists_isAttached_meetCell_of_reading`: the first cells under any reading.
* `TangleGeneral.Higher.exists_isAttached_meetCell`: **the first cells attach the middle.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon.Bordism HigherBord HigherTangle
open CobordismGeneral
open HigherCat (extSimplexTop)
open CobordismGeneral.Generation (cubeIndex rowDir)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Sub IsLocal)
open TangleGeneral.Generation (IsAttached OffBoundary slotPart)
open TangleGeneral.Continuous
open scoped Matrix

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

/-- **An image of a cell is read as its members**: the values at the centres of its new images
are those at the marked points of the cell. -/
theorem IsCentredStep.readingIn_eq_of_cell {N : ℕ} {F : Local.Diagram N} {M : PointMarking F}
    {W : Sub F} (h : IsCentredStep M W) {R : Type} [TopologicalSpace R] (v : M.PointValue R)
    {A : Set R} (hA : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
      (z : (F.obj K).obj L) (q : M.Point z), W.Mem z → v.value z q ∈ A)
    {a : Fin N → SimplexCategory} (ha : HigherCat.cellIndex N N = a) {S : SSet.{0}}
    (φ : HigherCat.representable.{0} a ⋙ tensorRight S ⟶ F)
    (hφ : ∀ (L : SimplexCategoryᵒᵖ) (u : S.obj L),
      W.Mem ((φ.app (op a)).app L (ULift.up (𝟙 _), u)))
    (hnew : ∀ (L : SimplexCategoryᵒᵖ) (u : S.obj L),
      ¬ M.unmarked.Mem ((φ.app (op a)).app L (ULift.up (𝟙 _), u)))
    {R' : Type*} (Φ : A → R')
    (f : ∀ (L : SimplexCategoryᵒᵖ), S.obj L → ExtSimplex L.unop.len → R')
    (hval : ∀ (L : SimplexCategoryᵒᵖ) (u : S.obj L) y (t : ExtSimplex L.unop.len)
      (hy : M.IsPoint ((φ.app (op a)).app L (ULift.up (𝟙 _), u)) y t),
      Φ ⟨v.value _ ⟨(y, t), hy⟩, hA _ _ (hφ L u)⟩ = f L u t)
    {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} a ⋙ tensorRight S).obj K).obj L)
    (hz : (φ.app K).app L z ∈ (Generation.newPart h.mem_of_simplicial K).obj L)
    (t : ExtSimplex L.unop.len) :
    Φ ((show C(ExtSimplex L.unop.len, A) from
      (h.readingIn v hA K).app L ⟨_, hz⟩) t) = f L z.2 t := by
  subst ha
  rw [h.readingIn_app_cell v hA φ (mem_app_of_mem_cell W rfl φ hφ) hnew z hz]
  let u := (h.cellMembers φ (mem_app_of_mem_cell W rfl φ hφ) hnew).app L z.2
  have hy := h.isPoint_centre u t
  exact (congrArg Φ (Subtype.ext
    (h.cellReadingIn_apply v hA φ (mem_app_of_mem_cell W rfl φ hφ) hnew z.2 hy))).trans
    (hval L z.2 _ t hy)

section Meet

variable {k n : ℕ}

variable (k n) in
/-- **A meet inside the middle** of its step. -/
abbrev middleMeet (g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (j : ℕ) (s : Finset ℕ) :
    MarkCondition k (n + 1) (Mark k n) :=
  (middleCondition k n j).inter (slopeMeet k n g j s) rfl

/-- The standard slopes of the labels of a frame are those of the times, each times a positive
factor, at the directions before the last. -/
theorem slope_slopeLabels_eq {U : Set (Canon.Bordism.Ambient (n + 1))}
    {x : Canon.Bordism.Ambient (n + 1)}
    {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)} (hc : IsFrameChart U x f c)
    (w : Mark k n) (u : Fin (n + 1) → ℝ) (d : Fin n) :
    (slopeData (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
      (criticalData c (slopeLabels w f))).slope u d.castSucc =
        Real.exp (w.2.2 (Fin.natAdd k d.castSucc) / 2) *
          (criticalData c (readLabels w f)).slope u d.castSucc := by
  show frameMap (rowVectors 1 (normalFrame w.2.2 f)) u d.castSucc =
    _ * fderiv ℝ (fun ξ ↦ (c ξ).2) 0 u d.castSucc
  rw [hc.fderiv_snd, frameMap_apply, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [rowVectors, Fin.snoc_castSucc, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
    normalFrame]
  show u b * (Real.exp (w.2.2 (Fin.natAdd k d).castSucc / 2) *
    coordVector (f b) (Fin.natAdd k d).castSucc) = _
  rw [show (Fin.natAdd k d).castSucc = Fin.natAdd k d.castSucc from rfl, coordVector_natAdd]
  ring

variable {p : Fin (n + 1)} {g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {s : Finset ℕ}

/-- **The new data of the middle in a meet with the identity are positive where the rows are
stationary.** -/
theorem hasFrameData_rows_of_middleMeet (hp : (p : ℕ) < n) (hone : ∃ i : s, g i = 1)
    {U : Set (Canon.Bordism.Ambient (k + (n + 1)))} {e : Canon.Bordism.Ambient (k + (n + 1))}
    {w : Mark k n} (h : (middleMeet k n g ((p : ℕ) + 1) s).Good U e w) :
    HasFrameData (fun J : CriticalData (n + 1) ↦ J.IsInFiltration ((p : ℕ) + 1) ∨
      ∀ u, u ≠ 0 → (∀ i : Fin ((p : ℕ) + 1), J.slope u (rowDir i) = 0) → 0 < J.hessian u u)
      U e w := by
  obtain ⟨⟨i₀, hi₀⟩, hg₀ : g i₀ = 1⟩ := hone
  intro f hf c hc hcrit
  set J₀ := criticalData c (readLabels w f)
  refine (em (J₀.IsInFiltration ((p : ℕ) + 1))).imp id fun hnot ↦ fun u hu hrows ↦ ?_
  have hm := CriticalData.IsBeforeBirths.isMorse_of_not (h.1 f hf c hc hcrit) hnot
  have hreg₀ := Generation.isRegular_criticalData hc.contDiffAt_snd (readLabels w f)
  set J := slopeData (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (criticalData c (slopeLabels w f))
  have hs : J.IsMorseSlope ((p : ℕ) + 1) := by
    refine (((hg₀ ▸ slopeCondition_of_slopeMeet h.2 hi₀ :
      (slopeCondition k n 1 ((p : ℕ) + 1)).Good U e w) f hf c hc hcrit).resolve_left fun h' ↦
        hnot (CriticalData.IsInFiltration.congr (J := J) rfl rfl (fun _ _ ↦ rfl) h')).2.1
  let R : Matrix (Fin ((p : ℕ) + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun a b ↦ J.slope (Pi.single b 1) (rowDir a)
  have hlin : ∀ u, J.slope u = frameMap (rowVectors 1 (normalFrame w.2.2 f)) u := fun u ↦ rfl
  have hR : ∀ u a, (R *ᵥ u) a = J.slope u (rowDir a) := fun u a ↦ by
    simp only [R, hlin, frameMap_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by simp [Pi.single_apply, mul_comm]
  have hform := (isAlignedForm_of_isMorseSlope (J := J)
    ⟨hreg₀.hessian_eq, hreg₀.transpose_eq, hreg₀.cubic_smul⟩
    (CriticalData.IsMorse.congr (J := J₀) rfl rfl hm) (Nat.succ_le_of_lt hp) hR hs).2.1
  refine (hform.pos_rows (funext fun a ↦ ?_) hu).trans_eq (hreg₀.hessian_eq u u).symm
  have hd : (rowDir a : Fin (n + 1)) = Fin.castSucc ⟨n + a - ((p : ℕ) + 1), by omega⟩ :=
    Fin.ext (by simp [Generation.val_rowDir])
  have e := slope_slopeLabels_eq hc w u ⟨n + a - ((p : ℕ) + 1), by omega⟩
  rw [← hd] at e
  rw [hR, e, hrows a, mul_zero]
  rfl

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}

/-- **The tangles with Morse charts in a meet are local among one new point** in the middle of
its step. -/
theorem isLocal_morseChartSub_meet (hone : ∃ i : s, g i = 1)
    (hU : morseChartSub π (middleMeet k n g ((p : ℕ) + 1) s)
      (filtrationCondition k n ((p : ℕ) + 1)) ((p : ℕ) + 1) ≤
        middleOneSub ((p : ℕ) + 1) π (slopeMeet k n g ((p : ℕ) + 1) s)) :
    IsLocal (Sub.homOfLE hU) := by
  have e : middleOneSub ((p : ℕ) + 1) π (middleMeet k n g ((p : ℕ) + 1) s) =
      middleOneSub ((p : ℕ) + 1) π (slopeMeet k n g ((p : ℕ) + 1) s) :=
    middleOneSub_congr fun hm ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hm, h⟩⟩
  have hG : (middleMeet k n g ((p : ℕ) + 1) s).IsOpenCondition :=
    (isOpenCondition_middleCondition _ _ _).inter isOpenCondition_slopeMeet rfl
  revert hU
  rw [← e]
  exact fun _ ↦ isLocal_morseChartSub_le_middleOneSub hG (fun h ↦ h.1)
    (fun h ↦ ⟨good_middleCondition_of_filtrationCondition h, slopeMeet_of_filtrationCondition h⟩)
    (isLocal_morseChartSub hG (Nat.succ_le_succ (Nat.lt_succ_iff.1 p.isLt)) (fun h ↦ h.1)
      fun hj {_ _ _} h ↦ hasFrameData_rows_of_middleMeet hj hone h)

end Meet

variable {k m : ℕ} {p : Fin (m + 2)}
  {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}

/-- The middle of the step in a meet holds its tangles with Morse charts. -/
theorem morseChartSub_middleMeet_le_birthMiddle :
    morseChartSub (baseMap 0 k (m + 2)) (middleMeet k (m + 1) g ((p : ℕ) + 1) s)
      (filtrationCondition k (m + 1) ((p : ℕ) + 1)) ((p : ℕ) + 1) ≤
        birthMiddle p (isCentreCondition_mem
          (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))) :=
  fun _ _ z h ↦ ⟨markedSub_mono (G := middleMeet k (m + 1) g ((p : ℕ) + 1) s) (fun h ↦ h.1) z h.1,
    h.2.imp_right fun hc ↦ ⟨hc.1,
      markedSub_mono (G := middleMeet k (m + 1) g ((p : ℕ) + 1) s) (fun h ↦ h.2) z h.1⟩⟩

/-- The tangles with Morse charts in a meet are a centred step over the step before. -/
theorem isCentredStep_morseChartSub_meet :
    IsCentredStep (newMarking (baseMap 0 k (m + 2))
      (filtrationCondition k (m + 1) ((p : ℕ) + 1)))
      (morseChartSub (baseMap 0 k (m + 2)) (middleMeet k (m + 1) g ((p : ℕ) + 1) s)
        (filtrationCondition k (m + 1) ((p : ℕ) + 1)) ((p : ℕ) + 1)) :=
  isCentredStep_morseChartSub (isGoodOffHorizontal_classCondition _ _)
    (G := middleMeet k (m + 1) g ((p : ℕ) + 1) s)
    (fun h ↦ ⟨good_middleCondition_of_filtrationCondition h, slopeMeet_of_filtrationCondition h⟩) _

/-- **The first cells attach the middle under a reading**: a cell of tangles with aligned Morse
charts in the meet, new at the cell, read by a weak equivalence, when each slot is read by one. -/
theorem exists_isAttached_meetCell_of_reading (hone : ∃ i : s, g i = 1) {S : SSet.{0}}
    (φ : HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight S ⟶
      (birthMiddle p (isCentreCondition_mem
        (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).toDiagram)
    (hφ : ∀ (L : SimplexCategoryᵒᵖ) (u : S.obj L),
      (morseChartSub (baseMap 0 k (m + 2)) (middleMeet k (m + 1) g ((p : ℕ) + 1) s)
        (filtrationCondition k (m + 1) ((p : ℕ) + 1)) ((p : ℕ) + 1)).Mem
          (((φ ≫ (birthMiddle p _).ι).app (op (cubeIndex (k + m + 2)))).app L
            (ULift.up (𝟙 _), u)))
    (hnew : ∀ (L : SimplexCategoryᵒᵖ) (u : S.obj L),
      ¬ (markedPart k (m + 1) ((p : ℕ) + 1)).Mem
        (((φ ≫ (birthMiddle p _).ι).app (op (cubeIndex (k + m + 2)))).app L
          (ULift.up (𝟙 _), u)))
    {Y : Type} [TopologicalSpace Y] (ρ : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop Y)
    (hρ : Canon.IsWeakEquivalence ρ)
    (r : ∀ K, (Generation.newPart
      (isCentredStep_morseChartSub_meet (p := p) (g := g) (s := s)).mem_of_simplicial K :
        SSet.{0}) ⟶ ContinuousMap.yonedaPresheaf extSimplexTop Y)
    (hread : ∀ {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
      (z : ((HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight S).obj K).obj L)
      (hz : ((φ ≫ (birthMiddle p _).ι).app K).app L z ∈ (Generation.newPart
        (isCentredStep_morseChartSub_meet (p := p) (g := g) (s := s)).mem_of_simplicial K).obj L),
      (r K).app L ⟨_, hz⟩ = ρ.app L z.2)
    (hr : ∀ (K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ)
      (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) K),
      Canon.IsWeakEquivalence
        ((slotPart (isCentredStep_morseChartSub_meet (p := p) (g := g) (s := s)).mem_of_simplicial
          (isCentredStep_morseChartSub_meet (p := p) (g := g) (s := s)).slotMap t).ι ≫ r K)) :
    ∃ w₀, IsAttached
      (Functor.whiskerRight (HigherCat.representableBoundaryι.{0} (cubeIndex (k + m + 2)))
        (tensorRight S)) w₀ φ
      (Sub.homOfLE (markedPart_le_birthMiddle (p := p) (isCentreCondition_mem
        (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))))) := by
  let M := newMarking (baseMap 0 k (m + 2)) (filtrationCondition k (m + 1) ((p : ℕ) + 1))
  let U₀ := morseChartSub (baseMap 0 k (m + 2)) (middleMeet k (m + 1) g ((p : ℕ) + 1) s)
    (filtrationCondition k (m + 1) ((p : ℕ) + 1)) ((p : ℕ) + 1)
  let U := birthMiddle p (isCentreCondition_mem
    (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))
  have h₀ : IsCentredStep M U₀ := isCentredStep_morseChartSub_meet
  suffices ∀ (V : Sub (markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))))
      (_ : V = M.unmarked) (hVU : V ≤ U),
      ∃ w₀, IsAttached (Functor.whiskerRight
        (HigherCat.representableBoundaryι.{0} (cubeIndex (k + m + 2))) (tensorRight S)) w₀ φ
        (Sub.homOfLE hVU) from
    this _ (unmarked_newMarking_filtrationCondition _).symm _
  rintro _ rfl hVU
  refine h₀.isAttached_of_subStep morseChartSub_middleMeet_le_birthMiddle
    (isLocal_morseChartSub_meet (n := m + 1) hone _)
    (cellIndex_eq_cubeIndex (k + m + 2)) φ (fun z ↦ ?_) (fun L u hu ↦ ?_)
    ρ hρ r hr fun K L z hz ↦ hread z hz
  · exact mem_app_of_mem_cell _ (cellIndex_eq_cubeIndex (k + m + 2)) (φ ≫ U.ι) hφ z
  · exact hnew L u ((unmarked_newMarking_filtrationCondition _).le _ hu)

/-- **The first cells attach the middle at a meet**: a cell of tangles with aligned Morse charts
in the meet, new at the cell, whose scaled turns at the new points are given by a weak
equivalence, when these read each slot by a weak equivalence. -/
theorem exists_isAttached_meetCell (hone : ∃ i : s, g i = 1) {S : SSet.{0}}
    (φ : HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight S ⟶
      (birthMiddle p (isCentreCondition_mem
        (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).toDiagram)
    (hφ : ∀ (L : SimplexCategoryᵒᵖ) (u : S.obj L),
      (morseChartSub (baseMap 0 k (m + 2)) (middleMeet k (m + 1) g ((p : ℕ) + 1) s)
        (filtrationCondition k (m + 1) ((p : ℕ) + 1)) ((p : ℕ) + 1)).Mem
          (((φ ≫ (birthMiddle p _).ι).app (op (cubeIndex (k + m + 2)))).app L
            (ULift.up (𝟙 _), u)))
    (hnew : ∀ (L : SimplexCategoryᵒᵖ) (u : S.obj L),
      ¬ (markedPart k (m + 1) ((p : ℕ) + 1)).Mem
        (((φ ≫ (birthMiddle p _).ι).app (op (cubeIndex (k + m + 2)))).app L
          (ULift.up (𝟙 _), u)))
    (ρ : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop
      {γ : CapTurn k (m + 1) //
        startDir (CapTurn.frames γ) ∈ meetFrames p fun i : s ↦ g i})
    (hρ : Canon.IsWeakEquivalence ρ)
    (hval : ∀ (L : SimplexCategoryᵒᵖ) (u : S.obj L) y (t : ExtSimplex L.unop.len)
      (hy : (newMarking (baseMap 0 k (m + 2))
        (filtrationCondition k (m + 1) ((p : ℕ) + 1))).IsPoint
          (((φ ≫ (birthMiddle p _).ι).app (op (cubeIndex (k + m + 2)))).app L
            (ULift.up (𝟙 _), u)) y t),
      (meetTurnValue _).value _ ⟨(y, t), hy⟩ =
        ((show C(ExtSimplex L.unop.len, {γ : CapTurn k (m + 1) //
            startDir (CapTurn.frames γ) ∈ meetFrames p fun i : s ↦ g i}) from
          ρ.app L u) t).1)
    (hr : ∀ (K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ)
      (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) K),
      Canon.IsWeakEquivalence
        ((slotPart (isCentredStep_morseChartSub_meet (p := p) (g := g) (s := s)).mem_of_simplicial
          (isCentredStep_morseChartSub_meet (p := p) (g := g) (s := s)).slotMap t).ι ≫
          meetTurnReading (G := middleMeet k (m + 1) g ((p : ℕ) + 1) s)
            (g := fun i : s ↦ g i) hone id
            (fun h ↦ ⟨h.1, fun i ↦ slopeCondition_of_slopeMeet h.2 i.2⟩)
            (isCentredStep_morseChartSub_meet (p := p) (g := g) (s := s))
            (PointMarking.onePointSub_le _) K)) :
    ∃ w₀, IsAttached
      (Functor.whiskerRight (HigherCat.representableBoundaryι.{0} (cubeIndex (k + m + 2)))
        (tensorRight S)) w₀ φ
      (Sub.homOfLE (markedPart_le_birthMiddle (p := p) (isCentreCondition_mem
        (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))))) :=
  exists_isAttached_meetCell_of_reading hone φ hφ hnew ρ hρ _ (fun {_ _} z hz ↦
    ContinuousMap.ext fun t ↦ Subtype.ext
      (isCentredStep_morseChartSub_meet.readingIn_eq_of_cell (meetTurnValue _) (fun z x hz ↦
          mem_meetFrames_of_mem_birthMiddle hone z x
            (morseChartSub_middleMeet_le_birthMiddle z hz))
        (cellIndex_eq_cubeIndex (k + m + 2)) (φ ≫ (birthMiddle p _).ι) hφ
        (fun L u hu ↦ hnew L u ((unmarked_newMarking_filtrationCondition _).le _ hu))
        Subtype.val
        (fun L u t ↦ ((show C(ExtSimplex L.unop.len, {γ : CapTurn k (m + 1) //
            startDir (CapTurn.frames γ) ∈ meetFrames p fun i : s ↦ g i}) from
          ρ.app L u) t).1) hval z hz t)) hr

end TangleGeneral.Higher
