import Canon.TangleGeneral.Higher.Proofs.Pairs.FlatMirroredBirths
import Canon.TangleGeneral.Higher.Proofs.Pairs.FlippedMarks
import Canon.TangleGeneral.Higher.Proofs.Pairs.MirroredCells
import Canon.TangleGeneral.Higher.Proofs.Pairs.PairBirth

/-!
# The mirrored configurations with the covector at the axis negated are mirrored births

The cubic of the second chirality falls through its inflection.  So with the covector at the axis
negated the mirrored configurations over the parameters and their moving long boxes lie in the
step two above the axis, and at each parameter their readings in the plane are mirrored births
there.

## Main definitions

* `TangleGeneral.Higher.flippedBirthCells`, `flippedBirthBox`: **the maps into the step.**

## Main results

* `TangleGeneral.Higher.exists_isMirroredBirth_flippedBirthCells`: **they are mirrored births.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherBord HigherTangle HigherCat
open CobordismGeneral.Generation (cubeIndex cubeFaces)
open CobordismGeneral.Values (mirrorRegion)
open TangleGeneral.Generation (edgeTime edgeTime_const contDiff_edgeTime chirality)
open TangleGeneral.Continuous (constMark)
open TangleGeneral.Values (shape plane cubeReading IsMirroredBirth mirrorLongValue)
open Canon (mapSpace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

/-- A critical point of the cubic of the second chirality is Morse, or flat with a negative third
derivative. -/
theorem pairAxisProfile_morse_or_falling {l : ℕ} (T : (Fin (l + 1) → ℝ) → ℝ)
    (σ : Fin (l + 1) → ℝ) (X : ℝ) :
    deriv (deriv fun t ↦ pairAxisProfile false T (t, σ)) X < 0 ∨
      0 < deriv (deriv fun t ↦ pairAxisProfile false T (t, σ)) X ∨
      (deriv (deriv fun t ↦ pairAxisProfile false T (t, σ)) X = 0 ∧
        iteratedDeriv 3 (fun t ↦ pairAxisProfile false T (t, σ)) X < 0) := by
  rw [(deriv_pairAxisProfile false T σ X).2.1, (deriv_pairAxisProfile false T σ X).2.2]
  simp only [chirality, Bool.false_eq_true, ↓reduceIte]
  rcases lt_trichotomy X 0 with h | rfl | h
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr ⟨by norm_num, by norm_num⟩)
  · exact Or.inl (by linarith)

/-- The cell of the cube as functions on its faces is the representable. -/
theorem cellCorep_cubeIndex (j : ℕ) :
    Values.cellCorep (cubeIndex (j + 2)) = representableToCorep _ := by
  refine IsIso.inv_eq_of_hom_inv_id ?_
  rfl

/-- **On the long box the mirrored grid has the intervals of the configuration.** -/
theorem mirrorGrid_comp_cubeLongMap {j l : ℕ} {K : Fin (j + 2) → SimplexCategory}
    (g : K ⟶ cubeIndex (j + 2)) :
    Generation.faceIntervals (Generation.mirrorGrid j) (g ≫ cubeLongMap j) l =
      fun i ↦ (longIntervals j l i).reindex (g i).toOrderHom := by
  have e : g ≫ cubeLongMap j =
      (g ≫ eqToHom (Generation.cellIndex_eq_cubeIndex j).symm) ≫ Generation.longMap j := by
    simp [Generation.longMap, Generation.cellCube]
    rfl
  refine Eq.trans ?_ (funext fun i ↦ (longIntervals_reindex g i).symm)
  rw [e, Generation.mirrorGrid_comp_longMap, Generation.pairIntervals_comp_longMap]

variable {k n : ℕ} {p : Fin (n + 2)}

/-- The tangles of flat births of this chirality with the covector at the axis negated are in the
step two above the axis. -/
theorem Member.IsFlatBirth.tangle_constMark_flipAxis_mem_markedPart
    {d : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    {M : Member k (n + 1) L.unop.len} {T : (Fin (L.unop.len + 1) → ℝ) → ℝ}
    {I : ∀ i, IntSimplex (d.unop i).len L.unop.len}
    (h : M.IsFlatBirth p (pairAxisProfile false T)) (hT : ContDiff ℝ ∞ T)
    (hP : IsPairPlaced (j := k + n) I (pairAxisProfile false T)) (hp : (p : ℕ) ≤ n)
    {v : Mark k (n + 1)} (hv : ReadsRows p v) (hI : M.sheet.IsPlaced I) :
    (markedPart k (n + 1) ((p : ℕ) + 2)).Mem
      (((constMark k (n + 2) (flipAxis p v)).app d).app L (M.sheet.tangle hI)) :=
  h.tangle_constMark_flipAxis_mem_filtration (contDiff_pairAxisProfile false hT) hP hp hv hI
    fun s X _ _ ↦ (pairAxisProfile_morse_or_falling T s.1 X).imp (fun h ↦ ⟨h, le_rfl⟩)
      (Or.imp (fun h ↦ ⟨h, Nat.le_succ _⟩) fun h ↦ ⟨h.1, h.2, le_rfl⟩)

variable {S : SSet.{0}} (ι : S ⟶ (rowFrameSet k (n + 1) p : SSet.{0})) (hp : (p : ℕ) ≤ n)
  {v : Mark k (n + 1)} (hv : ReadsRows p v)

/-- **The mirrored configurations with the negated covector as maps into the step.** -/
def flippedBirthCells :
    (shape (cubeFaces (k + n) mirrorRegion)).toDiagram ⋙ tensorRight S ⟶
      (markedPart k (n + 1) ((p : ℕ) + 2)).toDiagram :=
  Local.Sub.lift (mirrorConfigurationTang ι ≫ constMark k (n + 2) (flipAxis p v)) _ fun z ↦
    (isFlatBirth_pairFamily ι false z.2).tangle_constMark_flipAxis_mem_markedPart contDiff_const
      (isPairPlaced_mirrorGrid z.1.1.unop z.1.2) hp hv _

/-- They are the configurations with the mark. -/
theorem flippedBirthCells_ι :
    flippedBirthCells ι hp hv ≫ (markedPart k (n + 1) ((p : ℕ) + 2)).ι =
      mirrorConfigurationTang ι ≫ constMark k (n + 2) (flipAxis p v) :=
  rfl

/-- **The moving long boxes as maps into the step.** -/
def flippedBirthBox :
    representable.{0} (cubeIndex (k + n + 2)) ⋙ tensorRight (S ⊗ Δ[1]) ⟶
      (markedPart k (n + 1) ((p : ℕ) + 2)).toDiagram :=
  Local.Sub.lift (movingBoxTang ι false ≫ constMark k (n + 2) (flipAxis p v)) _ fun z ↦
    (isFlatBirth_movingFamily ι false z.2).tangle_constMark_flipAxis_mem_markedPart
      (contDiff_edgeTime _ _)
      (isPairPlaced_longIntervals z.1.down false fun _ ↦
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩) hp hv _

/-- **The long box starts at the mirrored configuration.** -/
theorem cellPathEnd_flippedBirthBox :
    cellPathEnd (cubeIndex (k + n + 2)) SSet.ι₀ ≫ flippedBirthBox ι hp hv =
      Functor.whiskerRight (mirrorLongValue (k + n)) (tensorRight S) ≫
        flippedBirthCells ι hp hv := by
  ext K L ⟨g, u⟩
  refine Subtype.ext (congrArg (((constMark k (n + 2) (flipAxis p v)).app K).app L) ?_)
  refine Member.SameOn.tangle_eq ?_ ?_ _ _
  rotate_left
  · have e : (((mirrorLongValue (k + n)).app K).app L g).1.unop =
        ULift.down g ≫ cubeLongMap (k + n) := by
      rw [mirrorLongValue, cellCorep_cubeIndex]
      rfl
    exact (mirrorGrid_comp_cubeLongMap (ULift.down g)).symm.trans
      (congrArg (fun h : K.unop ⟶ CobordismGeneral.Generation.cubePairIndex (k + n) ↦
        Generation.faceIntervals (Generation.mirrorGrid (k + n)) h L.unop.len) e).symm
  have hT : ∀ s : ExtSimplex L.unop.len,
      edgeTime L.unop (SSet.stdSimplex.objEquiv ((SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app L u).2) s.1 = 0 :=
    fun s ↦ by
    have he : SSet.stdSimplex.objEquiv ((SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app L u).2 =
        SimplexCategory.const L.unop ⦋1⦌ 0 :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (SSet.ι₀_app_snd_apply u)))
    rw [he, edgeTime_const]
    simp
  exact
    { dir := fun _ ↦ rfl
      along := fun _ ↦ rfl
      turn := rfl
      height := fun τ s ↦ by
        show flatHeight p (pairAxisProfile false (edgeTime L.unop
            (SSet.stdSimplex.objEquiv ((SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app L u).2))) _ =
          flatHeight p (pairAxisProfile false fun _ ↦ 0) _
        simp only [flatHeight, pairAxisProfile, hT s]
        rfl }

/-- **At every parameter the configuration is a mirrored birth in the step.** -/
theorem exists_isMirroredBirth_flippedBirthCells (a : S _⦋0⦌) :
    ∃ w : (shape mirrorRegion).toDiagram ⟶
        plane (k + n) (markedPart k (n + 1) ((p : ℕ) + 2)).toDiagram,
      mapSpace.ofHom w =
          (cubeReading (k + n) (S := cubeFaces (k + n) mirrorRegion) le_rfl _).app _
            ((Local.member _ _ S).app (op ⦋0⦌) (a, mapSpace.ofHom (flippedBirthCells ι hp hv))) ∧
        IsMirroredBirth w := by
  simpa only [Category.comp_id] using exists_isMirroredBirth_of_isFlatBirth (pairFamily ι false)
    mirrorIntervals_spatial (isPlacedOver_mirrorFamily ι) (flipAxis p v)
    (W := markedPart k (n + 1) ((p : ℕ) + 2))
    (fun σ J hJ hcut h s ↦ isMarkedAt_cutDown σ J hJ hcut (h s))
    (monotone_markedPart (Nat.zero_le _)) (𝟙 _) (flippedBirthCells ι hp hv)
    (flippedBirthCells_ι ι hp hv) a (isFlatBirth_pairFamily ι false a) (movingFamily ι false)
    longIntervals_spatial (isPlacedOver_movingFamily ι false) (flippedBirthBox ι hp hv) rfl
    (cellPathEnd_flippedBirthBox ι hp hv) (isFlatBirth_movingFamily_one ι false a)

end TangleGeneral.Higher

end
