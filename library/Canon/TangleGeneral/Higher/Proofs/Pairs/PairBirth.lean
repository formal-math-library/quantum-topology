import Canon.TangleGeneral.Higher.Proofs.Classes.FrameGenerators
import Canon.TangleGeneral.Higher.Proofs.Pairs.Bend
import Canon.TangleGeneral.Higher.Proofs.Pairs.FlatBirths
import Canon.TangleGeneral.Higher.Proofs.Pairs.FlatMarks
import Canon.TangleGeneral.Higher.Proofs.Pairs.Models

/-!
# The configurations of pairs among the marked tangles are births

With a mark reading the rows, the configurations of pairs over the parameters and their moving long
boxes lie in the step two above the axis: at a critical point the cubic of the first chirality has a
second derivative or vanishing second and positive third one.  So at each parameter the reading of
the configuration in the plane is a birth there.

## Main definitions

* `TangleGeneral.Higher.pairBirthCells`, `pairBirthBox`: **the maps into the step.**

## Main results

* `TangleGeneral.Higher.exists_isBirth_pairBirthCells`: **they are births.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherBord HigherTangle HigherCat
open CobordismLow.Local (pairRegion)
open CobordismGeneral.Generation (cubeIndex cubeRegion cubeLong_le)
open TangleGeneral.Generation (GraphInBox edgeTime edgeTime_const contDiff_edgeTime chirality)
open TangleGeneral.Continuous (constMark)
open TangleGeneral.Values (shape shapeMap plane cubeReading IsBirth)
open Canon (mapSpace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

/-- A critical point of the cubic of the first chirality is Morse, or flat with a positive third
derivative. -/
theorem pairAxisProfile_morse_or_birth {l : ℕ} (T : (Fin (l + 1) → ℝ) → ℝ) (σ : Fin (l + 1) → ℝ)
    (X : ℝ) :
    deriv (deriv fun t ↦ pairAxisProfile true T (t, σ)) X < 0 ∨
      0 < deriv (deriv fun t ↦ pairAxisProfile true T (t, σ)) X ∨
      (deriv (deriv fun t ↦ pairAxisProfile true T (t, σ)) X = 0 ∧
        0 < iteratedDeriv 3 (fun t ↦ pairAxisProfile true T (t, σ)) X) := by
  rw [(deriv_pairAxisProfile true T σ X).2.1, (deriv_pairAxisProfile true T σ X).2.2]
  simp only [chirality, ↓reduceIte]
  rcases lt_trichotomy X 0 with h | rfl | h
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inr ⟨by norm_num, by norm_num⟩)
  · exact Or.inr (Or.inl (by linarith))

variable {k n : ℕ} {p : Fin (n + 2)}

/-- The tangles of flat births of this chirality are in the step two above the axis. -/
theorem Member.IsFlatBirth.tangle_constMark_mem_markedPart
    {d : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    {M : Member k (n + 1) L.unop.len} {T : (Fin (L.unop.len + 1) → ℝ) → ℝ}
    {I : ∀ i, IntSimplex (d.unop i).len L.unop.len}
    (h : M.IsFlatBirth p (pairAxisProfile true T)) (hT : ContDiff ℝ ∞ T)
    (hP : IsPairPlaced (j := k + n) I (pairAxisProfile true T)) (hp : (p : ℕ) ≤ n)
    {v : Mark k (n + 1)} (hv : ReadsRows p v) (hI : M.sheet.IsPlaced I) :
    (markedPart k (n + 1) ((p : ℕ) + 2)).Mem
      (((constMark k (n + 2) v).app d).app L (M.sheet.tangle hI)) :=
  h.tangle_constMark_mem_filtration (contDiff_pairAxisProfile true hT) hP hp hv hI fun s X _ _ ↦
    (pairAxisProfile_morse_or_birth T s.1 X).imp (fun h ↦ ⟨h, le_rfl⟩)
      (Or.imp (fun h ↦ ⟨h, Nat.le_succ _⟩) fun h ↦ ⟨h.1, h.2, le_rfl⟩)

variable {S : SSet.{0}} (ι : S ⟶ (rowFrameSet k (n + 1) p : SSet.{0})) (hp : (p : ℕ) ≤ n)
  {v : Mark k (n + 1)} (hv : ReadsRows p v)

/-- **The configurations of pairs as maps into the step.** -/
def pairBirthCells :
    (shape (cubeRegion (k + n))).toDiagram ⋙ tensorRight S ⟶
      (markedPart k (n + 1) ((p : ℕ) + 2)).toDiagram :=
  Local.Sub.lift (pairConfigurationTang ι ≫ constMark k (n + 2) v) _ fun z ↦
    (isFlatBirth_pairFamily ι true z.2).tangle_constMark_mem_markedPart contDiff_const
      (isPairPlaced_pairIntervals z.1.1.unop z.1.2) hp hv _

/-- They are the configurations with the mark. -/
theorem pairBirthCells_ι :
    pairBirthCells ι hp hv ≫ (markedPart k (n + 1) ((p : ℕ) + 2)).ι =
      pairConfigurationTang ι ≫ constMark k (n + 2) v :=
  rfl

/-- **The moving long boxes as maps into the step.** -/
def pairBirthBox :
    representable.{0} (cubeIndex (k + n + 2)) ⋙ tensorRight (S ⊗ Δ[1]) ⟶
      (markedPart k (n + 1) ((p : ℕ) + 2)).toDiagram :=
  Local.Sub.lift (movingBoxTang ι true ≫ constMark k (n + 2) v) _ fun z ↦
    (isFlatBirth_movingFamily ι true z.2).tangle_constMark_mem_markedPart (contDiff_edgeTime _ _)
      (isPairPlaced_longIntervals z.1.down true fun _ ↦
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩) hp hv _

/-- **The long box starts at the configuration.** -/
theorem cellPathEnd_pairBirthBox :
    cellPathEnd (cubeIndex (k + n + 2)) SSet.ι₀ ≫ pairBirthBox ι hp hv =
      Functor.whiskerRight (longCell (k + n) ≫ shapeMap (cubeLong_le (k + n))) (tensorRight S) ≫
        pairBirthCells ι hp hv := by
  ext K L ⟨g, u⟩
  refine Subtype.ext (congrArg (((constMark k (n + 2) v).app K).app L) ?_)
  refine Member.SameOn.tangle_eq ?_ (funext fun _ ↦ rfl) _ _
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
        show flatHeight p (pairAxisProfile true (edgeTime L.unop
            (SSet.stdSimplex.objEquiv ((SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app L u).2))) _ =
          flatHeight p (pairAxisProfile true fun _ ↦ 0) _
        simp only [flatHeight, pairAxisProfile, hT s]
        rfl }

/-- At the last position the member of the long box is a flat birth at time one. -/
theorem isFlatBirth_movingFamily_one (c : Bool) (a : S _⦋0⦌) :
    ((movingFamily ι c).member ((SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app (op ⦋0⦌) a)).IsFlatBirth p
      (pairAxisProfile c fun _ ↦ 1) where
  hasRowAxes := (isFlatBirth_movingFamily ι c _).hasRowAxes
  height_eq τ s := by
    rw [(isFlatBirth_movingFamily ι c _).height_eq τ s]
    have he : SSet.stdSimplex.objEquiv ((SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app (op ⦋0⦌) a).2 =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (SSet.ι₁_app_snd_apply a)))
    simp only [flatHeight, pairAxisProfile, he, edgeTime_const]
    norm_num

/-- **At every parameter the configuration is a birth in the step.** -/
theorem exists_isBirth_pairBirthCells (a : S _⦋0⦌) :
    ∃ w : (shape pairRegion).toDiagram ⟶
        plane (k + n) (markedPart k (n + 1) ((p : ℕ) + 2)).toDiagram,
      mapSpace.ofHom w =
          (cubeReading (k + n) (s := pairRegion) (S := cubeRegion (k + n)) le_rfl _).app _
            ((Local.member _ _ S).app (op ⦋0⦌) (a, mapSpace.ofHom (pairBirthCells ι hp hv))) ∧
        IsBirth w := by
  simpa only [Category.comp_id] using exists_isBirth_of_isFlatBirth (pairFamily ι true)
    pairIntervals_spatial (isPlacedOver_pairFamily ι) v
    (W := markedPart k (n + 1) ((p : ℕ) + 2))
    (fun σ J hJ hcut h s ↦ isMarkedAt_cutDown σ J hJ hcut (h s))
    (monotone_markedPart (Nat.zero_le _)) (𝟙 _) (pairBirthCells ι hp hv)
    (pairBirthCells_ι ι hp hv) a (isFlatBirth_pairFamily ι true a) (movingFamily ι true)
    longIntervals_spatial (isPlacedOver_movingFamily ι true) (pairBirthBox ι hp hv) rfl
    (cellPathEnd_pairBirthBox ι hp hv) (isFlatBirth_movingFamily_one ι true a)

end TangleGeneral.Higher
