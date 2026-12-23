import Canon.TangleGeneral.Higher.Proofs.Meets.MovedFormed
import Canon.TangleGeneral.Higher.Proofs.Meets.MovingCells
import Canon.TangleGeneral.Higher.Proofs.Pairs.TopFormed

/-!
# The moved flat births of a meet at the top axis are formed

At the top axis the coordinate without a row vanishes where the pairing of a birth is asked, so a
flat birth moved by a squeezed map, with the mark of a moved member of a mark reading an aligned
basis and the rows, has the form of a birth in the class of the pairs of matrices whose slopes
after the map and its shear pair positively near the axes of the rows.  So the moved configurations
and long boxes with squeezed marks are formed, for marks of either sign.

## Main results

* `TangleGeneral.Higher.pairing_pos_of_isPositiveNearRows_top`: the pairing on the rows alone.
* `TangleGeneral.Higher.Member.IsFlatBirth.hasBirthForm_squeezeImage_top`: **moved flat births at
  the top axis are formed.**
* `TangleGeneral.Higher.movedConfiguration_mem_formed_top`, `movedBend_mem_birthFormed_top`:
  **the moved configurations and long boxes are formed.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set Function
open Matrix Canon Canon.Bordism HigherBord HigherTangle
open HigherCat (extSimplexTop)
open CobordismGeneral (CriticalData)
open CobordismGeneral.Generation (Coord cubeIndex cubePairIndex cubeRegion)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart baseMap ofTang)
open TangleGeneral.Generation (pairIntervals edgeTime contDiff_edgeTime chirality)
open TangleGeneral.Values (shape)
open TangleGeneral.Local (Sub)
open scoped ContDiff

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m l : ℕ} {ι : Type*}

/-- **Slopes positive near the rows pair positively on the times** where the coordinates in space
vanish. -/
theorem pairing_pos_of_isPositiveNearRows_top
    {g : Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : IsPositiveNearRows (Fin.last (m + 1)) g C) {y : Fin (k + (m + 1)) → ℝ} (hy : y ≠ 0)
    (hy₀ : ∀ a, y (Fin.castAdd (m + 1) a) = 0) :
    0 < ∑ a : Fin (m + 1), (g *ᵥ y) (Fin.natAdd k a) * y (Fin.natAdd k a) := by
  have hoff : offRowPart (Fin.last (m + 1)) y = 0 := funext fun r ↦ by
    rw [offRowPart_apply, Pi.zero_apply]
    split_ifs with hr
    · rfl
    · induction r using Fin.addCases with
      | left a => exact hy₀ a
      | right a => exact absurd ⟨by simp, by simp; omega⟩ hr
  have hq : rowCount (Fin.last (m + 1) : Fin (m + 2)) = m + 1 := by simp [rowCount]
  refine (hg y hy (by
    rw [hoff, dotProduct_zero]
    exact mul_nonneg hC (dotProduct_self_star_nonneg _))).trans_eq ?_
  refine Fintype.sum_equiv (finCongr hq) _ _ fun a ↦ ?_
  rw [show (Fin.natAdd k (finCongr hq a) : Fin (k + (m + 1))) = slopeRow (Fin.last (m + 1)) a from
    Fin.ext (by simp [slopeRow])]
  rfl

variable {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  {A : (Fin (k + (m + 1)) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ)} {δ : ℝ} {v : Mark k (m + 1)}

/-- **Moved flat births at the top axis are formed**: a tangle whose points at a parameter are
those of a flat birth at the top axis moved by the squeezed map into boxes, with the mark of a
moved member of a mark reading an aligned basis and the rows, has the form in the class of the
pairs of matrices whose slopes after the map and its shear pair positively near the rows. -/
theorem Member.IsFlatBirth.hasBirthForm_squeezeImage_top {M : Member k (m + 1) l}
    {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ} (hM : M.IsFlatBirth (Fin.last (m + 1)) μ)
    (hμ : ContDiff ℝ ∞ μ) {s : ExtSimplex l}
    (h₃ : ∀ X, 0 < iteratedDeriv 3 (fun x ↦ μ (x, s.1)) X)
    (h : IsRowPositive (Fin.last (m + 1)) A δ)
    {kk : Fin (k + (m + 1 + 1)) → ℕ} {I : ∀ i, IntSimplex (kk i) l}
    (σ : LabelledSimplex (r := 0)
      (pathStart (markProj (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1)))) kk l)
    (hσ : ∀ y, ((0 : Fin 0 → ℝ), y, s) ∈ σ.M ↔ (y, s) ∈ boxFamily I ∧
      ∃ τ, horizontalLift (squeezeLinear (Fin.last (m + 1)) A) (M.sheet.path (τ, s.1)) = y)
    (hv : ReadsBasis (Fin.last (m + 1)) v (M.dir s.1))
    (hv' : ReadsTimedRows (Fin.last (m + 1)) v) (hv₃ : v.2.2 = 0)
    (hval : ∀ e z, (simplexMembers σ s).label e = some z →
      z.1.1.2 = squeezeMark (Fin.last (m + 1)) A v)
    {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ i, IsPositiveNearRows (Fin.last (m + 1)) (shiftedSlope (g i) A) C) :
    HasBirthForm (Fin.last (m + 1)) (IsPairClass g (Fin.last (m + 1) : Fin (m + 2)))
      (simplexMembers σ s) := by
  obtain ⟨M', A₀, hA₀, halign, -, hh, hpath, hread⟩ := hM.exists_aligned_read hμ hv
  have hflat : ∀ τ, birthHeight (Fin.last (m + 1)) μ (τ, s.1) =
      flatHeight (Fin.last (m + 1)) μ (M'.dir s.1 τ, s.1) := fun τ ↦ by
    rw [← congrFun hh, ← Member.height_basis hpath, ← Member.dir_basis hpath]
    exact hM.height_eq _ s
  exact halign.hasBirthForm_squeezeImage (by rw [hh]; exact isAxisFunction_birthHeight hμ s.1 h₃)
    h σ (fun y ↦ (hσ y).trans (and_congr_right fun _ ↦
      exists_horizontalLift_path_iff hA₀ hpath _ y)) hval
    (fun X _ V hV ↦ Member.hasAxisDataAt_top
      (g := fun i ↦ shiftedSlope (g i) A)
      (fun i _ hy hy₀ ↦ pairing_pos_of_isPositiveNearRows_top hC (hg i) hy hy₀) hμ halign hflat
      (fun a τ ↦ hread s a (Fin.le_last a) τ) hv₃ (fun a ↦ hv'.1 a (Fin.le_last a)) (h₃ X)
      (fun y ↦ congrFun hh (y, s.1)) hV)
    fun _ _ _ _ hfr hJ hJ' hh' hcub' hJg ↦
      IsPairClass.of_squeezeMark h hv' hv₃ hfr hJ hJ' hh' hcub' hJg

/-! ### The moved configurations and long boxes -/

section Moving

variable {S : SSet.{0}}
  (A : ∀ {L : SimplexCategoryᵒᵖ}, S.obj L → (Fin (L.unop.len + 1) → ℝ) →
    (Fin (k + (m + 1)) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ))
  (hA : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), ContDiff ℝ ∞ (A z))
  (hpos : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) y,
    ∃ δ, IsRowPositive (Fin.last (m + 1)) (A z y) δ)
  (hAmap : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : S.obj L)
    (s : ExtSimplex L'.unop.len), A (S.map φ z) s.1 = A z (ExtSimplex.map φ.unop.toOrderHom s).1)
  (κ : S ⟶ (rowFrameSet k (m + 1) (Fin.last (m + 1)) : SSet.{0}))
  (μ : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (m + 1)))
  (η : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Fin (k + (m + 2)) → ℝ))
  (hμ : ReadsModels κ μ)
  (hμ' : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) (s : ExtSimplex L.unop.len),
    ReadsTimedRows (Fin.last (m + 1))
      ((show C(ExtSimplex L.unop.len, Mark k (m + 1)) from μ.app L z) s))
  (hμ₃ : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) (s : ExtSimplex L.unop.len),
    ((show C(ExtSimplex L.unop.len, Mark k (m + 1)) from μ.app L z) s).2.2 = 0)
  (hη : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) (s : ExtSimplex L.unop.len),
    (show C(ExtSimplex L.unop.len, Fin (k + (m + 2)) → ℝ) from η.app L z) s =
      squeezeWeights (Fin.last (m + 1)) (A z s.1))
  {C : ℝ} (hC : 0 ≤ C)
  (hg : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) (s : ExtSimplex L.unop.len) i,
    IsPositiveNearRows (Fin.last (m + 1)) (shiftedSlope (g i) (A z s.1)) C)

include hη

/-- **The marks of the moved families are squeezed marks.** -/
theorem movedMarks_apply {L : SimplexCategoryᵒᵖ} (z : S.obj L) (s : ExtSimplex L.unop.len) :
    (show C(ExtSimplex L.unop.len, Mark k (m + 1)) from
        (movedMarks A hA hpos hAmap μ η).app L z) s =
      squeezeMark (Fin.last (m + 1)) (A z s.1)
        ((show C(ExtSimplex L.unop.len, Mark k (m + 1)) from μ.app L z) s) := by
  let F := fun B A' : (Fin (k + (m + 1)) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ) ↦
    (markTwistAction k (m + 1)).act (timesEuclid (horizontalLift B))
      (shearRowMark (Fin.last (m + 1)) A'
        ((show C(ExtSimplex L.unop.len, Mark k (m + 1)) from μ.app L z) s))
  show (((F (squeezePath (Fin.last (m + 1)) (A z s.1) 1) (A z s.1)).1,
    (F (squeezePath (Fin.last (m + 1)) (A z s.1) 1) (A z s.1)).2.1,
    (F (squeezePath (Fin.last (m + 1)) (A z s.1) 1) (A z s.1)).2.2 +
      (1 : ℝ) • (show C(ExtSimplex L.unop.len, Fin (k + (m + 2)) → ℝ) from η.app L z) s) :
        Mark k (m + 1)) = _
  rw [squeezePath_one, hη, one_smul]
  rfl

include hμ hμ' hμ₃ hC hg

/-- **The moved configurations are formed.** -/
theorem movedConfiguration_mem_formed_top {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (z : (((shape (cubeRegion (k + m))).toDiagram ⋙ tensorRight S).obj K).obj L) :
    (memberwiseSub (π := baseMap 0 k (m + 2))
      (HasBirthFormNear (Fin.last (m + 1)) (IsPairClass g (Fin.last (m + 1) : Fin (m + 2))))
        (fun g' _ h ↦ h.restrict g')).Mem
          (((movedConfiguration A hA hpos hAmap κ μ η).app K).app L z) := fun s ↦
  Member.hasBirthFormNear_linearImage_of_form
    (P := squeezeMoves (p := Fin.last (m + 1)) A z.2) (u := fun _ ↦ 1)
    (hI := fun _ ↦ ⟨zero_le_one, le_rfl⟩) (hPc := contDiff_squeezePath (hA z.2) (hpos z.2))
    (hu := fun w ↦ isUnit_squeezePath (hpos z.2 w.1).choose_spec w.2)
    (h₀ := fun _ ↦ squeezePath_zero _) (hc := contDiff_const)
    (isPlacedOver_movedPairFamily_region A hA hpos hAmap κ z.1 z.2) _ s (squeezePath_one _)
    (movedMarks_apply A hA hpos hAmap μ η hη z.2 s) fun σ hσ hval ↦
      (isFlatBirth_pairFamily κ true z.2).hasBirthForm_squeezeImage_top
        (contDiff_pairAxisProfile true contDiff_const)
        (fun X ↦ by
          rw [(deriv_pairAxisProfile true (fun _ ↦ 0) s.1 X).2.2]
          norm_num [chirality])
        (hpos z.2 s.1).choose_spec σ hσ (hμ z.2 s) (hμ' z.2 s) (hμ₃ z.2 s) hval hC (hg z.2 s)

omit hg in
/-- **The moved long boxes are formed** in a meet. -/
theorem movedBend_mem_birthFormed_top
    {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {r : Finset ℕ}
    (hg : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) (s : ExtSimplex L.unop.len) (i : r),
      IsPositiveNearRows (Fin.last (m + 1)) (shiftedSlope (g i) (A z s.1)) C)
    (L : SimplexCategoryᵒᵖ) (y : (S ⊗ Δ[1] : SSet.{0}).obj L) :
    (birthFormedSub (baseMap 0 k (m + 2)) (Fin.last (m + 1))
      (IsPairClass (fun i : r ↦ g i) (Fin.last (m + 1) : Fin (m + 2)))
      (markedSub (slopeMeet k (m + 1) g (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1) r)
        (baseMap 0 k (m + 2)))).Mem
          (((movedBend A hA hpos hAmap κ μ η).app (op (cubeIndex (k + m + 2)))).app L
            (ULift.up (𝟙 _), y)) := by
  let z : ((HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙
      tensorRight (S ⊗ Δ[1])).obj (op (cubeIndex (k + m + 2)))).obj L := (ULift.up (𝟙 _), y)
  suffices h : (memberwiseSub (π := baseMap 0 k (m + 2))
      (HasBirthFormNear (Fin.last (m + 1))
        (IsPairClass (fun i : r ↦ g i) (Fin.last (m + 1) : Fin (m + 2))))
        (fun g' _ h ↦ h.restrict g')).Mem
          (((movedBend A hA hpos hAmap κ μ η).app (op (cubeIndex (k + m + 2)))).app L z) from
    ⟨h, formedSub_le_slopeMeet (fun _ ↦ toSubmodule_baseGrass) _ h⟩
  exact fun s ↦
  Member.hasBirthFormNear_linearImage_of_form
    (P := fun q ↦ squeezePath (Fin.last (m + 1)) (A z.2.1 q.1) q.2) (u := fun _ ↦ 1)
    (hI := fun _ ↦ ⟨zero_le_one, le_rfl⟩) (hPc := contDiff_squeezePath (hA z.2.1) (hpos z.2.1))
    (hu := fun w ↦ isUnit_squeezePath (hpos z.2.1 w.1).choose_spec w.2)
    (h₀ := fun _ ↦ squeezePath_zero _) (hc := contDiff_const)
    (isPlacedOver_movedMovingFamily A hA hpos hAmap κ z.1 z.2) _ s (squeezePath_one _)
    (movedMarks_apply A hA hpos hAmap μ η hη z.2.1 s) fun σ hσ hval ↦
      (isFlatBirth_movingFamily κ true z.2).hasBirthForm_squeezeImage_top
        (contDiff_pairAxisProfile true (contDiff_edgeTime _ _))
        (fun X ↦ by
          rw [(deriv_pairAxisProfile true _ s.1 X).2.2]
          norm_num [chirality])
        (hpos z.2.1 s.1).choose_spec σ hσ (hμ z.2.1 s) (hμ' z.2.1 s) (hμ₃ z.2.1 s) hval hC
        (hg z.2.1 s)

end Moving

end TangleGeneral.Higher
