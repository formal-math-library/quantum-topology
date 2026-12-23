import Canon.AlgebraicGeometry.Perverse.Decomposition.Leray
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Complex.Basic

open TopologicalSpace

namespace RT.Witnesses.AlgebraicGeometry.Perverse.Decomposition.Leray

/-- The closed subset `{0}` of `ℂ`. -/
def originCloseds : Closeds ℂ := ⟨{0}, isClosed_singleton⟩

/-- The `1`-flag `ℂ ⊇ {0}` of the affine line: `Y_p = ℂ` for `p ≥ 0`, `Y_{-1} = {0}` and
`Y_p = ∅` for `p < -1`. -/
noncomputable def affineLineFlag : ClosedFlag ℂ 1 where
  toFun p := if 0 ≤ p then ⊤ else if p = -1 then originCloseds else ⊥
  monotone' p q hpq := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  eq_top_of_nonneg p hp := if_pos hp
  eq_bot_of_lt p hp := by
    rw [if_neg (by omega), if_neg (by omega)]

/-- `Y_{-1} = {0}` is a proper, nonempty member of the flag. -/
theorem affineLineFlag_neg_one : (affineLineFlag.toFun (-1) : Set ℂ) = {0} := rfl

/-- The bigrading of `H^*(ℙ¹; ℚ) = ℚ[ε]/(ε²)` for `ℙ¹ → pt`: `H^0 = ℚ·1` in bidegree `(0, -1)`,
`H^2 = ℚ·ε` in bidegree `(2, 1)` (perverse degree `b = a - dim ℙ¹`), `0` elsewhere. -/
noncomputable def projectiveLinePiece (a b : ℤ) : Submodule ℚ (DualNumber ℚ) :=
  if (a, b) = (0, -1) then LinearMap.ker (TrivSqZeroExt.sndHom ℚ ℚ)
  else if (a, b) = (2, 1) then LinearMap.ker (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap
  else ⊥

lemma projectiveLinePiece_le (a b : ℤ) (h : (a, b) ≠ (0, -1)) :
    projectiveLinePiece a b ≤ LinearMap.ker (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap := by
  unfold projectiveLinePiece
  rw [if_neg h]
  split_ifs <;> first | exact le_rfl | exact bot_le

lemma projectiveLinePiece_le' (a b : ℤ) (h : (a, b) ≠ (2, 1)) :
    projectiveLinePiece a b ≤ LinearMap.ker (TrivSqZeroExt.sndHom ℚ ℚ) := by
  unfold projectiveLinePiece
  split_ifs <;> first | exact le_rfl | exact bot_le

lemma disjoint_ker_fst_ker_snd :
    Disjoint (LinearMap.ker (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap)
      (LinearMap.ker (TrivSqZeroExt.sndHom ℚ ℚ)) := by
  rw [Submodule.disjoint_def]
  intro x h₁ h₂
  simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply, TrivSqZeroExt.fstHom_apply,
    TrivSqZeroExt.sndHom_apply] at h₁ h₂
  exact TrivSqZeroExt.ext h₁ h₂

lemma projectiveLinePiece_isInternal :
    DirectSum.IsInternal fun ab : ℤ × ℤ => projectiveLinePiece ab.1 ab.2 := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top, iSupIndep_def]
  refine ⟨fun i => ?_, ?_⟩
  · by_cases h₀ : (i.1, i.2) = (0, -1)
    · have hle : (⨆ (j : ℤ × ℤ) (_ : j ≠ i), projectiveLinePiece j.1 j.2) ≤
          LinearMap.ker (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap :=
        iSup₂_le fun j hj => projectiveLinePiece_le _ _ fun e => hj (e.trans h₀.symm)
      refine Disjoint.mono_right hle (Disjoint.symm ?_)
      refine disjoint_ker_fst_ker_snd.mono_right ?_
      exact projectiveLinePiece_le' _ _ (by rw [h₀]; decide)
    · by_cases h₂ : (i.1, i.2) = (2, 1)
      · refine Disjoint.mono_left (projectiveLinePiece_le _ _ h₀) ?_
        refine disjoint_ker_fst_ker_snd.mono_right (iSup₂_le fun j hj => ?_)
        exact projectiveLinePiece_le' _ _ fun e => hj (e.trans h₂.symm)
      · have : projectiveLinePiece i.1 i.2 = ⊥ := by
          unfold projectiveLinePiece; rw [if_neg h₀, if_neg h₂]
        rw [this]
        exact disjoint_bot_left
  · refine eq_top_iff.2 fun x _ => ?_
    have h₁ : TrivSqZeroExt.inl x.fst ∈ projectiveLinePiece 0 (-1) := by
      simp [projectiveLinePiece]
    have h₂ : TrivSqZeroExt.inr x.snd ∈ projectiveLinePiece 2 1 := by
      simp [projectiveLinePiece]
    have e : x = TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd :=
      (TrivSqZeroExt.inl_fst_add_inr_snd_eq x).symm
    rw [e]
    exact Submodule.add_mem _
      (Submodule.mem_iSup_of_mem ((0, -1) : ℤ × ℤ) h₁)
      (Submodule.mem_iSup_of_mem ((2, 1) : ℤ × ℤ) h₂)

/-- `H^*(ℙ¹; ℚ) = ℚ[ε]/(ε²)` for `f : ℙ¹ → pt` as a bigraded Lefschetz module: pieces
`H^0_{-1} = ℚ·1`, `H^2_1 = ℚ·ε`, `η = c₁(O(1)) = ε·` of bidegree `(2, 2)` (nonzero:
`η(1) = ε`), and `L = 0` (pulled back from the point). -/
noncomputable def projectiveLineLefschetz : BigradedLefschetzModule ℚ (DualNumber ℚ) where
  piece := projectiveLinePiece
  isInternal := projectiveLinePiece_isInternal
  eta := LinearMap.mulLeft ℚ DualNumber.eps
  lef := 0
  map_eta_le a b := by
    rintro _ ⟨x, hx, rfl⟩
    unfold projectiveLinePiece at hx ⊢
    split_ifs at hx with h₁ h₂
    · have : (a + 2, b + 2) = (2, 1) := by
        simp only [Prod.mk.injEq] at h₁ ⊢; omega
      rw [if_neg (by simp only [Prod.mk.injEq] at h₁ ⊢; omega), if_pos this]
      simp
    · have h₃ : (a + 2, b + 2) ≠ (0, -1) := by
        simp only [Prod.mk.injEq, ne_eq] at h₂ ⊢; omega
      have h₄ : (a + 2, b + 2) ≠ (2, 1) := by
        simp only [Prod.mk.injEq, ne_eq] at h₂ ⊢; omega
      rw [if_neg h₃, if_neg h₄, Submodule.mem_bot]
      have hx' : x.fst = 0 := by simpa using hx
      ext <;> simp [hx']
    · rw [SetLike.mem_coe, Submodule.mem_bot] at hx
      simp [hx]
  map_lef_le a b := by
    rintro _ ⟨x, _, rfl⟩
    exact Submodule.zero_mem _

/-- `η ≠ 0` on the model: `η(1) = ε`. -/
theorem projectiveLineLefschetz_eta_one :
    projectiveLineLefschetz.eta 1 = DualNumber.eps := by
  simp [projectiveLineLefschetz]

end RT.Witnesses.AlgebraicGeometry.Perverse.Decomposition.Leray
