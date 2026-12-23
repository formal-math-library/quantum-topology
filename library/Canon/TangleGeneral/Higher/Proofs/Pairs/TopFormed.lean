import Canon.TangleGeneral.Higher.Proofs.Pairs.BirthStar
import Canon.TangleGeneral.Higher.Proofs.Pairs.TopMarks

/-!
# The data along the axis of flat births at the top axis

At the top axis the coordinate without a row is the first, and where it vanishes so do the
horizontal coordinates off the rows. So with marks which read a basis and vanish on the last time,
as the top marks of either sign do, with weights zero, the data along the axis of a flat birth are
in the class of the pairs of all matrices whose rows of the times pair positively with the times.

## Main results

* `TangleGeneral.Higher.Member.dir_castAdd_eq_zero_of_flatHeight_top`: no coordinates in space.
* `TangleGeneral.Higher.Member.hasAxisDataAt_top`: the data along the axis.
-/

open CategoryTheory Opposite Set Canon Canon.Bordism HigherBord HigherTangle CobordismGeneral
open CobordismGeneral.Generation (Coord rowDir val_rowDir)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart baseMap ofTang)
open TangleGeneral.Local (Sub)
open scoped ContDiff Matrix

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m l : ℕ} {ι : Type*}

namespace Member

/-- **At the top axis an aligned flat basis has no coordinates in space** where the first
coordinate vanishes. -/
theorem dir_castAdd_eq_zero_of_flatHeight_top {M : Member k (m + 1) l}
    {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ} (ha : M.IsAligned (Fin.last (m + 1))) (s : ExtSimplex l)
    (hflat : ∀ τ, birthHeight (Fin.last (m + 1)) μ (τ, s.1) =
      flatHeight (Fin.last (m + 1)) μ (M.dir s.1 τ, s.1))
    {τ : Fin (m + 2) → ℝ} (hτ : τ 0 = 0) (a : Fin k) :
    M.dir s.1 τ (Fin.castAdd (m + 1) a) = 0 := by
  classical
  have h := hflat τ
  rw [birthHeight, flatHeight] at h
  dsimp only at h
  rw [ha.dir_axis s τ, add_right_inj] at h
  have hleft : ∑ b, axisSign (Fin.last (m + 1)) b * τ b ^ 2 =
      ∑ b, if HasRow (Fin.last (m + 1)) b then
        (if b = Fin.last (m + 1) then 0 else -1) * τ b ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    cases b using Fin.cases with
    | zero => simp [hτ]
    | succ b =>
      rcases eq_or_ne b.succ (Fin.last (m + 1)) with e | e
      · simp [e, axisSign_self]
      · simp [axisSign, hasRow_last_succ b, e, (Fin.le_last b.succ).lt_of_ne e]
  have hright : ∀ r, flatWeight (Fin.last (m + 1)) r * M.dir s.1 τ r ^ 2 =
      (if IsRow (Fin.last (m + 1)) r then (if rowCoord (Fin.last (m + 1)) r = Fin.last (m + 1)
          then 0 else -1) * τ (rowCoord (Fin.last (m + 1)) r) ^ 2 else 0) -
        if IsRow (Fin.last (m + 1)) r then 0 else 3 * ((m : ℝ) + 2) * M.dir s.1 τ r ^ 2 :=
    fun r ↦ by
    by_cases hr : IsRow (Fin.last (m + 1)) r
    · have hd : M.dir s.1 τ r = τ (rowCoord (Fin.last (m + 1)) r) := by
        have h₁ := hr.2
        exact ha s τ _ (Fin.le_last _) r hr.1 (by simp; omega)
      simp only [flatWeight, if_pos hr, hd, rowCoord_eq_self_iff hr]
      ring
    · simp only [flatWeight, if_neg hr, restSign, if_true]
      ring
  rw [hleft, Finset.sum_congr rfl fun r _ ↦ hright r, Finset.sum_sub_distrib,
    sum_isRow (k := k) fun b ↦ (if b = Fin.last (m + 1) then 0 else -1) * τ b ^ 2,
    eq_comm, sub_eq_self] at h
  have h' := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ ?_).1 h (Fin.castAdd (m + 1) a)
    (Finset.mem_univ _)
  · rw [if_neg fun e ↦ by have := e.1; simp at this; omega] at h'
    exact sq_eq_zero_iff.1 ((mul_eq_zero.1 h').resolve_left (by positivity))
  · split_ifs <;> positivity

variable {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  (hg : ∀ i y, y ≠ 0 → (∀ a, y (Fin.castAdd (m + 1) a) = 0) →
    0 < ∑ a : Fin (m + 1), (g i *ᵥ y) (Fin.natAdd k a) * y (Fin.natAdd k a))

include hg

section Point

variable {M : Member k (m + 1) l} {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ} {s : ExtSimplex l}
  (hμ : ContDiff ℝ ∞ μ) (ha : M.IsAligned (Fin.last (m + 1)))
  (hflat : ∀ τ, birthHeight (Fin.last (m + 1)) μ (τ, s.1) =
    flatHeight (Fin.last (m + 1)) μ (M.dir s.1 τ, s.1))
  {v : Mark k (m + 1)} (hread : ∀ a τ, v.1 a ⬝ᵥ horizontalIncl k (m + 1) (M.dir s.1 τ) = τ a)
  (hw : v.2.2 = 0) (hlast : ∀ a, v.1 a ⬝ᵥ lastUnit k (m + 1) = 0) {t₀ : ℝ}
  (hthird : 0 < iteratedDeriv 3 (fun x ↦ μ (x, s.1)) t₀) {f : Coord (m + 2) → ℝ}
  (hF : ∀ y, f y = birthHeight (Fin.last (m + 1)) μ (y, s.1))

include hμ ha hflat hread hw hlast hthird hF

/-- **The data of flat births at the top axis in one frame**: with a mark reading an aligned basis
the jet along the axis is in the class of the pairs. -/
theorem isPairClass_axisJet_top (E : Coord (m + 2) →L[ℝ] Canon.Bordism.Ambient (m + 2))
    (A : Coord (m + 2) →L[ℝ] Coord (m + 2))
    (hE : ∀ u, coordVector (k := k) (E u) = horizontalIncl k (m + 1) (M.dir s.1 u) +
      M.slope (Pi.single (Fin.last (m + 1)) t₀, s.1) u • lastUnit k (m + 1))
    {Mf : Fin (m + 2) → Coord (m + 2)} (hf : IsOrthoFrame v.2.1 fun i ↦ E (Mf i)) {c : ℝ}
    (hc : c ∈ uIcc 0 (deriv (deriv (axisRestriction f (Fin.last (m + 1)))) t₀)) :
    IsPairClass g (Fin.last (m + 1) : Fin (m + 2))
      (ofJet (Generation.axisJet f (Fin.last (m + 1)) t₀ A Mf
        (slopeLabels v fun i ↦ E (Mf i)) c)) := by
  refine isPairClass_axisJet_birth (M := M) hμ hF E A (fun u ↦ ?_) (fun b _ u ↦ ?_)
    (fun u u' hu _ ↦ ?_) hthird (fun c _ _ i τ hτ _ h0 ↦ ?_) hf hc
  · ext r
    simp [hw, hE u, horizontal, horizontalIncl, lastUnit]
  · rw [hE u, dotProduct_add, dotProduct_smul, hread, hlast, smul_zero, add_zero]
  · rw [show u = 0 from funext fun a ↦ hu a (Fin.le_last a)]
    simp [coordVector, weightedDot]
  · have hτ0 : τ 0 = 0 := h0 (by simp)
    have hy : M.dir s.1 τ ≠ 0 := fun e ↦ hτ <| by rw [← M.along_dir s τ, e, map_zero]
    have hrow : ∀ a : Fin (m + 1), M.dir s.1 τ (Fin.natAdd k a) = τ a.succ := fun a ↦
      ha s τ a.succ (Fin.le_last _) _ (by simp) (by simp; omega)
    refine (hg i _ hy (dir_castAdd_eq_zero_of_flatHeight_top ha s hflat hτ0)).trans_eq ?_
    show _ = ∑ b : Fin (m + 1 + 1),
      birthRows M (g i) LinearMap.id s.1 τ (rowDir b) * τ b
    rw [Fin.sum_univ_succ (n := m + 1), hτ0, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show (rowDir (a.succ : Fin (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)) : Fin (m + 2)) =
      a.castSucc from Fin.ext (by simp [val_rowDir]; omega), birthRows, Fin.snoc_castSucc, hrow]
    rfl

/-- **The data at a point of the axis of flat births at the top axis** for their velocities. -/
theorem hasAxisDataAt_top {V : Coord (m + 2) →L[ℝ] (Fin (k + (m + 2)) → ℝ)}
    (hV : ∀ u, V u = horizontalIncl k (m + 1) (M.dir s.1 u) +
      M.slope (Pi.single (Fin.last (m + 1)) t₀, s.1) u • lastUnit k (m + 1)) :
    HasAxisDataAt (Fin.last (m + 1)) (IsPairClass g (Fin.last (m + 1) : Fin (m + 2))) v V f t₀ :=
  fun _ hf _ hc ↦ isPairClass_axisJet_top hg hμ ha hflat hread hw hlast hthird hF
    (((prependTimesEquiv k (m + 2) : Canon.Bordism.Ambient (k + (m + 2)) →L[ℝ]
      Canon.Bordism.Ambient (m + 2))).comp ((ContinuousLinearMap.inr ℝ (ℕ → ℝ) _).comp V))
    (velocityTimes V) (fun u ↦ (congrArg Prod.snd
      ((prependTimesEquiv k (m + 2)).symm_apply_apply (0, V u))).trans (hV u)) hf hc

end Point

end Member

end TangleGeneral.Higher
