import Canon.TangleGeneral.Higher.Proofs.Birth.CovectorMargins
import Canon.TangleGeneral.Higher.Proofs.Birth.EndFrames

/-!
# Zero second derivatives between zoomed ends and moves of framings

The covectors on the way from the end of a zoom to the rows of the fields, and those rows along the
restarted frame, allow vanishing second derivatives when both project to the rows, the slopes in
the coordinates read the matrices on the planes and the projections fix the planes.  So the factors
for which second derivatives up to a bound are allowed there exist.

## Main results

* `TangleGeneral.Higher.IsDualFields.zero_mem_boundSet_weightedFrame`: **zero along the covectors.**
* `TangleGeneral.Higher.IsDualFields.zero_mem_boundSet_restartFrame`: **zero along the restart.**
-/

open Matrix Set HigherBord
open CobordismGeneral.Generation (rowDir)
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ}

namespace IsDualFields

variable {ι : Type*} [Fintype ι] {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : DualFields k n i l} (h : IsDualFields R₀ F)
  {σ m : (Fin (l + 1) → ℝ) → ℝ} {e : (Fin (l + 1) → ℝ) → Fin (i + 1) → ℝ}
  {P : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  (hP : ∀ u, P u * P u = P u) (horth : ∀ u, (P u)ᵀ * F.splitForm u = F.splitForm u * P u)
  (hrows : ∀ u, F.rows u * P u = F.rows u) (hσ : ContDiff ℝ ∞ σ) (hσ₀ : ∀ u, 0 < σ u)
  (he : ContDiff ℝ ∞ e) (he₀ : ∀ u b, 0 < e u b)
  (hsmall : ∀ u, σ u ≤ slopeScale (fun a ↦ diagonal (e u)⁻¹ * F.restrictedSlopes R₀ P u a)
    (diagonal (e u) * F.readRows u))
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {ax : Fin (k + n)} {s : ExtSimplex l}
  (hi : i ≤ n) {a₀ : ι} (hR₀ : ∀ y, (R₀ a₀ *ᵥ y) (Fin.last i) = y ax)
  (hkeep : R₀ a₀ * P s.1 = R₀ a₀) (hfix : ∀ y, F.plane s.1 y = y → P s.1 *ᵥ y = y)
  (hslope : ∀ a y (b : Fin (i + 1)), F.plane s.1 y = y → (R₀ a *ᵥ y) b =
    (Fin.snoc (fun c : Fin n ↦ (g a *ᵥ y) (Fin.natAdd k c)) 0 : Fin (n + 1) → ℝ) (rowDir b))

omit [Fintype ι] in
include hfix hslope in
/-- The restricted slopes read the matrices on the planes. -/
theorem restrictedSlopes_mulVec_of_fixed (a : ι) (x : Fin (k + n) → ℝ) (b : Fin (i + 1))
    (hx : F.plane s.1 (F.frame.lift s.1 x) = F.frame.lift s.1 x) :
    (F.restrictedSlopes R₀ P s.1 a *ᵥ x) b = (Fin.snoc (fun c : Fin n ↦ (g a *ᵥ fun r ↦
      Real.exp (0 / 2) * F.frame.lift s.1 x r) (Fin.natAdd k c)) 0 : Fin (n + 1) → ℝ)
        (rowDir b) := by
  rw [DualFields.restrictedSlopes, ← mulVec_mulVec, ← mulVec_mulVec]
  show (R₀ a *ᵥ (P s.1 *ᵥ F.frame.lift s.1 x)) b = _
  rw [hfix _ hx, hslope a _ b hx]
  simp

omit [Fintype ι] in
include hR₀ hkeep in
/-- The last restricted slope is the axis coordinate. -/
theorem lift_apply_eq_restrictedSlopes (x : Fin (k + n) → ℝ) :
    F.frame.lift s.1 x ax = (F.restrictedSlopes R₀ P s.1 a₀ *ᵥ x) (Fin.last i) := by
  rw [DualFields.restrictedSlopes, hkeep, ← mulVec_mulVec]
  exact (hR₀ _).symm

include h hP horth hrows hσ hσ₀ he he₀ hsmall hi hR₀ hkeep hfix hslope in
/-- **Zero is allowed on the way of covectors over the frame with factors** where both covectors
project to the rows. -/
theorem zero_mem_boundSet_weightedFrame (hm : ContDiff ℝ ∞ m) (hm₀ : ∀ u, 0 < m u)
    {ℓ₀ ℓ₁ : ExtSimplex l → Fin (n + 1) → Fin (k + n) → ℝ}
    (h₀ : ∀ b : Fin (i + 1), rowProjection (F.readRows s.1) *ᵥ
      ℓ₀ s (b.castLE (Nat.succ_le_succ hi)) = F.readRows s.1 b)
    (h₁ : ∀ b : Fin (i + 1), rowProjection (F.readRows s.1) *ᵥ
      ℓ₁ s (b.castLE (Nat.succ_le_succ hi)) = F.readRows s.1 b) (c : ℝ) :
    (s, (0 : ℝ)) ∈ (F.weightedFrame σ e m).boundSet ax g (covectorLine ℓ₀ ℓ₁ c) fun _ ↦ 0 := by
  have hrow : ∀ b, (e s.1 b)⁻¹ • (diagonal (e s.1) * F.readRows s.1) b = F.readRows s.1 b :=
    fun b ↦ funext fun r ↦ by simp [diagonal_mul, (he₀ s.1 b).ne']
  have hproj : rowProjection (F.weightedFrame σ e m |>.rows s.1) = rowProjection (F.readRows s.1) :=
    rowProjection_diagonal_mul (he₀ s.1)
  refine (h.isStraightFrame_weightedFrame hP horth hrows hσ hσ₀ he he₀ hm hm₀
    hsmall).mem_covectorBoundSet_zero hi a₀ (fun x hx ↦ ?_) (he₀ s.1)
    (fun b ↦ by rw [hproj, h₀ b]; exact (hrow b).symm)
    (fun b ↦ by rw [hproj, h₁ b]; exact (hrow b).symm) (fun a x b _ hx ↦ ?_) c
  · rw [← mulVec_mulVec, mulVec_diagonal, Pi.inv_apply,
      ← lift_apply_eq_restrictedSlopes hR₀ hkeep x] at hx
    exact pos_of_mul_pos_right hx (inv_pos.2 (he₀ s.1 _)).le
  · rw [← mulVec_mulVec, mulVec_diagonal, Pi.inv_apply, mul_inv_cancel_left₀ (he₀ s.1 b).ne']
    exact restrictedSlopes_mulVec_of_fixed hfix hslope a x b hx

include h hP horth hrows hσ hσ₀ he he₀ hsmall hi hR₀ hkeep hfix hslope in
/-- **Zero is allowed along the restarted frame** where the covectors project to its rows. -/
theorem zero_mem_boundSet_restartFrame
    {ℓ : ExtSimplex l → Fin (n + 1) → Fin (k + n) → ℝ}
    (hℓ : ∀ b : Fin (i + 1), rowProjection (F.readRows s.1) *ᵥ
      ℓ s (b.castLE (Nat.succ_le_succ hi)) = F.readRows s.1 b) :
    (s, (0 : ℝ)) ∈ (F.restartFrame σ e).boundSet ax g ℓ fun _ ↦ 0 :=
  (h.isStraightFrame_restartFrame hP horth hrows hσ hσ₀ (contDiff_pi.1 he) he₀
    hsmall).mem_boundSet_zero hi a₀ (fun x ↦ lift_apply_eq_restrictedSlopes hR₀ hkeep x)
    (e := fun _ ↦ 1) (fun _ ↦ one_pos)
    (fun b ↦ by rw [inv_one, one_smul]; exact hℓ b)
    fun a x b _ hx ↦ by
      rw [one_mul]
      exact restrictedSlopes_mulVec_of_fixed hfix hslope a x b hx

end IsDualFields

end TangleGeneral.Higher

end
