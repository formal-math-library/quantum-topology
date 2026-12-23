import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Profile

/-!
# Bands

A band is the zero set of `(2 y - 1) ^ 2 - g`, for a function `g` of time, or of height and time.
Where `g` is `1` it consists of the two lines over `0` and `1`, where it is negative it is empty,
and it is a regular zero set exactly if `0` is a regular value of `g`.

## Main definitions

* `Bord2.band`, `Bord2.sheet`: the functions of bands of curves and of surfaces.
* `Bord2.pairFn`, `Bord2.emptyFn`: the functions of a pair of points and of the empty object.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon.Bord2

/-- A function of position vanishing at `0` and `1`. -/
def pairFn (y : ℝ) : ℝ := (2 * y - 1) ^ 2 - 1

/-- A positive function of position. -/
def emptyFn (y : ℝ) : ℝ := (2 * y - 1) ^ 2 + 1

theorem emptyFn_pos (y : ℝ) : 0 < emptyFn y := by
  unfold emptyFn
  positivity

theorem pairFn_eq_zero_iff {y : ℝ} : pairFn y = 0 ↔ y = 0 ∨ y = 1 := by
  rw [show pairFn y = 4 * (y * (y - 1)) by unfold pairFn; ring]
  simp [sub_eq_zero]

/-- The function of the band of a function of time. -/
def band (g : ℝ → ℝ) (x : ℝ × ℝ) : ℝ := (2 * x.2 - 1) ^ 2 - g x.1

/-- The function of the band of a function of height and time. -/
def sheet (G : ℝ × ℝ → ℝ) (x : ℝ × ℝ × ℝ) : ℝ := (2 * x.2.2 - 1) ^ 2 - G (x.1, x.2.1)

theorem hasFDerivAt_band {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x : ℝ × ℝ) :
    HasFDerivAt (band g) ((4 * (2 * x.2 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ -
      deriv g x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
  have h1 := (((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).const_mul 2).sub_const 1).pow 2
  have h2 := ((hg.differentiable (by simp) x.1).hasDerivAt).comp_hasFDerivAt x
    (hasFDerivAt_fst (𝕜 := ℝ))
  refine (h1.sub h2).congr_fderiv ?_
  ext <;> (simp; try ring)

theorem contDiff_band {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (band g) :=
  (((contDiff_const.mul contDiff_snd).sub contDiff_const).pow 2).sub (hg.comp contDiff_fst)

/-- The band of a function is regular if `0` is a regular value of the function. -/
theorem isRegularFunction_band {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (h : ∀ t, g t = 0 → deriv g t ≠ 0) : IsRegularFunction (band g) := by
  refine ⟨contDiff_band hg, fun x hx h0 ↦ ?_⟩
  have e₂ := DFunLike.congr_fun ((hasFDerivAt_band hg x).fderiv.symm.trans h0) (0, 1)
  have e₁ := DFunLike.congr_fun ((hasFDerivAt_band hg x).fderiv.symm.trans h0) (1, 0)
  simp at e₁ e₂
  refine h x.1 ?_ e₁
  simpa [band, e₂] using hx

theorem hasFDerivAt_sheet {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (x : ℝ × ℝ × ℝ) :
    HasFDerivAt (sheet G) ((4 * (2 * x.2.2 - 1)) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) - (fderiv ℝ G (x.1, x.2.1)).comp
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) x := by
  have h1 := ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := x)).const_mul 2).sub_const 1 |>.pow 2
  have h2 := ((hG.differentiable (by simp) (x.1, x.2.1)).hasFDerivAt).comp x
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt
  refine (h1.sub h2).congr_fderiv ?_
  ext <;> (simp; try ring)

theorem contDiff_sheet {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (sheet G) :=
  (((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).sub contDiff_const).pow 2).sub
    (hG.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))

/-- The band of a function of height and time is regular if `0` is a regular value of it. -/
theorem isRegularFunction_sheet {G : ℝ × ℝ → ℝ} (hG : IsRegularFunction G) :
    IsRegularFunction (sheet G) := by
  refine ⟨contDiff_sheet hG.contDiff, fun x hx h0 ↦ ?_⟩
  have h' := (hasFDerivAt_sheet hG.contDiff x).fderiv.symm.trans h0
  have e₂ := DFunLike.congr_fun h' (0, 0, 1)
  simp at e₂
  refine hG.fderiv_ne_zero (x.1, x.2.1) ?_ ?_
  · simp only [sheet] at hx
    rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero, sub_zero, mul_eq_zero] at e₂
    rw [e₂.resolve_left (by norm_num)] at hx
    linarith
  ext
  · simpa using DFunLike.congr_fun h' (1, 0, 0)
  · simpa using DFunLike.congr_fun h' (0, 1, 0)

theorem abs_le_one_of_sq_le_one {y : ℝ} (h : (2 * y - 1) ^ 2 ≤ 1) : |y| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith

/-- A band of a function at most `1` with the signs of `p` up to some positive time and of `q`
from shortly before its length, as a curve profile. -/
def CurveProfile.ofBand {p q : ℝ → ℝ} (g : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hg : ContDiff ℝ ∞ g)
    (hreg : ∀ t, g t = 0 → deriv g t ≠ 0) (hle : ∀ t, g t ≤ 1)
    (hcol : ∃ δ > 0, (∀ t y, t < δ → band g (t, y) = p y) ∧
      ∀ t y, L - δ < t → band g (t, y) = q y) :
    CurveProfile p q where
  fn := band g
  length := L
  length_nonneg := hL
  regular := isRegularFunction_band hg hreg
  exists_bound := ⟨1, fun x hx ↦ abs_le_one_of_sq_le_one (by
    have := hle x.1
    unfold band at hx
    linarith)⟩
  exists_collar := let ⟨δ, hδ, hp, hq⟩ := hcol
    ⟨δ, hδ, fun t y ht ↦ by rw [hp t y ht], fun t y ht ↦ by rw [hq t y ht]⟩

end Canon.Bord2
