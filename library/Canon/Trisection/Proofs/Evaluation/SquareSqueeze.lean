/-
Squeezing a square towards one of its axes.
-/
import Canon.Trisection.Proofs.Evaluation.Plumbing
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Squeezing a square towards an axis

The square of half side two is mapped to itself by a map that fixes it near its edge, moves every
point along one of the axes and there, over the square of half side three halves, is the
contraction by a given factor.

## Main definitions

* `HandleCalculus.squareSqueeze`: the map, along the second axis for `true`, the first for `false`.

## Main results

* `HandleCalculus.injective_squareSqueeze`, `HandleCalculus.squareSqueeze_of_abs_le`.
-/

noncomputable section

open Set Function
open scoped ContDiff Topology

namespace HandleCalculus

/-- One on the middle interval of half length three halves, zero from half length fifteen eighths
on. -/
def squareWeight (x : ℝ) : ℝ := Real.smoothTransition ((225 - 64 * x ^ 2) / 81)

/-- The weight is smooth. -/
theorem contDiff_squareWeight : ContDiff ℝ ∞ squareWeight :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))).div_const _)

/-- The weight is one on the middle. -/
theorem squareWeight_eq_one {x : ℝ} (h : |x| ≤ 3 / 2) : squareWeight x = 1 :=
  Real.smoothTransition.one_of_one_le <| by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [sq_abs x, abs_nonneg x]

/-- The weight vanishes near the ends and beyond. -/
theorem squareWeight_eq_zero {x : ℝ} (h : 15 / 8 ≤ |x|) : squareWeight x = 0 :=
  Real.smoothTransition.zero_of_nonpos <| div_nonpos_of_nonpos_of_nonneg (by
    nlinarith [sq_abs x]) (by norm_num)

/-- The weight is non-negative. -/
theorem squareWeight_nonneg (x : ℝ) : 0 ≤ squareWeight x := Real.smoothTransition.nonneg _

/-- The weight is at most one. -/
theorem squareWeight_le_one (x : ℝ) : squareWeight x ≤ 1 := Real.smoothTransition.le_one _

/-- The contraction of the line at the strength `s`. -/
def lineSqueeze (s x : ℝ) : ℝ := (1 - s * squareWeight x) * x

/-- The contraction grows with the point. -/
theorem exists_hasDerivAt_lineSqueeze {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (x : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (lineSqueeze s) d x := by
  have harg : HasDerivAt (fun y : ℝ => (225 - 64 * y ^ 2) / 81) (-(128 * x) / 81) x := by
    refine ((((hasDerivAt_id x).pow 2).const_mul 64).const_sub 225 |>.div_const 81).congr_deriv ?_
    simp
    ring
  set T' := deriv Real.smoothTransition ((225 - 64 * x ^ 2) / 81)
  have hT : 0 ≤ T' := Real.smoothTransition.monotone.deriv_nonneg
  have hw : HasDerivAt squareWeight (T' * (-(128 * x) / 81)) x :=
    ((Real.smoothTransition.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      _).hasDerivAt).comp x harg
  refine ⟨_, ?_, (((hw.const_mul s).const_sub 1).mul (hasDerivAt_id x))⟩
  have h1 : 0 < 1 - s * squareWeight x := by
    linarith [mul_le_of_le_one_right hs.1 (squareWeight_le_one x), hs.2]
  have h2 : 0 ≤ s * T' * (128 * x ^ 2 / 81) := mul_nonneg (mul_nonneg hs.1 hT) (by positivity)
  show 0 < -(s * (T' * (-(128 * x) / 81))) * x + (1 - s * squareWeight x) * 1
  nlinarith

/-- The contraction keeps the interval of half length two. -/
theorem abs_lineSqueeze_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : ℝ) : |lineSqueeze s x| ≤ |x| := by
  rw [lineSqueeze, abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg x) (abs_le.2 ⟨?_, ?_⟩) <;>
    nlinarith [hs.1, hs.2, squareWeight_nonneg x, squareWeight_le_one x]

/-- The square squeezed at the strength `u`: along the second axis for `true`, along the first
one for `false`, the strength tapered across. -/
def squareSqueeze (u : ℝ) : Bool → ℝ × ℝ → ℝ × ℝ
  | false, z => (lineSqueeze (u * squareWeight z.2) z.1, z.2)
  | true, z => (z.1, lineSqueeze (u * squareWeight z.1) z.2)

/-- The squeeze is smooth, jointly in the strength. -/
theorem contDiff_squareSqueeze (b : Bool) : ContDiff ℝ ∞ (uncurry fun u => squareSqueeze u b) := by
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have hy : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  cases b
  · exact ((contDiff_const.sub ((contDiff_fst.mul (contDiff_squareWeight.comp hy)).mul
      (contDiff_squareWeight.comp hx))).mul hx).prodMk hy
  · exact hx.prodMk ((contDiff_const.sub ((contDiff_fst.mul (contDiff_squareWeight.comp hx)).mul
      (contDiff_squareWeight.comp hy))).mul hy)

/-- No squeeze at the strength zero. -/
theorem squareSqueeze_zero (b : Bool) (z : ℝ × ℝ) : squareSqueeze 0 b z = z := by
  cases b <;> simp [squareSqueeze, lineSqueeze]

/-- Near the edge of the square and beyond nothing moves. -/
theorem squareSqueeze_of_le (u : ℝ) (b : Bool) {z : ℝ × ℝ}
    (h : 15 / 8 ≤ |z.1| ∨ 15 / 8 ≤ |z.2|) : squareSqueeze u b z = z := by
  rcases h with h | h <;> cases b <;>
    simp [squareSqueeze, lineSqueeze, squareWeight_eq_zero h]

/-- In the middle the squeeze is the contraction. -/
theorem squareSqueeze_of_abs_le (u : ℝ) (b : Bool) {z : ℝ × ℝ} (h1 : |z.1| ≤ 3 / 2)
    (h2 : |z.2| ≤ 3 / 2) :
    squareSqueeze u b z = if b then (z.1, (1 - u) * z.2) else ((1 - u) * z.1, z.2) := by
  cases b <;> simp [squareSqueeze, lineSqueeze, squareWeight_eq_one h1, squareWeight_eq_one h2]

/-- Points move towards the axis. -/
theorem abs_squareSqueeze_le {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (b : Bool) (z : ℝ × ℝ) :
    |(squareSqueeze u b z).1| ≤ |z.1| ∧ |(squareSqueeze u b z).2| ≤ |z.2| := by
  have h : ∀ x, u * squareWeight x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨mul_nonneg hu.1 (squareWeight_nonneg x),
      mul_le_one₀ hu.2.le (squareWeight_nonneg x) (squareWeight_le_one x)⟩
  cases b
  · exact ⟨abs_lineSqueeze_le (h _) _, le_rfl⟩
  · exact ⟨le_rfl, abs_lineSqueeze_le (h _) _⟩

/-- The strength tapered across stays below one. -/
theorem taper_mem {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (x : ℝ) :
    u * squareWeight x ∈ Ico (0 : ℝ) 1 :=
  ⟨mul_nonneg hu.1 (squareWeight_nonneg x),
    lt_of_le_of_lt (mul_le_of_le_one_right hu.1 (squareWeight_le_one x)) hu.2⟩

/-- The squeeze is injective. -/
theorem injective_squareSqueeze {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (b : Bool) :
    Injective (squareSqueeze u b) := by
  have hmono : ∀ x, StrictMono (lineSqueeze (u * squareWeight x)) := fun x =>
    strictMono_of_deriv_pos fun y => by
      obtain ⟨d, hd, h⟩ := exists_hasDerivAt_lineSqueeze (taper_mem hu x) y
      rwa [h.deriv]
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  cases b <;> simp only [squareSqueeze, Prod.mk.injEq] at h
  · obtain ⟨h, rfl⟩ := h
    rw [(hmono y).injective h]
  · obtain ⟨rfl, h⟩ := h
    rw [(hmono x).injective h]

/-- The derivative of the squeeze is injective. -/
theorem injective_fderiv_squareSqueeze {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (b : Bool) (z : ℝ × ℝ) :
    Injective (fderiv ℝ (squareSqueeze u b) z) := by
  have hs : ContDiff ℝ ∞ (squareSqueeze u b) :=
    (contDiff_squareSqueeze b).comp (contDiff_const.prodMk contDiff_id)
  have hF := (hs.differentiable (by simp) z).hasFDerivAt
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  cases b
  · have h2 : v.2 = 0 := by
      have := ((hasFDerivAt_snd (𝕜 := ℝ) (p := squareSqueeze u false z)).comp z hF).unique
        (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
      simpa [hv] using (DFunLike.congr_fun this v).symm
    obtain ⟨d, hd, hL⟩ := exists_hasDerivAt_lineSqueeze (taper_mem hu z.2) z.1
    have hl : HasDerivAt (fun x => (x, z.2)) ((1 : ℝ), (0 : ℝ)) z.1 :=
      (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
    have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := squareSqueeze u false z)).comp z hF)
      |>.comp_hasDerivAt_of_eq z.1 hl rfl
    have := h1.unique hL
    have hv' : v = v.1 • ((1 : ℝ), (0 : ℝ)) := Prod.ext (by simp) (by simp [h2])
    rw [hv', map_smul] at hv
    rcases smul_eq_zero.1 hv with h | h
    · exact Prod.ext h h2
    · simp [h] at this
      exact absurd this.symm hd.ne'
  · have h1 : v.1 = 0 := by
      have := ((hasFDerivAt_fst (𝕜 := ℝ) (p := squareSqueeze u true z)).comp z hF).unique
        (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
      simpa [hv] using (DFunLike.congr_fun this v).symm
    obtain ⟨d, hd, hL⟩ := exists_hasDerivAt_lineSqueeze (taper_mem hu z.1) z.2
    have hl : HasDerivAt (fun y => (z.1, y)) ((0 : ℝ), (1 : ℝ)) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := squareSqueeze u true z)).comp z hF)
      |>.comp_hasDerivAt_of_eq z.2 hl rfl
    have := h2.unique hL
    have hv' : v = v.2 • ((0 : ℝ), (1 : ℝ)) := Prod.ext (by simp [h1]) (by simp)
    rw [hv', map_smul] at hv
    rcases smul_eq_zero.1 hv with h | h
    · exact Prod.ext h1 h
    · simp [h] at this
      exact absurd this.symm hd.ne'

end HandleCalculus
