import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.TipTurn
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.TipCorner

/-!
# The chart at the crossing of a tip and a loop

A loop of slope `u` crosses the middle of a tip by the step `v`. The chart there has the loop
along the first axis and the tip along the second, sees the models of a crossing in a square of
half width `1 / 64` and keeps the heights below the ends of a tip out.

## Main definitions

* `Canon.Skein.ShellTip.IsCross`: the directions of a loop and a tip that cross once.
* `Canon.Skein.ShellTip.crossChart`: the chart at their crossing.
-/

noncomputable section

open Real Set Filter Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein.ShellTip

open LineKink (Space framed)
open Torus (squash Window toHeight angleMap)
open Torus.Window (height)

/-- The vector of a lattice point. -/
def dir (u : ℤ × ℤ) : ℝ × ℝ := (u.1, u.2)

/-- The directions of a loop and of a tip that meet once, in a positive order and transversely. -/
structure IsCross (u : ℤ × ℤ) (v : ℝ × ℝ) : Prop where
  coprime : IsCoprime u.1 u.2
  det_pos : 0 < (u.1 : ℝ) * v.2 - u.2 * v.1
  det_le : (u.1 : ℝ) * v.2 - u.2 * v.1 ≤ 1
  small_fst : |(u.1 : ℝ)| + |v.1| ≤ 4
  small_snd : |(u.2 : ℝ)| + |v.2| ≤ 4
  half : ∃ n : ℤ, v.2 = n + 1 / 2
  step : IsStep v

/-- The point with the coordinates `q` along a loop and a tip round their crossing `c`. -/
def gridPoint (c : ℝ × ℝ) (u : ℤ × ℤ) (v q : ℝ × ℝ) : ℝ × ℝ := c + q.1 • dir u + q.2 • v

/-- A whole number of turns along a loop closes up. -/
lemma gridPoint_add_int (c : ℝ × ℝ) (u : ℤ × ℤ) (v q : ℝ × ℝ) (k : ℤ) :
    ∀ z : ℝ, shellPoint !₂[(gridPoint c u v (q.1 + k, q.2)).1,
        (gridPoint c u v (q.1 + k, q.2)).2, z] =
      shellPoint !₂[(gridPoint c u v q).1, (gridPoint c u v q).2, z] := fun z =>
  shellPoint_eq_iff.2 ⟨⟨⟨k * u.1, by simp [gridPoint, dir]; ring⟩,
    k * u.2, by simp [gridPoint, dir]; ring⟩, rfl⟩

/-- Two points round a crossing that cover one point have whole turns between them. -/
lemma IsCross.of_shellPoint_eq {u : ℤ × ℤ} {v : ℝ × ℝ} (h : IsCross u v) {c q q' : ℝ × ℝ}
    {z z' : ℝ} (hY : |q.2 - q'.2| < 1)
    (e : shellPoint !₂[(gridPoint c u v q).1, (gridPoint c u v q).2, z] =
      shellPoint !₂[(gridPoint c u v q').1, (gridPoint c u v q').2, z']) :
    q.2 = q'.2 ∧ (∃ k : ℤ, q.1 = q'.1 + k) ∧ z = z' := by
  obtain ⟨⟨⟨m, hm⟩, n, hn⟩, hz⟩ := shellPoint_eq_iff.1 e
  simp [gridPoint, dir] at hm hn hz
  set d := (u.1 : ℝ) * v.2 - u.2 * v.1 with hd
  have hdet : (q.2 - q'.2) * d = ((u.1 * n - u.2 * m : ℤ) : ℝ) := by
    push_cast
    linear_combination (u.1 : ℝ) * hn - (u.2 : ℝ) * hm
  have hlt : |(((u.1 * n - u.2 * m : ℤ)) : ℝ)| < 1 := by
    rw [← hdet, abs_mul, abs_of_pos h.det_pos]
    calc |q.2 - q'.2| * d ≤ |q.2 - q'.2| * 1 :=
          mul_le_mul_of_nonneg_left h.det_le (abs_nonneg _)
      _ < 1 := by linarith
  have hk0 : u.1 * n - u.2 * m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  rw [hk0, Int.cast_zero] at hdet
  have hq : q.2 - q'.2 = 0 := (mul_eq_zero.1 hdet).resolve_right h.det_pos.ne'
  refine ⟨by linarith, ?_, hz⟩
  obtain ⟨a, b, hab⟩ := h.coprime
  refine ⟨a * m + b * n, ?_⟩
  have hab' : (a : ℝ) * u.1 + b * u.2 = 1 := by exact_mod_cast hab
  push_cast
  rw [show q.2 = q'.2 by linarith] at hm hn
  linear_combination (a : ℝ) * hm + (b : ℝ) * hn - (q.1 - q'.1) * hab'

/-- The squeeze of the vertical axis into the levels of a tip. -/
def squeeze (p : Space) : Space := !₂[p 0, p 1, squash (8 * p 2) / 8]

lemma contDiff_squeeze : ContDiff ℝ ∞ squeeze := by
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : Space => p k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  exact contDiff_point (hp 0) (hp 1)
    ((Torus.contDiff_squash.comp (contDiff_const.mul (hp 2))).div_const 8)

lemma fderiv_squeeze (p v : Space) :
    fderiv ℝ squeeze p v = !₂[v 0, v 1, deriv squash (8 * p 2) * v 2] := by
  have hline : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h := ((contDiff_squeeze.differentiable (by simp)) p).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have h3 := ((Torus.contDiff_squash.differentiable (by simp) (8 * (p 2 + 0 * v 2))).hasDerivAt.comp
    (0 : ℝ) ((((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).const_add (p 2)).const_mul 8)).div_const 8
  have := hasDerivAt_point (((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0))
    (((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 1)) h3
  refine h.unique ((this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
  · ext k; fin_cases k <;> simp
    ring
  · ext k; fin_cases k <;> simp [squeeze]

lemma isPositiveEmbedding_squeeze : IsPositiveEmbedding (standardOrientation 3) squeeze := by
  refine isPositiveEmbedding_of_isOrientationPreserving contDiff_squeeze.contMDiff
    (fun p q h => ?_) fun p => ?_
  · have e : ∀ i, squeeze p i = squeeze q i := fun i => by rw [h]
    ext i
    fin_cases i
    · simpa [squeeze] using e 0
    · simpa [squeeze] using e 1
    · exact mul_left_cancel₀ (show (8 : ℝ) ≠ 0 by norm_num)
        (Torus.squash_injective (by simpa [squeeze] using e 2))
  · show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
    rw [preservesOrientation_self_iff_det_pos]
    set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, Closure.differential_eq_fderiv, fderiv_squeeze, b,
      Torus.deriv_squash_pos]

/-- The window of angles round a crossing. -/
def crossWindow {u : ℤ × ℤ} {v : ℝ × ℝ} (h : IsCross u v) (c : ℝ × ℝ) : Window where
  centre := (2 * π * c.1, 2 * π * c.2)
  fstEdge := (2 * π / 64 * u.1, 2 * π / 64 * u.2)
  sndEdge := (2 * π / 64 * v.1, 2 * π / 64 * v.2)
  det_pos := by
    have hπ : 0 < 2 * π / 64 := by positivity
    have := mul_pos (mul_pos hπ hπ) h.det_pos
    linarith
  small_fst := by
    rw [abs_mul, abs_mul, ← mul_add, abs_of_pos (show 0 < 2 * π / 64 by positivity)]
    have := mul_le_mul_of_nonneg_left h.small_fst (show 0 ≤ 2 * π / 64 by positivity)
    linarith [pi_le_four]
  small_snd := by
    rw [abs_mul, abs_mul, ← mul_add, abs_of_pos (show 0 < 2 * π / 64 by positivity)]
    have := mul_le_mul_of_nonneg_left h.small_snd (show 0 ≤ 2 * π / 64 by positivity)
    linarith [pi_le_four]

/-- The chart at the crossing of a loop and a tip. -/
def crossChart {u : ℤ × ℤ} {v : ℝ × ℝ} (h : IsCross u v) (c : ℝ × ℝ) :
    Space → Torus × openUnitInterval :=
  (crossWindow h c).chart ∘ squeeze

lemma crossChart_apply {u : ℤ × ℤ} {v : ℝ × ℝ} (h : IsCross u v) (c : ℝ × ℝ) {p : Space}
    (hp : p ∈ modelBox) :
    crossChart h c p = shellPoint !₂[(gridPoint c u v (p 0 / 64, p 1 / 64)).1,
      (gridPoint c u v (p 0 / 64, p 1 / 64)).2, squash (8 * p 2) / 8] := by
  have h0 : squash (p 0) = p 0 := Torus.squash_eq_self (hp 0).le
  have h1 : squash (p 1) = p 1 := Torus.squash_eq_self (hp 1).le
  simp only [crossChart, Function.comp_apply, Window.chart, Window.planeMap, Torus.angleCover,
    shellPoint, squeeze, crossWindow, Window.angles, Prod.map_apply, id_eq,
    PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]
  refine Prod.ext (congrArg (angleMap 1) ?_) ?_
  · simp [gridPoint, dir]
    constructor <;> ring
  · simp

lemma framed_crossChart {u : ℤ × ℤ} {v : ℝ × ℝ} (h : IsCross u v) (c : ℝ × ℝ) {p : Space}
    (hp : p ∈ modelBox) (h2 : |p 2| < 1 / 8) :
    framed (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (crossChart h c) (p, vertical) =
      framed (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) shellPoint
        (!₂[(gridPoint c u v (p 0 / 64, p 1 / 64)).1,
          (gridPoint c u v (p 0 / 64, p 1 / 64)).2, p 2], vertical) := by
  have h8 : |8 * p 2| < 1 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hs : squeeze p = p := by
    ext k; fin_cases k <;> simp [squeeze, Torus.squash_eq_self h8.le]
  rw [framed_shellPoint_vertical (by simp; linarith), framed, crossChart,
    tangentMap_comp_at _ ((crossWindow h c).contMDiff_chart.mdifferentiableAt (by simp))
      (contDiff_squeeze.contMDiff.mdifferentiableAt (n := ∞) (by simp))]
  have hd : tangentMap (𝓡 3) (𝓡 3) squeeze ⟨p, vertical⟩ = ⟨p, vertical⟩ :=
    Bundle.TotalSpace.ext hs (heq_of_eq ((DFunLike.congr_fun
      (Closure.differential_eq_fderiv _ _) vertical).trans (by
        rw [fderiv_squeeze, Torus.deriv_squash_eq_one h8]
        ext k; fin_cases k <;> simp [vertical])))
  rw [hd, (crossWindow h c).tangentMap_chart_vertical hp]
  congr 1
  simp [crossWindow, Window.angles, gridPoint, dir]
  constructor <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {ι : Torus × openUnitInterval → M}
  (hs : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ∞ ι) (hi : Function.Injective ι)
  (ho : IsOrientationPreserving (thickeningOrientation Torus.orientation) o ι)
include hs hi ho

lemma isPositiveEmbedding_crossChart {u : ℤ × ℤ} {v : ℝ × ℝ} (h : IsCross u v) (c : ℝ × ℝ) :
    IsPositiveEmbedding o (ι ∘ crossChart h c) := by
  have hw : IsPositiveEmbedding o (ι ∘ (crossWindow h c).chart) :=
    (crossWindow h c).isPositiveEmbedding_chart.comp hs hi ho
  exact isPositiveEmbedding_squeeze.comp hw.2.1 hw.1.injective hw.isOrientationPreserving

end Canon.Skein.ShellTip
