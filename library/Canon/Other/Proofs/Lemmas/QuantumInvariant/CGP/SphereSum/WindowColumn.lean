import Canon.Other.Proofs.Knot.KnotType
import Canon.Other.Proofs.Lemmas.Analysis.IncreasingThrough
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Manifold.Slab.GermPlacement
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DilationReading
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Basic
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Encircling.Picture

/-!
# A column in the window of the shell

A map of space into the window of the shell carries the vertical lines at the lanes of the middle
plane onto radial lines in the plane of the diagrams, downwards as the height increases. So a
radial row is seen there as a straight row, and beside the unit circle the flat circle round the
lanes is moved onto that circle away from the row.

## Main definitions

* `Canon.CircleSurgery.windowColumn`: the map of space, for given places of the lines.

## Main results

* `Canon.CircleSurgery.exists_columnPlaces`
* `Canon.CircleSurgery.isPositiveEmbedding_boxSpace_windowColumn`
* `Canon.CircleSurgery.eq_lane_of_windowColumn`
* `Canon.Skein.IsRadialRow.isStraightRow_windowColumn`
* `Canon.CircleSurgery.exists_ambientIsotopy_windowCircle`
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon.CircleSurgery

open Skein (Encircled.lane)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The coordinate of the window across the shell over a height: it decreases, and keeps between
the radii two and three. -/
def columnTime (y : ℝ) : ℝ := tan (log (3 / 2) / 2 - π / 2) - exp y

/-- The first coordinate of the point of the unit circle in the direction of `(f t, -1)`. -/
def columnRe (f : ℝ → ℝ) (t : ℝ) : ℝ := f t / √(1 + f t ^ 2)

/-- Minus the second coordinate of the point of the unit circle in the direction of `(f t, -1)`. -/
def columnIm (f : ℝ → ℝ) (t : ℝ) : ℝ := 1 / √(1 + f t ^ 2)

/-- The column in the coordinates of the window, the lines at `t` going to the direction of
`(f t, -1, 0)`. -/
def windowColumn (f : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[columnRe f (z 0), 2 * z 2 - columnIm f (z 0), columnTime (z 1)]

/-- Finitely many increasing places are taken at the lanes by a smooth increasing function. -/
theorem exists_columnPlaces {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ ∀ j, f (Encircled.lane n j) = x j := by
  cases n with
  | zero => exact ⟨id, contDiff_id, fun t => by simp, fun j => j.elim0⟩
  | succ n =>
    exact exists_increasing_through n _ _
      (fun i j h => mul_lt_mul_of_pos_left (Skein.lanePlace_strictMono _ h) (by norm_num)) hx

section Coordinates

variable {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ t, 0 < deriv f t)

private lemma contDiff_columnTime : ContDiff ℝ ∞ columnTime :=
  contDiff_const.sub Real.contDiff_exp

private lemma hasDerivAt_columnTime (y : ℝ) : HasDerivAt columnTime (-exp y) y :=
  (Real.hasDerivAt_exp y).const_sub _

/-- The column stays in the lower part of the shell. -/
private lemma exp_windowTime_columnTime_lt (y : ℝ) :
    exp (2 * π * windowTime (columnTime y)) < 3 / 2 := by
  have h0 : 0 < log (3 / 2) := log_pos (by norm_num)
  have h1 : log (3 / 2) < 2 * π := by
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num), two_le_pi]
  have ht : arctan (columnTime y) < log (3 / 2) / 2 - π / 2 := by
    rw [← arctan_tan (x := log (3 / 2) / 2 - π / 2) (by linarith) (by linarith)]
    exact arctan_strictMono (by rw [columnTime]; linarith [exp_pos y])
  have h : 2 * π * windowTime (columnTime y) = π + 2 * arctan (columnTime y) := by
    rw [windowTime]
    field_simp
  calc exp (2 * π * windowTime (columnTime y)) < exp (log (3 / 2)) :=
        exp_lt_exp.2 (by rw [h]; linarith)
    _ = 3 / 2 := exp_log (by norm_num)

/-- The middle of the column is below the middle of the window. -/
private lemma sin_windowTime_columnTime_pos (y : ℝ) :
    0 < sin (2 * π * windowTime (columnTime y)) := by
  have h := windowTime_mem (columnTime y)
  refine sin_pos_of_pos_of_lt_pi (mul_pos two_pi_pos h.1) ?_
  have := (lt_log_iff_exp_lt (by norm_num)).2 (exp_windowTime_columnTime_lt y)
  linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num), two_le_pi]

private lemma sqrt_one_add_sq_pos (a : ℝ) : 0 < √(1 + a ^ 2) := sqrt_pos.2 (by positivity)

private lemma columnRe_sq_add (f : ℝ → ℝ) (t : ℝ) : columnRe f t ^ 2 + columnIm f t ^ 2 = 1 := by
  have h := sqrt_one_add_sq_pos (f t)
  rw [columnRe, columnIm, div_pow, div_pow, ← add_div, sq_sqrt (by positivity),
    div_eq_one_iff_eq (by positivity)]
  ring

private lemma columnIm_mem (f : ℝ → ℝ) (t : ℝ) : columnIm f t ∈ Ioc (0 : ℝ) 1 :=
  ⟨one_div_pos.2 (sqrt_one_add_sq_pos _),
    (div_le_one (sqrt_one_add_sq_pos _)).2 (one_le_sqrt.2 (by nlinarith [sq_nonneg (f t)]))⟩

include hf in
private lemma contDiff_sqrt_one_add : ContDiff ℝ ∞ fun t => √(1 + f t ^ 2) :=
  (contDiff_const.add (hf.pow 2)).sqrt fun t =>
    (show (0 : ℝ) < 1 + f t ^ 2 by positivity).ne'

include hf in
private lemma contDiff_columnRe : ContDiff ℝ ∞ (columnRe f) :=
  hf.div (contDiff_sqrt_one_add hf) fun _ => (sqrt_one_add_sq_pos _).ne'

include hf in
private lemma contDiff_columnIm : ContDiff ℝ ∞ (columnIm f) :=
  contDiff_const.div (contDiff_sqrt_one_add hf) fun _ => (sqrt_one_add_sq_pos _).ne'

include hf in
private lemma hasDerivAt_sqrt_one_add (t : ℝ) :
    HasDerivAt (fun t => √(1 + f t ^ 2)) (f t * deriv f t / √(1 + f t ^ 2)) t := by
  refine ((((hf.differentiable (by simp) t).hasDerivAt.pow 2).const_add 1).sqrt
    (show (0 : ℝ) < 1 + f t ^ 2 by positivity).ne').congr_deriv ?_
  have := (sqrt_one_add_sq_pos (f t)).ne'
  field_simp
  simp [mul_assoc]
  field_simp

include hf in
private lemma hasDerivAt_columnRe (t : ℝ) :
    HasDerivAt (columnRe f) (deriv f t / √(1 + f t ^ 2) ^ 3) t := by
  refine ((hf.differentiable (by simp) t).hasDerivAt.div (hasDerivAt_sqrt_one_add hf t)
    (sqrt_one_add_sq_pos _).ne').congr_deriv ?_
  have := (sqrt_one_add_sq_pos (f t)).ne'
  have h := sq_sqrt (show (0 : ℝ) ≤ 1 + f t ^ 2 by positivity)
  field_simp
  linear_combination deriv f t * h

include hf in
private lemma hasDerivAt_columnIm (t : ℝ) :
    HasDerivAt (columnIm f) (-(f t * deriv f t) / √(1 + f t ^ 2) ^ 3) t := by
  refine ((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_sqrt_one_add hf t)
    (sqrt_one_add_sq_pos _).ne').congr_deriv ?_
  have := (sqrt_one_add_sq_pos (f t)).ne'
  field_simp
  ring

include hf hf' in
private lemma strictMono_columnRe : StrictMono (columnRe f) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_columnRe hf) fun t =>
    div_pos (hf' t) (pow_pos (sqrt_one_add_sq_pos _) 3)

include hf in
lemma contDiff_windowColumn : ContDiff ℝ ∞ (windowColumn f) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun z : E3 => z i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (contDiff_columnRe hf).comp (hc 0)
  · exact (contDiff_const.mul (hc 2)).sub ((contDiff_columnIm hf).comp (hc 0))
  · exact contDiff_columnTime.comp (hc 1)

include hf hf' in
theorem windowColumn_injective : Injective (windowColumn f) := fun v w h => by
  have h0 := congrArg (fun q : E3 => q 0) h
  have h1 := congrArg (fun q : E3 => q 1) h
  have h2 := congrArg (fun q : E3 => q 2) h
  simp [windowColumn] at h0 h1 h2
  have e0 := (strictMono_columnRe hf hf').injective h0
  have e1 : v 1 = w 1 := exp_injective (sub_right_injective h2)
  ext i
  fin_cases i
  exacts [e0, e1, by rw [e0] at h1; simpa using h1]

private lemma fderiv_apply_of_line {φ : E3 → E3} {z e : E3} (hφ : DifferentiableAt ℝ φ z) {d : ℝ}
    {i : Fin 3} (h : HasDerivAt (fun t : ℝ => φ (z + t • e) i) d 0) :
    fderiv ℝ φ z e i = d := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (HasFDerivAt.comp_hasDerivAt (l := φ) (0 : ℝ) (by simpa using hφ.hasFDerivAt) h1)
  exact (h2.unique h).symm ▸ rfl

include hf in
private lemma fderiv_windowColumn_apply (z u : E3) :
    fderiv ℝ (windowColumn f) z u =
      !₂[deriv (columnRe f) (z 0) * u 0, 2 * u 2 - deriv (columnIm f) (z 0) * u 0,
        -exp (z 1) * u 1] := by
  have hd := (contDiff_windowColumn hf).differentiable (by simp) z
  have hsh : ∀ {g : ℝ → ℝ} {g' a b : ℝ}, HasDerivAt g g' a →
      HasDerivAt (fun t : ℝ => g (a + t * b)) (g' * b) 0 := fun {g g' a b} h => by
    have h1 : HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
    exact HasDerivAt.comp (0 : ℝ) (by simpa using h) h1
  ext i
  refine fderiv_apply_of_line hd ?_
  have h0 := hsh (b := u 0) ((contDiff_columnRe hf).differentiable (by simp) (z 0)).hasDerivAt
  have h1 := hsh (b := u 0) ((contDiff_columnIm hf).differentiable (by simp) (z 0)).hasDerivAt
  have h2 := hsh (b := u 1) (hasDerivAt_columnTime (z 1))
  have h3 : HasDerivAt (fun t : ℝ => 2 * (z 2 + t * u 2)) (2 * u 2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (u 2)).const_add (z 2)).const_mul 2
  fin_cases i <;> simp [windowColumn]
  exacts [h0, h3.sub h1, h2.congr_deriv (by ring)]

include hf hf' in
private lemma det_fderiv_windowColumn_pos (z : E3) :
    0 < LinearMap.det (fderiv ℝ (windowColumn f) z).toLinearMap := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, fderiv_windowColumn_apply hf, (hasDerivAt_columnRe hf _).deriv]
  exact mul_pos (mul_pos (div_pos (hf' _) (pow_pos (sqrt_one_add_sq_pos _) 3)) two_pos) (exp_pos _)

private lemma det_fderiv_boxSpace_pos (x : E3) :
    0 < LinearMap.det (fderiv ℝ boxSpace x).toLinearMap := by
  have hc : Continuous fun y => LinearMap.det (fderiv ℝ boxSpace y).toLinearMap :=
    ContinuousLinearMap.continuous_det.comp (contDiff_boxSpace.continuous_fderiv (by simp))
  have hne : ∀ y, LinearMap.det (fderiv ℝ boxSpace y).toLinearMap ≠ 0 := fun y => by
    have h := bijective_differential (isLocalDiffeomorphAt_boxSpace y) (by simp)
    rw [Skein.Closure.differential_eq_fderiv] at h
    exact (LinearEquiv.ofBijective (fderiv ℝ boxSpace y).toLinearMap h).isUnit_det'.ne_zero
  have h0 : 0 < LinearMap.det (fderiv ℝ boxSpace 0).toLinearMap := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    convert det_fderiv_boxSpace using 2
    ext i j
    simp [LinearMap.toMatrix_apply]
  by_contra hx
  obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨x, not_lt.1 hx⟩ ⟨0, h0.le⟩
  exact hne y hy

include hf hf' in
/-- The column is positively embedded in the coordinates of the window. -/
theorem isPositiveEmbedding_windowColumn :
    Skein.IsPositiveEmbedding (standardOrientation 3) (windowColumn f) :=
  isPositiveEmbedding_of_det_fderiv_pos (contDiff_windowColumn hf) (windowColumn_injective hf hf')
    (det_fderiv_windowColumn_pos hf hf')

include hf hf' in
/-- Beside the unit circle the column is positively embedded. -/
theorem isPositiveEmbedding_boxSpace_windowColumn :
    Skein.IsPositiveEmbedding (standardOrientation 3) (boxSpace ∘ windowColumn f) :=
  isPositiveEmbedding_of_det_fderiv_pos (contDiff_boxSpace.comp (contDiff_windowColumn hf))
    (boxSpace_injective.comp (windowColumn_injective hf hf')) fun z => by
      rw [fderiv_comp z (contDiff_boxSpace.differentiable (by simp) _)
        ((contDiff_windowColumn hf).differentiable (by simp) _)]
      show 0 < LinearMap.det ((fderiv ℝ boxSpace (windowColumn f z)).toLinearMap ∘ₗ
        (fderiv ℝ (windowColumn f) z).toLinearMap)
      rw [LinearMap.det_comp]
      exact mul_pos (det_fderiv_boxSpace_pos _) (det_fderiv_windowColumn_pos hf hf' z)

include hf hf' in
theorem boxShell_windowColumn_injective : Injective (boxShell ∘ windowColumn f) :=
  boxShell_injective.comp (windowColumn_injective hf hf')

/-- The column lies between the radii two and three. -/
theorem norm_boxShell_windowColumn_mem (f : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    ‖boxShell (windowColumn f z)‖ ∈ Ioo (2 : ℝ) 3 := by
  rw [norm_boxShell]
  have h := one_lt_exp_iff.2 (mul_pos two_pi_pos (windowTime_mem (windowColumn f z 2)).1)
  have h' := exp_windowTime_columnTime_lt (z 1)
  have e : windowColumn f z 2 = columnTime (z 1) := by simp [windowColumn]
  rw [e] at h ⊢
  exact ⟨by linarith, by linarith⟩

/-- In the middle plane the column is on the page, each vertical line on a radial line. -/
theorem boxShell_windowColumn_mid (f : ℝ → ℝ) (t y : ℝ) :
    boxShell (windowColumn f !₂[t, y, 0]) =
      (2 * exp (2 * π * windowTime (columnTime y)) / √(1 + f t ^ 2)) • !₂[f t, -1, 0] := by
  have h := (sqrt_one_add_sq_pos (f t)).ne'
  have hs := columnRe_sq_add f t
  ext i
  fin_cases i <;> simp [boxShell, windowColumn, polarVec, sphereVec, windowPoint,
    Complex.normSq_apply, ← pow_two, hs]
  all_goals simp [columnRe, columnIm]
  all_goals field_simp
  all_goals norm_num

/-- The lines at the lanes go to the rays at the places. -/
theorem exists_boxShell_windowColumn_lane {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ j, f (Encircled.lane n j) = x j) (j : Fin n) (y : ℝ) :
    ∃ s : ℝ, 0 < s ∧
      boxShell (windowColumn f !₂[Encircled.lane n j, y, 0]) = s • !₂[x j, -1, 0] := by
  have h := boxShell_windowColumn_mid f (Encircled.lane n j) y
  rw [hx j] at h
  exact ⟨_, div_pos (mul_pos two_pos (exp_pos _)) (sqrt_one_add_sq_pos _), h⟩

/-- A point of the window on a ray in the page has the direction of the ray as its coordinates
across. -/
private lemma coordinates_of_mem_ray {v : E3} {a s : ℝ} (hs : 0 < s)
    (h : boxShell v = s • !₂[a, -1, 0]) :
    v 0 = a / √(1 + a ^ 2) ∧ v 1 = -(1 / √(1 + a ^ 2)) := by
  have e0 := congrArg (fun q : E3 => q 0) h
  have e1 := congrArg (fun q : E3 => q 1) h
  have e2 := congrArg (fun q : E3 => q 2) h
  simp [boxShell, polarVec, sphereVec, windowPoint, Complex.normSq_apply] at e0 e1 e2
  set E := exp (2 * π * windowTime (v 2)) with hE
  have hE0 : 0 < E := exp_pos _
  have hN : (1 + (v 0 * v 0 + v 1 * v 1) : ℝ) ≠ 0 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hn : v 0 * v 0 + v 1 * v 1 = 1 := by
    rcases e2 with h | h
    · exact absurd h hN
    · linarith
  rw [hn] at e0 e1
  have h0 : v 0 = (s / (2 * E)) * a := by field_simp; linarith
  have h1 : v 1 = -(s / (2 * E)) := by field_simp; linarith
  have hk : (s / (2 * E)) ^ 2 * (1 + a ^ 2) = 1 := by
    rw [h0, h1] at hn
    linarith
  have hk' : s / (2 * E) = 1 / √(1 + a ^ 2) := by
    rw [eq_div_iff (sqrt_one_add_sq_pos a).ne']
    refine (pow_left_inj₀ (by positivity) zero_le_one two_ne_zero).1 ?_
    rw [mul_pow, sq_sqrt (by positivity), hk, one_pow]
  rw [h0, h1, hk']
  exact ⟨by ring, rfl⟩

include hf hf' in
/-- A point of the column on the ray at a place is on the line at its lane. -/
theorem eq_lane_of_windowColumn {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ j, f (Encircled.lane n j) = x j) {z : EuclideanSpace ℝ (Fin 3)} {j : Fin n} {s : ℝ}
    (hs : 0 < s) (h : boxShell (windowColumn f z) = s • !₂[x j, -1, 0]) :
    z 0 = Encircled.lane n j ∧ z 2 = 0 := by
  obtain ⟨h0, h1⟩ := coordinates_of_mem_ray hs h
  rw [← hx j] at h0 h1
  simp [windowColumn] at h0 h1
  have e0 : z 0 = Encircled.lane n j := (strictMono_columnRe hf hf').injective h0
  rw [e0] at h1
  simp [columnIm] at h1
  exact ⟨e0, h1⟩

include hf hf' in
/-- The differential of the column at a point of the middle plane, in the coordinates of the page:
across to the left, outwards, and off the page. -/
private theorem exists_fderiv_windowColumn_mid (t y : ℝ) : ∃ A R K a b : ℝ, 0 < A ∧ R < 0 ∧ 0 < K ∧
    ∀ u : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (boxShell ∘ windowColumn f) !₂[t, y, 0] u =
        !₂[u 0 * A + u 1 * R * f t + u 2 * a, u 0 * A * f t - u 1 * R + u 2 * b, u 2 * K] := by
  set φ := boxShell ∘ windowColumn f with hφ
  have hd : DifferentiableAt ℝ φ !₂[t, y, 0] :=
    (contDiff_boxShell.comp (contDiff_windowColumn hf)).differentiable (by simp) _
  set E : ℝ → ℝ := fun v => 2 * exp (2 * π * windowTime (columnTime v)) with hE
  set S := √(1 + f t ^ 2) with hS
  have hS0 : 0 < S := sqrt_one_add_sq_pos _
  set E' := E y * (2 * π * (1 / (1 + columnTime y ^ 2) / π * -exp y))
  have hE' : HasDerivAt E E' y := by
    have hw : HasDerivAt windowTime (1 / (1 + columnTime y ^ 2) / π) (columnTime y) :=
      ((hasDerivAt_arctan _).div_const π).const_add (1 / 2)
    exact (((hw.comp y (hasDerivAt_columnTime y)).const_mul (2 * π)).exp.const_mul 2).congr_deriv
      (by simp only [E', E, Function.comp]; ring)
  set A := E y * (deriv f t / S ^ 3)
  set a := fderiv ℝ φ !₂[t, y, 0] (EuclideanSpace.single 2 1) 0
  set b := fderiv ℝ φ !₂[t, y, 0] (EuclideanSpace.single 2 1) 1
  have hmid : ∀ t' y', φ !₂[t', y', 0] =
      !₂[E y' * columnRe f t', -(E y' * columnIm f t'), 0] := fun t' y' => by
    rw [hφ, Function.comp, boxShell_windowColumn_mid]
    ext i
    fin_cases i <;> simp [E, columnRe, columnIm] <;> ring
  have hline : ∀ (k : Fin 3) (s : ℝ), (!₂[t, y, 0] : E3) + s • EuclideanSpace.single k 1 =
      ![!₂[t + s, y, 0], !₂[t, y + s, 0], !₂[t, y, s]] k := fun k s => by
    ext i
    fin_cases k <;> fin_cases i <;> simp
  have hadd : ∀ {g : ℝ → ℝ} {g' v : ℝ}, HasDerivAt g g' v →
      HasDerivAt (fun s => g (v + s)) g' 0 := fun {g g' v} h =>
    HasDerivAt.comp_const_add v 0 (by simpa using h)
  have c0 : fderiv ℝ φ !₂[t, y, 0] (EuclideanSpace.single 0 1) = !₂[A, A * f t, 0] := by
    ext i
    refine fderiv_apply_of_line hd ?_
    simp only [hline, Matrix.cons_val, hmid]
    fin_cases i <;> simp
    · exact (hadd (hasDerivAt_columnRe hf t)).const_mul (E y)
    · exact (((hadd (hasDerivAt_columnIm hf t)).const_mul (E y)).neg).congr_deriv
        (by simp only [A]; ring)
    · exact hasDerivAt_const _ _
  have c1 : fderiv ℝ φ !₂[t, y, 0] (EuclideanSpace.single 1 1) =
      !₂[E' / S * f t, -(E' / S), 0] := by
    ext i
    refine fderiv_apply_of_line hd ?_
    simp only [hline, Matrix.cons_val, hmid]
    fin_cases i <;> simp
    · exact ((hadd hE').mul_const (columnRe f t)).congr_deriv (by simp [columnRe, ← hS]; ring)
    · exact ((hadd hE').mul_const (columnIm f t)).neg.congr_deriv (by simp [columnIm, ← hS]; ring)
    · exact hasDerivAt_const _ _
  have c2 : fderiv ℝ φ !₂[t, y, 0] (EuclideanSpace.single 2 1) 2 = E y * (2 * columnIm f t) := by
    refine fderiv_apply_of_line hd ?_
    simp only [hline, Matrix.cons_val]
    simp [φ, boxShell, windowColumn, polarVec, sphereVec, windowPoint, Complex.normSq_apply]
    set p := columnRe f t
    set h := columnIm f t
    have hph : p * p + h * h = 1 := by rw [← pow_two, ← pow_two]; exact columnRe_sq_add f t
    have hN : HasDerivAt (fun s : ℝ => p * p + (2 * s - h) * (2 * s - h)) (-4 * h) 0 := by
      have h2 := ((hasDerivAt_id (0 : ℝ)).const_mul 2).sub_const h
      exact ((h2.mul h2).const_add (p * p)).congr_deriv (by simp; ring)
    exact ((((hN.const_add 1).inv (by simp [hph])).mul (hN.const_sub 1)).const_mul
      (exp (2 * π * windowTime (columnTime y)))).const_mul 2 |>.congr_deriv
        (by simp [E, hph]; ring)
  refine ⟨A, E' / S, E y * (2 * columnIm f t), a, b,
    mul_pos (by positivity) (div_pos (hf' t) (pow_pos hS0 3)),
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity)
      (mul_neg_of_pos_of_neg two_pi_pos (mul_neg_of_pos_of_neg (by positivity)
        (neg_lt_zero.2 (exp_pos y))))) hS0,
    mul_pos (by positivity) (mul_pos two_pos (columnIm_mem f t).1), fun u => ?_⟩
  have hu : u = u 0 • EuclideanSpace.single 0 (1 : ℝ) + u 1 • EuclideanSpace.single 1 1 +
      u 2 • EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hu]
  simp only [map_add, map_smul, c0, c1]
  ext i
  fin_cases i <;> simp [a, b, c2] <;> ring

end Coordinates

/-! ### The circle round the lanes -/

section Circle

variable {f : ℝ → ℝ}

/-- The first coordinate over the height of the moving circle. -/
private def circleRe (f : ℝ → ℝ) (τ t : ℝ) : ℝ :=
  (1 - τ) * cos t + τ * columnRe f (3 / 4 * cos t)

/-- The second coordinate over the height of the moving circle. -/
private def circleIm (f : ℝ → ℝ) (τ t : ℝ) : ℝ :=
  -((1 + τ / 2) * sin t) - τ * columnIm f (3 / 4 * cos t)

/-- The denominator of the moving circle. -/
private def circleDen (f : ℝ → ℝ) (θ τ t : ℝ) : ℝ :=
  √(τ ^ 2 + circleRe f τ t ^ 2 + circleIm f τ t ^ 2) - τ * cos θ

/-- The circle moving from the unit circle into the window. -/
private def circlePath (f : ℝ → ℝ) (θ τ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (circleDen f θ τ t)⁻¹ • !₂[circleRe f τ t, circleIm f τ t, -(τ * sin θ)]

private lemma circle_sq_pos (f : ℝ → ℝ) (τ t : ℝ) :
    0 < τ ^ 2 + circleRe f τ t ^ 2 + circleIm f τ t ^ 2 := by
  rcases eq_or_ne τ 0 with rfl | h
  · simp [circleRe, circleIm]
  · positivity

private lemma circleDen_zero (f : ℝ → ℝ) (θ t : ℝ) : circleDen f θ 0 t = 1 := by
  simp [circleDen, circleRe, circleIm]

private lemma circlePath_zero (f : ℝ → ℝ) (θ t : ℝ) :
    circlePath f θ 0 t = !₂[cos t, -sin t, 0] := by
  simp [circlePath, circleDen_zero, circleRe, circleIm]

private lemma circleDen_pos (f : ℝ → ℝ) {θ : ℝ} (hθ : 0 < sin θ) {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) :
    0 < circleDen f θ τ t := by
  rcases hτ.eq_or_lt with rfl | hτ
  · rw [circleDen_zero]
    exact one_pos
  · have hc : cos θ < 1 := by nlinarith [sin_sq_add_cos_sq θ]
    have hs : τ ≤ √(τ ^ 2 + circleRe f τ t ^ 2 + circleIm f τ t ^ 2) :=
      le_sqrt_of_sq_le (by nlinarith [sq_nonneg (circleRe f τ t), sq_nonneg (circleIm f τ t)])
    rw [circleDen]
    nlinarith

variable (hf : ContDiff ℝ ∞ f) (hf' : ∀ t, 0 < deriv f t)

include hf hf' in
private lemma circleRe_lt {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) {a b : ℝ} (h : cos a < cos b) :
    circleRe f τ a < circleRe f τ b := by
  have hp := strictMono_columnRe hf hf' (show 3 / 4 * cos a < 3 / 4 * cos b by linarith)
  rw [circleRe, circleRe]
  rcases h0.eq_or_lt with rfl | h0
  · linarith
  · nlinarith

include hf hf' in
private lemma circlePath_eq_imp {θ τ : ℝ} (hθ : 0 < sin θ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) {a b : ℝ}
    (h : circlePath f θ τ (2 * π * a) = circlePath f θ τ (2 * π * b)) :
    (a : UnitAddCircle) = b := by
  set A := 2 * π * a with hA
  set B := 2 * π * b with hB
  have hd : circleDen f θ τ A = circleDen f θ τ B := by
    rcases h0.eq_or_lt with rfl | h0
    · rw [circleDen_zero, circleDen_zero]
    · have e := congrArg (fun q : E3 => q 2) h
      simpa [circlePath, h0.ne', hθ.ne'] using e
  have hne := (inv_pos.2 (circleDen_pos f hθ h0 B)).ne'
  rw [circlePath, circlePath, hd] at h
  have e := smul_right_injective E3 hne h
  have e0 : circleRe f τ A = circleRe f τ B := by simpa using congrArg (fun q : E3 => q 0) e
  have e1 : circleIm f τ A = circleIm f τ B := by simpa using congrArg (fun q : E3 => q 1) e
  have hc : cos A = cos B := by
    rcases lt_trichotomy (cos A) (cos B) with h | h | h
    · exact absurd e0 (circleRe_lt hf hf' h0 h1 h).ne
    · exact h
    · exact absurd e0 (circleRe_lt hf hf' h0 h1 h).ne'
  have hs : sin A = sin B := by
    rw [circleIm, circleIm, hc] at e1
    exact mul_left_cancel₀ (show (1 + τ / 2) ≠ 0 by positivity) (by linarith)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  refine (QuotientAddGroup.eq).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-k, ?_⟩)
  have : a - b = k := mul_left_cancel₀ two_pi_pos.ne' (by rw [hA, hB] at hk; linarith)
  simp
  linarith

include hf in
private lemma contDiff_circlePath {θ : ℝ} (hθ : 0 < sin θ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      circlePath f θ (Real.smoothTransition p.1) (2 * π * p.2) := by
  have hτ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * π * p.2 := contDiff_const.mul contDiff_snd
  have hR : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      circleRe f (Real.smoothTransition p.1) (2 * π * p.2) :=
    ((contDiff_const.sub hτ).mul ha.cos).add
      (hτ.mul ((contDiff_columnRe hf).comp (contDiff_const.mul ha.cos)))
  have hI : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      circleIm f (Real.smoothTransition p.1) (2 * π * p.2) :=
    ((contDiff_const.add (hτ.div_const 2)).mul ha.sin).neg.sub
      (hτ.mul ((contDiff_columnIm hf).comp (contDiff_const.mul ha.cos)))
  have hD : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      circleDen f θ (Real.smoothTransition p.1) (2 * π * p.2) :=
    ((((hτ.pow 2).add (hR.pow 2)).add (hI.pow 2)).sqrt fun p => (circle_sq_pos f _ _).ne').sub
      (hτ.mul contDiff_const)
  refine (hD.inv fun p => (circleDen_pos f hθ (Real.smoothTransition.nonneg _) _).ne').smul
    (contDiff_euclidean.2 fun i => ?_)
  fin_cases i
  exacts [hR, hI, (hτ.mul contDiff_const).neg]

include hf hf' in
private lemma deriv_circlePath_ne_zero {θ τ : ℝ} (hθ : 0 < sin θ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (u : ℝ) : deriv (fun u => circlePath f θ τ (2 * π * u)) u ≠ 0 := by
  have ha : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * π)
  set a := 2 * π * u with hau
  have hp := (hasDerivAt_columnRe hf (3 / 4 * cos a)).comp u (ha.cos.const_mul (3 / 4))
  have hh := (hasDerivAt_columnIm hf (3 / 4 * cos a)).comp u (ha.cos.const_mul (3 / 4))
  set p' := deriv f (3 / 4 * cos a) / √(1 + f (3 / 4 * cos a) ^ 2) ^ 3
  set h' := -(f (3 / 4 * cos a) * deriv f (3 / 4 * cos a)) / √(1 + f (3 / 4 * cos a) ^ 2) ^ 3
  have hR : HasDerivAt (fun u => circleRe f τ (2 * π * u))
      (-(2 * π * sin a) * ((1 - τ) + τ * p' * (3 / 4))) u :=
    ((ha.cos.const_mul (1 - τ)).add (hp.const_mul τ)).congr_deriv (by rw [← hau]; ring)
  have hI : HasDerivAt (fun u => circleIm f τ (2 * π * u))
      (-((1 + τ / 2) * (2 * π * cos a)) + 2 * π * sin a * (τ * h' * (3 / 4))) u :=
    (((ha.sin.const_mul (1 + τ / 2)).neg).sub (hh.const_mul τ)).congr_deriv
      (by rw [← hau]; ring)
  have hden := circleDen_pos f hθ h0 a
  have hD : DifferentiableAt ℝ (fun u => (circleDen f θ τ (2 * π * u))⁻¹) u := by
    refine (((((hR.differentiableAt.pow 2).const_add (τ ^ 2)).add (hI.differentiableAt.pow 2)).sqrt
      (circle_sq_pos f τ a).ne').sub_const (τ * cos θ)).inv hden.ne'
  set k := deriv (fun u => (circleDen f θ τ (2 * π * u))⁻¹) u with hk
  intro hzero
  have key : ∀ (i : Fin 3) {g : ℝ → ℝ} {g' : ℝ}, HasDerivAt g g' u →
      (∀ v, (!₂[circleRe f τ (2 * π * v), circleIm f τ (2 * π * v), -(τ * sin θ)] : E3) i = g v) →
      k * g u + (circleDen f θ τ a)⁻¹ * g' = 0 := fun i g g' hg he => by
    have hdd : DifferentiableAt ℝ (fun u => circlePath f θ τ (2 * π * u)) u := by
      refine hD.smul (differentiableAt_euclidean.2 fun j => ?_)
      fin_cases j
      exacts [hR.differentiableAt, hI.differentiableAt, differentiableAt_const _]
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt u hdd.hasDerivAt
    rw [hzero, map_zero] at h2
    refine (h2.unique ((hD.hasDerivAt.mul hg).congr_of_eventuallyEq
      (.of_forall fun v => ?_))).symm
    simp [circlePath, ← he]
  have hk0 : k = 0 := by
    rcases h0.eq_or_lt with rfl | h0
    · simp [k, circleDen_zero]
    · simpa [h0.ne', hθ.ne'] using key 2 (hasDerivAt_const u (-(τ * sin θ))) fun v => by simp
  have k0 := key 0 hR fun v => by simp
  have k1 := key 1 hI fun v => by simp
  rw [hk0, zero_mul, zero_add, mul_eq_zero] at k0 k1
  have hD0 := (inv_pos.2 hden).ne'
  have hq : 0 < (1 - τ) + τ * p' * (3 / 4) := by
    have hp0 : 0 < p' := div_pos (hf' _) (pow_pos (sqrt_one_add_sq_pos _) 3)
    rcases h0.eq_or_lt with rfl | h0
    · simp
    · nlinarith [mul_pos h0 hp0]
  have hs : sin a = 0 := by simpa [hq.ne', pi_ne_zero] using k0.resolve_left hD0
  have hc : cos a = 0 := by
    simpa [hs, show (1 + τ / 2) ≠ 0 by positivity, pi_ne_zero] using k1.resolve_left hD0
  simpa [hs, hc] using sin_sq_add_cos_sq a

private lemma circlePath_eq_boxSpace (f : ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) (y t : ℝ) :
    circlePath f (2 * π * windowTime y) τ t =
      boxSpace !₂[circleRe f τ t / τ, circleIm f τ t / τ, y] := by
  have hs : √(τ ^ 2 + circleRe f τ t ^ 2 + circleIm f τ t ^ 2) =
      τ * √(1 + ((circleRe f τ t / τ) * (circleRe f τ t / τ) +
        (circleIm f τ t / τ) * (circleIm f τ t / τ))) := by
    rw [← sqrt_sq hτ.le, ← sqrt_mul (sq_nonneg τ), sqrt_sq hτ.le]
    congr 1
    field_simp
    ring
  rw [circlePath, circleDen, hs, ← mul_sub, mul_inv, boxSpace, windowSpace]
  ext i
  fin_cases i <;> simp [windowPoint, Complex.normSq_apply] <;> field_simp

include hf hf' in
private lemma circlePath_notMem_ray {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ j, f (Encircled.lane n j) = x j) {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) {t y : ℝ}
    {j : Fin n} {s : ℝ} (hs : 0 < s) :
    boxShell !₂[circleRe f τ t / τ, circleIm f τ t / τ, y] ≠ s • !₂[x j, -1, 0] := fun h => by
  obtain ⟨e0, e1⟩ := coordinates_of_mem_ray hs h
  rw [← hx j] at e0 e1
  simp at e0 e1
  set l := Encircled.lane n j
  have hl : |l| < 3 / 8 := by
    simp only [l, Encircled.lane, abs_mul, abs_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)]
    linarith [Skein.abs_lanePlace_lt n j]
  have hR : circleRe f τ t = τ * columnRe f l := by
    rw [div_eq_iff h0.ne'] at e0; rw [e0, columnRe]; ring
  have hI : circleIm f τ t = -(τ * columnIm f l) := by
    rw [div_eq_iff h0.ne'] at e1; rw [e1, columnIm]; ring
  rw [circleRe] at hR
  rw [circleIm] at hI
  have hmono := strictMono_columnRe hf hf'
  have hc : |cos t| ≤ 1 / 2 := by
    by_contra hc
    rcases lt_abs.1 (not_le.1 hc) with hc | hc
    · have := hmono (show l < 3 / 4 * cos t by linarith [(abs_lt.1 hl).2])
      nlinarith
    · have := hmono (show 3 / 4 * cos t < l by linarith [(abs_lt.1 hl).1])
      nlinarith
  have hsin : 4 / 5 ≤ |sin t| := by
    nlinarith [sin_sq_add_cos_sq t, sq_abs (sin t), sq_abs (cos t), abs_nonneg (sin t),
      abs_nonneg (cos t)]
  have m1 := columnIm_mem f l
  have m2 := columnIm_mem f (3 / 4 * cos t)
  rcases le_abs.1 hsin with h | h <;> nlinarith [m1.1, m1.2, m2.1, m2.2]

/-- A simple closed curve as a link with one component. -/
private lemma exists_link_of_curve {γ : ℝ → E3} (hγ : ContDiff ℝ ∞ γ) (hper : Periodic γ 1)
    (hreg : ∀ t, deriv γ t ≠ 0) (hinj : ∀ a b : ℝ, γ a = γ b → (a : UnitAddCircle) = b) :
    ∃ (L : Link) (e : Fin 1 ≃ Fin L.numComponents), ∀ i, L.curve (e i) = γ :=
  ⟨(Knot.ofCurve γ hγ hper hreg hinj).1, Equiv.refl (Fin 1), fun _ => rfl⟩

include hf hf' in
/-- A motion fixed near a closed set off the unit circle, meeting the page only in the rays at the
places, carries that circle, run backwards, onto the flat circle round the lanes. -/
theorem exists_ambientIsotopy_windowCircle {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ j, f (Encircled.lane n j) = x j) {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : IsClosed F)
    (hpage : ∀ v, ‖v‖ = ‖boxShell (windowColumn f 0)‖ → v ∈ range boxShell → windowMap v ∈ F →
      ∃ (j : Fin n) (s : ℝ), 0 < s ∧ v = s • !₂[x j, -1, 0])
    (hcirc : Disjoint F (Link.unlink 1).image) :
    ∃ Φ : AmbientIsotopy, (∀ z ∈ F, ∀ᶠ w in 𝓝 z, Φ.toFun 1 w = w) ∧
      ∀ u : ℝ, Φ.toFun 1 !₂[cos (2 * π * u), -sin (2 * π * u), 0] =
        boxSpace (windowColumn f
          !₂[3 / 4 * cos (2 * π * u), 0, -(3 / 4 * sin (2 * π * u))]) := by
  set y := columnTime 0 with hy
  set θ := 2 * π * windowTime y with hθd
  have hθ : 0 < sin θ := sin_windowTime_columnTime_pos 0
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ → E3,
      ∀ T, H T = fun u => circlePath f θ (Real.smoothTransition T) (2 * π * u) :=
    ⟨_, fun _ => rfl⟩
  have hHs : ContDiff ℝ ∞ (uncurry H) := by
    rw [show uncurry H = fun p : ℝ × ℝ =>
      circlePath f θ (Real.smoothTransition p.1) (2 * π * p.2) from
        funext fun p => congrFun (hH p.1) p.2]
    exact contDiff_circlePath hf hθ
  have hper : ∀ T, Periodic (H T) 1 := fun T u => by
    simp only [hH, circlePath, circleDen, circleRe, circleIm, mul_add, mul_one, cos_add_two_pi,
      sin_add_two_pi]
  have hoff : ∀ T u, H T u ∉ F := fun T u hm => by
    rcases (Real.smoothTransition.nonneg T).eq_or_lt with h | h
    · refine disjoint_left.1 hcirc hm ?_
      simp only [hH, ← h, circlePath_zero, Link.image]
      refine mem_iUnion.2 ⟨⟨0, Nat.zero_lt_one⟩, -u, ?_⟩
      simp [Link.unlink, Link.unitCircleAt]
    · simp only [hH, hθd, circlePath_eq_boxSpace f h] at hm
      rw [← windowMap_boxShell] at hm
      obtain ⟨j, s, hs, he⟩ := hpage _ (by simp [norm_boxShell, windowColumn, hy])
        (mem_range_self _)
        hm
      exact circlePath_notMem_ray hf hf' hx h (Real.smoothTransition.le_one T) hs he
  obtain ⟨K, hKd⟩ : ∃ K, K = uncurry H '' Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨_, rfl⟩
  have hK : IsCompact K := hKd ▸ (isCompact_Icc.prod isCompact_Icc).image hHs.continuous
  have hd : ∀ T u, deriv (H T) u ≠ 0 := fun T u => by
    have := deriv_circlePath_ne_zero hf hf' (θ := θ) (τ := Real.smoothTransition T) hθ
      (Real.smoothTransition.nonneg T) (Real.smoothTransition.le_one T) u
    rw [hH]
    exact this
  have hi : ∀ T a b, H T a = H T b → (a : UnitAddCircle) = b := fun T a b hab => by
    have := circlePath_eq_imp hf hf' (θ := θ) (τ := Real.smoothTransition T) hθ
      (Real.smoothTransition.nonneg T) (Real.smoothTransition.le_one T) (a := a) (b := b)
      (by simpa [hH] using hab)
    exact this
  have hlink : ∀ T, ∃ (L : Link) (e : Fin 1 ≃ Fin L.numComponents),
      ∀ i, L.curve (e i) = H T := fun T => by
    have hs : ContDiff ℝ ∞ (H T) := hHs.comp (contDiff_const.prodMk contDiff_id)
    exact exists_link_of_curve hs (hper T) (hd T) (hi T)
  have hKF : F ⊆ Kᶜ := fun z hz => by
    rw [hKd]
    rintro ⟨⟨T, u⟩, -, rfl⟩
    exact hoff T u hz
  have hmem : ∀ T ∈ uIcc (0 : ℝ) 1, ∀ u, H T u ∈ K := fun T hT u => by
    rw [uIcc_of_le (zero_le_one' ℝ)] at hT
    have hm : (T, Int.fract u) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨hT, Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
    have hp := (hper T).int_mul ⌊u⌋ (Int.fract u)
    rw [mul_one, Int.fract_add_floor] at hp
    rw [hp]
    rw [hKd]
    exact mem_image_of_mem (uncurry H) hm
  obtain ⟨O, hO, hFO, hcl⟩ := normal_exists_closure_subset hF hK.isClosed.isOpen_compl hKF
  obtain ⟨Φ, hΦ, hΦF⟩ := Link.exists_ambientIsotopy_of_family_fixing (n := 1) (H := fun _ => H)
    (fun _ => hHs) (fun T _ => hlink T) isClosed_closure hK.isClosed.isOpen_compl hcl
    (a := 0) (b := 1) fun _ T hT u hu => absurd (hmem T hT u) hu
  refine ⟨Φ, fun z hz => ?_, fun u => ?_⟩
  · filter_upwards [hO.mem_nhds (hFO hz)] with w hw using hΦF w (subset_closure hw)
  have h := hΦ 0 u
  simp only [hH, Real.smoothTransition.zero, Real.smoothTransition.one, circlePath_zero] at h
  rw [h, hθd, circlePath_eq_boxSpace f one_pos]
  congr 1
  ext i
  fin_cases i <;> simp [windowColumn, circleRe, circleIm, hy]
  ring

end Circle

end Canon.CircleSurgery

namespace Canon.Skein

open CircleSurgery
open RibbonTangle (IsEnd)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A picture that the column carries onto a radial row is a straight row at the lanes. -/
theorem IsRadialRow.isStraightRow_windowColumn {P Q : SpacePicture κ Coupon}
    {t : List (TangleEnd κ)} {x : Fin t.length → ℝ} (h : IsRadialRow P t x)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ s, 0 < deriv f s)
    (hx : ∀ j, f (Encircled.lane t.length j) = x j)
    (hdir : ∀ d ∈ Q.ribbons, d.direction.proj = d.framed.proj) {a b : ℝ}
    (hQ : (Q.restrict (columnBox a b)).map (boxShell ∘ windowColumn f) =
      P.restrict ((boxShell ∘ windowColumn f) '' columnBox a b)) :
    IsStraightRow Q t (Encircled.lane t.length) a b := by
  set φ := boxShell ∘ windowColumn f
  have hinj : Injective φ := boxShell_windowColumn_injective hf hf'
  have hl : ∀ j, |Encircled.lane t.length j| < 1 := fun j => by
    simp only [Encircled.lane, abs_mul, abs_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)]
    linarith [abs_lanePlace_lt t.length j]
  refine ⟨fun i j hij => mul_lt_mul_of_pos_left (lanePlace_strictMono _ hij) (by norm_num), hl,
    ?_, fun j y hy => ?_, fun d hd hU => ?_⟩
  · refine eq_empty_of_forall_notMem fun c hc => ?_
    have hm : (φ ∘ c.1, c.2) ∈
        ((Q.restrict (columnBox a b)).map φ : SpacePicture κ Coupon).coupons :=
      ⟨c, hc, rfl⟩
    rw [hQ] at hm
    exact eq_empty_iff_forall_notMem.1 h.coupons _ hm.1
  · have hv : (!₂[Encircled.lane t.length j, y, 0] : EuclideanSpace ℝ (Fin 3)) ∈ columnBox a b :=
      ⟨by simpa using (hl j).le, by simp, by simpa using hy⟩
    obtain ⟨s, hs, he⟩ := exists_boxShell_windowColumn_lane hx j y
    have hn := norm_boxShell_windowColumn_mem f !₂[Encircled.lane t.length j, y, 0]
    rw [he] at hn
    obtain ⟨e, he', hee⟩ := h.covered j s hs ⟨by linarith [hn.1], by linarith [hn.2]⟩
    have hmem : e ∈ (P.restrict (φ '' columnBox a b)).ribbons :=
      ⟨he', _, hv, he.trans hee.symm⟩
    rw [← hQ] at hmem
    obtain ⟨d, ⟨hd, -⟩, rfl⟩ := hmem
    exact ⟨d, hd, hinj (hee.trans he.symm)⟩
  · obtain ⟨⟨z, w⟩, ⟨z', u⟩, c⟩ := d
    obtain rfl : z' = z := hdir _ hd
    obtain ⟨u, rfl⟩ :
        ∃ u' : EuclideanSpace ℝ (Fin 3), (u' : TangentSpace (𝓡 3) z') = u := ⟨u, rfl⟩
    obtain ⟨w, rfl⟩ :
        ∃ w' : EuclideanSpace ℝ (Fin 3), (w' : TangentSpace (𝓡 3) z') = w := ⟨w, rfl⟩
    change z' ∈ _ at hU
    have hP : (tangentMap (𝓡 3) (𝓡 3) φ ⟨z', w⟩, tangentMap (𝓡 3) (𝓡 3) φ ⟨z', u⟩, c) ∈
        ((Q.restrict (columnBox a b)).map φ).ribbons := ⟨_, ⟨hd, hU⟩, rfl⟩
    rw [hQ] at hP
    obtain ⟨-, j, s, k, hs, he, ⟨hl2, hlc⟩, ⟨hcolour, hsign⟩, hdirc⟩ := h.straight _ hP.1
    obtain ⟨hz0, hz2⟩ := eq_lane_of_windowColumn hf hf' hx hs he
    obtain ⟨A, R, K, a', b', hA, hR, hK, hD⟩ := exists_fderiv_windowColumn_mid hf hf' (z' 0) (z' 1)
    have hz : (!₂[z' 0, z' 1, 0] : EuclideanSpace ℝ (Fin 3)) = z' := by
      ext i
      fin_cases i <;> simp
      exact hz2.symm
    rw [hz, show z' 0 = Encircled.lane t.length j from hz0, hx] at hD
    have hd' : ∀ v : EuclideanSpace ℝ (Fin 3),
        (tangentMap (𝓡 3) (𝓡 3) φ ⟨z', v⟩).2 = fderiv ℝ φ z' v := fun v => by
      show mfderiv (𝓡 3) (𝓡 3) φ z' v = _
      rw [mfderiv_eq_fderiv]
      rfl
    have hc : ∀ i, coord i (tangentMap (𝓡 3) (𝓡 3) φ ⟨z', u⟩) = fderiv ℝ φ z' u i :=
      fun i => congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q i) (hd' u)
    have hcw : ∀ i, coord i (tangentMap (𝓡 3) (𝓡 3) φ ⟨z', w⟩) = fderiv ℝ φ z' w i :=
      fun i => congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q i) (hd' w)
    simp only [RibbonPoint.direction, RibbonPoint.framed] at hdirc hl2 hlc hsign
    rw [hd', hD] at hdirc
    have k0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) hdirc
    have k1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) hdirc
    have k2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) hdirc
    simp [hK.ne'] at k0 k1 k2
    have hDφ : ∀ v, fderiv ℝ φ z' v = _ := hD
    simp only [hc, hcw, hDφ] at hl2 hlc hsign
    simp [hK.ne'] at hl2 hlc hsign
    rw [k2] at k0 k1 hlc hsign
    have hu0 : u 0 = 0 := by
      have h0 : u 0 * (A * (1 + x j ^ 2)) = 0 := by linear_combination k0 + x j * k1
      exact (mul_eq_zero.1 h0).resolve_right (by positivity)
    rw [hu0, hl2] at hlc
    rw [hu0] at hsign
    refine ⟨j, hz0, hz2, ⟨hl2, ?_⟩, ⟨hcolour, ?_⟩, hu0, k2⟩
    · show 0 < u 0 * w 1 - u 1 * w 0
      rw [hu0]
      have h0 : 0 < -(u 1 * w 0) * (-R * A * (1 + x j ^ 2)) := by linarith
      have := (pos_iff_pos_of_mul_pos h0).2 (by nlinarith [mul_pos (neg_pos.2 hR) hA])
      linarith
    · show bif (t.get j).2 then 0 < u 1 else u 1 < 0
      simp only [List.get_eq_getElem]
      cases hb : t[(j : ℕ)].2 <;> simp [hb] at hsign ⊢ <;> nlinarith

end Canon.Skein

end
