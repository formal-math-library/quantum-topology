import Canon.Other.Proofs.Lemmas.Skein.Torus.LatticePaths.Samples
import Canon.Other.Proofs.Lemmas.Skein.Torus.SpaceFamily
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fine samplings of embedded curves

Embedded closed curves of the thickened torus have samplings so fine that points with separated
times are farther apart than the curves vary over a window of samples, and that the staircase of
the samples follows the dominant coordinate of the velocity.
-/

noncomputable section

open Real Set
open scoped ContDiff Topology

namespace Canon.Skein.Torus.Lattice

variable {n : ℕ} {V : Fin n → ℝ → (ℝ × ℝ) × ℝ}

/-- The samples that control the staircase near a time. -/
def window (m : ℕ) (t : ℝ) : Finset ℤ :=
  Finset.Icc (⌊(m : ℝ) * t⌋ - 1 - 1) (⌊(m : ℝ) * t⌋ + 2 + 1)

/-- A window is not empty. -/
lemma window_nonempty (m : ℕ) (t : ℝ) : (window m t).Nonempty :=
  Finset.nonempty_Icc.2 (by omega)

/-- The samples of a window are near its time. -/
lemma abs_sub_le_of_mem_window {m : ℕ} (hm : 0 < m) {t : ℝ} {l : ℤ} (hl : l ∈ window m t) :
    |(l : ℝ) / m - t| ≤ 3 / m := by
  set K := ⌊(m : ℝ) * t⌋
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have f1 : (K : ℝ) ≤ m * t := Int.floor_le _
  have f2 : (m : ℝ) * t < K + 1 := Int.lt_floor_add_one _
  obtain ⟨l1, l2⟩ := Finset.mem_Icc.1 hl
  have g1 : (K : ℝ) - 2 ≤ l := by exact_mod_cast (by omega : K - 2 ≤ l)
  have g2 : (l : ℝ) ≤ K + 3 := by exact_mod_cast (by omega : l ≤ K + 3)
  rw [show (l : ℝ) / m - t = (l - m * t) / m by field_simp, abs_div, abs_of_pos hm0]
  gcongr
  rw [abs_le]; constructor <;> linarith

/-- A fine sampling of lifted closed curves: lattice corners at the coordinates of samples near
the curves, with the constants for which windows of samples see the embedding. -/
structure Sampling (V : Fin n → ℝ → (ℝ × ℝ) × ℝ) where
  /-- Half of one less than the number of lattice steps in a turn. -/
  M : ℕ
  /-- The corners. -/
  corners : Corners (2 * M + 1) n
  /-- The samples of the first angle. -/
  X : Fin n → ℤ → ℝ
  /-- The samples of the second angle. -/
  Y : Fin n → ℤ → ℝ
  /-- The values of the first samples up to turns. -/
  SX : Finset ℝ
  /-- The values of the second samples up to turns. -/
  SY : Finset ℝ
  card_X : SX.card ≤ 2 * M
  card_Y : SY.card ≤ 2 * M
  marked_X : ∀ i k, IsMarkedAngle SX (X i k)
  marked_Y : ∀ i k, IsMarkedAngle SY (Y i k)
  x_eq : ∀ i k, corners.x i k = latticeCoord SX M (X i k)
  y_eq : ∀ i k, corners.y i k = latticeCoord SY M (Y i k)
  turns : ∀ i t, V i (t + 1) = V i t +
    ((((corners.shift i).1 : ℝ) * (2 * π), ((corners.shift i).2 : ℝ) * (2 * π)), 0)
  /-- The distance below which times are near. -/
  w : ℝ
  /-- The separation. -/
  δ : ℝ
  w_pos : 0 < w
  δ_pos : 0 < δ
  δ_le_one : δ ≤ 1
  near : ∀ i t, ∀ l ∈ window corners.period t,
    |X i l - (V i t).1.1| < δ / 4 ∧ |Y i l - (V i t).1.2| < δ / 4
  close : ∀ i t t', |t - t'| ≤ w → ‖V i t - V i t'‖ ≤ 1 / 2
  gap : ∀ i j (s t : ℝ), (i = j → ∀ k : ℤ, w ≤ |t - s - k|) →
    ∀ g ∈ periods, δ ≤ ‖V j t - V i s - g‖
  puncture_gap : (∀ i t, angleMap 1 (V i t).1 ∈ punctured) → ∀ i t (j l : ℤ),
    δ ≤ |(V i t).1.1 - (π + j * (2 * π))| ∨ δ ≤ |(V i t).1.2 - (π + l * (2 * π))|
  dominant : ∀ i t₀, ∃ (c : Fin 3) (σ : ℝ), σ ≠ 0 ∧ ∀ t, |t - t₀| ≤ w →
    0 < σ * coord c (deriv (V i) t) ∧
      (c ≠ 2 → 0 ≤ σ * coord c (deriv (corners.curve i) (corners.time i t), (0 : ℝ)))

/-- The turns of embedded lifted curves are whole. -/
lemma exists_turns (hV : IsSpaceCurves V) (i : Fin n) :
    ∃ a b : ℤ, ∀ t, V i (t + 1) = V i t + (((a : ℝ) * (2 * π), (b : ℝ) * (2 * π)), 0) := by
  have hc : ∀ c : Fin 3, ∀ s : ℝ, ∃ k : ℤ, coord c (V i (s + 1) - V i s) = k * (2 * π) :=
    fun c s => by
      obtain ⟨h2, a, b, hab⟩ := hV.periodic i s
      fin_cases c
      · exact ⟨a, by simpa [coord] using congrArg Prod.fst hab⟩
      · exact ⟨b, by simpa [coord] using congrArg Prod.snd hab⟩
      · exact ⟨0, by simpa [coord] using h2⟩
  obtain ⟨h2, a, b, hab⟩ := hV.periodic i 0
  refine ⟨a, b, fun t => ?_⟩
  have key : ∀ c : Fin 3, coord c (V i (t + 1) - V i t) = coord c (V i (0 + 1) - V i 0) :=
    fun c => eq_of_forall_mem_two_pi_multiples (f := fun s => coord c (V i (s + 1) - V i s))
      (by have := (hV.smooth i).continuous; fin_cases c <;> simp [coord] <;> fun_prop) (hc c) t 0
  have k0 := key 0; have k1 := key 1; have k2 := key 2
  simp [coord] at k0 k1 k2 h2 hab
  simp [Prod.ext_iff] at hab
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp <;> linarith [hab.1, hab.2]

/-- A bound of the velocities bounds the variation. -/
lemma exists_lipschitz (hV : IsSpaceCurves V) :
    ∃ Λ, 1 ≤ Λ ∧ ∀ i t t', ‖V i t - V i t'‖ ≤ Λ * |t - t'| := by
  have hb : ∀ i, ∃ B, ∀ t, ‖deriv (V i) t‖ ≤ B := fun i => by
    have hd : Continuous (deriv (V i)) := (contDiff_infty_iff_deriv.1 (hV.smooth i)).2.continuous
    obtain ⟨a, b, hab⟩ := exists_turns hV i
    have hp : Function.Periodic (deriv (V i)) 1 := fun u => by
      rw [← deriv_comp_add_const, funext hab, deriv_add_const]
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hd.norm.continuousOn
    refine ⟨B, fun t => ?_⟩
    have e : deriv (V i) t = deriv (V i) (Int.fract t) := (hp.sub_int_mul_eq ⌊t⌋).symm.trans
      (congrArg _ (by rw [Int.fract, mul_one]))
    rw [e]
    exact hB ⟨_, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩
  choose B hB using hb
  refine ⟨max 1 (∑ i, |B i|), le_max_left _ _, fun i t t' => ?_⟩
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := V i)
    (fun x _ => (hV.smooth i).differentiable (by simp) x) (fun x _ => ((hB i x).trans
      (le_abs_self _)).trans ((Finset.single_le_sum (fun j _ => abs_nonneg (B j))
        (Finset.mem_univ i)).trans (le_max_right 1 _))) (mem_univ t') (mem_univ t)
  rwa [Real.norm_eq_abs] at this

/-- Close samples of a function of definite velocity are ordered like it, and so are their
coordinates. -/
lemma latticeCoord_sign {S : Finset ℝ} {M m : ℕ} {f f' : ℝ → ℝ} {Z : ℤ → ℝ} {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) {μ η : ℝ} (hm : 0 < m) (hηm : η * (4 * m) ≤ μ) (hμ : 0 < μ) {l : ℤ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Icc ((l : ℝ) / m) ((l + 1 : ℝ) / m), μ ≤ σ * f' x)
    (hZ : ∀ k, IsMarkedAngle S (Z k)) (hZc : ∀ k : ℤ, |Z k - f (k / m)| < η) :
    0 < σ * (latticeCoord S M (Z (l + 1)) - latticeCoord S M (Z l)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hlt : (l : ℝ) / m < (l + 1) / m := by gcongr; linarith
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope f f' hlt
    (fun x _ => (hf x).continuousAt.continuousWithinAt) fun x _ => hf x
  have hμx := hpos x (Ioo_subset_Icc_self hx)
  rw [he, ← sub_div, add_sub_cancel_left, div_div_eq_mul_div, div_one] at hμx
  have b1 := abs_lt.1 (hZc l)
  have b2 := abs_lt.1 (hZc (l + 1))
  push_cast at b2
  rcases hσ with rfl | rfl
  · push_cast at hμx
    have := latticeCoord_lt (M := M) (hZ (l + 1)) (show Z l < Z (l + 1) by nlinarith)
    omega
  · push_cast at hμx
    have := latticeCoord_lt (M := M) (hZ l) (show Z (l + 1) < Z l by nlinarith)
    omega

/-- Marked angles less than a turn apart have coordinates less than a turn apart on both sides. -/
lemma abs_latticeCoord_sub_lt {S : Finset ℝ} {M : ℕ} (hM : S.card ≤ 2 * M) {x y : ℝ}
    (hx : IsMarkedAngle S x) (hy : IsMarkedAngle S y) (h : |x - y| < 2 * π) :
    |latticeCoord S M x - latticeCoord S M y| < (2 * M + 1 : ℕ) := by
  obtain ⟨p, q⟩ := abs_lt.1 h
  have h1 := latticeCoord_sub_lt hM hy (x := x) (by linarith)
  have h2 := latticeCoord_sub_lt hM hx (x := y) (by linarith)
  rw [abs_lt]; omega

/-- Every family of embedded lifted curves has a fine sampling. -/
theorem exists_sampling (hV : IsSpaceCurves V) : Nonempty (Sampling V) := by
  classical
  have hcont : ∀ i, Continuous (V i) := fun i => (hV.smooth i).continuous
  choose a b hab using exists_turns hV
  have hper : ∀ i, ∃ w ∈ periods, ∀ t, V i (t + 1) = V i t + w := fun i =>
    ⟨_, ⟨rfl, a i, b i, rfl⟩, hab i⟩
  obtain ⟨w₀, hw₀, μ, hμ, hdom⟩ := exists_dominant hper hV.smooth hV.immersion
  obtain ⟨Λ, hΛ1, hΛ⟩ := exists_lipschitz hV
  set w := min (w₀ / 2) (1 / (2 * Λ))
  have hw : 0 < w := lt_min (half_pos hw₀) (by positivity)
  obtain ⟨δ₁, hδ₁, hgap⟩ := exists_gap hcont hper hw hV.injective
  obtain ⟨δ₂, hδ₂, hpunct⟩ : ∃ δ₂ > 0, (∀ i t, angleMap 1 (V i t).1 ∈ punctured) → ∀ i t (j l : ℤ),
      δ₂ ≤ |(V i t).1.1 - (π + j * (2 * π))| ∨ δ₂ ≤ |(V i t).1.2 - (π + l * (2 * π))| := by
    by_cases h : ∀ i t, angleMap 1 (V i t).1 ∈ punctured
    · obtain ⟨δ, hδ, hle⟩ := exists_puncture_gap hcont hper fun i t => h i t
      exact ⟨δ, hδ, fun _ => hle⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  set δ := min (min δ₁ δ₂) 1
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  obtain ⟨m, hm⟩ := exists_nat_gt (24 * Λ / δ + 8 / w₀ + 2)
  have h0 : (0 : ℝ) ≤ 24 * Λ / δ := by positivity
  have h0' : (0 : ℝ) ≤ 8 / w₀ := by positivity
  have hm2 : 2 < (m : ℝ) := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hm' : 0 < m := by exact_mod_cast hm0
  have hmδ : Λ * (3 / m) < δ / 8 := by
    rw [mul_div_assoc', div_lt_div_iff₀ hm0 (by norm_num)]
    have : 24 * Λ / δ < m := by linarith
    rw [div_lt_iff₀ hδ] at this
    linarith
  have hmw : 4 / (m : ℝ) ≤ w₀ / 2 := by
    rw [div_le_div_iff₀ hm0 (by norm_num)]
    have : 8 / w₀ < m := by linarith
    rw [div_lt_iff₀ hw₀] at this
    linarith
  set η := min (δ / 16) (μ / (4 * m))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηm : η * (4 * m) ≤ μ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨X, SX, hSX, hXm, hXp, hXc, -, hXi⟩ := exists_samples hm' (fun i t => (V i t).1.1) a
    (fun i t => by simp [hab i t]) hη
  obtain ⟨Y, SY, hSY, hYm, hYp, hYc, -, hYi⟩ := exists_samples hm' (fun i t => (V i t).1.2) b
    (fun i t => by simp [hab i t]) hη
  set M := n * m + 1
  have hMX : SX.card ≤ 2 * M := by omega
  have hMY : SY.card ≤ 2 * M := by omega
  have hnear : ∀ i t, ∀ l ∈ window m t,
      |X i l - (V i t).1.1| < δ / 4 ∧ |Y i l - (V i t).1.2| < δ / 4 := fun i t l hl => by
    have h1 := (hΛ i (l / m) t).trans
      (mul_le_mul_of_nonneg_left (abs_sub_le_of_mem_window hm' hl) (by linarith))
    have hη' : η ≤ δ / 16 := min_le_left _ _
    have e1 := abs_le.1 ((abs_coord_le 0 _).trans (h1.trans hmδ.le))
    have e2 := abs_le.1 ((abs_coord_le 1 _).trans (h1.trans hmδ.le))
    have b1 := abs_lt.1 (hXc i l)
    have b2 := abs_lt.1 (hYc i l)
    simp [coord] at e1 e2
    constructor <;> rw [abs_lt] <;> constructor <;> linarith
  have hshort : ∀ i (k : ℤ), |X i (k + 1) - X i k| < 2 * π ∧ |Y i (k + 1) - Y i k| < 2 * π := by
    intro i k
    have hf : ⌊(m : ℝ) * ((k : ℝ) / m)⌋ = k := by
      rw [mul_div_cancel₀ _ hm0.ne', Int.floor_intCast]
    obtain ⟨p1, p2⟩ := hnear i (k / m) k (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    obtain ⟨q1, q2⟩ := hnear i (k / m) (k + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    rw [abs_lt] at p1 p2 q1 q2
    constructor <;> rw [abs_lt] <;> constructor <;> linarith [pi_gt_three]
  let C : Corners (2 * M + 1) n :=
    { period := m
      x := fun i k => latticeCoord SX M (X i k)
      y := fun i k => latticeCoord SY M (Y i k)
      shift := fun i => (a i, b i)
      two_le := by exact_mod_cast hm2.le
      x_period := fun i k => by rw [hXp, latticeCoord_add_turns hMX]
      y_period := fun i k => by rw [hYp, latticeCoord_add_turns hMY]
      x_distinct := fun i i' k k' ⟨q, hq⟩ => hXi i i' k k' q
        (eq_add_turns_of_latticeCoord hMX (hXm i k) (hXm i' k') (by linarith))
      y_distinct := fun i i' k k' ⟨q, hq⟩ => hYi i i' k k' q
        (eq_add_turns_of_latticeCoord hMY (hYm i k) (hYm i' k') (by linarith))
      x_short := fun i k => abs_latticeCoord_sub_lt hMX (hXm _ _) (hXm _ _) (hshort i k).1
      y_short := fun i k => abs_latticeCoord_sub_lt hMY (hYm _ _) (hYm _ _) (hshort i k).2 }
  refine ⟨{ M := M, corners := C, X := X, Y := Y, SX := SX, SY := SY, card_X := hMX, card_Y := hMY,
            marked_X := hXm, marked_Y := hYm, x_eq := fun _ _ => rfl, y_eq := fun _ _ => rfl,
            turns := hab, w := w, δ := δ, w_pos := hw, δ_pos := hδ, δ_le_one := hδ1,
            near := hnear, close := fun i t t' h => ?_,
            gap := fun i j s t h g hg =>
              ((min_le_left _ _).trans (min_le_left _ _)).trans (hgap i j s t h g hg),
            puncture_gap := fun h i t j l => (hpunct h i t j l).imp
              (fun h => ((min_le_left _ _).trans (min_le_right _ _)).trans h)
              fun h => ((min_le_left _ _).trans (min_le_right _ _)).trans h,
            dominant := fun i t₀ => ?_ }⟩
  · refine (hΛ i t t').trans ((mul_le_mul_of_nonneg_left (h.trans (min_le_right _ _))
      (by linarith)).trans_eq ?_)
    field_simp
  · obtain ⟨c, σ, hσ, hc⟩ := hdom i t₀
    refine ⟨c, σ, by rcases hσ with rfl | rfl <;> norm_num, fun t ht => ?_⟩
    have ht' : |t - t₀| ≤ w₀ / 2 := ht.trans (min_le_left _ _)
    refine ⟨lt_of_lt_of_le hμ (hc t (ht'.trans (by linarith))), fun hc2 => ?_⟩
    have hK := C.time_mem_Icc i (Int.floor_le ((m : ℝ) * t)) (Int.lt_floor_add_one _)
    have hin : ∀ l ∈ Finset.Icc (⌊(m : ℝ) * t⌋ - 1 - 1) (⌊(m : ℝ) * t⌋ + 2),
        ∀ x ∈ Icc ((l : ℝ) / m) ((l + 1 : ℝ) / m), μ ≤ σ * coord c (deriv (V i) x) := by
      intro l hl x hx
      obtain ⟨l1, l2⟩ := Finset.mem_Icc.1 hl
      have a1 := abs_le.1 (abs_sub_le_of_mem_window hm' (t := t) (l := l)
        (Finset.mem_Icc.2 ⟨l1, by omega⟩))
      have a2 := abs_le.1 (abs_sub_le_of_mem_window hm' (t := t) (l := l + 1)
        (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
      push_cast at a2
      have a3 := abs_le.1 ht'
      have : 3 / (m : ℝ) ≤ 4 / m := by gcongr; norm_num
      exact hc x (abs_le.2 ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩)
    have hder := C.deriv_curve_nonneg i hK hσ
    have hcoord : ∀ c x, HasDerivAt (fun u => coord c (V i u)) (coord c (deriv (V i) x)) x := by
      intro c x
      have h := ((hV.smooth i).differentiable (by simp) x).hasDerivAt
      fin_cases c
      · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt.comp_hasDerivAt x h
      · exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt.comp_hasDerivAt x h
      · exact (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt x h
    fin_cases c
    · exact hder.1 fun l hl => latticeCoord_sign hσ hm' hηm hμ (hcoord 0) (hin l hl) (hXm i) (hXc i)
    · exact hder.2 fun l hl => latticeCoord_sign hσ hm' hηm hμ (hcoord 1) (hin l hl) (hYm i) (hYc i)
    · exact absurd rfl hc2

end Canon.Skein.Torus.Lattice

end
