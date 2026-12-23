import Canon.TangleGeneral.Generation.Proofs.Pair.BirthPath
import Canon.TangleGeneral.Higher.Proofs.Morse.BirthPoints

/-!
# The configurations of a pair in every dimension

Over an aligned plane whose axis is a coordinate and whose other coordinates are flat, the birth
height of the standard cubic, read forwards or backwards by a chirality, is placed on the faces of
the configuration of a pair or of the mirrored one.  Over the regular boxes it has no critical
point.

## Main definitions

* `TangleGeneral.Higher.Member.IsFlat p`: the bound on the coordinates which are not read.
* `TangleGeneral.Higher.IsPairPlaced`: the conditions on intervals and profile.

## Main results

* `TangleGeneral.Higher.IsPairPlaced.isBirthPlaced`: **such members are placed.**
* `TangleGeneral.Higher.isPairPlaced_pairIntervals`, `isPairPlaced_mirrorGrid`: the two
  configurations.
* `TangleGeneral.Higher.slope_ne_zero_of_regularBox`: no critical point over the regular boxes.
-/

open CategoryTheory Opposite Set Finset HigherBord
open CobordismLow (MovingGrid)
open CobordismLow.Sites (pairProfile)
open CobordismGeneral.Generation (cubePairIndex cubeRegion cubeOld cubeFaces pairCubeGrid
  isBirthModel_pairCubeGrid prefixGrid prefixGrid_outside exists_lastVertices pairGrid_bounds
  pairProfile_le IsRegularBoxFace lastFace)
open CobordismGeneral.Values (mirrorRegion revMap revDirections)
open TangleGeneral.Generation (faceIntervals pairIntervals mirrorGrid chirality spannedFace
  axisIndex GraphInBox)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ}

/-- The coordinates of a plane which are neither read by rows nor the axis are flat: they do not
see the axis and are small against the others. -/
def Member.IsFlat (M : Member k n l) (p : Fin (n + 1)) : Prop :=
  ∀ (s : ExtSimplex l) (τ : Fin (n + 1) → ℝ) (r : Fin (k + n)),
    ((r : ℕ) < k ∨ (r : ℕ) + p + 1 < k + n) →
      3 * ((n : ℝ) + 1) * M.dir s.1 τ r ^ 2 ≤ ∑ i, if i = p then 0 else τ i ^ 2

/-- The second last direction of the horizontal ones is the axis. -/
theorem Member.IsAligned.dir_axis {M : Member k (n + 1) l} {p : Fin (n + 2)} (hp : M.IsAligned p)
    (s : ExtSimplex l) (τ : Fin (n + 2) → ℝ) : M.dir s.1 τ (Fin.last (k + n)) = τ p :=
  hp s τ p le_rfl _ (by simp) (by simp; omega)

/-! ### The conditions -/

variable {j : ℕ} {kk kk' : Fin (j + 2) → ℕ}

/-- Intervals and profile of a pair: the intervals of the cube beyond eight and within nine, those
of the last two directions within four and three, a bounded profile, whose graph over the box
misses the intervals of the axis and whose critical values those of the last direction. -/
structure IsPairPlaced (I : ∀ i, IntSimplex (kk i) l) (μ : ℝ × (Fin (l + 1) → ℝ) → ℝ) : Prop where
  /-- The intervals of the cube are outside eight. -/
  outside : ∀ i : Fin (j + 2), (i : ℕ) < j → ∀ x s, (I i).b x s ≤ -8 ∨ 8 ≤ (I i).a x s
  /-- The box is within nine in the directions of the cube. -/
  within : ∀ i : Fin (j + 2), (i : ℕ) < j → ∀ x s, -9 ≤ (I i).a x s ∧ (I i).b x s ≤ 9
  /-- It is within four along the axis and three in the last direction. -/
  within_last : ∀ x y s,
    (-4 ≤ (I (Fin.last j).castSucc).a x s ∧ (I (Fin.last j).castSucc).b x s ≤ 4) ∧
      (-3 ≤ (I (Fin.last (j + 1))).a y s ∧ (I (Fin.last (j + 1))).b y s ≤ 3)
  /-- The profile is bounded over the axis. -/
  bound : ∀ (s : ExtSimplex l), ∀ X ∈ Icc (-4 : ℝ) 4, μ (X, s.1) ∈ Icc (-61 : ℝ) 61
  /-- The axis over the box misses its intervals. -/
  first : ∀ (s : ExtSimplex l) X,
    X ∈ Ioo ((I (Fin.last j).castSucc).a 0 s) ((I (Fin.last j).castSucc).b (Fin.last _) s) →
      μ (X, s.1) ∈ Ioo ((I (Fin.last (j + 1))).a 0 s) ((I (Fin.last (j + 1))).b (Fin.last _) s) →
        ∀ x, X < (I (Fin.last j).castSucc).a x s ∨ (I (Fin.last j).castSucc).b x s < X
  /-- The critical values over the box miss the intervals of the last direction. -/
  last : ∀ (s : ExtSimplex l) X,
    X ∈ Ioo ((I (Fin.last j).castSucc).a 0 s) ((I (Fin.last j).castSucc).b (Fin.last _) s) →
      μ (X, s.1) ∈ Ioo ((I (Fin.last (j + 1))).a 0 s) ((I (Fin.last (j + 1))).b (Fin.last _) s) →
        deriv (fun x ↦ μ (x, s.1)) X = 0 → ∀ y,
          μ (X, s.1) < (I (Fin.last (j + 1))).a y s ∨ (I (Fin.last (j + 1))).b y s < μ (X, s.1)

/-! ### The members -/

variable {kk : Fin (k + n + 2) → ℕ} {I : ∀ i, IntSimplex (kk i) l} {M : Member k (n + 1) l}
  {p : Fin (n + 2)} {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}

/-- In the box the coordinates off the axis are bounded. -/
theorem IsPairPlaced.sum_sq_le (h : IsPairPlaced I μ) (hp : M.IsAligned p)
    (hheight : M.height = birthHeight p μ) {τ : Fin (n + 2) → ℝ} {s : ExtSimplex l}
    (hbox : (M.sheet.path (τ, s.1), s) ∈ boxFamily I) :
    (∑ i, if i = p then 0 else τ i ^ 2) ≤ 64 + 162 * ((n : ℝ) + 1) := by
  have hax : τ p ∈ Icc (-4 : ℝ) 4 := by
    have e := hbox (Fin.last (k + n)).castSucc
    have e' : M.dir s.1 τ (Fin.last (k + n)) ∈ Ioo ((I (Fin.last (k + n)).castSucc).a 0 s)
        ((I (Fin.last (k + n)).castSucc).b (Fin.last _) s) :=
      M.sheet_path_castSucc (τ, s.1) (Fin.last (k + n)) ▸ e
    rw [hp.dir_axis] at e'
    exact ⟨((h.within_last 0 0 s).1.1.trans_lt e'.1).le,
      (e'.2.trans_le (h.within_last _ 0 s).1.2).le⟩
  have hh : μ (τ p, s.1) + ∑ i, axisSign p i * τ i ^ 2 ∈ Icc (-3 : ℝ) 3 := by
    have e := hbox (Fin.last (k + (n + 1)))
    dsimp only at e
    rw [M.sheet_path_last, hheight] at e
    exact ⟨((h.within_last 0 0 s).2.1.trans_lt e.1).le,
      (e.2.trans_le (h.within_last 0 _ s).2.2).le⟩
  obtain ⟨hμ₁, hμ₂⟩ := h.bound s _ hax
  have hsum : (∑ i, if i = p then 0 else τ i ^ 2) =
      (∑ i, axisSign p i * τ i ^ 2) + 2 * ∑ i, if i < p then τ i ^ 2 else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy i p with hi | rfl | hi
    · simp [axisSign, hi, hi.ne]
      ring
    · simp [axisSign_self]
    · simp [axisSign, not_lt.2 hi.le, hi.ne']
  rcases lt_or_eq_of_le (Fin.le_last p) with hlt | rfl
  · have hneg : (∑ i, if i < p then τ i ^ 2 else 0) ≤ 81 * ((n : ℝ) + 1) := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_le_card_nsmul _ _ 81 fun a ha ↦ ?_).trans ?_
      · have hap : a < p := (Finset.mem_filter.1 ha).2
        have h₁ := Fin.lt_def.1 hap
        have h₂ : (p : ℕ) < n + 1 := Fin.lt_def.1 hlt
        let r : Fin (k + (n + 1)) := ⟨k + (n + 1) + a - (p + 1), by omega⟩
        have e := hbox r.castSucc
        dsimp only at e
        rw [M.sheet_path_castSucc, hp s τ a hap.le r (by simp [r]; omega) (by simp [r]; omega)] at e
        have hr : (r.castSucc : ℕ) < k + n := by simp [r]; omega
        have e₁ := (h.within r.castSucc hr 0 s).1.trans_lt e.1
        have e₂ := e.2.trans_le (h.within r.castSucc hr _ s).2
        nlinarith
      · rw [nsmul_eq_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hc : (Finset.univ.filter fun i ↦ i < p).card ≤ n + 1 := by
          refine le_trans (Finset.card_le_card_of_injOn (t := Finset.range (n + 1))
            (fun i : Fin (n + 2) ↦ (i : ℕ)) (fun i hi ↦ ?_) fun i _ i' _ e ↦ Fin.ext e) (by simp)
          have h₁ := Fin.lt_def.1 (Finset.mem_filter.1 hi).2
          have h₂ := p.isLt
          exact Finset.mem_coe.2 (Finset.mem_range.2 (show (i : ℕ) < n + 1 by omega))
        exact_mod_cast hc
    linarith [hh.2]
  · have hneg : (∑ i, axisSign (Fin.last (n + 1)) i * τ i ^ 2) =
        -∑ i, if i < Fin.last (n + 1) then τ i ^ 2 else 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hi
      · simp [axisSign_self]
      · simp [axisSign, hi]
    have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    linarith [hh.1]

/-- **Flat aligned birth members are placed** on intervals of a pair. -/
theorem IsPairPlaced.isBirthPlaced (h : IsPairPlaced I μ) (hp : M.IsAligned p) (hf : M.IsFlat p)
    (hheight : M.height = birthHeight p μ) : IsBirthPlaced M p μ I where
  avoid τ s hbox r hr x := by
    have h₁ := hf s τ r hr
    have h₂ := h.sum_sq_le hp hheight hbox
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast at h₁
    have h64 : M.dir s.1 τ r ^ 2 < 64 := by
      by_contra hc
      nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hc)
        (show (0 : ℝ) ≤ 3 * ((n : ℝ) + 1 + 1) by positivity)]
    obtain ⟨h₃, h₄⟩ := abs_lt.1 (abs_lt_of_sq_lt_sq (h64.trans_eq (by norm_num : (64 : ℝ) = 8 ^ 2))
      (by norm_num))
    rcases h.outside r.castSucc (show (r : ℕ) < k + n by omega) x s with e | e
    · exact Or.inr (e.trans_lt h₃)
    · exact Or.inl (h₄.trans_le e)
  row s r ax _ hlt _ hax x t X ht ht' hX hX' := by
    obtain rfl : ax = Fin.last (k + n) := Fin.ext (by simp; omega)
    have hr : (r.castSucc : ℕ) < k + n := by
      have := Fin.lt_def.1 hlt
      simpa using this
    have hX₁ := (h.within_last 0 0 s).1.1.trans_lt hX
    have hX₂ := hX'.trans_le (h.within_last _ 0 s).1.2
    have hlo := (h.within_last 0 0 s).2.1
    have hμ := (h.bound s X ⟨hX₁.le, hX₂.le⟩).2
    refine le_trans ?_ hlo
    rcases h.outside r.castSucc hr x s with e | e <;> nlinarith
  first s ax _ hax X hX hX' hv hv' x := by
    obtain rfl : ax = Fin.last (k + n) := Fin.ext (by simp; omega)
    exact h.first s X ⟨hX, hX'⟩ ⟨hv, hv'⟩ x
  last s X hd hbox x := by
    have e := hbox (Fin.last (k + n)).castSucc
    have e' := hbox (Fin.last (k + (n + 1)))
    dsimp only at e e'
    rw [Member.sheet_path_axis_last hheight] at e'
    have e₁ : M.dir s.1 (Pi.single p X) (Fin.last (k + n)) ∈
        Ioo ((I (Fin.last (k + n)).castSucc).a 0 s)
          ((I (Fin.last (k + n)).castSucc).b (Fin.last _) s) :=
      M.sheet_path_castSucc (Pi.single p X, s.1) (Fin.last (k + n)) ▸ e
    rw [hp.dir_axis, Pi.single_eq_same] at e₁
    exact h.last s X e₁ e' hd x

/-- A critical point of a flat aligned birth member in the box is a point of the graph of the
profile in the box, on the axis. -/
theorem Member.graphInBox_of_slope_eq_zero (hμ : ContDiff ℝ ∞ μ) (hp : M.IsAligned p)
    (hf : M.IsFlat p) (hheight : M.height = birthHeight p μ) {τ : Fin (n + 2) → ℝ}
    {s : ExtSimplex l} (hbox : (M.sheet.path (τ, s.1), s) ∈ boxFamily I)
    (hs : M.slope (τ, s.1) = 0) :
    τ = Pi.single p (τ p) ∧ deriv (fun X ↦ μ (X, s.1)) (τ p) = 0 ∧
      GraphInBox (m := k + n) I s (τ p) (μ (τ p, s.1)) := by
  obtain ⟨hτ, hd⟩ := (M.slope_eq_zero_iff_axis hμ hheight τ s.1).1 hs
  refine ⟨hτ, hd, fun i hi ↦ ?_, ?_, ?_⟩
  · obtain ⟨r, rfl⟩ : ∃ r : Fin (k + (n + 1)), r.castSucc = i := by
      refine Fin.exists_castSucc_eq.2 fun e ↦ ?_
      rw [e] at hi
      simp at hi
    have e := hbox r.castSucc
    dsimp only at e
    rw [M.sheet_path_castSucc] at e
    suffices hz : M.dir s.1 τ r = 0 by rwa [hz] at e
    by_cases hr : (r : ℕ) < k ∨ (r : ℕ) + p + 1 < k + (n + 1)
    · have h₁ := hf s τ r hr
      have h₀ : (∑ i, if i = p then 0 else τ i ^ 2) = 0 := Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with h
        · rfl
        · rw [hτ, Pi.single_eq_of_ne h]
          simp
      rw [h₀] at h₁
      have : M.dir s.1 τ r ^ 2 ≤ 0 := by
        have hn : (0 : ℝ) < 3 * (((n + 1 : ℕ) : ℝ) + 1) := by positivity
        nlinarith
      exact sq_eq_zero_iff.1 (le_antisymm this (sq_nonneg _))
    · rw [not_or, not_lt, not_lt] at hr
      simp only [Fin.val_castSucc] at hi
      have := p.isLt
      let a : Fin (n + 2) := ⟨(r : ℕ) + p + 1 - (k + (n + 1)), by omega⟩
      have ha : a ≤ p := Fin.le_def.2 (by simp [a]; omega)
      rw [hp s τ a ha r hr.1 (by simp [a]; omega), hτ, Pi.single_eq_of_ne]
      intro e
      have := congrArg Fin.val e
      simp [a] at this
      omega
  · have e := hbox (Fin.last (k + n)).castSucc
    have e' : M.dir s.1 τ (Fin.last (k + n)) ∈ Ioo ((I (Fin.last (k + n)).castSucc).a 0 s)
        ((I (Fin.last (k + n)).castSucc).b (Fin.last _) s) :=
      M.sheet_path_castSucc (τ, s.1) (Fin.last (k + n)) ▸ e
    rwa [hp.dir_axis] at e'
  · have e := hbox (Fin.last (k + (n + 1)))
    rw [hτ] at e
    dsimp only at e
    rwa [Member.sheet_path_axis_last hheight] at e

/-! ### The configurations -/

/-- The profile of the standard cubic of a chirality at a moving time. -/
def pairAxisProfile (c : Bool) (T : (Fin (l + 1) → ℝ) → ℝ)
    (q : ℝ × (Fin (l + 1) → ℝ)) : ℝ :=
  pairProfile (T q.2) (chirality c * q.1)

/-- It is smooth. -/
theorem contDiff_pairAxisProfile (c : Bool) {T : (Fin (l + 1) → ℝ) → ℝ} (hT : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (pairAxisProfile c T) := by
  unfold pairAxisProfile pairProfile
  fun_prop

/-- It is bounded over the axis. -/
theorem pairAxisProfile_mem (c : Bool) {T : (Fin (l + 1) → ℝ) → ℝ}
    (hT : ∀ σ, T σ ∈ Icc (0 : ℝ) 1) (s : ExtSimplex l) :
    ∀ X ∈ Icc (-4 : ℝ) 4, pairAxisProfile c T (X, s.1) ∈ Icc (-61 : ℝ) 61 := fun X hX ↦ by
  have h₁ := pairProfile_le (hT s.1).1 (hT s.1).2 hX
  have h₂ := pairProfile_le (hT s.1).1 (hT s.1).2 (X := -X) ⟨by linarith [hX.2], by linarith [hX.1]⟩
  cases c <;> simp only [pairAxisProfile, chirality, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> simp only [pairProfile] at h₁ h₂ ⊢ <;> linarith

variable {K : Fin (j + 2) → SimplexCategory}

/-- The intervals of a face of the configuration of a pair are within and outside the walls. -/
theorem pairIntervals_walls (g : K ⟶ cubePairIndex j) (s : ExtSimplex l) :
    (∀ i : Fin (j + 2), (i : ℕ) < j → ∀ x,
      ((pairIntervals g l i).b x s ≤ -8 ∨ 8 ≤ (pairIntervals g l i).a x s) ∧
        -9 ≤ (pairIntervals g l i).a x s ∧ (pairIntervals g l i).b x s ≤ 9) ∧
      ∀ x y, (-4 ≤ (pairIntervals g l (Fin.last j).castSucc).a x s ∧
          (pairIntervals g l (Fin.last j).castSucc).b x s ≤ 4) ∧
        (-3 ≤ (pairIntervals g l (Fin.last (j + 1))).a y s ∧
          (pairIntervals g l (Fin.last (j + 1))).b y s ≤ 3) := by
  let D := CobordismLow.Sites.pairGrid PUnit.{1}
  have hin : ∀ (m : ℕ) (i : Fin (m + 2)), (i : ℕ) < m → ∀ x,
      -9 ≤ (prefixGrid D m).lo i x PUnit.unit ∧ (prefixGrid D m).hi i x PUnit.unit ≤ 9 := by
    intro m
    induction m with
    | zero => exact fun _ h ↦ absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro i h x
      induction i using Fin.cases with
      | zero =>
        change Fin 2 at x
        change (-9 : ℝ) ≤ (![-9, 8] : Fin 2 → ℝ) x ∧ (![-8, 9] : Fin 2 → ℝ) x ≤ (9 : ℝ)
        fin_cases x <;> norm_num
      | succ i => exact ih i (by simp at h; omega) x
  refine ⟨fun i hi x ↦ ⟨prefixGrid_outside D j i hi _ PUnit.unit, hin j i hi _⟩, fun x y ↦ ?_⟩
  obtain ⟨φ₀, h₀, -⟩ := exists_lastVertices (l := 1) D j (Fin.last j).castSucc 0 rfl
  obtain ⟨φ₁, h₁, -⟩ := exists_lastVertices (l := 1) D j (Fin.last (j + 1)) 1 rfl
  constructor
  · show -4 ≤ (prefixGrid D j).lo _ ((g _).toOrderHom x) PUnit.unit ∧
      (prefixGrid D j).hi _ ((g _).toOrderHom x) PUnit.unit ≤ 4
    rw [(h₀ _).1, (h₀ _).2]
    exact (pairGrid_bounds _ 0 _).1
  · show -3 ≤ (prefixGrid D j).lo _ ((g _).toOrderHom y) PUnit.unit ∧
      (prefixGrid D j).hi _ ((g _).toOrderHom y) PUnit.unit ≤ 3
    rw [(h₁ _).1, (h₁ _).2]
    exact (pairGrid_bounds 0 _ _).2

/-- **The configuration of a pair is placed.** -/
theorem isPairPlaced_pairIntervals (g : K ⟶ cubePairIndex j)
    (hg : spannedFace g ∈ cubeRegion j) :
    IsPairPlaced (pairIntervals g l) (pairAxisProfile true fun _ ↦ 0) := by
  have M := isBirthModel_pairCubeGrid (P := PUnit.{1}) 0 (Generation.labelledMap g) hg
  have e : ∀ q : ℝ × (Fin (l + 1) → ℝ),
      pairAxisProfile true (fun _ ↦ 0) q = pairProfile 0 q.1 := fun q ↦ by
    simp [pairAxisProfile, chirality]
  refine ⟨fun i hi x s ↦ ((pairIntervals_walls g s).1 i hi x).1,
    fun i hi x s ↦ ((pairIntervals_walls g s).1 i hi x).2,
    fun x y s ↦ (pairIntervals_walls g s).2 x y,
    pairAxisProfile_mem true fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun s X hX hh x ↦ ?_,
    fun s X hX hh hd y ↦ ?_⟩
  · simp only [e] at hh
    have h := M.first (Generation.isSome_colour_labelledMap g) PUnit.unit X hX hh x
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
    exact h
  · simp only [e] at hh hd ⊢
    have h := M.last (Generation.isSome_colour_labelledMap g) PUnit.unit X hX hh hd y
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
    exact h

/-- **The mirrored configuration is placed.** -/
theorem isPairPlaced_mirrorGrid (g : K ⟶ cubePairIndex j)
    (hg : spannedFace g ∈ cubeFaces j mirrorRegion) :
    IsPairPlaced (faceIntervals (mirrorGrid j) g l) (pairAxisProfile false fun _ ↦ 0) := by
  have hg' : spannedFace (revMap (axisIndex j) g) ∈ cubeRegion j := by
    rw [← Generation.reflectFaces_cubeRegion, Values.mem_reflectFaces] at hg
    exact (congrArg (· ∈ cubeRegion j) (Values.labelledFace_revOp_map (axisIndex j)
      (J := op K) g.op)).mpr hg
  have P := isPairPlaced_pairIntervals (l := l) _ hg'
  have e := fun i x (s : ExtSimplex l) ↦ Generation.mirrorGrid_faceIntervals g i x s
  have hne : Fin.last (j + 1) ≠ axisIndex j := (Fin.castSucc_lt_last _).ne'
  have hlt : ∀ i : Fin (j + 2), (i : ℕ) < j → i ≠ axisIndex j := fun i hi h ↦ by simp [h] at hi
  have hflip : ∀ q : ℝ × (Fin (l + 1) → ℝ), pairAxisProfile false (fun _ ↦ 0) q =
      pairAxisProfile true (fun _ ↦ 0) (-q.1, q.2) := fun q ↦ by
    simp [pairAxisProfile, chirality]
  have hin : ∀ (s : ExtSimplex l) X,
      X ∈ Ioo ((faceIntervals (mirrorGrid j) g l (Fin.last j).castSucc).a 0 s)
          ((faceIntervals (mirrorGrid j) g l (Fin.last j).castSucc).b (Fin.last _) s) →
        -X ∈ Ioo ((pairIntervals (revMap (axisIndex j) g) l (Fin.last j).castSucc).a 0 s)
          ((pairIntervals (revMap (axisIndex j) g) l (Fin.last j).castSucc).b (Fin.last _) s) :=
    fun s X hX ↦ by
    rw [(e _ _ s).1, (e _ _ s).2, if_pos rfl, if_pos rfl, Fin.rev_zero, Fin.rev_last] at hX
    exact ⟨by linarith [hX.2], by linarith [hX.1]⟩
  refine ⟨fun i hi x s ↦ ?_, fun i hi x s ↦ ?_, fun x y s ↦ ?_,
    pairAxisProfile_mem false fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun s X hX hh x ↦ ?_,
    fun s X hX hh hd y ↦ ?_⟩
  · rw [(e i x s).1, (e i x s).2, if_neg (hlt i hi), if_neg (hlt i hi)]
    exact P.outside i hi x s
  · rw [(e i x s).1, (e i x s).2, if_neg (hlt i hi), if_neg (hlt i hi)]
    exact P.within i hi x s
  · rw [(e _ x s).1, (e _ x s).2, (e _ y s).1, (e _ y s).2, if_pos rfl, if_pos rfl, if_neg hne,
      if_neg hne]
    exact ⟨⟨by linarith [(P.within_last x.rev y s).1.2],
      by linarith [(P.within_last x.rev y s).1.1]⟩, (P.within_last x.rev y s).2⟩
  · rw [hflip, (e _ _ s).1, (e _ _ s).2, if_neg hne, if_neg hne] at hh
    rw [(e _ x s).1, (e _ x s).2, if_pos rfl, if_pos rfl]
    rcases P.first s (-X) (hin s X hX) hh x.rev with h | h
    · right; linarith
    · left; linarith
  · simp only [hflip] at hd hh ⊢
    rw [(e _ _ s).1, (e _ _ s).2, if_neg hne, if_neg hne] at hh
    rw [deriv_comp_neg (f := fun x ↦ pairAxisProfile true (fun _ ↦ 0) (x, s.1)), neg_eq_zero] at hd
    rw [(e _ y s).1, (e _ y s).2, if_neg hne, if_neg hne]
    exact P.last s (-X) (hin s X hX) hh hd y

/-! ### The critical points -/

variable {K : Fin (k + n + 2) → SimplexCategory} (hp : M.IsAligned p) (hf : M.IsFlat p)

include hp hf

/-- **Over the regular boxes there is no critical point.** -/
theorem slope_ne_zero_of_regularBox
    (hheight : M.height = birthHeight p (pairAxisProfile true fun _ ↦ 0))
    (g : K ⟶ cubePairIndex (k + n))
    (hg : IsRegularBoxFace (lastFace (k + n) (spannedFace g)))
    {τ : Fin (n + 2) → ℝ} {s : ExtSimplex l}
    (hbox : (M.sheet.path (τ, s.1), s) ∈ boxFamily (pairIntervals g l)) :
    M.slope (τ, s.1) ≠ 0 := fun hs ↦ by
  obtain ⟨-, hd, hgr⟩ := M.graphInBox_of_slope_eq_zero
    (contDiff_pairAxisProfile true contDiff_const) hp hf hheight hbox hs
  simp only [pairAxisProfile, chirality, ↓reduceIte, one_mul] at hd hgr
  exact Generation.deriv_ne_zero_of_regularBox g hg s hgr hd

end TangleGeneral.Higher
