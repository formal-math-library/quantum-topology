import Canon.Other.Proofs.Lemmas.Skein.Torus.LatticePaths.Sampling

/-!
# From embedded curves to rounded staircases

Embedded closed curves in the thickened torus are moved straight, keeping their heights, to the
rounded staircases of a fine sampling. Points far apart stay apart by a gap of height or by
disjoint windows of an angle, near ones because the dominant coordinate keeps its sign.
-/

noncomputable section

open Real Set
open scoped ContDiff Topology

namespace Canon.Skein.Torus.Lattice

variable {n : ℕ} {V : Fin n → ℝ → (ℝ × ℝ) × ℝ}

/-- A combination of two strict inequalities with one offset is strict. -/
lemma combination_lt {a b a' b' d u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h : a < b + d)
    (h' : a' < b' + d) : (1 - u) * a + u * a' < (1 - u) * b + u * b' + d := by
  rcases hu.2.eq_or_lt with rfl | hlt
  · simpa using h'
  · nlinarith [mul_lt_mul_of_pos_left h (sub_pos.2 hlt), mul_le_mul_of_nonneg_left h'.le hu.1]

/-- A coordinate of a differentiable curve. -/
lemma hasDerivAt_coord {W : ℝ → (ℝ × ℝ) × ℝ} {d : (ℝ × ℝ) × ℝ} {t : ℝ} (h : HasDerivAt W d t)
    (c : Fin 3) : HasDerivAt (fun u => coord c (W u)) (coord c d) t := by
  fin_cases c
  · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt.comp_hasDerivAt t h
  · exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt.comp_hasDerivAt t h
  · exact (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt t h

/-- A curve with a weakly monotone coordinate, whose velocity is seen by a second coordinate where
it is not seen by the first, returns to no point. -/
lemma eq_of_monotone {W W' : ℝ → (ℝ × ℝ) × ℝ} {a b σ : ℝ} {c c' : Fin 3} (hσ : σ ≠ 0)
    (hd : ∀ t, HasDerivAt W (W' t) t) (hmono : ∀ t ∈ Icc a b, 0 ≤ σ * coord c (W' t))
    (hzero : ∀ t ∈ Icc a b, coord c (W' t) = 0 → coord c' (W' t) ≠ 0)
    (hab : a ≤ b) (h : W a = W b) : a = b := by
  by_contra hne'
  have hlt := lt_of_le_of_ne hab hne'
  set f : ℝ → ℝ := fun t => σ * coord c (W t)
  have hf : ∀ t, HasDerivAt f (σ * coord c (W' t)) t := fun t =>
    (hasDerivAt_coord (hd t) c).const_mul σ
  have hfm : MonotoneOn f (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt) fun t ht => by
        rw [(hf t).deriv]; exact hmono t (interior_subset ht)
  obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_zero hlt
    (fun t _ => (hasDerivAt_coord (hd t) c').continuousAt.continuousWithinAt)
    (congrArg (coord c') h) fun t _ => hasDerivAt_coord (hd t) c'
  refine hzero u (Ioo_subset_Icc_self hu) ?_ hu'
  have hev : f =ᶠ[𝓝 u] fun _ => f a := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    exact le_antisymm ((hfm (Ioo_subset_Icc_self hv) (right_mem_Icc.2 hab) hv.2.le).trans_eq
      (congrArg (fun v => σ * coord c v) h.symm))
      (hfm (left_mem_Icc.2 hab) (Ioo_subset_Icc_self hv) hv.1.le)
  exact (mul_eq_zero.1 (((hf u).congr_of_eventuallyEq hev.symm).unique
    (hasDerivAt_const u (f a)))).resolve_left hσ

namespace Sampling

variable (P : Sampling V)

/-- The straight movement to the staircases of a sampling, heights kept. -/
def interpolate (i : Fin n) (p : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  ((1 - p.1) • (V i p.2).1 + p.1 • P.corners.curve i (P.corners.time i p.2), (V i p.2).2)

/-- The velocity of the movement. -/
def velocity (u : ℝ) (i : Fin n) (t : ℝ) : (ℝ × ℝ) × ℝ :=
  ((1 - u) • (deriv (V i) t).1 + u • deriv (P.corners.time i) t •
    deriv (P.corners.curve i) (P.corners.time i t), (deriv (V i) t).2)

/-- The movement is smooth. -/
lemma contDiff_interpolate (hV : IsSpaceCurves V) (i : Fin n) :
    ContDiff ℝ ∞ (P.interpolate i) :=
  (((contDiff_const.sub contDiff_fst).smul ((hV.smooth i).fst.comp contDiff_snd)).add
    (contDiff_fst.smul ((P.corners.contDiff_curve i).comp
      ((P.corners.contDiff_time i).comp contDiff_snd)))).prodMk
        ((hV.smooth i).snd.comp contDiff_snd)

/-- The velocity is the derivative. -/
lemma hasDerivAt_interpolate (hV : IsSpaceCurves V) (u : ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun t => P.interpolate i (u, t)) (P.velocity u i t) t := by
  have h := ((hV.smooth i).differentiable (by simp) t).hasDerivAt
  have h1 : HasDerivAt (fun t => (V i t).1) (deriv (V i) t).1 t :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt t h
  have h2 : HasDerivAt (fun t => (V i t).2) (deriv (V i) t).2 t :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt t h
  exact ((h1.const_smul (1 - u)).add ((((P.corners.contDiff_curve i).differentiable (by simp) _)
    |>.hasDerivAt.scomp t ((P.corners.contDiff_time i).differentiable (by simp) t).hasDerivAt)
      |>.const_smul u)).prodMk h2

/-- The time moves forward. -/
lemma deriv_time_pos (i : Fin n) (t : ℝ) : 0 < deriv (P.corners.time i) t := by
  obtain ⟨d, hd, h⟩ := P.corners.exists_hasDerivAt_time i t
  rwa [h.deriv]

/-- At the end the velocity is not vertical. -/
lemma velocity_one_ne (i : Fin n) (t : ℝ) : (P.velocity 1 i t).1 ≠ 0 := by
  simp only [velocity, sub_self, zero_smul, zero_add, one_smul]
  exact smul_ne_zero (P.deriv_time_pos i t).ne' (P.corners.deriv_curve_ne_zero i (by omega) _)

/-- Near a time the dominant coordinate does not run backwards during the movement, and where it
stands another coordinate runs. -/
lemma exists_dominant_velocity {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (i : Fin n) (t₀ : ℝ) :
    ∃ (c c' : Fin 3) (σ : ℝ), σ ≠ 0 ∧ ∀ t, |t - t₀| ≤ P.w → 0 ≤ σ * coord c (P.velocity u i t) ∧
      (coord c (P.velocity u i t) = 0 → coord c' (P.velocity u i t) ≠ 0) := by
  obtain ⟨c, σ, hσ, h⟩ := P.dominant i t₀
  by_cases hc2 : c = 2
  · subst hc2
    refine ⟨2, 2, σ, hσ, fun t ht => ?_⟩
    have e : coord 2 (P.velocity u i t) = coord 2 (deriv (V i) t) := rfl
    rw [e]
    exact ⟨(h t ht).1.le, fun h0 => absurd h0 fun h0 => (h t ht).1.ne' (by rw [h0, mul_zero])⟩
  · refine ⟨c, if c = 0 then 1 else 0, σ, hσ, fun t ht => ?_⟩
    obtain ⟨hv, hC⟩ := h t ht
    have e : σ * coord c (P.velocity u i t) = (1 - u) * (σ * coord c (deriv (V i) t)) +
        u * deriv (P.corners.time i) t *
          (σ * coord c (deriv (P.corners.curve i) (P.corners.time i t), (0 : ℝ))) := by
      fin_cases c
      · simp [coord, velocity]; ring
      · simp [coord, velocity]; ring
      · exact absurd rfl hc2
    have p2 : 0 ≤ u * deriv (P.corners.time i) t *
        (σ * coord c (deriv (P.corners.curve i) (P.corners.time i t), (0 : ℝ))) :=
      mul_nonneg (mul_nonneg hu.1 (P.deriv_time_pos i t).le) (hC hc2)
    refine ⟨by rw [e]; exact add_nonneg (mul_nonneg (by linarith [hu.2]) hv.le) p2, fun h0 h1 => ?_⟩
    rcases hu.2.eq_or_lt with rfl | hlt
    · refine P.velocity_one_ne i t ?_
      fin_cases c
      · exact Prod.ext h0 (by simpa [coord] using h1)
      · exact Prod.ext (by simpa [coord] using h1) h0
      · exact absurd rfl hc2
    · rw [h0, mul_zero] at e
      linarith [mul_pos (sub_pos.2 hlt) hv]

/-- The movement keeps the curves immersed. -/
lemma velocity_ne_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (i : Fin n) (t : ℝ) :
    P.velocity u i t ≠ 0 := fun h0 => by
  obtain ⟨c, c', σ, -, h⟩ := P.exists_dominant_velocity hu i t
  have h' := (h t (by simpa using P.w_pos.le)).2
  rw [h0] at h'
  exact h' (by fin_cases c <;> simp [coord]) (by fin_cases c' <;> simp [coord])

/-- Whole periods move the curves by turns. -/
lemma interpolate_add_one (i : Fin n) (u t : ℝ) :
    P.interpolate i (u, t + 1) = P.interpolate i (u, t) +
      ((((P.corners.shift i).1 : ℝ) * (2 * π), ((P.corners.shift i).2 : ℝ) * (2 * π)), 0) := by
  simp only [interpolate, P.corners.time_add_one, P.corners.curve_add_steps i (by omega), P.turns]
  ext <;> simp <;> ring

/-- Whole periods keep the points up to periods. -/
lemma interpolate_add_int (i : Fin n) (u t : ℝ) (k : ℤ) :
    P.interpolate i (u, t + k) - P.interpolate i (u, t) ∈ periods := by
  refine sub_mem_periods_of_int (V := fun j t => P.interpolate j (u, t)) (fun j => ?_) i t k
  exact ⟨_, ⟨rfl, _, _, rfl⟩, P.interpolate_add_one j u⟩

/-- The windows bound the staircase. -/
lemma curve_le (i : Fin n) (t : ℝ) (c : ℤ) :
    ((∀ l ∈ window P.corners.period t, latticeCoord P.SX P.M (P.X i l) ≤ c) →
        (P.corners.curve i (P.corners.time i t)).1 ≤ Mosaic.scale (2 * P.M + 1) * c) ∧
    ((∀ l ∈ window P.corners.period t, c ≤ latticeCoord P.SX P.M (P.X i l)) →
        Mosaic.scale (2 * P.M + 1) * c ≤ (P.corners.curve i (P.corners.time i t)).1) ∧
    ((∀ l ∈ window P.corners.period t, latticeCoord P.SY P.M (P.Y i l) ≤ c) →
        (P.corners.curve i (P.corners.time i t)).2 ≤ Mosaic.scale (2 * P.M + 1) * c) ∧
    ((∀ l ∈ window P.corners.period t, c ≤ latticeCoord P.SY P.M (P.Y i l)) →
        Mosaic.scale (2 * P.M + 1) * c ≤ (P.corners.curve i (P.corners.time i t)).2) := by
  have h := P.corners.curve_le i (P.corners.time_mem_Icc i (Int.floor_le _)
    (Int.lt_floor_add_one ((P.corners.period : ℝ) * t))) c
  simp only [P.x_eq, P.y_eq] at h
  exact h

/-- Separated first angles stay separated. -/
lemma fst_lt {i j : Fin n} {s t u : ℝ} {q : ℤ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : P.δ ≤ (V j t).1.1 + q * (2 * π) - (V i s).1.1) :
    (P.interpolate i (u, s)).1.1 < (P.interpolate j (u, t)).1.1 + q * (2 * π) :=
  combination_lt hu (by linarith [P.δ_pos]) <| lt_of_windows rfl P.card_X (window_nonempty _ s)
    (fun l _ => P.marked_X j l) (fun l hl l' hl' => by
      linarith [abs_lt.1 (P.near i s l hl).1, abs_lt.1 (P.near j t l' hl').1, P.δ_pos])
    (fun c => (P.curve_le i s c).1) fun c => (P.curve_le j t c).2.1

/-- Separated second angles stay separated. -/
lemma snd_lt {i j : Fin n} {s t u : ℝ} {q : ℤ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : P.δ ≤ (V j t).1.2 + q * (2 * π) - (V i s).1.2) :
    (P.interpolate i (u, s)).1.2 < (P.interpolate j (u, t)).1.2 + q * (2 * π) :=
  combination_lt hu (by linarith [P.δ_pos]) <| lt_of_windows rfl P.card_Y (window_nonempty _ s)
    (fun l _ => P.marked_Y j l) (fun l hl l' hl' => by
      linarith [abs_lt.1 (P.near i s l hl).2, abs_lt.1 (P.near j t l' hl').2, P.δ_pos])
    (fun c => (P.curve_le i s c).2.2.1) fun c => (P.curve_le j t c).2.2.2

/-- Points with separated times stay apart. -/
lemma notMem_periods_of_far {i j : Fin n} {s t u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hfar : i = j → ∀ k : ℤ, P.w ≤ |t - s - k|) :
    P.interpolate j (u, t) - P.interpolate i (u, s) ∉ periods := by
  rintro ⟨h2, a, b, hab⟩
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.ext_iff] at hab h2
  have hg := P.gap i j s t hfar ((((a : ℤ) : ℝ) * (2 * π), ((b : ℤ) : ℝ) * (2 * π)), (0 : ℝ))
    ⟨rfl, a, b, rfl⟩
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, le_max_iff,
    le_abs, sub_zero] at hg
  rcases hg with ((hg | hg) | (hg | hg)) | hg
  · have := P.fst_lt (i := i) (j := j) (s := s) (t := t) (q := -a) hu (by push_cast; linarith)
    push_cast at this; linarith [hab.1]
  · have := P.fst_lt (i := j) (j := i) (s := t) (t := s) (q := a) hu (by linarith)
    linarith [hab.1]
  · have := P.snd_lt (i := i) (j := j) (s := s) (t := t) (q := -b) hu (by push_cast; linarith)
    push_cast at this; linarith [hab.2]
  · have := P.snd_lt (i := j) (j := i) (s := t) (t := s) (q := b) hu (by linarith)
    linarith [hab.2]
  · have e : (V j t).2 - (V i s).2 = 0 := h2
    rcases hg with hg | hg <;> linarith [P.δ_pos]

/-- Points with near times differ by less than a turn in both angles. -/
lemma abs_sub_lt_turn {i : Fin n} {s t u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h : |t - s| ≤ P.w) :
    |(P.interpolate i (u, t)).1.1 - (P.interpolate i (u, s)).1.1| < 2 * π ∧
      |(P.interpolate i (u, t)).1.2 - (P.interpolate i (u, s)).1.2| < 2 * π := by
  have h1 := abs_le.1 ((abs_coord_le 0 _).trans (P.close i t s h))
  have h2 := abs_le.1 ((abs_coord_le 1 _).trans (P.close i t s h))
  simp [coord] at h1 h2
  have hsep : ∀ {x y : ℝ}, P.δ ≤ y + (1 : ℤ) * (2 * π) - x ↔ P.δ ≤ y + 2 * π - x := by simp
  have a1 := P.fst_lt (i := i) (j := i) (s := t) (t := s) (q := 1) hu
    (hsep.2 (by linarith [P.δ_le_one, pi_gt_three]))
  have a2 := P.fst_lt (i := i) (j := i) (s := s) (t := t) (q := 1) hu
    (hsep.2 (by linarith [P.δ_le_one, pi_gt_three]))
  have a3 := P.snd_lt (i := i) (j := i) (s := t) (t := s) (q := 1) hu
    (hsep.2 (by linarith [P.δ_le_one, pi_gt_three]))
  have a4 := P.snd_lt (i := i) (j := i) (s := s) (t := t) (q := 1) hu
    (hsep.2 (by linarith [P.δ_le_one, pi_gt_three]))
  push_cast at a1 a2 a3 a4
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

/-- The movement keeps the curves embedded. -/
theorem isSpaceCurves (hV : IsSpaceCurves V) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsSpaceCurves fun i t => P.interpolate i (u, t) := by
  refine ⟨fun i => (P.contDiff_interpolate hV i).comp (contDiff_const.prodMk contDiff_id),
    fun i t => hV.height_mem i t, fun i t => by simpa using P.interpolate_add_int i u t 1,
    fun i j s t hg => ?_, fun i t => ?_⟩
  · by_cases hnear : i = j ∧ ∃ k : ℤ, |t - s - k| < P.w
    · obtain ⟨rfl, k, hk⟩ := hnear
      refine ⟨rfl, k, ?_⟩
      set t' := t - k
      have hg' : P.interpolate i (u, t') - P.interpolate i (u, s) ∈ periods := by
        have := periods.sub_mem hg (P.interpolate_add_int i u t' k)
        rw [show t' + k = t by ring] at this
        simpa using this
      have ht : |t' - s| ≤ P.w := by rw [show t' - s = t - s - k by ring]; exact hk.le
      have hzero : P.interpolate i (u, t') - P.interpolate i (u, s) = 0 := by
        obtain ⟨h2, a, b, hab⟩ := hg'
        obtain ⟨b1, b2⟩ := P.abs_sub_lt_turn (i := i) hu ht
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.ext_iff] at hab
        rw [hab.1] at b1
        rw [hab.2] at b2
        have hz : ∀ q : ℤ, |(q : ℝ) * (2 * π)| < 2 * π → q = 0 := fun q hq => by
          rw [abs_mul, abs_of_pos two_pi_pos, mul_lt_iff_lt_one_left two_pi_pos] at hq
          exact Int.abs_lt_one_iff.1 (by exact_mod_cast hq)
        rw [hz a b1] at hab
        rw [hz b b2] at hab
        refine Prod.ext (Prod.ext ?_ ?_) h2
        · simpa using hab.1
        · simpa using hab.2
      rw [sub_eq_zero] at hzero
      suffices t' = s by linarith
      obtain ⟨c, c', σ, hσ, hc⟩ := P.exists_dominant_velocity hu i s
      obtain ⟨ht1, ht2⟩ := abs_le.1 ht
      have key : ∀ p q, p ≤ q → |p - s| ≤ P.w → |q - s| ≤ P.w →
          P.interpolate i (u, p) = P.interpolate i (u, q) → p = q := fun p q hpq hp hq he =>
        eq_of_monotone hσ (P.hasDerivAt_interpolate hV u i)
          (fun x hx => (hc x (by rw [abs_le] at hp hq ⊢; constructor <;> linarith [hx.1, hx.2])).1)
          (fun x hx => (hc x (by rw [abs_le] at hp hq ⊢; constructor <;> linarith [hx.1, hx.2])).2)
          hpq he
      rcases le_total t' s with h | h
      · exact key t' s h ht (by simpa using P.w_pos.le) hzero
      · exact (key s t' h (by simpa using P.w_pos.le) ht hzero.symm).symm
    · exact absurd hg (P.notMem_periods_of_far hu fun hij k => not_lt.1 fun h =>
        hnear ⟨hij, k, h⟩)
  · rw [(P.hasDerivAt_interpolate hV u i t).deriv]
    exact P.velocity_ne_zero hu i t

/-- Curves that avoid the puncture avoid it during the movement. -/
theorem mem_punctured (hp : ∀ i t, angleMap 1 (V i t).1 ∈ punctured) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (i : Fin n) (t : ℝ) :
    angleMap 1 (P.interpolate i (u, t)).1 ∈ punctured := by
  refine angleMap_mem_punctured fun j l h1 h2 => ?_
  simp [interpolate] at h1 h2
  have hδ := P.δ_pos
  rcases P.puncture_gap hp i t j l with hd | hd <;> rcases le_abs'.1 hd with hd | hd
  · linarith [combination_lt hu (b := π) (b' := π) (d := j * (2 * π))
      (show (V i t).1.1 < π + j * (2 * π) by linarith)
      (lt_pi_of_window rfl P.card_X (window_nonempty _ t) (fun l hl => by
        linarith [abs_lt.1 (P.near i t l hl).1]) fun c => (P.curve_le i t c).1)]
  · linarith [combination_lt hu (a := π + j * (2 * π)) (a' := π + j * (2 * π)) (d := 0)
      (show π + j * (2 * π) < (V i t).1.1 + 0 by linarith)
      (show π + j * (2 * π) < (P.corners.curve i (P.corners.time i t)).1 + 0 by
        linarith [pi_lt_of_window rfl P.card_X (window_nonempty _ t) (fun l _ => P.marked_X i l)
          (j := j) (fun l hl => by linarith [abs_lt.1 (P.near i t l hl).1])
          fun c => (P.curve_le i t c).2.1])]
  · linarith [combination_lt hu (b := π) (b' := π) (d := l * (2 * π))
      (show (V i t).1.2 < π + l * (2 * π) by linarith)
      (lt_pi_of_window rfl P.card_Y (window_nonempty _ t) (fun l hl => by
        linarith [abs_lt.1 (P.near i t l hl).2]) fun c => (P.curve_le i t c).2.2.1)]
  · linarith [combination_lt hu (a := π + l * (2 * π)) (a' := π + l * (2 * π)) (d := 0)
      (show π + l * (2 * π) < (V i t).1.2 + 0 by linarith)
      (show π + l * (2 * π) < (P.corners.curve i (P.corners.time i t)).2 + 0 by
        linarith [pi_lt_of_window rfl P.card_Y (window_nonempty _ t) (fun l _ => P.marked_Y i l)
          (j := l) (fun l hl => by linarith [abs_lt.1 (P.near i t l hl).2])
          fun c => (P.curve_le i t c).2.2.2])]

end Sampling

end Canon.Skein.Torus.Lattice

end
