import Canon.Other.Proofs.Lemmas.TQFT.Extended.Immersion
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SignConnected
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Spread
import Canon.Other.Proofs.TQFT.Extended.DiffeoAlong

/-!
# The track of a diffeomorphism of bordisms

For a diffeomorphism `φ : M → N` that fixes the positions of the end lines, a surface from `M` to
`N` is swept out by interpolating each point with its image. Phases in height shift the bordism
into late times, lift it into fresh coordinates of `ℓ²`, interpolate positions and then times, and
undo lifting and shift.

## Main definitions

* `trackMap K E φ`: the sweep.
-/

open Set Filter Topology Real
open scoped ContDiff

noncomputable section

namespace Canon

/-- A smooth step up near `l` and down near `r`. -/
def smoothPlateau (l r x : ℝ) : ℝ := smoothTransition (x - l) * smoothTransition (r - x)

theorem smoothPlateau_eq_one {l r x : ℝ} (h : l + 1 ≤ x) (h' : x ≤ r - 1) :
    smoothPlateau l r x = 1 := by
  simp [smoothPlateau, smoothTransition.one_of_one_le (show 1 ≤ x - l by linarith),
    smoothTransition.one_of_one_le (show 1 ≤ r - x by linarith)]

theorem smoothPlateau_eq_zero {l r x : ℝ} (h : x ≤ l ∨ r ≤ x) : smoothPlateau l r x = 0 := by
  rcases h with h | h
  · simp [smoothPlateau, smoothTransition.zero_of_nonpos (show x - l ≤ 0 by linarith)]
  · simp [smoothPlateau, smoothTransition.zero_of_nonpos (show r - x ≤ 0 by linarith)]

theorem smoothPlateau_mem_Icc (l r x : ℝ) : smoothPlateau l r x ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

theorem contDiff_smoothPlateau (l r : ℝ) : ContDiff ℝ ∞ (smoothPlateau l r) :=
  (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

/-- The interpolated time before the shift. -/
def trackTime (x : ℝ × ((ℝ × BordismAmbient) × (ℝ × BordismAmbient))) : ℝ :=
  (1 - smoothTransition (x.1 - 4)) * x.2.1.1 + smoothTransition (x.1 - 4) * x.2.2.1

/-- The sweep, as a function of a height, a point and its image. -/
def trackPair (K E : ℝ) (x : ℝ × ((ℝ × BordismAmbient) × (ℝ × BordismAmbient))) : SurfaceAmbient :=
  (x.1, (trackTime x + K * smoothPlateau 0 8 x.1,
    interpPosition (smoothPlateau 1 7 x.1 * smoothPlateau (-E - 2) (E + 2) (trackTime x))
      (smoothPlateau 2 6 x.1 * smoothPlateau (-E - 1) (E + 1) (trackTime x))
      (smoothTransition (x.1 - 3)) x.2.1 x.2.2))

/-- The sweep of `φ`. -/
def trackMap (K E : ℝ) (φ : ℝ × BordismAmbient → ℝ × BordismAmbient) (q : SurfaceAmbient) :
    SurfaceAmbient :=
  trackPair K E (q.1, (q.2, φ q.2))

theorem contDiff_trackTime : ContDiff ℝ ∞ trackTime := by
  have hs : ContDiff ℝ ∞ fun x : ℝ × ((ℝ × BordismAmbient) × (ℝ × BordismAmbient)) =>
      smoothTransition (x.1 - 4) :=
    smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)
  exact ((contDiff_const.sub hs).mul (contDiff_snd.fst.fst)).add (hs.mul contDiff_snd.snd.fst)

theorem contDiff_trackPair (K E : ℝ) : ContDiff ℝ ∞ (trackPair K E) := by
  have hT := contDiff_trackTime
  have hα : ∀ l r L R : ℝ, ContDiff ℝ ∞ fun x : ℝ × ((ℝ × BordismAmbient) × (ℝ × BordismAmbient)) =>
      smoothPlateau l r x.1 * smoothPlateau L R (trackTime x) := fun l r L R =>
    ((contDiff_smoothPlateau l r).comp contDiff_fst).mul ((contDiff_smoothPlateau L R).comp hT)
  have ha : ContDiff ℝ ∞ fun x : ℝ × ((ℝ × BordismAmbient) × (ℝ × BordismAmbient)) =>
      smoothTransition (x.1 - 3) :=
    smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)
  have h1 := (contDiff_const (c := (1 : ℝ))).sub ha
  refine contDiff_fst.prodMk ((hT.add (contDiff_const.mul
    ((contDiff_smoothPlateau 0 8).comp contDiff_fst))).prodMk ?_)
  refine (((contDiff_const.sub (hα 1 7 (-E - 2) (E + 2))).smul
    ((h1.smul contDiff_snd.fst.snd).add (ha.smul contDiff_snd.snd.snd))).add
    ((hα 1 7 (-E - 2) (E + 2)).smul
      ((h1.smul (freshLeft.toContinuousLinearMap.contDiff.comp contDiff_snd.fst.snd)).add
        (ha.smul (freshRight.toContinuousLinearMap.contDiff.comp contDiff_snd.snd.snd))))).add ?_
  exact (hα 2 6 (-E - 1) (E + 1)).smul (((h1.mul contDiff_snd.fst.fst).smul contDiff_const).add
    ((ha.mul contDiff_snd.snd.fst).smul contDiff_const))

theorem trackMap_of_le {K E : ℝ} {φ : ℝ × BordismAmbient → ℝ × BordismAmbient} {q : SurfaceAmbient}
    (h : q.1 ≤ 0) : trackMap K E φ q = q := by
  refine Prod.ext rfl ?_
  have h8 := smoothPlateau_eq_zero (r := 8) (x := q.1) (l := 0) (Or.inl h)
  have h7 := smoothPlateau_eq_zero (r := 7) (x := q.1) (l := 1) (Or.inl (by linarith))
  have h6 := smoothPlateau_eq_zero (r := 6) (x := q.1) (l := 2) (Or.inl (by linarith))
  simp [trackMap, trackPair, trackTime, h8, h7, h6, interpPosition_zero,
    smoothTransition.zero_of_nonpos (show q.1 - 4 ≤ 0 by linarith),
    smoothTransition.zero_of_nonpos (show q.1 - 3 ≤ 0 by linarith)]

theorem trackMap_of_ge {K E : ℝ} {φ : ℝ × BordismAmbient → ℝ × BordismAmbient} {q : SurfaceAmbient}
    (h : 8 ≤ q.1) : trackMap K E φ q = Prod.map id φ q := by
  refine Prod.ext rfl ?_
  have h8 := smoothPlateau_eq_zero (r := 8) (x := q.1) (l := 0) (Or.inr h)
  have h7 := smoothPlateau_eq_zero (r := 7) (x := q.1) (l := 1) (Or.inr (by linarith))
  have h6 := smoothPlateau_eq_zero (r := 6) (x := q.1) (l := 2) (Or.inr (by linarith))
  simp [trackMap, trackPair, trackTime, h8, h7, h6, interpPosition_zero,
    smoothTransition.one_of_one_le (show (1 : ℝ) ≤ q.1 - 4 by linarith),
    smoothTransition.one_of_one_le (show (1 : ℝ) ≤ q.1 - 3 by linarith)]

/-- Outside the phases of lifting, and in late and early times, positions are interpolated
linearly. -/
theorem trackMap_position {K E : ℝ} {φ : ℝ × BordismAmbient → ℝ × BordismAmbient}
    {q : SurfaceAmbient} (h : q.1 ≤ 1 ∨ 7 ≤ q.1 ∨ E + 2 ≤ |trackTime (q.1, (q.2, φ q.2))|) :
    (trackMap K E φ q).2.2 =
      (1 - smoothTransition (q.1 - 3)) • q.2.2 + smoothTransition (q.1 - 3) • (φ q.2).2 := by
  rcases h with h | h | h
  · have h7 := smoothPlateau_eq_zero (r := 7) (x := q.1) (l := 1) (Or.inl h)
    have h6 := smoothPlateau_eq_zero (r := 6) (x := q.1) (l := 2) (Or.inl (by linarith))
    simp [trackMap, trackPair, h7, h6, interpPosition_zero]
  · have h7 := smoothPlateau_eq_zero (r := 7) (x := q.1) (l := 1) (Or.inr h)
    have h6 := smoothPlateau_eq_zero (r := 6) (x := q.1) (l := 2) (Or.inr (by linarith))
    simp [trackMap, trackPair, h7, h6, interpPosition_zero]
  · set τ := trackTime (q.1, (q.2, φ q.2))
    have hE : ∀ L : ℝ, L ≤ E + 2 → smoothPlateau (-L) L τ = 0 := fun L hL => by
      rcases lt_or_ge τ 0 with h0 | h0
      · exact smoothPlateau_eq_zero (Or.inl (by rw [abs_of_neg h0] at h; linarith))
      · exact smoothPlateau_eq_zero (Or.inr (by rw [abs_of_nonneg h0] at h; linarith))
    have hb := hE (E + 2) le_rfl
    have hk := hE (E + 1) (by linarith)
    rw [show -(E + 2) = -E - 2 by ring] at hb
    rw [show -(E + 1) = -E - 1 by ring] at hk
    simp only [trackMap, trackPair]
    rw [hb, hk, mul_zero, mul_zero]
    exact interpPosition_zero _ _ _

/-- Where the two shifts are on and the position phases are under way, lifting is complete. -/
theorem trackCase {E s τ : ℝ} (hs₁ : 3 < s) (hs₂ : s < 5) :
    smoothPlateau 0 8 s = 1 ∧ (|τ| ≤ E →
      smoothPlateau 1 7 s * smoothPlateau (-E - 2) (E + 2) τ = 1 ∧
        smoothPlateau 2 6 s * smoothPlateau (-E - 1) (E + 1) τ = 1) ∧
      (smoothPlateau 2 6 s * smoothPlateau (-E - 1) (E + 1) τ = 0 ∨
        smoothPlateau 1 7 s * smoothPlateau (-E - 2) (E + 2) τ = 1) := by
  have h7 := smoothPlateau_eq_one (l := 1) (r := 7) (x := s) (by linarith) (by linarith)
  have h6 := smoothPlateau_eq_one (l := 2) (r := 6) (x := s) (by linarith) (by linarith)
  rw [h7, h6, one_mul, one_mul]
  refine ⟨smoothPlateau_eq_one (by linarith) (by linarith), fun h => ?_, ?_⟩
  · rw [abs_le] at h
    exact ⟨smoothPlateau_eq_one (by linarith) (by linarith),
      smoothPlateau_eq_one (by linarith) (by linarith)⟩
  · by_cases h : |τ| ≤ E + 1
    · rw [abs_le] at h
      exact Or.inr (smoothPlateau_eq_one (by linarith) (by linarith))
    · refine Or.inl (smoothPlateau_eq_zero ?_)
      rcases lt_abs.1 (not_le.1 h) with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)

variable {ε : Type*} [InvolutiveNeg ε] {X Y : BordismPoints ε} {M N : MooreBordism X Y}

/-- Bounds for a diffeomorphism fixing the positions of end lines: it moves time by at most `D`,
and far out it is a translation of the lines. -/
theorem MooreBordism.Diffeo.exists_bounds (φ : M.Diffeo N)
    (hfix : ∃ R, ∀ p ∈ M.toSubmanifold.carrier, R < |p.1| → (φ.toFun p).2 = p.2) :
    ∃ B D, M.length ≤ B ∧ N.length ≤ B ∧ 0 ≤ D ∧
      (∀ p ∈ M.toSubmanifold.carrier, |(φ.toFun p).1 - p.1| ≤ D) ∧
      ∀ p ∈ M.toSubmanifold.carrier,
        (B < p.1 → (φ.toFun p).2 = p.2 ∧
          ∀ a : ℝ, 0 ≤ a → φ.toFun (p + a • (1, 0)) = φ.toFun p + a • (1, 0)) ∧
        (p.1 < -B → (φ.toFun p).2 = p.2 ∧
          ∀ a : ℝ, a ≤ 0 → φ.toFun (p + a • (1, 0)) = φ.toFun p + a • (1, 0)) := by
  obtain ⟨R, hR⟩ := hfix
  obtain ⟨S, hS⟩ := φ.shift_toFun 0
  set B := max (max R S) (max M.length N.length)
  have hB : R ≤ B ∧ S ≤ B ∧ M.length ≤ B ∧ N.length ≤ B := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [B]
  have hB0 : 0 ≤ B := M.length_nonneg.trans hB.2.2.1
  obtain ⟨D, hD⟩ := (M.isCompact_inter (-(B + 1)) (B + 1)).exists_bound_of_continuousOn
    (f := fun p => (φ.toFun p).1 - p.1)
    ((continuous_fst.comp_continuousOn (φ.isSignedMap_toFun.2.1.continuousOn.mono
      inter_subset_left)).sub continuous_fst.continuousOn)
  refine ⟨B, max D 0, hB.2.2.1, hB.2.2.2, le_max_right _ _, fun p hp => ?_, fun p hp =>
    ⟨fun h => ⟨hR p hp (lt_abs.2 (Or.inl (by linarith))), ((hS p hp).1 (by linarith)).2⟩,
      fun h => ⟨hR p hp (lt_abs.2 (Or.inr (by linarith))), ((hS p hp).2 (by linarith)).2⟩⟩⟩
  refine le_max_of_le_left ?_
  have hslab : ∀ r ∈ M.toSubmanifold.carrier, |r.1| ≤ B + 1 → |(φ.toFun r).1 - r.1| ≤ D :=
    fun r hr h => hD r ⟨hr, abs_le.1 h, trivial⟩
  rcases le_or_gt |p.1| (B + 1) with h | h
  · exact hslab p hp h
  rcases lt_abs.1 h with h | h
  · set r : ℝ × BordismAmbient := (B + 1, p.2)
    have hr : r ∈ M.toSubmanifold.carrier := (M.mem_iff_of_length_le
      (show M.length ≤ B + 1 by linarith)).1.2
        ⟨trivial, ((M.mem_iff_of_length_le (by linarith)).1.1 hp).2⟩
    have e := ((hS r hr).1 (show S < B + 1 by linarith)).2 (p.1 - (B + 1)) (by linarith)
    rw [show r + (p.1 - (B + 1)) • ((1, 0) : ℝ × BordismAmbient) = p by simp [r]] at e
    have := hslab r hr (by
      simp only [r]
      rw [abs_of_nonneg (by linarith)])
    rwa [e, Prod.fst_add, show (φ.toFun r).1 + ((p.1 - (B + 1)) • ((1, 0) : ℝ × BordismAmbient)).1
      - p.1 = (φ.toFun r).1 - r.1 by simp [r]; ring]
  · set r : ℝ × BordismAmbient := (-(B + 1), p.2)
    have hr : r ∈ M.toSubmanifold.carrier := (M.mem_iff_of_neg (show -(B + 1) ≤ 0 by linarith)).1.2
      ⟨trivial, ((M.mem_iff_of_neg (show p.1 ≤ 0 by linarith)).1.1 hp).2⟩
    have e := ((hS r hr).2 (show -(B + 1) < -S by linarith)).2 (p.1 + (B + 1)) (by linarith)
    rw [show r + (p.1 + (B + 1)) • ((1, 0) : ℝ × BordismAmbient) = p by
      simp [r, Prod.ext_iff]; ring] at e
    have := hslab r hr (by
      simp only [r, abs_neg]
      rw [abs_of_nonneg (by linarith)])
    rwa [e, Prod.fst_add, show (φ.toFun r).1 + ((p.1 + (B + 1)) • ((1, 0) : ℝ × BordismAmbient)).1
      - p.1 = (φ.toFun r).1 - r.1 by simp [r]; ring]

end Canon
