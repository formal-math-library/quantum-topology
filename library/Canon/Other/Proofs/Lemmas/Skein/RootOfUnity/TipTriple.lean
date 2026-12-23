import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.TipLoop
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.TipSmoothing

/-!
# A tip across a loop

The link of a tip and a loop lowered over its middle is a crossing, whose smoothings are the two
smoothed tips.

## Main results

* `Canon.Skein.ShellTip.mk_crossing`
-/

noncomputable section

open Real Set Filter Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein.ShellTip

open LineKink (Space framed)

/-- The part of a tip at the level zero and the loop over its middle, in their coordinates. -/
def crossGrid : Set (ℝ × ℝ) := {q | q.2 = 0 ∨ (q.1 = 0 ∧ |q.2| ≤ reach)}

/-- The square of the chart at the crossing and its translates along the loop. -/
def crossSquare : Set (ℝ × ℝ) := {q | (∃ k : ℤ, |q.1 - k| < 1 / 64) ∧ |q.2| < 1 / 64}

lemma sq_cornerGap (w : ℝ) : cornerGap w ^ 2 = w ^ 2 + 4 * bend ((64 * w) ^ 2) / 64 ^ 2 := by
  rw [cornerGap, div_pow, sq_smoothingWidth]; ring

lemma point_mem_modelBox {a b z : ℝ} (ha : |a| < 1) (hb : |b| < 1) (hz : |z| < 1) :
    (!₂[a, b, z] : Space) ∈ modelBox := by
  intro i
  fin_cases i <;> simpa

/-- Inside the square the smoothed path is a smoothing. -/
lemma cornerY_product {σ : ℝ} {j : ℤ} (hX : |σ - cornerY σ - j| < 1 / 64)
    (hY : |cornerY σ| < 1 / 64) :
    (σ - cornerY σ - j) * cornerY σ = -bend ((64 * (σ - j)) ^ 2) / 64 ^ 2 := by
  obtain ⟨hX1, hX2⟩ := abs_lt.1 hX
  obtain ⟨hY1, hY2⟩ := abs_lt.1 hY
  obtain ⟨h1, h2⟩ := sub_cornerY_mem σ
  obtain rfl | rfl : j = 0 ∨ j = 1 := by
    have a1 : (j : ℝ) < 2 := by linarith
    have a2 : (-1 : ℝ) < j := by linarith
    have a1' : j < 2 := by exact_mod_cast a1
    have a2' : -1 < j := by exact_mod_cast a2
    omega
  · simp only [Int.cast_zero, sub_zero] at hX2 ⊢
    rw [cornerY_of_le_half (by linarith)]
    linear_combination -(1 / 4 : ℝ) * sq_cornerGap σ
  · simp only [Int.cast_one] at hX1 ⊢
    rw [cornerY_of_half_le (by linarith)]
    linear_combination -(1 / 4 : ℝ) * sq_cornerGap (σ - 1)

/-- Each point of a smoothing in the square lies on the smoothed path. -/
lemma exists_cornerY_eq {ξ Y : ℝ} (hξ : |ξ| < 1 / 64) (hY : |Y| < 1 / 64)
    (h : ξ * Y = -bend ((64 * (ξ + Y)) ^ 2) / 64 ^ 2) :
    ∃ σ ∈ Icc (-reach) (1 + reach), ∃ j : ℤ, σ - cornerY σ = ξ + j ∧ cornerY σ = Y := by
  obtain ⟨hr, -⟩ := reach_mem
  obtain ⟨hξ1, hξ2⟩ := abs_lt.1 hξ
  obtain ⟨hY1, hY2⟩ := abs_lt.1 hY
  have hsq : (ξ - Y) ^ 2 = cornerGap (ξ + Y) ^ 2 := by
    rw [sq_cornerGap]; linear_combination -4 * h
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hd | hd
  · refine ⟨ξ + Y, ⟨by linarith, by linarith⟩, 0, ?_⟩
    rw [cornerY_of_le_half (by linarith), Int.cast_zero]
    constructor <;> linarith
  · refine ⟨1 + (ξ + Y), ⟨by linarith, by linarith⟩, 1, ?_⟩
    rw [cornerY_of_half_le (by linarith), show 1 + (ξ + Y) - 1 = ξ + Y by ring, Int.cast_one]
    constructor <;> linarith

/-- Outside the square the smoothed path runs on the grid. -/
lemma exists_grid_eq {σ : ℝ} (hσ : σ ∈ Icc (-reach) (1 + reach)) :
    (∃ k : ℤ, |σ - cornerY σ - k| < 1 / 64 ∧ |cornerY σ| < 1 / 64) ∨
      cornerY σ = 0 ∨ (∃ j : ℤ, σ - cornerY σ = j) ∧ |cornerY σ| ≤ reach := by
  obtain ⟨h1, h2⟩ := hσ
  rcases cornerY_cases σ with ⟨h, e⟩ | h | ⟨-, e⟩ | h | ⟨h, e⟩
  · refine .inr (.inr ⟨⟨0, by simp [e]⟩, ?_⟩)
    rw [e, abs_of_nonpos (by linarith)]; linarith
  · obtain ⟨⟨a, b⟩, a', b'⟩ := cornerY_corner h
    exact .inl ⟨0, by rw [Int.cast_zero, abs_lt]; constructor <;> linarith,
      abs_lt.2 ⟨by linarith, by linarith⟩⟩
  · exact .inr (.inl e)
  · obtain ⟨⟨a, b⟩, a', b'⟩ := cornerY_corner_one h
    exact .inl ⟨1, by rw [Int.cast_one, abs_lt]; constructor <;> linarith,
      abs_lt.2 ⟨by linarith, by linarith⟩⟩
  · refine .inr (.inr ⟨⟨1, by simp [e]⟩, ?_⟩)
    rw [e, abs_of_nonneg (by linarith)]; linarith

/-- Each point of the grid outside the square lies on the smoothed path. -/
lemma exists_cornerY_of_grid {q : ℝ × ℝ} (hg : q ∈ crossGrid) (hq : q ∉ crossSquare) :
    ∃ σ ∈ Icc (-reach) (1 + reach), ∃ j : ℤ, σ - cornerY σ = q.1 + j ∧ cornerY σ = q.2 := by
  obtain ⟨hr, -⟩ := reach_mem
  obtain ⟨X, Y⟩ := q
  rcases hg with rfl | ⟨rfl, hY⟩
  · have hb : ∀ k : ℤ, 1 / 64 ≤ |X - k| := fun k => by
      by_contra hc
      exact hq ⟨⟨k, not_le.1 hc⟩, by norm_num⟩
    have h1 := Int.floor_le X
    have h2 := Int.lt_floor_add_one X
    have b0 := hb ⌊X⌋
    have b1 := hb (⌊X⌋ + 1)
    rw [abs_of_nonneg (by linarith)] at b0
    push_cast at b1
    rw [abs_of_nonpos (by linarith)] at b1
    refine ⟨X - ⌊X⌋, ⟨by linarith, by linarith⟩, -⌊X⌋, ?_⟩
    rw [cornerY_of_middle (by linarith) (by linarith)]
    refine ⟨?_, rfl⟩
    push_cast
    ring
  · have hY' : 1 / 128 ≤ |Y| := by
      by_contra hc
      exact hq ⟨⟨0, by norm_num⟩, lt_trans (not_le.1 hc) (by norm_num)⟩
    obtain ⟨hy1, hy2⟩ := abs_le.1 hY
    rcases le_abs.1 hY' with hp | hn
    · refine ⟨1 + Y, ⟨by linarith, by linarith⟩, 1, ?_⟩
      rw [cornerY_of_ge (by linarith)]
      constructor <;> simp
    · refine ⟨Y, ⟨by linarith, by linarith⟩, 0, ?_⟩
      rw [cornerY_of_le (by linarith)]
      simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Torus × openUnitInterval → M} {u : ℤ × ℤ} {v p : ℝ × ℝ}
  (hs : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ∞ ι)
include hs

omit [IsManifold I ∞ M] in
lemma flatPoint_add_int (c : ℝ × ℝ) (u : ℤ × ℤ) (v : ℝ × ℝ) (X Y z : ℝ) (k : ℤ) :
    flatPoint I ι (gridPoint c u v (X + k, Y)) z = flatPoint I ι (gridPoint c u v (X, Y)) z :=
  shellFramed_congr hs (gridPoint_add_int c u v (X, Y) k z)

omit [IsManifold I ∞ M] in
lemma flatPoint_eq_of_eq_add_int (c : ℝ × ℝ) (u : ℤ × ℤ) (v : ℝ × ℝ) {X X' Y z : ℝ} {k : ℤ}
    (h : X = X' + k) :
    flatPoint I ι (gridPoint c u v (X, Y)) z = flatPoint I ι (gridPoint c u v (X', Y)) z := by
  rw [h, flatPoint_add_int hs]

omit [IsManifold I ∞ M] in
/-- The vertically framed points of the chart at a crossing. -/
lemma framed_crossChart_eq (h : IsCross u v) (c : ℝ × ℝ) {a : Space} (ha : a ∈ modelBox)
    (h2 : |a 2| < 1 / 8) :
    framed I (ι ∘ crossChart h c) (a, vertical) =
      flatPoint I ι (gridPoint c u v (a 0 / 64, a 1 / 64)) (a 2) := by
  have hc : ContMDiff (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ∞ (crossChart h c) :=
    (crossWindow h c).contMDiff_chart.comp contDiff_squeeze.contMDiff
  rw [flatPoint, shellFramed_eq hs, ← framed_crossChart h c ha h2]
  exact tangentMap_comp_at _ (hs.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))

omit [IsManifold I ∞ M] in
/-- A point of a model in the square gives a framed point of the chart at a crossing. -/
lemma flatPoint_mem_localPiece (h : IsCross u v) (c : ℝ × ℝ) {S : Set Space} {x y z : ℝ}
    (hS : (!₂[x, y, z] : Space) ∈ S) (hb : (!₂[x, y, z] : Space) ∈ modelBox) (hz : |z| < 1 / 8) :
    flatPoint I ι (gridPoint c u v (x / 64, y / 64)) z ∈ localPiece (ι ∘ crossChart h c) S :=
  ⟨_, ⟨hS, hb⟩, framed_crossChart_eq hs h c hb (by simpa using hz)⟩

omit hs [IsManifold I ∞ M] in
/-- The middle of a tip. -/
lemma shellFramed_stdTip_middle (p v : ℝ × ℝ) (u : ℤ × ℤ) {t : ℝ} (h : |t| ≤ 1) :
    shellFramed I ι (stdTip p v t) =
      flatPoint I ι (gridPoint (p + (1 / 2 : ℝ) • v) u v (0, progress t - 1 / 2)) 0 := by
  refine congrArg (shellFramed I ι) (Prod.ext ?_ ?_)
  · rw [stdTip_fst p v u t, legHeight_of_abs_le_one h]
  · show tipFrame _ _ t = vertical
    rw [legAngle_of_abs_le_one _ _ h]
    ext k; fin_cases k <;> simp [tipFrame, side_of_abs_le_one h, vertical]

omit hs [IsManifold I ∞ M] in
/-- The middle of a smoothed tip. -/
lemma shellFramed_smoothTip_middle (c : ℝ × ℝ) (u : ℤ × ℤ) (v : ℝ × ℝ) (e : ℤ) {t : ℝ}
    (h : |t| ≤ 1) :
    shellFramed I ι (smoothTip c u v e 0 t) = flatPoint I ι (gridPoint c u v
      (e * (phase t - cornerY (phase t)), cornerY (phase t))) 0 := by
  refine congrArg (shellFramed I ι) (Prod.ext ?_ ?_)
  · show (!₂[_, _, legHeight t] : Space) = _
    rw [legHeight_of_abs_le_one h]
    simp [smoothCoord]
  · show tipFrame _ _ t = vertical
    rw [legAngle_of_abs_le_one _ _ h]
    ext k; fin_cases k <;> simp [tipFrame, side_of_abs_le_one h, vertical]

omit [IsManifold I ∞ M] in
/-- A smoothed tip agrees with the tip away from the middle. -/
lemma shellFramed_smoothTip_outer (h : IsCross u v) (p : ℝ × ℝ) (e : ℤ) {t : ℝ} (ht : 1 ≤ |t|) :
    shellFramed I ι (smoothTip (p + (1 / 2 : ℝ) • v) u v e 0 t) =
      shellFramed I ι (stdTip p v t) := by
  set c := p + (1 / 2 : ℝ) • v
  obtain ⟨k, hk⟩ : ∃ k : ℤ, smoothCoord e 0 t = (0 + (k : ℝ), progress t - 1 / 2) := by
    rcases le_abs.1 ht with h1 | h1
    · exact ⟨e, by rw [smoothCoord_of_ge e 0 h1]; simp⟩
    · exact ⟨0, by rw [smoothCoord_of_le e 0 (by linarith)]; simp⟩
  have hfr : (smoothTip c u v e 0 t).2 = (stdTip p v t).2 := by
    simp [smoothTip, stdTip, straightTip, tipArc, smoothDir, h.stepTurn_zero]
  rw [← Prod.mk.eta (p := smoothTip c u v e 0 t), ← Prod.mk.eta (p := stdTip p v t), hfr]
  refine shellFramed_congr hs ?_
  rw [stdTip_fst p v u t]
  show shellPoint !₂[(gridPoint c u v (smoothCoord e 0 t)).1,
    (gridPoint c u v (smoothCoord e 0 t)).2, legHeight t] = _
  rw [hk]
  exact gridPoint_add_int c u v (0, progress t - 1 / 2) k (legHeight t)

omit [IsManifold I ∞ M] in
/-- The smoothed middle is the grid outside the square and a smoothing inside it. -/
lemma image_smoothed_middle (h : IsCross u v) (c : ℝ × ℝ) {e : ℤ} (he : e = 1 ∨ e = -1)
    {S : Set Space} (hS : S = {a | (e : ℝ) * a 0 * a 1 =
      -bend (((e : ℝ) * a 0 + a 1) ^ 2) ∧ a 2 = 0}) :
    (fun σ => flatPoint I ι (gridPoint c u v (e * (σ - cornerY σ), cornerY σ)) 0) ''
        Icc (-reach) (1 + reach) =
      (fun q => flatPoint I ι (gridPoint c u v q) 0) '' (crossGrid \ crossSquare) ∪
        localPiece (ι ∘ crossChart h c) S := by
  have he2 : (e : ℝ) * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have habs : ∀ x : ℝ, |(e : ℝ) * x| = |x| := fun x => by
    rw [abs_mul]; rcases he with rfl | rfl <;> simp
  have hmul : ∀ (X : ℝ) (k : ℤ), (e : ℝ) * (X + k) = e * X + ((e * k : ℤ) : ℝ) := fun X k => by
    push_cast; ring
  ext z
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    set Y := cornerY σ with hY
    by_cases hq : ((e : ℝ) * (σ - Y), Y) ∈ crossSquare
    · obtain ⟨⟨k, hk⟩, hYlt⟩ := hq
      refine .inr ?_
      set ξ := σ - Y - ((e * k : ℤ) : ℝ) with hξ
      have hk' : |ξ| < 1 / 64 := by
        rw [← habs ξ, show (e : ℝ) * ξ = e * (σ - Y) - k by
          rw [hξ]; push_cast; linear_combination -(k : ℝ) * he2]
        exact hk
      have hprod := cornerY_product (j := e * k) hk' hYlt
      have hbox : (!₂[64 * ((e : ℝ) * ξ), 64 * Y, 0] : Space) ∈ modelBox :=
        point_mem_modelBox
          (by rw [abs_mul, habs, abs_of_pos (by norm_num : (0 : ℝ) < 64)]; linarith)
          (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64)]; linarith) (by norm_num)
      have hmem : (!₂[64 * ((e : ℝ) * ξ), 64 * Y, 0] : Space) ∈ S := by
        rw [hS]
        refine ⟨?_, by simp⟩
        show (e : ℝ) * (64 * ((e : ℝ) * ξ)) * (64 * Y) =
          -bend (((e : ℝ) * (64 * ((e : ℝ) * ξ)) + 64 * Y) ^ 2)
        rw [show (e : ℝ) * (64 * ((e : ℝ) * ξ)) = 64 * ξ by linear_combination 64 * ξ * he2,
          show 64 * ξ + 64 * Y = 64 * (σ - ((e * k : ℤ) : ℝ)) by rw [hξ]; ring]
        linear_combination (64 : ℝ) ^ 2 * hprod
      have := flatPoint_mem_localPiece (I := I) hs h c hmem hbox (by norm_num)
      rw [show 64 * ((e : ℝ) * ξ) / 64 = (e : ℝ) * ξ by ring,
        show 64 * Y / 64 = Y by ring] at this
      show flatPoint I ι (gridPoint c u v ((e : ℝ) * (σ - Y), Y)) 0 ∈ _
      rw [flatPoint_eq_of_eq_add_int hs c u v (X' := (e : ℝ) * ξ) (k := e * (e * k))
        (by rw [← hmul, hξ]; ring)]
      exact this
    · refine .inl ?_
      rcases exists_grid_eq hσ with ⟨k, hk, hYlt⟩ | e' | ⟨⟨j, hj⟩, hYle⟩
      · refine absurd ⟨⟨e * k, ?_⟩, hYlt⟩ hq
        show |(e : ℝ) * (σ - Y) - ((e * k : ℤ) : ℝ)| < _
        rw [show (e : ℝ) * (σ - Y) - ((e * k : ℤ) : ℝ) = e * (σ - Y - k) by push_cast; ring, habs]
        exact hk
      · exact ⟨_, ⟨.inl e', hq⟩, rfl⟩
      · have he' : (e : ℝ) * (σ - Y) = 0 + ((e * j : ℤ) : ℝ) := by rw [hj]; push_cast; ring
        refine ⟨(0, Y), ⟨.inr ⟨rfl, hYle⟩, fun hsq => hq ⟨⟨e * j, ?_⟩, hsq.2⟩⟩,
          (flatPoint_eq_of_eq_add_int hs c u v he').symm⟩
        show |(e : ℝ) * (σ - Y) - ((e * j : ℤ) : ℝ)| < _
        rw [he']
        norm_num
  · rintro (⟨⟨X, Y⟩, ⟨hg, hq⟩, rfl⟩ | ⟨a, ⟨ha, hbox⟩, rfl⟩)
    · have hg' : ((e : ℝ) * X, Y) ∈ crossGrid := by
        rcases hg with h0 | ⟨h0, h1⟩
        · exact .inl h0
        · exact .inr ⟨by simp only at h0 ⊢; rw [h0, mul_zero], h1⟩
      have hq' : ((e : ℝ) * X, Y) ∉ crossSquare := fun ⟨⟨k, hk⟩, h2⟩ => hq ⟨⟨e * k, by
        show |X - ((e * k : ℤ) : ℝ)| < _
        rw [← habs, show (e : ℝ) * (X - ((e * k : ℤ) : ℝ)) = e * X - k by
          push_cast; linear_combination -(k : ℝ) * he2]
        exact hk⟩, h2⟩
      obtain ⟨σ, hσ, j, hj, hY⟩ := exists_cornerY_of_grid hg' hq'
      refine ⟨σ, hσ, ?_⟩
      show flatPoint I ι _ 0 = _
      rw [hj, hY]
      refine flatPoint_eq_of_eq_add_int hs c u v (k := e * j) ?_
      push_cast
      linear_combination X * he2
    · rw [hS] at ha
      obtain ⟨hprod, h2⟩ := ha
      show framed I (ι ∘ crossChart h c) (a, vertical) ∈ _
      rw [framed_crossChart_eq hs h c hbox (by rw [h2]; norm_num), h2]
      have h0 : |(e : ℝ) * a 0 / 64| < 1 / 64 := by
        rw [abs_div, habs, abs_of_pos (by norm_num : (0 : ℝ) < 64)]; linarith [hbox 0]
      have h1 : |a 1 / 64| < 1 / 64 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]; linarith [hbox 1]
      obtain ⟨σ, hσ, j, hj, hY⟩ := exists_cornerY_eq h0 h1 (by
        rw [show 64 * ((e : ℝ) * a 0 / 64 + a 1 / 64) = (e : ℝ) * a 0 + a 1 by ring]
        linear_combination (1 / 64 ^ 2 : ℝ) * hprod)
      refine ⟨σ, hσ, ?_⟩
      show flatPoint I ι _ 0 = _
      rw [hj, hY]
      refine flatPoint_eq_of_eq_add_int hs c u v (k := e * j) ?_
      push_cast
      linear_combination (a 0 / 64) * he2

omit [IsManifold I ∞ M] in
/-- The tip and the lowered loop are the grid outside the square and a crossing inside it. -/
lemma image_crossing_middle (h : IsCross u v) (c : ℝ × ℝ) :
    (fun Y => flatPoint I ι (gridPoint c u v (0, Y)) 0) '' Icc (-reach) reach ∪
        range (loopAt I ι u c loopBump) =
      (fun q => flatPoint I ι (gridPoint c u v q) 0) '' (crossGrid \ crossSquare) ∪
        localPiece (ι ∘ crossChart h c) crossingModel := by
  obtain ⟨hr, -⟩ := reach_mem
  have hloop : ∀ X, loopAt I ι u c loopBump X =
      flatPoint I ι (gridPoint c u v (X, 0)) (loopBump X) := fun X => by
    rw [gridPoint_zero]; rfl
  ext z
  constructor
  · rintro (⟨Y, hY, rfl⟩ | ⟨X, rfl⟩)
    · by_cases hq : |Y| < 1 / 64
      · have hbox : (!₂[0, 64 * Y, 0] : Space) ∈ modelBox := point_mem_modelBox (by norm_num)
          (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64)]; linarith) (by norm_num)
        have := flatPoint_mem_localPiece (I := I) hs h c (S := crossingModel)
          (.inr ⟨by simp, by simp⟩) hbox (by norm_num)
        rw [zero_div, show 64 * Y / 64 = Y by ring] at this
        exact .inr this
      · exact .inl ⟨(0, Y), ⟨.inr ⟨rfl, abs_le.2 hY⟩, fun hsq => hq hsq.2⟩, rfl⟩
    · by_cases hq : ∃ k : ℤ, |X - k| < 1 / 64
      · obtain ⟨k, hk⟩ := hq
        obtain ⟨hk1, hk2⟩ := abs_lt.1 hk
        have hb : bend ((64 * (X - k)) ^ 2) = loopBump X := by
          rw [← loopBump_eq (by linarith), sub_eq_add_neg, ← Int.cast_neg, loopBump_add_int]
        obtain ⟨b0, b1⟩ := loopBump_mem X
        have hbox : (!₂[64 * (X - k), 0, loopBump X] : Space) ∈ modelBox := point_mem_modelBox
          (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64)]; linarith) (by norm_num)
          (abs_lt.2 ⟨by linarith, by linarith⟩)
        have := flatPoint_mem_localPiece (I := I) hs h c (S := crossingModel)
          (.inl ⟨by simp, by simpa using hb.symm⟩) hbox (abs_lt.2 ⟨by linarith, by linarith⟩)
        rw [zero_div, show 64 * (X - (k : ℝ)) / 64 = X - k by ring] at this
        refine .inr ?_
        rw [hloop, flatPoint_eq_of_eq_add_int hs c u v (X := X) (X' := X - k) (k := k) (by ring)]
        exact this
      · refine .inl ⟨(X, 0), ⟨.inl rfl, fun hsq => hq hsq.1⟩, ?_⟩
        push Not at hq
        rw [hloop, loopBump_eq_zero fun k => by linarith [hq k]]
  · rintro (⟨⟨X, Y⟩, ⟨hg, hq⟩, rfl⟩ | ⟨a, ⟨ha, hbox⟩, rfl⟩)
    · rcases hg with rfl | ⟨rfl, hY⟩
      · refine .inr ⟨X, ?_⟩
        rw [hloop, loopBump_eq_zero fun k => ?_]
        by_contra hc
        exact hq ⟨⟨k, by linarith [not_le.1 hc]⟩, by norm_num⟩
      · exact .inl ⟨Y, abs_le.1 hY, rfl⟩
    · have h0' := abs_lt.1 (hbox 0)
      have h1' := abs_lt.1 (hbox 1)
      rcases ha with ⟨h1, h2⟩ | ⟨h0, h2⟩
      · refine .inr ⟨a 0 / 64, ?_⟩
        show _ = framed I (ι ∘ crossChart h c) (a, vertical)
        have hb := bend_le (a 0 ^ 2)
        have hb0 := bend_nonneg (a 0 ^ 2)
        rw [framed_crossChart_eq hs h c hbox (by rw [h2, abs_lt]; constructor <;> linarith), hloop,
          loopBump_eq (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
                          linarith [abs_lt.2 h0'])]
        rw [h2, h1, show 64 * (a 0 / 64) = a 0 by ring]
        simp
      · refine .inl ⟨a 1 / 64, ⟨by linarith, by linarith⟩, ?_⟩
        show _ = framed I (ι ∘ crossChart h c) (a, vertical)
        rw [framed_crossChart_eq hs h c hbox (by rw [h2]; norm_num), h2, h0]
        simp

variable [FiniteDimensional ℝ E] [T2Space M] {o : ManifoldOrientation I M} {𝕜 : Type*}
  [CommRing 𝕜] {A : 𝕜ˣ} (hi : Function.Injective ι)
  (ho : IsOrientationPreserving (thickeningOrientation Torus.orientation) o ι)
include hi ho

/-- A smoothed tip may take the place of a tip. -/
lemma exists_holdsArc_smoothTip {C : Set (TangentBundle I M)} (h : IsCross u v) {e : ℤ}
    (he : e = 1 ∨ e = -1) {L : FramedLink I M}
    (hL : HoldsArc (cap ι 3) C 3 (fun t => shellFramed I ι (stdTip p v t)) L) :
    ∃ L' : FramedLink I M, HoldsArc (cap ι 3) C 3
      (fun t => shellFramed I ι (smoothTip (p + (1 / 2 : ℝ) • v) u v e 0 t)) L' := by
  have hd : ∀ x, Function.Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ι x) :=
    fun x => (ho x).bijective.injective
  exact ((isTip_stdTip h.step).isArc hs hi hd (by norm_num) (by norm_num)).exists_holdsArc
    ((isTip_smoothTip h he (r := 0) (by norm_num)).isArc hs hi hd (by norm_num) (by norm_num))
    hL fun t ht => shellFramed_smoothTip_outer hs h p e (by linarith)

omit [T2Space M] in
/-- **A tip across a loop.** The link of a tip and a loop lowered over its middle is the sum of
the two smoothed tips, weighted by `A` and `A⁻¹`. -/
theorem mk_crossing {C : Set (TangentBundle I M)} (h : IsCross u v) {L Lx La Lb : FramedLink I M}
    (hL : HoldsArc (cap ι 3) C 3 (fun t => shellFramed I ι (stdTip p v t)) L)
    (hx : Lx.support = L.support ∪ range (loopAt I ι u (p + (1 / 2 : ℝ) • v) loopBump))
    (ha : HoldsArc (cap ι 3) C 3
      (fun t => shellFramed I ι (smoothTip (p + (1 / 2 : ℝ) • v) u v 1 0 t)) La)
    (hb : HoldsArc (cap ι 3) C 3
      (fun t => shellFramed I ι (smoothTip (p + (1 / 2 : ℝ) • v) u v (-1) 0 t)) Lb) :
    SkeinModule.mk o 𝕜 A Lx =
      (A : 𝕜) • SkeinModule.mk o 𝕜 A La + (↑A⁻¹ : 𝕜) • SkeinModule.mk o 𝕜 A Lb := by
  set c := p + (1 / 2 : ℝ) • v with hc
  set χ := ι ∘ crossChart h c
  set outer := (fun t => shellFramed I ι (stdTip p v t)) '' {t ∈ Ioo (-3 : ℝ) 3 | 1 < |t|}
  set K := C ∪ outer ∪
    (fun q => flatPoint I ι (gridPoint c u v q) 0) '' (crossGrid \ crossSquare) with hK
  obtain ⟨hr, hr'⟩ := reach_mem
  have hdisj : Disjoint (TotalSpace.proj '' K) (χ '' modelBox) := by
    refine disjoint_left.2 ?_
    rintro x ⟨z, hz, rfl⟩ ⟨a, haB, e⟩
    have hbox : χ a = ι (shellPoint !₂[(gridPoint c u v (a 0 / 64, a 1 / 64)).1,
        (gridPoint c u v (a 0 / 64, a 1 / 64)).2, Torus.squash (8 * a 2) / 8]) :=
      congrArg ι (crossChart_apply h c haB)
    obtain ⟨s1, s2⟩ := abs_lt.1 (Torus.squash_abs_lt (8 * a 2))
    have a1 := abs_lt.1 (haB 1)
    rcases hz with (hC | ⟨t, ⟨ht, ht1⟩, rfl⟩) | ⟨q, ⟨hg, hq⟩, rfl⟩
    · refine hL.1.notMem_of_mem_left (mem_image_of_mem _ hC) (e ▸ hbox ▸ ?_)
      rw [mem_cap_iff hi (by simp [abs_le]; constructor <;> linarith)]
      simp
      linarith
    · have e' := hi (hbox.symm.trans e)
      rw [stdTip_fst p v u t] at e'
      have hA := reach_le_abs_progress_sub_half ht1.le
      have hB : |progress t - 1 / 2| ≤ 1 / 2 :=
        abs_le.2 ⟨by linarith [progress_nonneg t], by linarith [progress_le_one t]⟩
      obtain ⟨hY, -, -⟩ := h.of_shellPoint_eq (show |a 1 / 64 - (progress t - 1 / 2)| < 1 by
        refine (abs_sub _ _).trans_lt ?_
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
        linarith [abs_lt.2 a1]) e'
      dsimp only at hY
      rw [← hY, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)] at hA
      linarith [abs_lt.2 a1]
    · have e' := hi (hbox.symm.trans e)
      have hY' : |q.2| ≤ reach := by
        rcases hg with h0 | ⟨-, h0⟩
        · rw [h0, abs_zero]; linarith
        · exact h0
      obtain ⟨hY, ⟨k, hk⟩, -⟩ := h.of_shellPoint_eq (show |a 1 / 64 - q.2| < 1 by
        refine (abs_sub _ _).trans_lt ?_
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
        linarith [abs_lt.2 a1]) e'
      dsimp only at hY hk
      refine hq ⟨⟨-k, ?_⟩, ?_⟩
      · push_cast
        rw [show q.1 - -(k : ℝ) = a 0 / 64 by linarith, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 64)]
        linarith [haB 0]
      · rw [← hY, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
        linarith [abs_lt.2 a1]
  have hsplit : Ioo (-3 : ℝ) 3 = {t ∈ Ioo (-3 : ℝ) 3 | 1 < |t|} ∪ Icc (-1) 1 := by
    ext t
    refine ⟨fun ht => ?_, fun ht => ?_⟩
    · rcases lt_or_ge 1 |t| with h1 | h1
      · exact .inl ⟨ht, h1⟩
      · exact .inr (abs_le.1 h1)
    · rcases ht with ht | ⟨h1, h2⟩
      · exact ht.1
      · exact ⟨by linarith, by linarith⟩
  have hsmooth : ∀ {e : ℤ} {N : FramedLink I M} {S : Set Space}, e = 1 ∨ e = -1 →
      S = {a | (e : ℝ) * a 0 * a 1 = -bend (((e : ℝ) * a 0 + a 1) ^ 2) ∧ a 2 = 0} →
      HoldsArc (cap ι 3) C 3 (fun t => shellFramed I ι (smoothTip c u v e 0 t)) N →
      AgreesWith χ K S N := fun {e N S} he hS hN => by
    refine ⟨hdisj, ?_⟩
    rw [hN.2, hsplit, image_union, hK, union_assoc (C ∪ outer),
      ← image_smoothed_middle hs h c he hS, ← union_assoc]
    congr 1
    · exact congrArg (C ∪ ·) (image_congr fun t ht =>
        shellFramed_smoothTip_outer hs h p e ht.2.le)
    · refine (image_congr fun t ht =>
        shellFramed_smoothTip_middle c u v e (abs_le.2 ht)).trans ?_
      ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨phase t, phase_mem (abs_le.2 ht), rfl⟩
      · rintro ⟨σ, hσ, rfl⟩
        obtain ⟨t, ht, rfl⟩ := exists_phase_eq hσ
        exact ⟨t, abs_le.1 ht, rfl⟩
  refine SkeinModule.mk_kauffmanTriple ⟨χ, K, isPositiveEmbedding_crossChart hs hi ho h c,
    ⟨hdisj, ?_⟩, hsmooth (.inl rfl) (by simp [smoothingModelA]) ha,
    hsmooth (.inr rfl) (by
      simp only [smoothingModelB, Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_inj]
      refine Set.ext fun a => and_congr_left fun _ => ?_
      rw [show (-(a 0) + a 1) ^ 2 = (a 0 - a 1) ^ 2 by ring]) hb⟩
  rw [hx, hL.2, hsplit, image_union, hK, union_assoc (C ∪ outer),
    ← image_crossing_middle hs h c, ← union_assoc (C ∪ outer), ← union_assoc C]
  congr 2
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨progress t - 1 / 2, abs_le.1 (abs_progress_sub_half_le (abs_le.2 ht)),
      (shellFramed_stdTip_middle p v u (abs_le.2 ht)).symm⟩
  · rintro ⟨Y, hY, rfl⟩
    obtain ⟨t, ht, rfl⟩ := exists_progress_eq (abs_le.2 hY)
    exact ⟨t, abs_le.1 ht, shellFramed_stdTip_middle p v u ht⟩

end Canon.Skein.ShellTip
