/-
The chain of the configuration on the standard surface.
-/
import Canon.Bridge.Proofs.Surface.ModelCurves
import Canon.Lemmas.Surface.CrossOnce
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.StandardNecklace
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Surface.CurveChain
import Canon.Surface.Wajnryb.Proofs.Relations.GapTwist
import Canon.Surface.Wajnryb.Proofs.Relations.RoundBand

/-!
# The chain of the standard surface

The rims of the holes and the ovals over the gaps between them, taken in turn, form a chain of
`2 * g` curves.  The circle of the upper sheet round all the holes crosses only the last oval, and
the one round the first two holes only the oval over the gap after them.

## Main definitions

* `Canon.StandardSurface.stdCurve`: the curves of the configuration.

## Main results

* `Canon.StandardSurface.isCurveChain_stdCurve`
* `Canon.StandardSurface.isCurveChain_stdCurve_last`
* `Canon.StandardSurface.crossOnce_stdCurve_zero`, `Canon.StandardSurface.disjoint_stdCurve_zero`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g i j k l : ℕ}

variable (g) in
/-- The curves of the configuration: the circle round the first two holes, then rims and ovals in
turn. -/
def stdCurve : ℕ → Set (Surface g)
  | 0 => roundCircle g 0 2
  | n + 1 => if n % 2 = 0 then rimCircle g (n / 2) else gapOval g (n / 2 + 1)

/-- The odd curves are the rims. -/
theorem stdCurve_odd (g k : ℕ) : stdCurve g (2 * k + 1) = rimCircle g k := by
  simp [stdCurve]

/-- The even curves are the ovals. -/
theorem stdCurve_even (g : ℕ) {k : ℕ} (hk : 0 < k) : stdCurve g (2 * k) = gapOval g k := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, stdCurve, if_neg (by omega)]
  congr 1
  omega

/-- The curve of a label. -/
theorem stdCurve_cases (g : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (∃ k, n = 2 * k + 1 ∧ stdCurve g n = rimCircle g k) ∨
      ∃ k, 0 < k ∧ n = 2 * k ∧ stdCurve g n = gapOval g k := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact .inr ⟨k, by omega, rfl, stdCurve_even g (by omega)⟩
  · exact .inl ⟨k, rfl, stdCurve_odd g k⟩

/-- The core of a band is a simple closed curve. -/
theorem isSimpleClosedCurve_bandCore {e : ℝ × ℝ → Surface g} (he : IsAnnularBand (𝓡 2) e) :
    _root_.Surface.IsSimpleClosedCurve (range fun x : ℝ => e (x, 0)) := by
  obtain ⟨b, hb, hbe⟩ := he.exists_isOpenEmbedding_circle
  refine ⟨fun z => b (z, 0), hb.isEmbedding.comp (isEmbedding_prodMkLeft 0),
    Subset.antisymm (range_subset_iff.2 fun z => ?_) (range_subset_iff.2 fun x => ?_)⟩
  · refine ⟨Complex.arg (z : ℂ) / (2 * π), ?_⟩
    show e _ = _
    rw [← hbe, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
  · exact ⟨_, hbe x 0⟩

/-- A small square of a band is a chart. -/
theorem isOpenEmbedding_bandSquare {e : ℝ × ℝ → Surface g} (he : IsAnnularBand (𝓡 2) e) (s₀ : ℝ) :
    IsOpenEmbedding fun p : ℝ × ℝ =>
      e (s₀ + (_root_.Surface.planeShrink (1 / 4) p).1,
        (_root_.Surface.planeShrink (1 / 4) p).2) := by
  have hs := _root_.Surface.isOpenEmbedding_planeShrink (show (0 : ℝ) < 1 / 4 by norm_num)
  have hball : ∀ p, |(_root_.Surface.planeShrink (1 / 4) p).1| < 1 / 4 := fun p => by
    have := _root_.Surface.planeShrink_mem_ball (show (0 : ℝ) < 1 / 4 by norm_num) p
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at this
    exact this.1
  refine .of_continuous_injective_isOpenMap (he.contMDiff.continuous.comp
    ((continuous_const.add hs.continuous.fst).prodMk hs.continuous.snd))
    (fun p q h => hs.injective ?_) ?_
  · obtain ⟨h2, m, h1⟩ := he.injective_mod _ _ h
    simp only at h1 h2
    have hm : |(m : ℝ)| < 1 := abs_lt.2 (by
      obtain ⟨a1, a2⟩ := abs_lt.1 (hball p)
      obtain ⟨b1, b2⟩ := abs_lt.1 (hball q)
      constructor <;> linarith)
    obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hm)
    exact Prod.ext (by simpa using h1.symm) h2
  · exact he.isLocalDiffeomorph.isOpenMap.comp
      (((Homeomorph.addLeft s₀).prodCongr (Homeomorph.refl ℝ)).isOpenMap.comp hs.isOpenMap)

/-- The middle of a band crosses once a set that contains one of its fibres and misses the others
near it, if it meets the set in one point only. -/
theorem crossOnce_bandCore {e : ℝ × ℝ → Surface g} (he : IsAnnularBand (𝓡 2) e) (s₀ : ℝ)
    {B : Set (Surface g)} (hB : ∀ σ t, |σ| < 1 / 4 → (e (s₀ + σ, t) ∈ B ↔ σ = 0))
    (hAB : (range fun x : ℝ => e (x, 0)) ∩ B ⊆ {e (s₀, 0)}) :
    _root_.Surface.CrossOnce (range fun x : ℝ => e (x, 0)) B := by
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  refine ⟨_, isOpenEmbedding_bandSquare he s₀, ?_, Set.ext fun p => ?_, Set.ext fun p => ?_⟩
  · have h0 : _root_.Surface.planeShrink (1 / 4) ((0, 0) : ℝ × ℝ) = 0 :=
      _root_.Surface.planeShrink_zero _
    simp only [h0, Prod.fst_zero, Prod.snd_zero, add_zero]
    refine Subset.antisymm hAB (singleton_subset_iff.2 ⟨⟨s₀, rfl⟩, ?_⟩)
    simpa using (hB 0 0 (by norm_num)).2 rfl
  · simp only [mem_preimage, mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx⟩
      exact (_root_.Surface.planeShrink_snd_eq_zero h4 p).1 (he.injective_mod _ _ hx).1.symm
    · intro hp
      exact ⟨_, by rw [(_root_.Surface.planeShrink_snd_eq_zero h4 p).2 hp]⟩
  · have := _root_.Surface.planeShrink_mem_ball h4 p
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at this
    exact (hB _ _ this.1).trans (_root_.Surface.planeShrink_fst_eq_zero h4 p)

/-- The sine of a turn near a start of a half is zero at that start only. -/
theorem sin_turn_eq_zero_iff {s₀ σ : ℝ} (hs₀ : s₀ = 0 ∨ s₀ = 1 / 2) (hσ : |σ| < 1 / 4) :
    Real.sin (2 * π * (s₀ + σ)) = 0 ↔ σ = 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hσ
  have hπ := Real.pi_pos
  have key : Real.sin (2 * π * σ) = 0 ↔ σ = 0 := by
    rw [Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith) (by nlinarith)]
    simp [hπ.ne']
  rcases hs₀ with rfl | rfl
  · rwa [zero_add]
  · rw [show 2 * π * (1 / 2 + σ) = 2 * π * σ + π by ring, Real.sin_add_pi, neg_eq_zero, key]

/-- A rim is a simple closed curve. -/
theorem isSimpleClosedCurve_rimCircle (g k : ℕ) :
    _root_.Surface.IsSimpleClosedCurve (rimCircle g k) := by
  obtain ⟨e, he, hr, hs⟩ := exists_equatorBand (g := g) (holeAt g k)
  convert isSimpleClosedCurve_bandCore he using 1
  refine Subset.antisymm (fun p hp => ?_) (range_subset_iff.2 fun x => ?_)
  · obtain ⟨⟨x, t⟩, rfl⟩ : p ∈ range e := by
      rw [hr]
      exact ⟨by rw [hp.2]; norm_num, by simpa [hp.1] using collarWidth_pos⟩
    have ht : t = 0 := sign_eq_zero_iff.1 (by rw [← (hs x t).1, hp.1, sign_zero])
    exact ⟨x, by simp [ht]⟩
  · have hz : incl (e (x, 0)) 2 = 0 := sign_eq_zero_iff.1 (by rw [(hs x 0).1, sign_zero])
    exact ⟨hz, factor_eq_zero_of_mem_collar (hr ▸ mem_range_self _) hz⟩

/-- An oval is a simple closed curve. -/
theorem isSimpleClosedCurve_gapOval (hk : k ≤ g) (hk0 : 0 < k) :
    _root_.Surface.IsSimpleClosedCurve (gapOval g k) := by
  obtain ⟨e, he, -, hcore, -⟩ := exists_gapBand hk hk0
  exact (show (range fun x : ℝ => e (x, 0)) = gapOval g k from hcore) ▸
    isSimpleClosedCurve_bandCore he

/-- A round circle is a simple closed curve. -/
theorem isSimpleClosedCurve_roundCircle (h : i < j) (hj : j ≤ g) :
    _root_.Surface.IsSimpleClosedCurve (roundCircle g i j) :=
  isSimpleClosedCurve_bandCore (isAnnularBand_holesBand h hj)

/-- Where a rim meets an oval. -/
theorem rim_mem_gap (hk : k ≤ g) (hk0 : 0 < k) (hl : l < g) {p : Surface g}
    (hp : p ∈ gap g k) (hy : incl p 1 = 0) (hr : p ∈ rimCircle g l) :
    (l = k ∧ incl p 0 = 3 * (k : ℝ) + 2) ∨ (l + 1 = k ∧ incl p 0 = 3 * (k : ℝ) + 1) := by
  have hL : holeAt g l = some ⟨l, hl⟩ := dif_pos hl
  rcases axisPoint_cases hk hp hy hr.2 with ⟨e, -, -⟩ | ⟨e, -, -⟩ | ⟨a, e, h1, hx⟩ |
      ⟨a, e, h1, hx⟩ <;> rw [hL] at e <;> simp at e
  · subst e
    exact .inl ⟨h1, hx⟩
  · subst e
    exact .inr ⟨h1, hx⟩

/-- A rim crosses once the oval of each of its two gaps. -/
theorem crossOnce_gapOval_rimCircle (hk : k ≤ g) (hk0 : 0 < k) (hl : l < g)
    (h : l = k ∨ l + 1 = k) :
    _root_.Surface.CrossOnce (gapOval g k) (rimCircle g l) := by
  obtain ⟨e, he, hsub, hcore, hs, -⟩ := exists_gapBand hk hk0
  set s₀ : ℝ := if l = k then 1 / 2 else 0 with hs₀
  have hs₀' : s₀ = 0 ∨ s₀ = 1 / 2 := by
    rw [hs₀]; split_ifs <;> simp
  have hsin : Real.sin (2 * π * s₀) = 0 := by
    rcases hs₀' with e | e <;> rw [e]
    · simp
    · rw [show 2 * π * (1 / 2 : ℝ) = π by ring, Real.sin_pi]
  have hz : ∀ t, incl (e (s₀, t)) 2 = 0 := fun t =>
    sign_eq_zero_iff.1 (by rw [(hs s₀ t).2.1, hsin, sign_zero])
  -- the fibre through the vertex lies on the rim
  have h0 : factor g (holeAt g l) (incl (e (s₀, 0))) = 0 := by
    obtain ⟨hp, hy⟩ : e (s₀, 0) ∈ gap g k ∩ {p | incl p 1 = 0} :=
      hcore ▸ mem_range_self (f := fun u : ℝ => e (u, 0)) s₀
    obtain ⟨L, hL⟩ := (height_eq_zero_iff _).1 (hz 0)
    have hc := (hs s₀ 0).2.2
    suffices L = holeAt g l from this ▸ hL
    have hlG : holeAt g l = some ⟨l, hl⟩ := dif_pos hl
    rw [hlG]
    rcases axisPoint_cases hk hp hy hL with ⟨-, h1, -⟩ | ⟨-, h1, hx⟩ | ⟨a, e1, h1, hx⟩ |
        ⟨a, e1, h1, hx⟩
    · omega
    · exfalso
      rcases h with rfl | h
      · omega
      · rw [hs₀, if_neg (by omega), mul_zero, Real.cos_zero, sign_one, sign_eq_one_iff,
          gapCentre] at hc
        rw [hs₀, if_neg (by omega)] at hx
        linarith
    · rcases h with h | h
      · rw [e1]
        congr 1
        exact Fin.ext (by simpa using h1.trans h.symm)
      · exfalso
        rw [hs₀, if_neg (by omega), mul_zero, Real.cos_zero, sign_one, sign_eq_one_iff,
          gapCentre] at hc
        rw [hs₀, if_neg (by omega)] at hx
        linarith
    · rcases h with h | h
      · exfalso
        rw [hs₀, if_pos h, show 2 * π * (1 / 2 : ℝ) = π by ring, Real.cos_pi,
          sign_neg (by norm_num : (-1 : ℝ) < 0), sign_eq_neg_one_iff, gapCentre] at hc
        rw [hs₀, if_pos h] at hx
        linarith
      · rw [e1]
        congr 1
        exact Fin.ext (show (a : ℕ) = l by omega)
  have hT : ∀ t, factor g (holeAt g l) (incl (e (s₀, t))) = 0 := by
    set F : ℝ → ℝ := fun t => factor g (holeAt g l) (incl (e (s₀, t)))
    have hF : Continuous F := (contDiff_factor g _).continuous.comp
      (isEmbedding_incl.continuous.comp (he.contMDiff.continuous.comp (.prodMk_right s₀)))
    have hdich : ∀ t, F t = 0 ∨ 1 / 2 ≤ F t := fun t => by
      obtain ⟨L, hL⟩ := (height_eq_zero_iff _).1 (hz t)
      rcases eq_or_ne (holeAt g l) L with hLl | hLl
      · exact .inl (show factor g (holeAt g l) (incl (e (s₀, t))) = 0 by rwa [‹holeAt g l = L›])
      · exact .inr (half_le_factor (k := L) (by rw [hL]; norm_num) (Ne.symm ‹_›))
    have heq : {t | F t = 0} = {t | F t < 1 / 2} := Set.ext fun t =>
      ⟨fun ht => by rw [mem_ofPred_eq, show F t = 0 from ht]; norm_num,
        fun ht => (hdich t).resolve_right (not_le.2 ht)⟩
    have hclopen : IsClopen {t | F t = 0} :=
      ⟨isClosed_eq hF continuous_const, heq ▸ isOpen_lt hF continuous_const⟩
    intro t
    exact eq_univ_iff_forall.1 (hclopen.eq_univ ⟨0, h0⟩) t
  rw [show gapOval g k = range fun x : ℝ => e (x, 0) from hcore.symm]
  refine crossOnce_bandCore he s₀ (fun σ t hσ => ⟨fun hmem => ?_, ?_⟩) ?_
  · exact (sin_turn_eq_zero_iff hs₀' hσ).1
      (sign_eq_zero_iff.1 (by rw [← (hs (s₀ + σ) t).2.1, hmem.1, sign_zero]))
  · rintro rfl
    rw [add_zero]
    exact ⟨hz t, hT t⟩
  · rintro _ ⟨⟨x, rfl⟩, hr⟩
    refine mem_singleton_iff.2 ?_
    obtain ⟨hp, hy⟩ : e (x, 0) ∈ gap g k ∩ {p | incl p 1 = 0} :=
      hcore ▸ mem_range_self (f := fun u : ℝ => e (u, 0)) x
    obtain ⟨hp', hy'⟩ : e (s₀, 0) ∈ gap g k ∩ {p | incl p 1 = 0} :=
      hcore ▸ mem_range_self (f := fun u : ℝ => e (u, 0)) s₀
    refine eq_of_axis hy hr.1 hy' (hz 0) ?_
    rcases rim_mem_gap hk hk0 hl hp hy hr with ⟨a, b⟩ | ⟨a, b⟩ <;>
      rcases rim_mem_gap hk hk0 hl hp' hy' ⟨hz 0, hT 0⟩ with ⟨a', b'⟩ | ⟨a', b'⟩
    · rw [b, b']
    · omega
    · omega
    · rw [b, b']

/-- A rim misses the ovals of the other gaps. -/
theorem disjoint_gapOval_rimCircle (hk : k ≤ g) (hk0 : 0 < k) (hl : l < g) (h : l ≠ k)
    (h' : l + 1 ≠ k) : Disjoint (gapOval g k) (rimCircle g l) :=
  disjoint_left.2 fun _ hp hr => by
    rcases rim_mem_gap hk hk0 hl hp.1 hp.2 hr with ⟨a, -⟩ | ⟨a, -⟩
    exacts [h a, h' a]

/-- Different ovals are disjoint. -/
theorem disjoint_gapOval (hk : k ≤ g) (hl : l ≤ g) (h : k ≠ l) :
    Disjoint (gapOval g k) (gapOval g l) :=
  disjoint_left.2 fun _ hp hp' => h (gap_unique hk hl hp.1 hp'.1)

/-- Different rims are disjoint. -/
theorem disjoint_rimCircle (hk : k < g) (hl : l < g) (h : k ≠ l) :
    Disjoint (rimCircle g k) (rimCircle g l) :=
  disjoint_left.2 fun p hp hp' => by
    have hne : holeAt g k ≠ holeAt g l := by simpa [holeAt, hk, hl] using h
    linarith [half_le_factor (k := holeAt g k) (l := holeAt g l) (q := incl p) (by rw [hp.2]; norm_num)
      hne, hp'.2]

/-- The height on a round circle is positive. -/
theorem roundCircle_height_pos (h : i < j) (hj : j ≤ g) {p : Surface g}
    (hp : p ∈ roundCircle g i j) : 0 < incl p 2 := by
  obtain ⟨x, rfl⟩ := hp
  simp [incl_holesBand h hj, profile_roundPlane_pos h hj]

/-- A round circle meets no rim. -/
theorem disjoint_roundCircle_rimCircle (h : i < j) (hj : j ≤ g) :
    Disjoint (roundCircle g i j) (rimCircle g l) :=
  disjoint_left.2 fun _ hp hr => (roundCircle_height_pos h hj hp).ne' hr.1

/-- Where a round circle meets the axis. -/
theorem holesBand_axis (h : i < j) (hj : j ≤ g) {x : ℝ}
    (hy : incl (holesBand g i j (x, 0)) 1 = 0) :
    (Real.cos (2 * π * x) = 1 ∧ holesBand g i j (x, 0) ∈ gap g j) ∨
      (Real.cos (2 * π * x) = -1 ∧ holesBand g i j (x, 0) ∈ gap g i) := by
  have hr := (roundRadius_mem h (0 : ℝ)).1
  rw [roundRadius_zero] at hr
  have hs : Real.sin (2 * π * x) = 0 := by
    simpa [incl_holesBand h hj, roundPlane, roundRadius_zero, hr.ne'] using hy
  have hc : Real.cos (2 * π * x) = 1 ∨ Real.cos (2 * π * x) = -1 := by
    rw [← sq_eq_one_iff]
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * x)]
  have hx : incl (holesBand g i j (x, 0)) 0 =
      centreBetween i j + middleRadius i j * Real.cos (2 * π * x) := by
    simp [incl_holesBand h hj, roundPlane, roundRadius_zero]
  have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  simp only [middleRadius, innerRadius, outerRadius, centreBetween] at hx
  rcases hc with hc | hc <;> rw [hc] at hx
  · refine .inl ⟨hc, mem_gap hj (by rw [hy]; norm_num) (fun _ => by linarith) fun _ => ?_⟩
    linarith
  · refine .inr ⟨hc, mem_gap (h.le.trans hj) (by rw [hy]; norm_num) (fun _ => by linarith)
      fun _ => ?_⟩
    linarith

/-- A round circle misses the ovals of the gaps off its two ends. -/
theorem disjoint_roundCircle_gapOval (h : i < j) (hj : j ≤ g) (hk : k ≤ g) (hi : k ≠ i)
    (hkj : k ≠ j) : Disjoint (roundCircle g i j) (gapOval g k) :=
  disjoint_left.2 fun _ ⟨x, hx⟩ hp => by
    subst hx
    rcases holesBand_axis h hj hp.2 with ⟨-, hg⟩ | ⟨-, hg⟩
    · exact hkj (gap_unique hk hj hp.1 hg)
    · exact hi (gap_unique hk (h.le.trans hj) hp.1 hg)

/-- A round circle crosses once the oval at its right end. -/
theorem crossOnce_roundCircle_gapOval (h : i < j) (hj : j ≤ g) :
    _root_.Surface.CrossOnce (roundCircle g i j) (gapOval g j) := by
  refine crossOnce_bandCore (isAnnularBand_holesBand h hj) 0 (fun σ t hσ => ?_) ?_
  · have hr := (roundRadius_mem h t).1
    constructor
    · rintro ⟨-, hy⟩
      refine (sin_turn_eq_zero_iff (s₀ := 0) (.inl rfl) hσ).1 ?_
      simpa [incl_holesBand h hj, roundPlane, hr.ne'] using hy
    · rintro rfl
      obtain ⟨-, h1, h2⟩ := roundRadius_mem h t
      have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      have hx : incl (holesBand g i j (0 + 0, t)) 0 = centreBetween i j + roundRadius i j t := by
        simp [incl_holesBand h hj, roundPlane]
      have hy : incl (holesBand g i j (0 + 0, t)) 1 = 0 := by
        simp [incl_holesBand h hj, roundPlane]
      simp only [middleRadius, innerRadius, outerRadius] at h1 h2
      simp only [centreBetween] at hx h1 h2
      have e1 : 3 * (j : ℝ) < incl (holesBand g i j (0 + 0, t)) 0 := by rw [hx]; linarith
      have e2 : incl (holesBand g i j (0 + 0, t)) 0 < 3 * (j : ℝ) + 3 := by rw [hx]; linarith
      exact ⟨mem_gap hj (by rw [hy]; norm_num) (fun _ => e1.le) fun _ => e2.le, hy⟩
  · rintro _ ⟨⟨x, rfl⟩, hp⟩
    refine mem_singleton_iff.2 ?_
    rcases holesBand_axis h hj hp.2 with ⟨hc, -⟩ | ⟨-, hg⟩
    · have hs : Real.sin (2 * π * x) = 0 := by
        nlinarith [Real.sin_sq_add_cos_sq (2 * π * x), sq_nonneg (Real.sin (2 * π * x))]
      simp [holesBand, roundPlane, hc, hs]
    · exact absurd (gap_unique hj (h.le.trans hj) hp.1 hg) h.ne'

/-- Each curve of the configuration is a simple closed curve. -/
theorem isSimpleClosedCurve_stdCurve (hg : 2 ≤ g) {n : ℕ} (hn : n ≤ 2 * g) :
    _root_.Surface.IsSimpleClosedCurve (stdCurve g n) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exact isSimpleClosedCurve_roundCircle (by norm_num) hg
  rcases stdCurve_cases g h with ⟨k, rfl, e⟩ | ⟨k, hk, rfl, e⟩ <;> rw [e]
  · exact isSimpleClosedCurve_rimCircle g k
  · exact isSimpleClosedCurve_gapOval (by omega) hk

/-- **The chain.** -/
theorem isCurveChain_stdCurve (hg : 2 ≤ g) :
    _root_.Surface.IsCurveChain fun i : Fin (2 * g) => stdCurve g (i + 1) where
  isSimpleClosedCurve i := isSimpleClosedCurve_stdCurve hg (by omega)
  crossOnce i j h := by
    have := j.2
    rcases stdCurve_cases g (Nat.succ_pos (i : ℕ)) with ⟨k, hk, e⟩ | ⟨k, hk0, hk, e⟩
    · have hj : stdCurve g ((j : ℕ) + 1) = gapOval g (k + 1) := by
        rw [show (j : ℕ) + 1 = 2 * (k + 1) by omega, stdCurve_even g (by omega)]
      show _root_.Surface.CrossOnce (stdCurve g ((i : ℕ) + 1)) (stdCurve g ((j : ℕ) + 1))
      rw [show (i : ℕ) + 1 = (i : ℕ).succ from rfl, e, hj]
      exact (crossOnce_gapOval_rimCircle (by omega) (by omega) (by omega) (.inr rfl)).symm
    · have hj : stdCurve g ((j : ℕ) + 1) = rimCircle g k := by
        rw [show (j : ℕ) + 1 = 2 * k + 1 by omega, stdCurve_odd]
      show _root_.Surface.CrossOnce (stdCurve g ((i : ℕ) + 1)) (stdCurve g ((j : ℕ) + 1))
      rw [show (i : ℕ) + 1 = (i : ℕ).succ from rfl, e, hj]
      exact crossOnce_gapOval_rimCircle (by omega) hk0 (by omega) (.inl rfl)
  disjoint i j h := by
    have := j.2
    rcases stdCurve_cases g (Nat.succ_pos (i : ℕ)) with ⟨k, hk, e⟩ | ⟨k, hk0, hk, e⟩ <;>
      rcases stdCurve_cases g (Nat.succ_pos (j : ℕ)) with ⟨l, hl, e'⟩ | ⟨l, hl0, hl, e'⟩ <;>
      (show Disjoint (stdCurve g (i : ℕ).succ) (stdCurve g (j : ℕ).succ); rw [e, e'])
    · exact disjoint_rimCircle (by omega) (by omega) (by omega)
    · exact (disjoint_gapOval_rimCircle (by omega) hl0 (by omega) (by omega) (by omega)).symm
    · exact disjoint_gapOval_rimCircle (by omega) hk0 (by omega) (by omega) (by omega)
    · exact disjoint_gapOval (by omega) (by omega) (by omega)

/-- The circle round all holes closes the chain to one of `2 * g + 1` curves. -/
theorem isCurveChain_stdCurve_last (hg : 2 ≤ g) :
    _root_.Surface.IsCurveChain
      (Fin.snoc (fun i : Fin (2 * g) => stdCurve g (i + 1)) (roundCircle g 0 g)) where
  isSimpleClosedCurve i := by
    induction i using Fin.lastCases with
    | last => simpa using isSimpleClosedCurve_roundCircle (by omega) le_rfl
    | cast i => simpa using (isCurveChain_stdCurve hg).isSimpleClosedCurve i
  crossOnce i j h := by
    induction i using Fin.lastCases with
    | last => have := j.2; simp at h; omega
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        simp at h
        rw [show (i : ℕ) + 1 = 2 * g by omega, stdCurve_even g (by omega)]
        exact (crossOnce_roundCircle_gapOval (by omega) le_rfl).symm
      | cast j => simpa using (isCurveChain_stdCurve hg).crossOnce i j (by simpa using h)
  disjoint i j h := by
    induction i using Fin.lastCases with
    | last => have := j.2; simp at h; omega
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        simp at h
        rcases stdCurve_cases g (Nat.succ_pos (i : ℕ)) with ⟨k, hk, e⟩ | ⟨k, hk0, hk, e⟩ <;>
          (rw [show (i : ℕ) + 1 = (i : ℕ).succ from rfl, e])
        · exact (disjoint_roundCircle_rimCircle (by omega) le_rfl).symm
        · exact (disjoint_roundCircle_gapOval (by omega) le_rfl (by omega) (by omega)
            (by omega)).symm
      | cast j => simpa using (isCurveChain_stdCurve hg).disjoint i j (by simpa using h)

/-- The circle round the first two holes crosses the fourth curve once. -/
theorem crossOnce_stdCurve_zero (hg : 2 ≤ g) :
    _root_.Surface.CrossOnce (stdCurve g 0) (stdCurve g 4) := by
  rw [show 4 = 2 * 2 from rfl, stdCurve_even g (by norm_num)]
  exact crossOnce_roundCircle_gapOval (by norm_num) hg

/-- The circle round the first two holes misses the other curves of the chain. -/
theorem disjoint_stdCurve_zero (hg : 2 ≤ g) {n : ℕ} (hn : 1 ≤ n) (h4 : n ≠ 4)
    (hn' : n ≤ 2 * g) : Disjoint (stdCurve g 0) (stdCurve g n) := by
  rcases stdCurve_cases g hn with ⟨k, rfl, e⟩ | ⟨k, hk, rfl, e⟩ <;> rw [e]
  · exact disjoint_roundCircle_rimCircle (by norm_num) hg
  · exact disjoint_roundCircle_gapOval (by norm_num) hg (by omega) (by omega) (by omega)

end Canon.StandardSurface

end
