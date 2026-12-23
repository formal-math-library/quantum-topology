/-
Tests and examples for the linear dilatation.
-/
import Canon.Topology.MetricSpace.LinearDilatation
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for linear dilatation and quasiconformality
-/

noncomputable section

namespace Quasiconformal.Sanity

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- What holds for every positive radius holds for arbitrarily small ones. -/
theorem frequently_pos {P : ℝ → Prop} (h : ∀ s, 0 < s → P s) : ∃ᶠ s in 𝓝[>] (0 : ℝ), P s :=
  Eventually.frequently (eventually_mem_nhdsWithin.mono h)

/-- Bounding the quotient for all small radii bounds the dilatation. -/
theorem linearDilatation_le {f : X → Y} {p : X} {C : ℝ≥0∞}
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (⨆ (q : X) (_ : edist p q = ENNReal.ofReal s), edist (f p) (f q)) /
        (⨅ (q : X) (_ : edist p q = ENNReal.ofReal s), edist (f p) (f q)) ≤ C) :
    linearDilatation f p ≤ C :=
  limsup_le_of_le (h := h)

/-- Two points on arbitrarily small spheres whose image distances have quotient at least `C`
force the dilatation up to `C`. -/
theorem le_linearDilatation {f : X → Y} {p : X} {C : ℝ≥0∞}
    (h : ∃ᶠ s in 𝓝[>] (0 : ℝ), ∃ q q' : X, dist p q = s ∧ dist p q' = s ∧
      C ≤ edist (f p) (f q) / edist (f p) (f q')) :
    C ≤ linearDilatation f p := by
  refine le_limsup_of_frequently_le (h.mono ?_)
  rintro s ⟨q, q', hq, hq', hC⟩
  refine hC.trans (ENNReal.div_le_div ?_ ?_)
  · exact le_iSup₂_of_le q (by rw [edist_dist, hq]) le_rfl
  · exact iInf₂_le_of_le q' (by rw [edist_dist, hq']) le_rfl

/-- A similarity with a positive factor has dilatation at most `1`. -/
theorem linearDilatation_le_one_of_dist_eq {f : X → Y} {c : ℝ} (hc : 0 < c)
    (hf : ∀ a b, dist (f a) (f b) = c * dist a b) (p : X) : linearDilatation f p ≤ 1 := by
  refine linearDilatation_le (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) => ?_)
  have he : ∀ q, edist p q = ENNReal.ofReal s → edist (f p) (f q) = ENNReal.ofReal (c * s) :=
    fun q hq => by
      rw [edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg hs.le] at hq
      rw [edist_dist, hf, hq]
  refine le_trans (ENNReal.div_le_div (iSup₂_le fun q hq => (he q hq).le)
    (le_iInf₂ fun q hq => (he q hq).ge)) ?_
  rw [ENNReal.div_self (by simpa using mul_pos hc hs) ENNReal.ofReal_ne_top]

/-- A surjection that distorts all distances by factors between `a` and `b` has dilatation at
most `b / a`, so bilipschitz homeomorphisms are quasiconformal. -/
theorem isQuasiconformal_of_bilipschitz {f : X → Y} {a b : ℝ} (ha : 0 < a)
    (hsurj : Function.Surjective f)
    (hf : ∀ p q, a * dist p q ≤ dist (f p) (f q) ∧ dist (f p) (f q) ≤ b * dist p q) :
    IsQuasiconformal f := by
  have hlip : LipschitzWith b.toNNReal f := LipschitzWith.of_dist_le_mul fun p q =>
    (hf p q).2.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal b) dist_nonneg)
  have hanti : AntilipschitzWith a⁻¹.toNNReal f := AntilipschitzWith.of_le_mul_dist fun p q => by
    rw [Real.coe_toNNReal _ (inv_nonneg.2 ha.le), ← div_eq_inv_mul, le_div_iff₀' ha]
    exact (hf p q).1
  refine ⟨isHomeomorph_iff_isEmbedding_surjective.2
    ⟨(hanti.isUniformEmbedding hlip.uniformContinuous).isEmbedding, hsurj⟩, b / a, fun p =>
    linearDilatation_le (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) => ?_)⟩
  have he : ∀ q, edist p q = ENNReal.ofReal s → edist (f p) (f q) ≤ ENNReal.ofReal (b * s) ∧
      ENNReal.ofReal (a * s) ≤ edist (f p) (f q) := fun q hq => by
    rw [edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg hs.le] at hq
    rw [edist_dist]
    exact ⟨ENNReal.ofReal_le_ofReal (hq ▸ (hf p q).2),
      ENNReal.ofReal_le_ofReal (hq ▸ (hf p q).1)⟩
  refine le_trans (ENNReal.div_le_div (iSup₂_le fun q hq => (he q hq).1)
    (le_iInf₂ fun q hq => (he q hq).2)) ?_
  rw [← ENNReal.ofReal_div_of_pos (mul_pos ha hs), mul_div_mul_right b a hs.ne']

/-- Similarities are quasiconformal. -/
theorem isQuasiconformal_of_dist_eq {f : X → Y} {c : ℝ} (hc : 0 < c) (hsurj : Function.Surjective f)
    (hf : ∀ a b, dist (f a) (f b) = c * dist a b) : IsQuasiconformal f :=
  isQuasiconformal_of_bilipschitz hc hsurj fun a b => ⟨(hf a b).ge, (hf a b).le⟩

/-- The identity is quasiconformal. -/
theorem isQuasiconformal_id : IsQuasiconformal (id : X → X) :=
  isQuasiconformal_of_dist_eq one_pos Function.surjective_id fun _ _ => by simp

/-- A constant map of the line is not quasiconformal, although every quotient `0 / 0` counts as
zero: a quasiconformal map is a homeomorphism. -/
theorem not_isQuasiconformal_const : ¬ IsQuasiconformal (fun _ : ℝ => (0 : ℝ)) :=
  fun h => one_ne_zero (h.1.injective (rfl : (fun _ : ℝ => (0 : ℝ)) 1 = (fun _ : ℝ => (0 : ℝ)) 0))

/-- At a point with points at every small distance, an injective map has dilatation at least
`1`. -/
theorem one_le_linearDilatation {f : X → Y} (hf : Function.Injective f) {p : X}
    (hp : ∃ᶠ s in 𝓝[>] (0 : ℝ), ∃ q, dist p q = s) : 1 ≤ linearDilatation f p := by
  refine le_linearDilatation ((hp.and_eventually eventually_mem_nhdsWithin).mono ?_)
  rintro s ⟨⟨q, hq⟩, hs⟩
  refine ⟨q, q, hq, hq, ?_⟩
  have hne : p ≠ q := fun h => by
    subst h
    rw [dist_self] at hq
    exact absurd hs (by simp [← hq])
  rw [ENNReal.div_self (by simp [hf.eq_iff, hne]) (edist_ne_top _ _)]

/-- The identity of the line has dilatation `1` at every point. -/
theorem linearDilatation_id (p : ℝ) : linearDilatation (id : ℝ → ℝ) p = 1 := by
  refine le_antisymm (linearDilatation_le_one_of_dist_eq one_pos (by simp) p)
    (one_le_linearDilatation Function.injective_id ?_)
  refine frequently_pos fun s hs => ?_
  exact ⟨p + s, by simp [abs_of_pos hs]⟩

/-- The sphere of radius `s` about `p` in the line. -/
theorem eq_add_or_eq_sub {p q s : ℝ} (hs : 0 ≤ s) (h : edist p q = ENNReal.ofReal s) :
    q = p + s ∨ q = p - s := by
  rw [edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg hs, Real.dist_eq] at h
  rcases (abs_eq hs).1 h with h | h <;> [right; left] <;> linarith

/-- Stretching one axis of the plane with its maximum norm by `2` has dilatation `2`. -/
theorem linearDilatation_stretch (p : ℝ × ℝ) :
    linearDilatation (fun x : ℝ × ℝ => (x.1, 2 * x.2)) p = 2 := by
  refine le_antisymm (linearDilatation_le (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) => ?_))
    (le_linearDilatation (frequently_pos fun s hs => ?_))
  · have he : ∀ q : ℝ × ℝ, edist p q = ENNReal.ofReal s →
        edist ((p.1, 2 * p.2) : ℝ × ℝ) (q.1, 2 * q.2) ≤ ENNReal.ofReal (2 * s) ∧
          ENNReal.ofReal s ≤ edist ((p.1, 2 * p.2) : ℝ × ℝ) (q.1, 2 * q.2) := fun q hq => by
      rw [edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg hs.le, Prod.dist_eq,
        Real.dist_eq, Real.dist_eq] at hq
      have h2 : |2 * p.2 - 2 * q.2| = 2 * |p.2 - q.2| := by
        rw [← mul_sub, abs_mul, abs_two]
      have := abs_nonneg (p.2 - q.2)
      simp only [edist_dist, Prod.dist_eq, Real.dist_eq, h2]
      constructor <;> apply ENNReal.ofReal_le_ofReal
      · exact max_le (by linarith [le_max_left |p.1 - q.1| |p.2 - q.2|])
          (by linarith [le_max_right |p.1 - q.1| |p.2 - q.2|])
      · rw [← hq]; exact max_le_max le_rfl (by linarith)
    refine le_trans (ENNReal.div_le_div (iSup₂_le fun q hq => (he q hq).1)
      (le_iInf₂ fun q hq => (he q hq).2)) ?_
    rw [← ENNReal.ofReal_div_of_pos hs, mul_div_assoc, div_self hs.ne', mul_one]
    simp
  · refine ⟨(p.1, p.2 + s), (p.1 + s, p.2), by simp [Prod.dist_eq, abs_of_pos hs, hs.le],
      by simp [Prod.dist_eq, abs_of_pos hs, hs.le], ?_⟩
    have h1 : dist ((p.1, 2 * p.2) : ℝ × ℝ) (p.1, 2 * (p.2 + s)) = 2 * s := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
        show 2 * p.2 - 2 * (p.2 + s) = -(2 * s) by ring, abs_neg, abs_of_pos (by linarith)]
      exact max_eq_right (by linarith)
    have h2 : dist ((p.1, 2 * p.2) : ℝ × ℝ) (p.1 + s, 2 * p.2) = s := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
        show p.1 - (p.1 + s) = -s by ring, abs_neg, abs_of_pos hs]
      exact max_eq_left hs.le
    simp only [edist_dist, h1, h2]
    rw [← ENNReal.ofReal_div_of_pos hs, mul_div_assoc, div_self hs.ne', mul_one]
    simp

/-- The map of the line that is `x ↦ x` on the left of `0` and `x ↦ c x` on the right. -/
def bend (c x : ℝ) : ℝ :=
  if x ≤ 0 then x else c * x

/-- A bend of the line has dilatation `c` at its corner, for `c ≥ 1`. -/
theorem linearDilatation_bend_zero {c : ℝ} (hc : 1 ≤ c) :
    linearDilatation (bend c) 0 = ENNReal.ofReal c := by
  have hl : ∀ s : ℝ, 0 < s → edist (bend c 0) (bend c (-s)) = ENNReal.ofReal s := fun s hs => by
    simp [bend, edist_dist, hs.le, abs_of_pos hs]
  have hr : ∀ s : ℝ, 0 < s → edist (bend c 0) (bend c s) = ENNReal.ofReal (c * s) := fun s hs => by
    rw [edist_dist, Real.dist_eq]
    simp [bend, not_le.2 hs, abs_of_pos hs, abs_of_pos (by linarith : (0 : ℝ) < c)]
  refine le_antisymm (linearDilatation_le (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) => ?_))
    (le_linearDilatation (frequently_pos fun s hs => ?_))
  · have he : ∀ q, edist (0 : ℝ) q = ENNReal.ofReal s →
        edist (bend c 0) (bend c q) ≤ ENNReal.ofReal (c * s) ∧
          ENNReal.ofReal s ≤ edist (bend c 0) (bend c q) := fun q hq => by
      have hcs : ENNReal.ofReal s ≤ ENNReal.ofReal (c * s) :=
        ENNReal.ofReal_le_ofReal (by nlinarith)
      rcases eq_add_or_eq_sub hs.le hq with rfl | rfl
      · rw [zero_add, hr s hs]; exact ⟨le_rfl, hcs⟩
      · rw [zero_sub, hl s hs]; exact ⟨hcs, le_rfl⟩
    refine le_trans (ENNReal.div_le_div (iSup₂_le fun q hq => (he q hq).1)
      (le_iInf₂ fun q hq => (he q hq).2)) ?_
    rw [← ENNReal.ofReal_div_of_pos hs, mul_div_assoc, div_self hs.ne', mul_one]
  · refine ⟨s, -s, by simp [abs_of_pos hs], by simp [abs_of_pos hs], ?_⟩
    rw [hl s hs, hr s hs, ← ENNReal.ofReal_div_of_pos hs, mul_div_assoc, div_self hs.ne', mul_one]

/-- A bend with a positive factor is a homeomorphism of the line. -/
theorem isHomeomorph_bend {c : ℝ} (hc : 0 < c) : IsHomeomorph (bend c) := by
  have hm : StrictMono (bend c) := fun a b hab => by
    unfold bend
    split_ifs with ha hb hb <;> nlinarith
  have hs : Function.Surjective (bend c) := fun y => by
    rcases le_or_gt y 0 with h | h
    · exact ⟨y, by simp [bend, h]⟩
    · exact ⟨y / c, by
        rw [bend, if_neg (not_le.2 (div_pos h hc))]
        field_simp⟩
  exact (hm.orderIsoOfSurjective _ hs).toHomeomorph.isHomeomorph

/-- Away from its corner a bend has dilatation at most `1`. -/
theorem linearDilatation_bend_le_one {c : ℝ} (hc : 0 < c) {p : ℝ} (hp : p ≠ 0) :
    linearDilatation (bend c) p ≤ 1 := by
  have key : ∀ k : ℝ, 0 < k → (∀ᶠ x in 𝓝 p, bend c x = k * x) →
      linearDilatation (bend c) p ≤ 1 := fun k hk he => by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 he
    refine linearDilatation_le ?_
    filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε)] with s
      (hs : 0 < s) (hsε : s < ε)
    have h' : ∀ q, edist p q = ENNReal.ofReal s →
        edist (bend c p) (bend c q) = ENNReal.ofReal (k * s) := fun q hq => by
      rw [edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg hs.le] at hq
      rw [h (show dist p p < ε by simpa using hε), h (show dist q p < ε by rwa [dist_comm, hq]),
        edist_dist, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hk, ← Real.dist_eq, hq]
    refine le_trans (ENNReal.div_le_div (iSup₂_le fun q hq => (h' q hq).le)
      (le_iInf₂ fun q hq => (h' q hq).ge)) ?_
    rw [ENNReal.div_self (by simpa using mul_pos hk hs) ENNReal.ofReal_ne_top]
  rcases lt_or_gt_of_ne hp with h | h
  · exact key 1 one_pos ((eventually_le_nhds h).mono fun x hx => by simp [bend, hx])
  · exact key c hc ((eventually_gt_nhds h).mono fun x hx => by simp [bend, not_le.2 hx])

/-- A bend is `1`-quasiconformal for Lebesgue measure, though its dilatation at the corner is
`3`: the bound is imposed almost everywhere only. -/
theorem isQuasiconformalWith_bend_one :
    IsQuasiconformalWith (bend 3) 1 volume ∧ ¬ linearDilatation (bend 3) 0 ≤ 1 := by
  have h0 := linearDilatation_bend_zero (c := 3) (by norm_num)
  refine ⟨⟨⟨isHomeomorph_bend (by norm_num), 3, fun p => ?_⟩, ?_⟩, by rw [h0]; norm_num⟩
  · rcases eq_or_ne p 0 with rfl | hp
    · exact h0.le
    · exact (linearDilatation_bend_le_one (by norm_num) hp).trans (by norm_num)
  · filter_upwards [Measure.ae_ne volume 0] with p hp
    have h := linearDilatation_bend_le_one (c := 3) (by norm_num) hp
    exact ⟨(h.trans_lt ENNReal.one_lt_top).ne, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa)⟩

/-- The stretch of the plane by `2` is `2`-quasiconformal for Lebesgue measure. -/
theorem isQuasiconformalWith_stretch :
    IsQuasiconformalWith (fun x : ℝ × ℝ => (x.1, 2 * x.2)) 2 volume := by
  refine ⟨isQuasiconformal_of_bilipschitz (a := 1) (b := 2) one_pos
    (fun y => ⟨(y.1, y.2 / 2), by simp [mul_div_cancel₀]⟩) fun p q => ?_, ae_of_all _ fun p => ?_⟩
  · have h : |2 * p.2 - 2 * q.2| = 2 * |p.2 - q.2| := by rw [← mul_sub, abs_mul, abs_two]
    have h1 := abs_nonneg (p.1 - q.1)
    have h2 := abs_nonneg (p.2 - q.2)
    simp only [Prod.dist_eq, Real.dist_eq, h]
    constructor
    · rw [one_mul]; exact max_le_max le_rfl (by linarith)
    · exact max_le (by linarith [le_max_left |p.1 - q.1| |p.2 - q.2|])
        (by linarith [le_max_right |p.1 - q.1| |p.2 - q.2|])
  · rw [linearDilatation_stretch]
    exact ⟨by simp, by simp⟩

/-- The stretch of the plane by `2` is `K`-quasiconformal for no `K < 2`. -/
theorem not_isQuasiconformalWith_stretch {K : ℝ} (hK : K < 2) :
    ¬ IsQuasiconformalWith (fun x : ℝ × ℝ => (x.1, 2 * x.2)) K volume := by
  rintro ⟨-, h⟩
  have : NeZero (volume : Measure (ℝ × ℝ)) := ⟨Measure.measure_univ_ne_zero.1
    (isOpen_univ.measure_ne_zero volume univ_nonempty)⟩
  obtain ⟨p, -, hp⟩ := h.exists
  rw [linearDilatation_stretch] at hp
  simp at hp
  linarith

/-- The map of the line that is `x ↦ x` on the left of `0` and `x ↦ x²` on the right. -/
def squareRight (x : ℝ) : ℝ :=
  if x ≤ 0 then x else x ^ 2

/-- It increases strictly and is onto, so it is a homeomorphism of the line. -/
theorem strictMono_squareRight : StrictMono squareRight := fun a b hab => by
  unfold squareRight
  split_ifs with ha hb hb <;> nlinarith

/-- It is a homeomorphism of the line. -/
theorem isHomeomorph_squareRight : IsHomeomorph squareRight := by
  have hs : Function.Surjective squareRight := fun y => by
    rcases le_or_gt y 0 with h | h
    · exact ⟨y, by simp [squareRight, h]⟩
    · exact ⟨√y, by rw [squareRight, if_neg (not_le.2 (Real.sqrt_pos.2 h)), Real.sq_sqrt h.le]⟩
  exact (strictMono_squareRight.orderIsoOfSurjective _ hs).toHomeomorph.isHomeomorph

/-- A homeomorphism of the line with unbounded distortion at a point is not quasiconformal. -/
theorem not_isQuasiconformal_squareRight : ¬ IsQuasiconformal squareRight := by
  rintro ⟨-, C, hC⟩
  have hle : ENNReal.ofReal (|C| + 1) ≤ linearDilatation squareRight 0 := by
    refine le_linearDilatation (Eventually.frequently ?_)
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / (|C| + 1) by positivity))] with s
      (hs : 0 < s) (hsC : s < 1 / (|C| + 1))
    refine ⟨-s, s, by simp [abs_of_pos hs], by simp [abs_of_pos hs], ?_⟩
    have h1 : dist (squareRight 0) (squareRight (-s)) = s := by
      simp [squareRight, hs.le, abs_of_pos hs]
    have h2 : dist (squareRight 0) (squareRight s) = s ^ 2 := by
      simp [squareRight, not_le.2 hs]
    rw [edist_dist, edist_dist, h1, h2, ← ENNReal.ofReal_div_of_pos (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [lt_div_iff₀ (by positivity)] at hsC
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have := (ENNReal.ofReal_le_ofReal_iff' ).1 (hle.trans (hC 0))
  rcases this with h | h
  · linarith [le_abs_self C]
  · linarith [abs_nonneg C]

/-- A bound almost everywhere does not replace the bound everywhere. -/
theorem not_isQuasiconformalWith_squareRight (K : ℝ) :
    ¬ IsQuasiconformalWith squareRight K volume :=
  fun h => not_isQuasiconformal_squareRight h.1

/-- For a measure that charges the corner, the bound at the corner counts. -/
theorem not_isQuasiconformalWith_bend_dirac :
    ¬ IsQuasiconformalWith (bend 3) 2 (Measure.dirac 0) := by
  rintro ⟨-, h⟩
  rw [ae_dirac_eq, Filter.eventually_pure] at h
  have := h.2
  rw [linearDilatation_bend_zero (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at this
  norm_num at this

/-- Finite dilatation at every point does not make a map quasiconformal: the bound must be one
number for all points. -/
theorem not_isQuasiconformal_bends :
    IsHomeomorph (fun x : ℕ × ℝ => (x.1, if x.2 ≤ 0 then x.2 else (x.1 + 1 : ℝ) * x.2)) ∧
      ¬ IsQuasiconformal
        fun x : ℕ × ℝ => (x.1, if x.2 ≤ 0 then x.2 else (x.1 + 1 : ℝ) * x.2) := by
  refine ⟨?_, ?_⟩
  · have hk : ∀ k : ℕ, IsHomeomorph (bend ((k : ℝ) + 1)) := fun k =>
      isHomeomorph_bend (by positivity)
    refine ⟨continuous_prod_of_discrete_left.2 fun k => continuous_const.prodMk (hk k).continuous,
      ?_, fun a b h => ?_, fun y => ?_⟩
    · refine isOpenMap_prod_of_discrete_left.2 fun k U hU => ?_
      have : (fun x : ℝ => ((k, bend ((k : ℝ) + 1) x) : ℕ × ℝ)) '' U =
          {k} ×ˢ (bend ((k : ℝ) + 1) '' U) := by
        ext ⟨j, z⟩
        simp only [mem_image, Prod.mk.injEq, mem_prod, mem_singleton_iff]
        exact ⟨fun ⟨x, hx, h1, h2⟩ => ⟨h1.symm, x, hx, h2⟩,
          fun ⟨h1, x, hx, h2⟩ => ⟨x, hx, h1.symm, h2⟩⟩
      exact this ▸ (isOpen_discrete _).prod ((hk k).isOpenMap U hU)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      simp only at h1 h2
      rw [← h1] at h2
      exact Prod.ext h1 ((hk a.1).injective h2)
    · obtain ⟨x, hx⟩ := (hk y.1).surjective y.2
      exact ⟨(y.1, x), Prod.ext rfl hx⟩
  set bends : ℕ × ℝ → ℕ × ℝ :=
    fun x => (x.1, if x.2 ≤ 0 then x.2 else (x.1 + 1 : ℝ) * x.2) with hbends
  rintro ⟨-, C, hC⟩
  obtain ⟨k, hk⟩ := exists_nat_gt |C|
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hle : ENNReal.ofReal (k + 1) ≤ linearDilatation bends (k, 0) := by
    refine le_linearDilatation (frequently_pos fun s hs => ?_)
    refine ⟨(k, s), (k, -s), by simp [Prod.dist_eq, abs_of_pos hs, hs.le],
      by simp [Prod.dist_eq, abs_of_pos hs, hs.le], ?_⟩
    have h1 : dist (bends (k, 0)) (bends (k, s)) = (k + 1) * s := by
      simp [hbends, Prod.dist_eq, not_le.2 hs, abs_of_pos hk1, abs_of_pos hs,
        (mul_pos hk1 hs).le]
    have h2 : dist (bends (k, 0)) (bends (k, -s)) = s := by
      simp [hbends, Prod.dist_eq, hs.le, abs_of_pos hs]
    rw [edist_dist, edist_dist, h1, h2, ← ENNReal.ofReal_div_of_pos hs, mul_div_assoc,
      div_self hs.ne', mul_one]
  rcases (ENNReal.ofReal_le_ofReal_iff').1 (hle.trans (hC (k, 0))) with h | h
  · linarith [le_abs_self C]
  · linarith

/-- A bend is `2`-quasiconformal for a measure that sees one point away from the corner only,
though its dilatation at the corner is `3`. -/
theorem isQuasiconformalWith_bend_dirac :
    IsQuasiconformalWith (fun x : ℝ => if x ≤ 0 then x else 3 * x) 2 (Measure.dirac (-1)) := by
  refine ⟨isQuasiconformalWith_bend_one.1.1, ?_⟩
  rw [ae_dirac_eq, Filter.eventually_pure]
  have h : linearDilatation (bend 3) (-1) ≤ 1 :=
    linearDilatation_bend_le_one (by norm_num) (by norm_num)
  exact ⟨(h.trans_lt ENNReal.one_lt_top).ne,
    ENNReal.toReal_le_of_le_ofReal (by norm_num) (h.trans (by norm_num))⟩

/-- A bound almost everywhere does not replace the bound everywhere, also for a point mass. -/
theorem not_isQuasiconformalWith_square_dirac :
    ¬ IsQuasiconformalWith (fun x : ℝ => if x ≤ 0 then x else x ^ 2) 1 (Measure.dirac (-1)) :=
  fun h => not_isQuasiconformal_squareRight h.1

/-- A strictly increasing map whose stretching factor on the right of `0` oscillates. -/
def wavy (x : ℝ) : ℝ :=
  if x ≤ 0 then x else x * (2 + Real.sin (Real.log x))

/-- The dilatation is an upper limit: the oscillating map reaches the factor `3` at `0`. -/
theorem three_le_linearDilatation_wavy : 3 ≤ linearDilatation wavy 0 := by
  refine le_linearDilatation (frequently_iff.2 fun {U} hU => ?_)
  obtain ⟨ε, hε, hεU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
  obtain ⟨m, hm⟩ := exists_nat_gt ((Real.pi / 2 - Real.log ε) / (2 * Real.pi))
  rw [div_lt_iff₀ (by positivity)] at hm
  refine ⟨Real.exp (Real.pi / 2 - m * (2 * Real.pi)), hεU ⟨Real.exp_pos _, ?_⟩,
    Real.exp (Real.pi / 2 - m * (2 * Real.pi)), -Real.exp (Real.pi / 2 - m * (2 * Real.pi)),
    by simp [abs_of_pos (Real.exp_pos _)], by simp [abs_of_pos (Real.exp_pos _)], ?_⟩
  · rw [← Real.lt_log_iff_exp_lt hε]; linarith
  · set s := Real.exp (Real.pi / 2 - m * (2 * Real.pi)) with hsdef
    have hs : 0 < s := Real.exp_pos _
    have h1 : dist (wavy 0) (wavy s) = 3 * s := by
      have : Real.sin (Real.log s) = 1 := by
        rw [hsdef, Real.log_exp, Real.sin_sub_nat_mul_two_pi, Real.sin_pi_div_two]
      simp [wavy, not_le.2 hs, this, abs_of_pos hs]
      ring
    have h2 : dist (wavy 0) (wavy (-s)) = s := by simp [wavy, hs.le, abs_of_pos hs]
    rw [edist_dist, edist_dist, h1, h2, ← ENNReal.ofReal_div_of_pos hs, mul_div_assoc,
      div_self hs.ne', mul_one]
    simp

end Quasiconformal.Sanity

end
