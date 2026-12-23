import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.HeightShear
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.SplitFamily

/-!
# Straightening ordered graphs

Flat strands in a box that are graphs over the axis in a fixed order, straight near the faces,
are isotopic to straight ones: the straight homotopy keeps the gaps, so it is made of many small
shears across the axis, each supported in bumps round the strands.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff Topology

namespace Canon

namespace Skein.Encircling

open LineKink (Space framed)

variable {n : ℕ}

/-- The displacement across the axis: bumps of radius `r` round the positions `a` times the
displacements `v`. -/
def graphShift (r : ℝ) (a v : Fin n → ℝ → ℝ) (u y : ℝ) : ℝ :=
  ∑ i, shiftCut ((u - a i y) / r) * v i y

/-- A point of space with its first coordinate shifted by the displacement, cut off away from
height zero, at time `s`. -/
def graphShear (r : ℝ) (a v : Fin n → ℝ → ℝ) (s : ℝ) (p : Space) : Space :=
  p + (smoothTransition s * shiftCut (p 2) * graphShift r a v (p 0) (p 1)) •
    EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

lemma shiftCut_mem (z : ℝ) : |shiftCut z| ≤ 1 := by
  rw [shiftCut, abs_le]
  constructor <;>
    linarith [smoothTransition.nonneg (5 / 2 - 3 * z), smoothTransition.nonneg (5 / 2 + 3 * z),
      smoothTransition.le_one (5 / 2 - 3 * z), smoothTransition.le_one (5 / 2 + 3 * z)]

/-- Finitely many ordered positions depending smoothly on a parameter and constant outside a
bounded interval keep a positive gap, also along the straight homotopy to their constant
values. -/
lemma exists_gap {x : Fin n → ℝ} {f : Fin n → ℝ → ℝ} (hf : ∀ i, Continuous (f i))
    (hout : ∀ i y, 1 / 4 ≤ |y| → f i y = x i) (hord : ∀ y, StrictMono fun i => f i y) :
    ∃ d, 0 < d ∧ d ≤ 1 / 2 ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → ∀ y,
      d ≤ |((1 - s) * f i y + s * x i) - ((1 - s) * f j y + s * x j)| := by
  have hx : StrictMono x := fun i j h => by
    simpa [hout i 1 (by norm_num), hout j 1 (by norm_num)] using hord 1 h
  have hpair : ∀ i j : Fin n, ∃ d, 0 < d ∧
      (i < j → ∀ y, d ≤ f j y - f i y ∧ d ≤ x j - x i) := by
    intro i j
    by_cases hij : i < j
    · obtain ⟨y₀, -, hy₀⟩ := (isCompact_Icc (a := -(1 / 4 : ℝ)) (b := 1 / 4)).exists_isMinOn
        ⟨0, by norm_num⟩ ((hf j).sub (hf i)).continuousOn
      refine ⟨min (f j y₀ - f i y₀) (x j - x i),
        lt_min (sub_pos.2 (hord y₀ hij)) (sub_pos.2 (hx hij)), fun _ y => ⟨?_, min_le_right _ _⟩⟩
      rcases le_total |y| (1 / 4) with hy | hy
      · exact (min_le_left _ _).trans (hy₀ (abs_le.1 hy))
      · rw [hout i y hy, hout j y hy]
        exact min_le_right _ _
    · exact ⟨1, one_pos, fun h => absurd h hij⟩
  choose d hd hgap using hpair
  obtain ⟨e, he, hle⟩ : ∃ e, 0 < e ∧ ∀ i j, e ≤ d i j := by
    rcases isEmpty_or_nonempty (Fin n × Fin n) with h | h
    · exact ⟨1, one_pos, fun i j => (h.false (i, j)).elim⟩
    · obtain ⟨p, hp⟩ := Finite.exists_min fun p : Fin n × Fin n => d p.1 p.2
      exact ⟨_, hd p.1 p.2, fun i j => hp (i, j)⟩
  refine ⟨min e (1 / 2), lt_min he (by norm_num), min_le_right _ _, fun s hs i j hij y => ?_⟩
  wlog h : i < j generalizing i j
  · rw [abs_sub_comm]
    exact this j i hij.symm (lt_of_le_of_ne (not_lt.1 h) hij.symm)
  obtain ⟨h₁, h₂⟩ := hgap i j h y
  rw [abs_sub_comm]
  refine le_trans ?_ (le_abs_self _)
  nlinarith [hs.1, hs.2, hle i j, min_le_left e (1 / 2)]

variable {r : ℝ} {a v : Fin n → ℝ → ℝ}

lemma contDiff_graphShear (r : ℝ) (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hv : ∀ i, ContDiff ℝ ∞ (v i)) :
    ContDiff ℝ ∞ fun x : ℝ × Space => graphShear r a v x.1 x.2 := by
  have hp : ∀ i, ContDiff ℝ ∞ fun x : ℝ × Space => x.2 i := contDiff_euclidean.1 contDiff_snd
  refine contDiff_snd.add ((((smoothTransition.contDiff.comp contDiff_fst).mul
    (contDiff_shiftCut.comp (hp 2))).mul (ContDiff.sum fun i _ => ?_)).smul contDiff_const)
  exact (contDiff_shiftCut.comp (((hp 0).sub ((ha i).comp (hp 1))).div_const r)).mul
    ((hv i).comp (hp 1))

/-- Small displacements move the first coordinate injectively. -/
lemma exists_deriv_graphShift (hr : 0 < r) (hv : ∀ i y, (n : ℝ) * (12 * |v i y|) < r) {k : ℝ}
    (hk : |k| ≤ 1) (y u : ℝ) :
    ∃ c, 0 < c ∧ HasDerivAt (fun u => u + k * graphShift r a v u y) c u := by
  have hd : ∀ i, HasDerivAt (fun u => shiftCut ((u - a i y) / r) * v i y)
      (deriv shiftCut ((u - a i y) / r) * (1 / r) * v i y) u := fun i =>
    ((contDiff_shiftCut.differentiable (by simp) _).hasDerivAt.comp u
      (((hasDerivAt_id u).sub_const _).div_const r)).mul_const _
  refine ⟨1 + k * ∑ i, deriv shiftCut ((u - a i y) / r) * (1 / r) * v i y, ?_,
    (hasDerivAt_id u).add ((HasDerivAt.fun_sum fun i _ => hd i).const_mul k)⟩
  suffices h : |k * ∑ i, deriv shiftCut ((u - a i y) / r) * (1 / r) * v i y| < 1 by
    linarith [(abs_lt.1 h).1]
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hk).trans_lt
    ((Finset.abs_sum_le_sum_abs _ _).trans_lt ?_)
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (g := fun _ => 1 / (n : ℝ)) fun i _ => ?_).trans_le ?_
  · rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / r)]
    calc |deriv shiftCut ((u - a i y) / r)| * (1 / r) * |v i y|
        ≤ 12 * (1 / r) * |v i y| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_deriv_shiftCut_le _)
            (by positivity)) (abs_nonneg _)
      _ < 1 / n := by
          rw [lt_div_iff₀ hn']
          calc 12 * (1 / r) * |v i y| * n = (n * (12 * |v i y|)) / r := by ring
            _ < 1 := (div_lt_one hr).2 (hv i y)
  · simp [hn'.ne']

lemma graphShear_apply_zero (r : ℝ) (a v : Fin n → ℝ → ℝ) (s : ℝ) (p : Space) :
    graphShear r a v s p 0 =
      p 0 + smoothTransition s * shiftCut (p 2) * graphShift r a v (p 0) (p 1) := by
  simp [graphShear]

lemma graphShear_apply_one_two (r : ℝ) (a v : Fin n → ℝ → ℝ) (s : ℝ) (p : Space) :
    graphShear r a v s p 1 = p 1 ∧ graphShear r a v s p 2 = p 2 := by
  simp [graphShear]

lemma abs_time_mul_shiftCut_le (s z : ℝ) : |smoothTransition s * shiftCut z| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg s)]
  exact mul_le_one₀ (smoothTransition.le_one s) (abs_nonneg _) (shiftCut_mem z)

lemma injective_graphShear (hr : 0 < r) (hv : ∀ i y, (n : ℝ) * (12 * |v i y|) < r) (s : ℝ) :
    Injective (graphShear r a v s) := by
  intro p q e
  obtain ⟨ep1, ep2⟩ := graphShear_apply_one_two r a v s p
  obtain ⟨eq1, eq2⟩ := graphShear_apply_one_two r a v s q
  have h1 : p 1 = q 1 := by rw [← ep1, e, eq1]
  have h2 : p 2 = q 2 := by rw [← ep2, e, eq2]
  have h0 := congrArg (fun p : Space => p 0) e
  simp only [graphShear_apply_zero, h1, h2] at h0
  have hmono : StrictMono fun u => u + smoothTransition s * shiftCut (q 2) *
      graphShift r a v u (q 1) := strictMono_of_deriv_pos fun u => by
    obtain ⟨c, hc, hc'⟩ := exists_deriv_graphShift hr hv (abs_time_mul_shiftCut_le s (q 2)) (q 1) u
    exact hc'.deriv.symm ▸ hc
  ext i
  fin_cases i
  exacts [hmono.injective h0, h1, h2]

lemma injective_fderiv_graphShear (hr : 0 < r) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hv' : ∀ i, ContDiff ℝ ∞ (v i)) (hv : ∀ i y, (n : ℝ) * (12 * |v i y|) < r) (s : ℝ)
    (p : Space) : Injective (fderiv ℝ (graphShear r a v s) p) := by
  have hd : HasFDerivAt (graphShear r a v s) (fderiv ℝ (graphShear r a v s) p) p :=
    (((contDiff_graphShear r ha hv').comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) p).hasFDerivAt
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hline : HasDerivAt (fun h : ℝ => graphShear r a v s (p + h • w)) 0 0 := by
    have := hd.comp_hasDerivAt_of_eq (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p)
      (by simp)
    simpa [hw, comp_def] using this
  have hcoord : ∀ i : Fin 3, HasDerivAt (fun h : ℝ => p i + h * w i) (w i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (p i)
  have hev : ∀ i : Fin 3, HasDerivAt (fun h : ℝ => graphShear r a v s (p + h • w) i) 0 0 :=
    fun i => by simpa [comp_def] using (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt 0 hline
  have h1 : w 1 = 0 := (hcoord 1).unique (by simpa [graphShear] using hev 1)
  have h2 : w 2 = 0 := (hcoord 2).unique (by simpa [graphShear] using hev 2)
  obtain ⟨c, hc, hc'⟩ :=
    exists_deriv_graphShift (a := a) hr hv (abs_time_mul_shiftCut_le s (p 2)) (p 1) (p 0)
  have h0 : c * w 0 = 0 := by
    refine (hc'.comp_of_eq (0 : ℝ) (hcoord 0) (by simp)).unique ?_
    simpa [graphShear, h1, h2, comp_def] using hev 0
  ext i
  fin_cases i
  exacts [(mul_eq_zero.1 h0).resolve_left hc.ne', h1, h2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : ManifoldOrientation I M} {φ : Space → M}
  {C : Set (TangentBundle I M)} {L : FramedLink I M}

/-- Flat graphs over the axis with a gap move by small displacements. -/
theorem HoldsInBox.exists_isIsotopic_displace (hφ : IsPositiveEmbedding o φ) (hr : 0 < r)
    (hr' : r ≤ 1 / 4) (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (hb : ∀ i y, |a i y| ≤ 9 / 16)
    (hv0 : ∀ i y, 1 / 4 ≤ |y| → v i y = 0) (hsmall : ∀ i y, (n : ℝ) * (12 * |v i y|) < r)
    (hgap : ∀ i j, i ≠ j → ∀ y, 2 * r ≤ |a i y - a j y|)
    (h : HoldsInBox φ C (planarLift {P | ∃ i, P.1 = a i P.2}) L) :
    ∃ L', L.IsIsotopic L' ∧
      HoldsInBox φ C (planarLift {P | ∃ i, P.1 = a i P.2 + v i P.2}) L' := by
  set g := graphShear r a v with hg
  have hfix : ∀ s, ∀ q ∉ {p : Space | ∀ i, |p i| ≤ 5 / 6}, g s q = q := fun s q hq => by
    have hzero : shiftCut (q 2) * graphShift r a v (q 0) (q 1) = 0 := by
      by_contra hne
      obtain ⟨hc, hS⟩ := mul_ne_zero_iff.1 hne
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
      obtain ⟨hb1, hv1⟩ := mul_ne_zero_iff.1 hi
      have h1 : |q 1| < 1 / 4 := not_le.1 fun hle => hv1 (hv0 i _ hle)
      have h0 : |(q 0 - a i (q 1)) / r| < 5 / 6 := not_le.1 fun hle => hb1 (shiftCut_eq_zero hle)
      rw [abs_div, abs_of_pos hr, div_lt_iff₀ hr] at h0
      refine hq fun j => ?_
      fin_cases j
      · show |q 0| ≤ 5 / 6
        have := abs_sub_abs_le_abs_sub (q 0) (a i (q 1))
        linarith [hb i (q 1)]
      · exact h1.le.trans (by norm_num)
      · exact (not_le.1 fun hle => hc (shiftCut_eq_zero hle)).le
    simp [g, graphShear, mul_assoc, hzero]
  obtain ⟨L', hiso, hL'⟩ := h.exists_move hφ (g := g) (contDiff_graphShear r ha hv)
    (isCompact_closedCube _) (fun p hp i => (hp i).trans_lt (by norm_num)) hfix
    (injective_graphShear hr hsmall) (injective_fderiv_graphShear hr ha hv hsmall)
    (fun q => by simp [g, graphShear, smoothTransition.zero])
  refine ⟨L', hiso, hL'.congr ?_⟩
  have hsum : ∀ i y, graphShift r a v (a i y) y = v i y := fun i y => by
    rw [graphShift, Finset.sum_eq_single i (fun j _ hj => ?_) fun hi => absurd (Finset.mem_univ i)
        hi]
    · rw [sub_self, zero_div, shiftCut_eq_one (by simp), one_mul]
    · rw [shiftCut_eq_zero, zero_mul]
      rw [abs_div, abs_of_pos hr, le_div_iff₀ hr]
      linarith [hgap i j hj.symm y]
  have hpush : ∀ (q : Space × Space) (i : Fin n), q.1 0 = a i (q.1 1) → q.1 2 = 0 →
      q.2 = vertical → g 1 q.1 0 = a i (q.1 1) + v i (q.1 1) ∧ g 1 q.1 1 = q.1 1 ∧
        g 1 q.1 2 = 0 ∧ fderiv ℝ (g 1) q.1 q.2 = vertical := by
    intro q i e0 e2 ev
    obtain ⟨g1, g2⟩ := graphShear_apply_one_two r a v 1 q.1
    refine ⟨?_, g1, g2.trans e2, ?_⟩
    · rw [hg, graphShear_apply_zero, e2, e0, hsum, smoothTransition.one,
        shiftCut_eq_one (by simp)]
      ring
    have hd : HasFDerivAt (g 1) (fderiv ℝ (g 1) q.1) q.1 :=
      ((((contDiff_graphShear r ha hv).comp (contDiff_const.prodMk contDiff_id))).differentiable
        (by simp) q.1).hasFDerivAt
    rw [ev]
    have hline : HasDerivAt (fun t : ℝ => q.1 + t • vertical) vertical 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add q.1
    refine (hd.comp_hasDerivAt_of_eq 0 hline (by simp)).unique
      (HasDerivAt.congr_of_eventuallyEq (f := fun t : ℝ => g 1 q.1 + t • vertical) ?_ ?_)
    · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add (g 1 q.1)
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      have e : ∀ j : Fin 3, j ≠ 2 → (q.1 + t • vertical) j = q.1 j := fun j hj => by
        fin_cases j <;> simp_all [vertical]
      have e' : shiftCut ((q.1 + t • vertical) 2) = shiftCut (q.1 2) := by
        rw [shiftCut_eq_one (by simp [vertical, e2]; linarith),
          shiftCut_eq_one (by simp [e2])]
      simp only [comp_apply, g, graphShear, e', e 0 (by decide), e 1 (by decide)]
      abel
  ext z
  constructor
  · rintro ⟨⟨q, ⟨⟨⟨i, e0⟩, e2, ev⟩, -⟩, rfl⟩, hbox⟩
    obtain ⟨h0, h1, h2, hvv⟩ := hpush q i e0 e2 ev
    exact ⟨⟨⟨i, by simp only [h0, h1]⟩, h2, hvv⟩, hbox⟩
  · rintro ⟨⟨⟨i, e0⟩, e2, ev⟩, hbox⟩
    simp only at e0
    set q : Space × Space := (!₂[a i (z.1 1), z.1 1, 0], vertical) with hq
    obtain ⟨h0, h1, h2, hvv⟩ := hpush q i rfl rfl rfl
    have hqbox : q.1 ∈ modelBox := by
      intro j
      fin_cases j
      · exact (hb i (z.1 1)).trans_lt (by norm_num)
      · exact hbox 1
      · simp [q]
    refine ⟨⟨q, ⟨⟨⟨i, rfl⟩, rfl, rfl⟩, hqbox⟩, Prod.ext ?_ (hvv.trans ev.symm)⟩, hbox⟩
    ext j
    fin_cases j
    exacts [h0.trans (e0.symm ▸ rfl), h1, h2.trans e2.symm]

/-- **Straightening.** Flat strands that are graphs over the axis in a fixed order and straight
near the faces are isotopic to straight strands. -/
theorem HoldsInBox.exists_isIsotopic_straight (hφ : IsPositiveEmbedding o φ) {x : Fin n → ℝ}
    {f : Fin n → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hout : ∀ i y, 1 / 4 ≤ |y| → f i y = x i) (hord : ∀ y, StrictMono fun i => f i y)
    (hb : ∀ i y, |f i y| ≤ 9 / 16) (h : HoldsInBox φ C (planarLift {P | ∃ i, P.1 = f i P.2}) L) :
    ∃ L', L.IsIsotopic L' ∧ HoldsInBox φ C (lineSet (Finset.univ.image x)) L' := by
  obtain ⟨d, hd0, hd1, hd⟩ := exists_gap (fun i => (hf i).continuous) hout hord
  obtain ⟨N, hN⟩ := exists_nat_gt ((n : ℝ) * (24 * (9 / 16)) / (d / 2))
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hxb : ∀ i, |x i| ≤ 9 / 16 := fun i => by simpa [hout i 1 (by norm_num)] using hb i 1
  set F : ℕ → Fin n → ℝ → ℝ := fun k i y => (1 - (k : ℝ) / N) * f i y + (k : ℝ) / N * x i with hF
  have key : ∀ k ≤ N, ∃ L', L.IsIsotopic L' ∧
      HoldsInBox φ C (planarLift {P | ∃ i, P.1 = F k i P.2}) L' := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨L, Relation.EqvGen.refl L, by simpa [F] using h⟩
    | succ k ih =>
      intro hk
      obtain ⟨L₁, hL₁, h₁⟩ := ih (by omega)
      have hs : ∀ l ≤ N, (l : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun l hl =>
        ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast hl)⟩
      have hFb : ∀ l ≤ N, ∀ i y, |F l i y| ≤ 9 / 16 := fun l hl i y => by
        obtain ⟨s0, s1⟩ := hs l hl
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg s0, abs_of_nonneg (sub_nonneg.2 s1)]
        nlinarith [hb i y, hxb i]
      have hstep : ∀ i y, F k i y + (x i - f i y) / N = F (k + 1) i y := fun i y => by
        simp only [F]
        push_cast
        field_simp
        ring
      obtain ⟨L₂, hL₂, h₂⟩ := h₁.exists_isIsotopic_displace hφ (r := d / 2)
        (v := fun i y => (x i - f i y) / N) (by linarith) (by linarith)
        (fun i => (contDiff_const.mul (hf i)).add contDiff_const)
        (fun i => (contDiff_const.sub (hf i)).div_const _) (hFb k (by omega))
        (fun i y hy => by simp [hout i y hy])
        (fun i y => by
          have hxf : |x i - f i y| ≤ 2 * (9 / 16) :=
            (abs_sub _ _).trans (by linarith [hxb i, hb i y])
          rw [div_lt_iff₀ (by linarith)] at hN
          rw [abs_div, abs_of_pos hN0,
            show (n : ℝ) * (12 * (|x i - f i y| / N)) = n * (12 * |x i - f i y|) / N by ring,
            div_lt_iff₀ hN0]
          nlinarith [Nat.cast_nonneg (α := ℝ) n])
        fun i j hij y => by
          have := hd _ (hs k (by omega)) i j hij y
          linarith
      refine ⟨L₂, Relation.EqvGen.trans _ _ _ hL₁ hL₂, ?_⟩
      have e : {P : ℝ × ℝ | ∃ i, P.1 = F k i P.2 + (x i - f i P.2) / N} =
          {P | ∃ i, P.1 = F (k + 1) i P.2} := by simp only [hstep]
      exact e ▸ h₂
  obtain ⟨L', hL', h'⟩ := key N le_rfl
  refine ⟨L', hL', ?_⟩
  have e : planarLift {P | ∃ i, P.1 = F N i P.2} = lineSet (Finset.univ.image x) := by
    ext q
    simp [planarLift, lineSet, F, hN0.ne', eq_comm]
  rwa [e] at h'

end Skein.Encircling

end Canon

end
