/-
Tests for pushed discs and dotted balls.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Kirby.FlatDisc
import Canon.Lemmas.Knot.Stereographic
import Canon.Published2.DottedLink.DottedBall
import Mathlib.Tactic

/-!
# Tests for `pushedDisc` and `dottedBall`

The pushed disc is an embedded disc in the ball that meets the sphere in its boundary circle only,
so other components of a link may cross the disc that is pushed. The dotted ball of the standard
unknot is computed; it is not simply connected.
-/

namespace Published2.DottedLink.DottedBallTests

open Metric Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} {r : ℝ}
  {Δ Δ' : ℂ → sphere (0 : E) 1}

/-- Two positive multiples of points of the sphere are equal only if factors and points are. -/
theorem eq_of_smul_eq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {x y : sphere (0 : E) 1}
    (h : s • (x : E) = t • (y : E)) : s = t ∧ x = y := by
  have hst : s = t := by
    have := congrArg norm h
    rwa [norm_smul, norm_smul, mem_sphere_zero_iff_norm.1 x.2, mem_sphere_zero_iff_norm.1 y.2,
      mul_one, mul_one, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le] at this
  subst hst
  exact ⟨rfl, Subtype.ext (smul_right_injective E hs.ne' h)⟩

/-- The pushed disc is the union of the collar and the copy of the disc. -/
theorem mem_pushedDisc_iff {p : E} : p ∈ pushedDisc r Δ ↔
    (∃ t ∈ Icc r 1, ∃ z ∈ sphere (0 : ℂ) 1, t • (Δ z : E) = p) ∨
      ∃ z ∈ closedBall (0 : ℂ) 1, r • (Δ z : E) = p := by
  constructor
  · rintro ⟨⟨t, z⟩, ⟨ht, hz⟩ | ⟨rfl, hz⟩, rfl⟩
    · exact Or.inl ⟨t, ht, z, hz, rfl⟩
    · exact Or.inr ⟨z, hz, rfl⟩
  · rintro (⟨t, ht, z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact ⟨(t, z), Or.inl ⟨ht, hz⟩, rfl⟩
    · exact ⟨(r, z), Or.inr ⟨rfl, hz⟩, rfl⟩

/-- The pushed disc meets the sphere exactly in the boundary circle of the disc. -/
theorem pushedDisc_inter_sphere (hr : 0 < r) (hr1 : r < 1) :
    pushedDisc r Δ ∩ sphere 0 1 = (fun z => (Δ z : E)) '' sphere 0 1 := by
  ext p
  constructor
  · rintro ⟨hp, hp1⟩
    rcases mem_pushedDisc_iff.1 hp with ⟨t, ht, z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (hr.le.trans ht.1)] at hp1
      exact ⟨z, hz, by simp [hp1]⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg hr.le] at hp1
      exact absurd hp1 hr1.ne
  · rintro ⟨z, hz, rfl⟩
    exact ⟨mem_pushedDisc_iff.2 (Or.inl ⟨1, ⟨hr1.le, le_rfl⟩, z, hz, one_smul _ _⟩), (Δ z).2⟩

/-- The pushed disc is an embedded disc with the same boundary. -/
theorem exists_isEmbedding (hr : 0 < r) (hr1 : r < 1) (hc : Continuous Δ)
    (hi : InjOn Δ (closedBall 0 1)) : ∃ φ : closedBall (0 : ℂ) 1 → E, IsEmbedding φ ∧
      range φ = pushedDisc r Δ ∧ ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → φ z = Δ z := by
  have hpos : ∀ z : ℂ, 0 < max 1 (2 * ‖z‖) := fun z => zero_lt_one.trans_le (le_max_left _ _)
  let a : ℂ → ℝ := fun z => r + (1 - r) * max 0 (2 * ‖z‖ - 1)
  let u : ℂ → ℂ := fun z => (2 / max 1 (2 * ‖z‖)) • z
  have ha : ∀ z, r ≤ a z := fun z => by
    have := mul_nonneg (sub_nonneg.2 hr1.le) (le_max_left 0 (2 * ‖z‖ - 1))
    simp only [a]
    linarith
  have hin : ∀ z : ℂ, 2 * ‖z‖ ≤ 1 → a z = r ∧ u z = (2 : ℝ) • z := fun z hz => by
    simp [a, u, max_eq_left hz, max_eq_left (sub_nonpos.2 hz)]
  have hout : ∀ z : ℂ, 1 ≤ 2 * ‖z‖ → a z = r + (1 - r) * (2 * ‖z‖ - 1) ∧ u z = ‖z‖⁻¹ • z := by
    intro z hz
    have h0 : ‖z‖ ≠ 0 := by
      rintro h
      norm_num [h] at hz
    refine ⟨by simp [a, max_eq_right (sub_nonneg.2 hz)], ?_⟩
    simp only [u, max_eq_right hz]
    congr 1
    field_simp
  have hu : ∀ z, 1 ≤ 2 * ‖z‖ → ‖u z‖ = 1 := fun z hz => by
    rw [(hout z hz).2, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    rintro h
    norm_num [h] at hz
  have hu1 : ∀ z, u z ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff]
    rcases le_total (2 * ‖z‖) 1 with hz | hz
    · rw [(hin z hz).2, norm_smul]
      simpa using hz
    · exact (hu z hz).le
  refine ⟨fun z => a z • (Δ (u z) : E), (Continuous.isClosedEmbedding ?_ ?_).isEmbedding, ?_, ?_⟩
  · have hu : Continuous u := by
      refine (continuous_const.div (by fun_prop) fun z => (hpos z).ne').smul continuous_id
    have ha : Continuous a := by fun_prop
    exact (ha.comp continuous_subtype_val).smul
      (continuous_subtype_val.comp (hc.comp (hu.comp continuous_subtype_val)))
  · intro z w h
    obtain ⟨h1, h2⟩ := eq_of_smul_eq (hr.trans_le (ha z)) (hr.trans_le (ha w)) h
    have h3 : u z = u w := hi (hu1 _) (hu1 _) h2
    have h4 : max 0 (2 * ‖(z : ℂ)‖ - 1) = max 0 (2 * ‖(w : ℂ)‖ - 1) := by
      have := sub_pos.2 hr1
      simp only [a] at h1
      nlinarith
    refine Subtype.ext ?_
    rcases le_total (2 * ‖(z : ℂ)‖) 1 with hz | hz <;>
      rcases le_total (2 * ‖(w : ℂ)‖) 1 with hw | hw
    · rw [(hin _ hz).2, (hin _ hw).2] at h3
      exact smul_right_injective ℂ two_ne_zero h3
    · rw [max_eq_left (sub_nonpos.2 hz), max_eq_right (sub_nonneg.2 hw)] at h4
      rw [(hin _ hz).2, (hin _ (by linarith)).2] at h3
      exact smul_right_injective ℂ two_ne_zero h3
    · rw [max_eq_left (sub_nonpos.2 hw), max_eq_right (sub_nonneg.2 hz)] at h4
      rw [(hin _ hw).2, (hin _ (by linarith)).2] at h3
      exact smul_right_injective ℂ two_ne_zero h3
    · rw [max_eq_right (sub_nonneg.2 hw), max_eq_right (sub_nonneg.2 hz)] at h4
      have h5 : ‖(z : ℂ)‖ = ‖(w : ℂ)‖ := by linarith
      rw [(hout _ hz).2, (hout _ hw).2, h5] at h3
      have h6 : ‖(w : ℂ)‖ ≠ 0 := by
        rintro h
        norm_num [h] at hw
      exact smul_right_injective ℂ (inv_ne_zero h6) h3
  · ext p
    rw [mem_pushedDisc_iff]
    constructor
    · rintro ⟨z, rfl⟩
      have hz1 := mem_closedBall_zero_iff.1 z.2
      rcases le_total (2 * ‖(z : ℂ)‖) 1 with hz | hz
      · exact Or.inr ⟨u z, hu1 z, by simp only [(hin _ hz).1]⟩
      · refine Or.inl ⟨a z, ⟨ha z, ?_⟩, u z, by simpa using hu z hz, rfl⟩
        rw [(hout _ hz).1]
        nlinarith
    · rintro (⟨t, ht, w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · have hw1 := mem_sphere_zero_iff_norm.1 hw
        have h1r := sub_pos.2 hr1
        set n : ℝ := (1 + (t - r) / (1 - r)) / 2 with hn
        have h0 : 0 ≤ (t - r) / (1 - r) := div_nonneg (sub_nonneg.2 ht.1) h1r.le
        have h1 : (t - r) / (1 - r) ≤ 1 := (div_le_one h1r).2 (by linarith [ht.2])
        have hnn : ‖n • w‖ = n := by
          rw [norm_smul, hw1, mul_one, Real.norm_of_nonneg (by linarith)]
        have hz : 1 ≤ 2 * ‖n • w‖ := by rw [hnn]; linarith
        refine ⟨⟨n • w, by rw [mem_closedBall_zero_iff, hnn]; linarith⟩, ?_⟩
        have h2 : a (n • w) = t := by
          rw [(hout _ hz).1, hnn, hn]
          field_simp
          ring
        have h3 : u (n • w) = w := by
          rw [(hout _ hz).2, hnn, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
        simp only [h2, h3]
      · have hw1 := mem_closedBall_zero_iff.1 hw
        have hz : 2 * ‖(1 / 2 : ℝ) • w‖ ≤ 1 := by
          rw [norm_smul]
          norm_num
          linarith
        refine ⟨⟨(1 / 2 : ℝ) • w, by rw [mem_closedBall_zero_iff]; linarith⟩, ?_⟩
        simp only [(hin _ hz).1, (hin _ hz).2, smul_smul]
        norm_num
  · intro z hz
    have hz' : 1 ≤ 2 * ‖(z : ℂ)‖ := by rw [hz]; norm_num
    simp only [(hout _ hz').1, (hout _ hz').2, hz]
    norm_num

/-- Disjoint discs are pushed to disjoint discs. -/
theorem disjoint_pushedDisc (hr : 0 < r)
    (h : Disjoint (Δ '' closedBall 0 1) (Δ' '' closedBall 0 1)) :
    Disjoint (pushedDisc r Δ) (pushedDisc r Δ') := by
  refine disjoint_left.2 fun p hp hp' => ?_
  obtain ⟨t, ht, z, hz, rfl⟩ : ∃ t > (0 : ℝ), ∃ z ∈ closedBall (0 : ℂ) 1, t • (Δ z : E) = p := by
    rcases mem_pushedDisc_iff.1 hp with ⟨t, ht, z, hz, h⟩ | ⟨z, hz, h⟩
    · exact ⟨t, hr.trans_le ht.1, z, sphere_subset_closedBall hz, h⟩
    · exact ⟨r, hr, z, hz, h⟩
  obtain ⟨s, hs, w, hw, h'⟩ : ∃ s > (0 : ℝ), ∃ w ∈ closedBall (0 : ℂ) 1,
      s • (Δ' w : E) = t • (Δ z : E) := by
    rcases mem_pushedDisc_iff.1 hp' with ⟨s, hs, w, hw, h⟩ | ⟨w, hw, h⟩
    · exact ⟨s, hr.trans_le hs.1, w, sphere_subset_closedBall hw, h⟩
    · exact ⟨r, hr, w, hw, h⟩
  exact disjoint_left.1 h ⟨z, hz, rfl⟩ ⟨w, hw, (eq_of_smul_eq hs ht h').2⟩

/-- Above the depth of the disc only the collar over the boundary circle belongs to the pushed disc.
So a component of the link that crosses the disc does not meet the pushed disc. -/
theorem smul_notMem_pushedDisc (hr : 0 < r) {x : sphere (0 : E) 1} (hx : x ∉ Δ '' sphere 0 1)
    {t : ℝ} (ht : r < t) : t • (x : E) ∉ pushedDisc r Δ := fun h => by
  rcases mem_pushedDisc_iff.1 h with ⟨s, hs, z, hz, h⟩ | ⟨z, hz, h⟩
  · exact hx ⟨z, hz, (eq_of_smul_eq (hr.trans_le hs.1) (hr.trans ht) h).2⟩
  · exact ht.ne (eq_of_smul_eq hr (hr.trans ht) h).1

/-- Without dots the dotted ball is the ball. -/
theorem dottedBall_empty (Δ : ι → ℂ → sphere (0 : E) 1) : dottedBall r ∅ Δ = ball 0 1 := by
  simp [dottedBall]

/-- The dotted ball is open. -/
theorem isOpen_dottedBall [Finite ι] (d : Set ι) {Δ : ι → ℂ → sphere (0 : E) 1}
    (hΔ : ∀ i, Continuous (Δ i)) : IsOpen (dottedBall r d Δ) := by
  refine isOpen_ball.sdiff (d.toFinite.isClosed_biUnion fun i _ => IsCompact.isClosed ?_)
  refine ((isCompact_Icc.prod (isCompact_sphere _ _)).union
    (isCompact_singleton.prod (isCompact_closedBall _ _))).image ?_
  have := hΔ i
  fun_prop

/-! ### The unknot -/

/-- The flat disc of the unit circle of `ℝ³`, seen in the 3-sphere: its last two coordinates. -/
theorem stereoInv_flatDisc_apply (z : ℂ) :
    (Knot.stereoInv (Kirby.flatDisc 0 z) : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧
      (Knot.stereoInv (Kirby.flatDisc 0 z) : EuclideanSpace ℝ (Fin 4)) 3 =
        (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1) := by
  have h : ‖Kirby.flatDisc 0 z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [Kirby.flatDisc_apply, Knot.norm_sq_eq_sum_three, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [Knot.stereoInv_apply, h, Kirby.flatDisc_apply]
  simp

/-- The vectors with `p₂ = 0` and `p₃ ≤ 0` are multiples of points of the disc, and those with
`p₃ = 0` of points of its boundary. -/
theorem exists_smul_flatDisc {p : EuclideanSpace ℝ (Fin 4)} {t : ℝ} (ht : 0 < t) (hp : ‖p‖ = t)
    (h2 : p 2 = 0) (h3 : p 3 ≤ 0) : ∃ z : ℂ, ‖z‖ ≤ 1 ∧ (p 3 = 0 → ‖z‖ = 1) ∧
      t • (Knot.stereoInv (Kirby.flatDisc 0 z) : EuclideanSpace ℝ (Fin 4)) = p := by
  have hy : ‖t⁻¹ • p‖ = 1 := by
    rw [norm_smul, hp, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_cancel₀ ht.ne']
  have hy3 : (t⁻¹ • p) 3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht.le) h3
  obtain ⟨z, hz⟩ : ∃ z : ℂ, (Knot.stereoInv (Kirby.flatDisc 0 z) : EuclideanSpace ℝ (Fin 4)) =
      t⁻¹ • p := by
    refine ⟨⟨(1 - (t⁻¹ • p) 3)⁻¹ * (t⁻¹ • p) 0, (1 - (t⁻¹ • p) 3)⁻¹ * (t⁻¹ • p) 1⟩,
      Eq.trans ?_ (Knot.stereoInv_stereoProj hy (by linarith))⟩
    rw [Kirby.flatDisc_apply, Knot.stereoProj]
    congr 2
    ext i
    fin_cases i <;> simp [h2]
  have hz3 := (stereoInv_flatDisc_apply z).2
  rw [hz, eq_div_iff (by positivity)] at hz3
  have hz1 : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z, sq_nonneg ‖z‖]
  refine ⟨z, hz1, fun h => ?_, by rw [hz, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]⟩
  rw [PiLp.smul_apply, h, smul_zero, zero_mul] at hz3
  nlinarith [norm_nonneg z]

/-- The unit circle of `ℝ³` with its flat disc, seen in the 3-sphere: the pushed disc is the graph
of a function, and the dotted ball is the part of the ball off this graph. -/
theorem mem_dottedBall_unknot (hr : 0 < r) (hr1 : r < 1) {p : EuclideanSpace ℝ (Fin 4)} :
    p ∈ dottedBall r univ (fun _ : Unit => Knot.stereoInv ∘ Kirby.flatDisc 0) ↔
      ‖p‖ < 1 ∧ (p 2 = 0 → p 3 ≠ -√(r ^ 2 - (p 0 ^ 2 + p 1 ^ 2))) := by
  have hsum : ∀ (t : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), x.1 2 = 0 →
      (t * x.1 0) ^ 2 + (t * x.1 1) ^ 2 = t ^ 2 - (t * x.1 3) ^ 2 := fun t x h2 => by
    have : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 = 1 := by
      rw [← Knot.norm_sq_eq_sum_four, mem_sphere_zero_iff_norm.1 x.2, one_pow]
    rw [h2] at this
    linear_combination t ^ 2 * this
  have key : ‖p‖ < 1 → (p ∈ pushedDisc r (Knot.stereoInv ∘ Kirby.flatDisc 0) ↔
      p 2 = 0 ∧ p 3 = -√(r ^ 2 - (p 0 ^ 2 + p 1 ^ 2))) := by
    intro hp
    rw [mem_pushedDisc_iff]
    constructor
    · rintro (⟨t, ht, z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · obtain ⟨h2, h3⟩ := stereoInv_flatDisc_apply z
        rw [mem_sphere_zero_iff_norm.1 hz] at h3
        norm_num at h3
        simp only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul, h2, hsum t _ h2, h3]
        refine ⟨by simp, ?_⟩
        rw [Real.sqrt_eq_zero_of_nonpos]
        · simp
        · nlinarith [ht.1]
      · obtain ⟨h2, h3⟩ := stereoInv_flatDisc_apply z
        have hz1 := mem_closedBall_zero_iff.1 hz
        have h3' : r * (Knot.stereoInv (Kirby.flatDisc 0 z) : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0 := by
          rw [h3]
          exact mul_nonpos_of_nonneg_of_nonpos hr.le
            (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg z]) (by positivity))
        simp only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul, h2, hsum r _ h2]
        refine ⟨by simp, ?_⟩
        rw [sub_sub_cancel, Real.sqrt_sq_eq_abs, abs_of_nonpos h3', neg_neg]
    · rintro ⟨h2, h3⟩
      have hnorm := Knot.norm_sq_eq_sum_four p
      rcases le_total (p 0 ^ 2 + p 1 ^ 2) (r ^ 2) with hq | hq
      · have h4 := Real.sq_sqrt (sub_nonneg.2 hq)
        have h5 : ‖p‖ = r := by
          rw [← Real.sqrt_sq (norm_nonneg p), ← Real.sqrt_sq hr.le, hnorm, h2, h3]
          congr 1
          linarith
        obtain ⟨z, hz, -, h⟩ := exists_smul_flatDisc hr h5 h2 (by rw [h3]; simp)
        exact Or.inr ⟨z, mem_closedBall_zero_iff.2 hz, h⟩
      · rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 hq), neg_zero] at h3
        have h4 : r ≤ ‖p‖ :=
          (abs_le_of_sq_le_sq' (by rw [hnorm, h2, h3]; linarith) (norm_nonneg p)).2
        obtain ⟨z, -, hz, h⟩ := exists_smul_flatDisc (hr.trans_le h4) rfl h2 h3.le
        exact Or.inl ⟨‖p‖, ⟨h4, hp.le⟩, z, mem_sphere_zero_iff_norm.2 (hz h3), h⟩
  simp only [dottedBall, mem_sdiff, mem_ball_zero_iff, mem_univ, iUnion_const]
  constructor
  · exact fun ⟨h1, h2⟩ => ⟨h1, fun h3 h4 => h2 ((key h1).2 ⟨h3, h4⟩)⟩
  · exact fun ⟨h1, h2⟩ => ⟨h1, fun h3 => h2 ((key h1).1 h3).1 ((key h1).1 h3).2⟩

/-- A retract of a simply connected space is simply connected. -/
theorem simplyConnectedSpace_of_retract {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [SimplyConnectedSpace A] (i : C(B, A)) (r : C(A, B)) (h : ∀ b, r (i b) = b) :
    SimplyConnectedSpace B := by
  have hs : Function.Surjective r := fun b => ⟨i b, h b⟩
  refine simply_connected_iff_paths_homotopic'.2
    ⟨hs.pathConnectedSpace r.continuous, fun {x y} p q => ?_⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (p.map i.continuous) (q.map i.continuous)
  have e : ∀ p : Path x y, p =
      ((p.map i.continuous).map r.continuous).cast (h x).symm (h y).symm := fun p => by
    ext t
    simp [h]
  rw [e p, e q]
  exact ⟨(H.map r).cast (by simp) (by simp)⟩

/-- The dotted ball of the unknot is not simply connected: a circle around the pushed disc goes
once through the 1-handle. -/
theorem not_simplyConnectedSpace_dottedBall_unknot (hr : 0 < r) (hr1 : r < 1) :
    ¬ SimplyConnectedSpace
      (dottedBall r univ (fun _ : Unit => Knot.stereoInv ∘ Kirby.flatDisc 0)) := by
  intro h
  set ε := (1 - r) / 2 with hε
  have hε0 : 0 < ε := by linarith
  let f : EuclideanSpace ℝ (Fin 4) → ℂ := fun p =>
    ⟨p 2, p 3 + √(r ^ 2 - (p 0 ^ 2 + p 1 ^ 2))⟩
  have hf : Continuous f := Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun p : EuclideanSpace ℝ (Fin 4) => (p 2, p 3 + √(r ^ 2 - (p 0 ^ 2 + p 1 ^ 2))))
    (by fun_prop)
  have hf0 : ∀ p ∈ dottedBall r univ (fun _ : Unit => Knot.stereoInv ∘ Kirby.flatDisc 0),
      f p ≠ 0 := fun p hp h => ((mem_dottedBall_unknot hr hr1).1 hp).2 (congrArg Complex.re h)
    (eq_neg_of_add_eq_zero_left (congrArg Complex.im h))
  let c : Circle → EuclideanSpace ℝ (Fin 4) := fun u => !₂[0, 0, ε * (u : ℂ).re, ε * (u : ℂ).im - r]
  have hc : Continuous c := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hfc : ∀ u, f (c u) = ε • (u : ℂ) := fun u => by
    apply Complex.ext <;> simp [f, c, Real.sqrt_sq hr.le]
  have hcn : ∀ u, ‖c u‖ < 1 := fun u => by
    have h1 : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
      have := Circle.normSq_coe u
      rw [Complex.normSq_apply] at this
      linarith
    have h4 : -1 ≤ (u : ℂ).im := by nlinarith [sq_nonneg (u : ℂ).re]
    have h2 : ‖c u‖ ^ 2 < 1 ^ 2 := by
      have h3 : ‖c u‖ ^ 2 = ε ^ 2 - 2 * ε * r * (u : ℂ).im + r ^ 2 := by
        rw [Knot.norm_sq_eq_sum_four]
        simp [c]
        linear_combination ε ^ 2 * h1
      rw [h3]
      nlinarith [mul_pos hε0 hr]
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one h2
  let γ : C(Circle, dottedBall r univ (fun _ : Unit => Knot.stereoInv ∘ Kirby.flatDisc 0)) :=
    ⟨fun u => ⟨c u, (mem_dottedBall_unknot hr hr1).2 ⟨hcn u, fun h2 h3 => by
      have h4 : f (c u) = 0 := Complex.ext h2 (by simp only [f]; rw [h3]; simp)
      rw [hfc] at h4
      exact (smul_ne_zero hε0.ne' u.coe_ne_zero) h4⟩⟩, hc.subtype_mk _⟩
  have hρ : Continuous fun p : dottedBall r univ
      (fun _ : Unit => Knot.stereoInv ∘ Kirby.flatDisc 0) => (‖f p‖⁻¹ : ℝ) • f p := by
    have := hf.comp (continuous_subtype_val
      (p := (· ∈ dottedBall r univ (fun _ : Unit => Knot.stereoInv ∘ Kirby.flatDisc 0))))
    exact (this.norm.inv₀ fun p => norm_ne_zero_iff.2 (hf0 p p.2)).smul this
  have hmem : ∀ p : dottedBall r univ (fun _ : Unit => Knot.stereoInv ∘ Kirby.flatDisc 0),
      (‖f p‖⁻¹ : ℝ) • f p ∈ Submonoid.unitSphere ℂ := fun p => by
    simp [Submonoid.unitSphere, hf0 p p.2]
  refine Circle.not_simplyConnectedSpace (simplyConnectedSpace_of_retract γ
    ⟨fun p => ⟨(‖f p‖⁻¹ : ℝ) • f p, hmem p⟩, hρ.subtype_mk hmem⟩ fun u => Subtype.ext ?_)
  change (‖f (c u)‖⁻¹ : ℝ) • f (c u) = u
  rw [hfc, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hε0.le, smul_smul,
    inv_mul_cancel₀ hε0.ne', one_smul]

end Published2.DottedLink.DottedBallTests
