/-
Tests for plumbed tubes.
-/
import Canon.Published2.PlumbedTubes
import Canon.Lemmas.Links2.PlumbedTubes.Torus

/-!
# Tests for `Published2.PlumbedTubes.IsPlumbed`

* The longitude of the standard torus and a curve that crosses it once have plumbed tubes.
* Tubes that agree in the right way near one common point of two knots are not plumbed if the knots
  meet once more.
* The relation is symmetric, and no tube is plumbed with itself.
* Thin annuli in two plumbed tubes meet exactly in a square, which two fibres cut out of either
  annulus.
-/

namespace Published2.PlumbedTubes.Sanity

open scoped Manifold ContDiff Topology
open Set Filter

/-- **Plumbed tubes.**  The longitude of the standard torus in `ℝ³` and a closed curve on it that
winds once in the direction of the meridian have tubular neighbourhoods that are plumbed. -/
theorem exists_isPlumbed (m : ℤ) :
    ∃ (K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Knot.Tube K) (T' : Knot.Tube K'),
      (∀ t, K 0 t = torusPoint t 0 0) ∧ (∀ t, K' 0 t = torusPoint (m * t) t 0) ∧
      IsPlumbed T T' := by
  obtain ⟨K, K', T, T', hK, hK', h⟩ := exists_tubes_torus (m := m) isCoprime_one_right one_ne_zero
  simp only [Int.cast_one, one_mul, inv_one] at hK' h
  refine ⟨K, K', T, T', hK, hK', 0, 0, ?_, 1, 1, -1, by simpa using h⟩
  ext z
  simp only [Knot.Link.carrier, mem_inter_iff, mem_iUnion, mem_range, mem_singleton_iff,
    Fin.exists_fin_one, hK, hK']
  constructor
  · rintro ⟨⟨s, rfl⟩, t, ht⟩
    obtain ⟨⟨k, hk⟩, l, hl⟩ := torusPoint_eq_iff.1 ht
    refine torusPoint_eq_iff.2 ⟨⟨m * l - k, ?_⟩, 0, by simp⟩
    push_cast
    linear_combination m * hl - hk
  · rintro rfl
    exact ⟨⟨0, rfl⟩, 0, by simp⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K K' : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K} {T' : Knot.Tube K'}

/-- The parameters in the definition of plumbed tubes are those of the common point. -/
theorem apply_eq_apply {s s' a b c : ℝ}
    (h : ∀ᶠ p : ℝ × ℂ in 𝓝 0, T 0 (s + p.1, p.2) = T' 0 (s' + a * p.2.re, ⟨b * p.1, c * p.2.im⟩)) :
    K 0 s = K' 0 s' := by
  have h1 := h.self_of_nhds
  simp only [Prod.fst_zero, Prod.snd_zero, add_zero, Complex.zero_re, mul_zero, Complex.zero_im,
    T.core] at h1
  exact h1.trans (T'.core 0 s')

/-- Plumbing is symmetric in the two tubes. -/
theorem isPlumbed_symm (h : IsPlumbed T T') : IsPlumbed T' T := by
  obtain ⟨s, s', hs, a, b, c, h⟩ := h
  refine ⟨s', s, by rw [inter_comm, hs, apply_eq_apply h], b⁻¹, a⁻¹, c⁻¹, ?_⟩
  have hc : Tendsto (fun p : ℝ × ℂ => (((b⁻¹ : ℝˣ) * p.2.re,
      ⟨(a⁻¹ : ℝˣ) * p.1, (c⁻¹ : ℝˣ) * p.2.im⟩) : ℝ × ℂ)) (𝓝 0) (𝓝 0) := by
    refine Continuous.tendsto' ?_ 0 0 (by simp [Prod.ext_iff, Complex.ext_iff])
    simp_rw [Complex.mk_eq_add_mul_I]
    fun_prop
  filter_upwards [hc.eventually h] with p hp
  simpa using hp.symm

/-- A tube is not plumbed with itself: the knots would coincide. -/
theorem not_isPlumbed_self : ¬ IsPlumbed T T := by
  rintro ⟨s, s', hs, -⟩
  have h1 : K 0 (s + Real.pi) = K 0 s := by
    have h : K 0 (s + Real.pi) ∈ K.carrier ∩ K.carrier := by
      simp only [inter_self, Knot.Link.carrier, mem_iUnion, mem_range]
      exact ⟨0, s + Real.pi, rfl⟩
    rwa [hs] at h
  obtain ⟨-, k, hk⟩ := K.injective h1
  have h2 : (1 : ℝ) = 2 * k := by
    refine mul_right_cancel₀ Real.pi_ne_zero ?_
    linear_combination hk
  have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
  omega

/-- **Two squares are one too many.**  The longitude of the standard torus and the closed curve that
winds once in its direction and twice in that of the meridian have tubular neighbourhoods that agree
near one of their common points after an exchange of the core with the first normal direction.  They
are not plumbed, as the curves have a second common point. -/
theorem exists_not_isPlumbed :
    ∃ (K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Knot.Tube K) (T' : Knot.Tube K'),
      (∀ᶠ p : ℝ × ℂ in 𝓝 0, T 0 p = T' 0 (2⁻¹ * p.2.re, ⟨p.1, -p.2.im⟩)) ∧ ¬ IsPlumbed T T' := by
  obtain ⟨K, K', T, T', hK, hK', h⟩ :=
    exists_tubes_torus (m := 1) (n := 2) isCoprime_one_left two_ne_zero
  simp only [Int.cast_one, one_mul, Int.cast_ofNat] at hK' h
  refine ⟨K, K', T, T', h, fun ⟨s, s', hs, _⟩ => ?_⟩
  have key : ∀ t : ℝ, (∃ k : ℤ, 2 * t = k * (2 * Real.pi)) → torusPoint t 0 0 = K 0 s :=
    fun t ⟨k, hk⟩ => by
    have h1 : torusPoint t 0 0 ∈ K.carrier ∩ K'.carrier := by
      simp only [Knot.Link.carrier, mem_inter_iff, mem_iUnion, mem_range, Fin.exists_fin_one, hK, hK']
      exact ⟨⟨t, rfl⟩, t, torusPoint_eq_iff.2 ⟨⟨0, by simp⟩, k, by rw [sub_zero, hk]⟩⟩
    rwa [hs] at h1
  obtain ⟨⟨k, hk⟩, -⟩ := torusPoint_eq_iff.1
    ((key Real.pi ⟨1, by simp⟩).trans (key 0 ⟨0, by simp⟩).symm)
  have h2 : (1 : ℝ) = 2 * k := by
    refine mul_right_cancel₀ Real.pi_ne_zero ?_
    linear_combination hk
  have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
  omega

/-- The annulus of width `r` about the core of a tube, whose fibres are real intervals. -/
def annulus (T : Knot.Tube K) (r : ℝ) : Set M :=
  (fun p : ℝ × ℝ => T 0 (p.1, p.2)) '' (univ ×ˢ Icc (-r) r)

/-- **The square.**  If two tubes are plumbed, then the thin annuli about their cores meet exactly
in a square, the piece of the first annulus between two of its fibres. -/
theorem exists_annulus_inter_annulus_eq (h : IsPlumbed T T') :
    ∃ (s : ℝ) (b : ℝ), 0 < b ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), annulus T r ∩ annulus T' r =
      (fun p : ℝ × ℝ => T 0 (s + p.1, p.2)) '' (Icc (-(b * r)) (b * r) ×ˢ Icc (-r) r) := by
  have := K.t2Space
  obtain ⟨s, s', hs, a, b, c, h⟩ := h
  have hT : Continuous fun p : ℝ × ℝ => T 0 (p.1, p.2) :=
    (T.contMDiff 0).continuous.comp (by fun_prop)
  have hT' : Continuous fun p : ℝ × ℝ => T' 0 (p.1, p.2) :=
    (T'.contMDiff 0).continuous.comp (by fun_prop)
  obtain ⟨δ, hδ, hex⟩ : ∃ δ > 0, ∀ u x : ℝ, |u| < δ → |x| < δ →
      T 0 (s + u, x) = T' 0 (s' + a * x, (b * u : ℝ)) := by
    obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨δ, hδ, fun u x hu hx => ?_⟩
    have h2 := @h1 (u, x) (by simpa [Prod.dist_eq] using ⟨hu, hx⟩)
    simpa [← Complex.ofReal_def] using h2
  obtain ⟨r₀, hr₀, hfar⟩ : ∃ r₀ > 0, ∀ t t' x x' : ℝ, |x| < r₀ → |x'| < r₀ →
      T 0 (t, x) = T' 0 (t', x') → ∃ k : ℤ, |t - s - k * (2 * Real.pi)| < δ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s₀, t₀, u, hu, hR⟩ := ThinTube.exists_seq_tendsto
      (fun p q : ℝ × ℝ => T 0 (p.1, p.2) = T' 0 (q.1, q.2) ∧
        ∀ k : ℤ, δ ≤ |p.1 - s - k * (2 * Real.pi)|) fun ε hε => by
      obtain ⟨t, t', x, x', hx, hx', heq, hk⟩ := hcon ε hε
      obtain ⟨t₁, ht₁, m, rfl⟩ := ThinTube.exists_mem_Ico_add_int_mul t
      obtain ⟨t₁', ht₁', m', rfl⟩ := ThinTube.exists_mem_Ico_add_int_mul t'
      rw [ThinTube.apply_add_int_mul (T.periodic 0), ThinTube.apply_add_int_mul (T'.periodic 0)]
        at heq
      refine ⟨t₁, ht₁, t₁', ht₁', x, x', hx, hx', heq, fun k => ?_⟩
      refine (hk (k + m)).trans_eq (congrArg _ ?_)
      push_cast
      ring
    have h1 : T 0 (s₀, (0 : ℝ)) = T' 0 (t₀, (0 : ℝ)) :=
      tendsto_nhds_unique_of_eventuallyEq ((hT.tendsto _).comp (continuous_fst.tendsto _ |>.comp hu))
        ((hT'.tendsto _).comp (continuous_snd.tendsto _ |>.comp hu)) (.of_forall fun n => (hR n).1)
    rw [Complex.ofReal_zero, T.core, T'.core] at h1
    have h2 : K 0 s₀ = K 0 s := by
      have h3 : K 0 s₀ ∈ K.carrier ∩ K'.carrier := by
        simp only [Knot.Link.carrier, mem_inter_iff, mem_iUnion, mem_range]
        exact ⟨⟨0, s₀, rfl⟩, 0, t₀, h1.symm⟩
      rwa [hs] at h3
    obtain ⟨-, k, hk⟩ := K.injective h2
    have h3 : δ ≤ |s₀ - s - k * (2 * Real.pi)| :=
      ge_of_tendsto' ((by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ × ℝ =>
        |p.1.1 - s - k * (2 * Real.pi)|).tendsto _ |>.comp hu) fun n => (hR n).2 k
    rw [hk, sub_self, abs_zero] at h3
    linarith
  have hb' : 0 < |(b : ℝ)| := abs_pos.2 b.ne_zero
  have hb : 0 < |(b : ℝ)|⁻¹ := inv_pos.2 hb'
  refine ⟨s, |(b : ℝ)|⁻¹, hb, ?_⟩
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < r₀ ∧ r < δ ∧ |(b : ℝ)|⁻¹ * r < δ :=
    eventually_nhdsWithin_of_eventually_nhds (((eventually_lt_nhds hr₀).and (eventually_lt_nhds hδ)).and
      ((continuous_const_mul _).tendsto' 0 0 (mul_zero _) |>.eventually_lt_const hδ) |>.mono
        fun _ h => ⟨h.1.1, h.1.2, h.2⟩)
  filter_upwards [hsmall] with r ⟨hr₁, hr₂, hr₃⟩
  ext z
  simp only [annulus, mem_inter_iff, mem_image, mem_prod, mem_univ, true_and, mem_Icc, ← abs_le,
    Prod.exists]
  constructor
  · rintro ⟨⟨t, x, hx, rfl⟩, t', x', hx', heq⟩
    obtain ⟨k, hk⟩ := hfar t t' x x' (hx.trans_lt hr₁) (hx'.trans_lt hr₁) heq.symm
    have h1 : T 0 (s + (t - s - k * (2 * Real.pi)), x) = T 0 (t, x) := by
      rw [← ThinTube.apply_add_int_mul (T.periodic 0) _ k]
      congr 2
      ring
    refine ⟨t - s - k * (2 * Real.pi), x, ⟨?_, hx⟩, h1⟩
    rw [hex _ _ hk (hx.trans_lt hr₂), ← heq] at h1
    have h2 := Complex.ofReal_injective (T'.disc_eq_of_apply_eq h1)
    rwa [← h2, abs_mul, ← le_inv_mul_iff₀ hb'] at hx'
  · rintro ⟨u, x, ⟨hu, hx⟩, rfl⟩
    refine ⟨⟨s + u, x, hx, rfl⟩, s' + a * x, b * u, ?_,
      (hex u x (hu.trans_lt hr₃) (hx.trans_lt hr₂)).symm⟩
    rwa [abs_mul, ← le_inv_mul_iff₀ hb']

end Published2.PlumbedTubes.Sanity
