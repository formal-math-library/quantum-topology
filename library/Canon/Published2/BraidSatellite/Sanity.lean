/-
Checks on satellites of a knot.
-/
import Canon.Knot.SatelliteLink
import Canon.Knot.Transverse.BraidAxis
import Canon.Lemmas.FoamCategories.Kirby.UnknotTube
import Canon.Lemmas.Links2.BraidSatellite
import Canon.Published2.BraidSatellite

/-!
# Satellites of a knot: checks

The companion itself, in both directions, its parallels and its cables are satellites, and so is a
small circle that bounds a disc in the annulus.  A satellite is determined by the tube and the
pattern and lies in the open tube, so the parallel on the boundary of the tube is none.  When the
pattern is a closed braid, a component that runs `n` times along the companion meets every meridian
disc `n` times.  In the 3-sphere these are the satellites in the sense of `Knot.IsSatelliteLink`.
Around the round circle of space the satellites by closed braids are closed braids about its axis.
-/

namespace Published2.BraidSatelliteTest

open Published2.BraidSatellite Knot
open scoped Manifold ContDiff

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {m : ℕ}
  {K : Link (𝓡 3) M 1}

/-- The companion is its satellite with the core of the solid torus as pattern. -/
theorem isSatellite_companion (T : Tube K) : IsSatellite T (fun _ t => (t, 0)) K where
  contDiff_pattern _ := contDiff_id.prodMk contDiff_const
  norm_place_lt_one _ _ := by simp
  apply_eq i t := by rw [T.core, Subsingleton.elim i 0]

/-- The pattern run backwards gives the satellite run backwards. -/
theorem isSatellite_reverse {T : Tube K} {Q : Fin m → ℝ → ℝ × ℂ} {S : Link (𝓡 3) M m}
    (h : IsSatellite T Q S) : IsSatellite T (fun i t => Q i (-t)) S.reverse where
  contDiff_pattern i := (h.contDiff_pattern i).comp contDiff_neg
  norm_place_lt_one i t := h.norm_place_lt_one i (-t)
  apply_eq i t := h.apply_eq i (-t)

/-- The tube and the pattern determine the satellite. -/
theorem isSatellite_unique {T : Tube K} {Q : Fin m → ℝ → ℝ × ℂ} {S S' : Link (𝓡 3) M m}
    (h : IsSatellite T Q S) (h' : IsSatellite T Q S') : S = S' :=
  Link.ext fun i t => (h.apply_eq i t).trans (h'.apply_eq i t).symm

/-- A closed braid whose strands stand still in the disc gives parallels of the companion. -/
theorem exists_parallels (T : Tube K) {z : Fin m → ℂ} (hz : Function.Injective z)
    (hb : ∀ i, ‖z i‖ < 1) : ∃ S : Link (𝓡 3) M m,
      IsSatellite T (fun i t => (t, z i)) S ∧ ∀ i t, S i t = T 0 (t, z i) := by
  obtain ⟨S, hS⟩ := exists_isSatellite T (n := fun _ => 1) (w := fun i _ => z i)
    (fun _ => one_pos) (fun _ => contDiff_const) (fun _ _ => rfl) (fun i _ => hb i)
    fun i j s t h e => ⟨hz e, by simpa using h⟩
  exact ⟨S, by simpa using hS, fun i t => by simp [hS.apply_eq]⟩

/-- The cable that runs twice along the companion while it turns once around it. -/
theorem exists_cable (T : Tube K) : ∃ S : Link (𝓡 3) M 1,
    IsSatellite T (fun _ t => (2 * t, Complex.exp (t * Complex.I) / 2)) S ∧
      ∀ t, S 0 t = T 0 (2 * t, Complex.exp (t * Complex.I) / 2) := by
  have hp : Function.Periodic (fun t : ℝ => Complex.exp (t * Complex.I) / 2) (2 * Real.pi) := by
    intro t
    simp only
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hb : ∀ t : ℝ, ‖Complex.exp (t * Complex.I) / 2‖ < 1 := fun t => by
    rw [norm_div, Complex.norm_exp_ofReal_mul_I]
    norm_num
  obtain ⟨S, hS⟩ := exists_isSatellite T (n := fun _ : Fin 1 => 2)
    (w := fun _ t => Complex.exp (t * Complex.I) / 2) (fun _ => two_pos)
    (fun _ => Tube.contDiff_cexp_mul_I.div_const 2) (fun _ => hp) (fun _ => hb)
    fun i j s t h e => by
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
        (show Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I) by simpa using e)
      refine ⟨Subsingleton.elim i j, k, ?_⟩
      have h2 : ((s - t : ℝ) : ℂ) * Complex.I = ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast
        linear_combination hk
      exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h2)
  exact ⟨S, by simpa using hS, fun t => by rw [hS.apply_eq, Nat.cast_ofNat]⟩

/-- A small circle that bounds a disc in the annulus is a pattern: its satellite does not run along
the companion. -/
theorem exists_smallCircle (T : Tube K) : ∃ S : Link (𝓡 3) M 1,
    IsSatellite T (fun _ t => (Real.sin t, (Real.cos t : ℂ) / 2)) S := by
  refine (exists_isSatellite_iff T).2 ⟨fun _ => Real.contDiff_sin.prodMk
    ((Complex.ofRealCLM.contDiff.comp Real.contDiff_cos).div_const 2), fun _ t => ?_,
    fun _ t => ⟨0, by simp⟩, fun _ t h => ?_, fun i j s t ⟨k, hk⟩ h => ⟨Subsingleton.elim i j, ?_⟩⟩
  · rw [norm_div, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs]
    linarith [Real.abs_cos_le_one t]
  · rw [(HasDerivAt.prodMk (Real.hasDerivAt_sin t)
      ((Real.hasDerivAt_cos t).ofReal_comp.div_const 2)).deriv, Prod.mk_eq_zero] at h
    have h2 : Real.sin t = 0 := Complex.ofReal_injective (by simpa using h.2)
    simpa [h.1, h2] using Real.sin_sq_add_cos_sq t
  · have hc : Real.cos s = Real.cos t := Complex.ofReal_injective (by simpa using h)
    have hk0 : k = 0 := by
      have h1 := Real.two_le_pi
      have h2 : |(k : ℝ) * (2 * Real.pi)| ≤ 2 := by
        rw [← hk]
        exact (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one s, Real.abs_sin_le_one t])
      by_contra hk0
      have h3 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at h2
      nlinarith
    obtain ⟨l, hl⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj hc (by simpa [hk0, sub_eq_zero] using hk))
    exact ⟨l, by rw [hl, mul_comm]⟩

/-- A satellite lies in the open tube. -/
theorem mem_openTube {T : Tube K} {Q : Fin m → ℝ → ℝ × ℂ} {S : Link (𝓡 3) M m}
    (h : IsSatellite T Q S) (i : Fin m) (t : ℝ) : S i t ∈ T.openTube :=
  Set.mem_iUnion.2 ⟨0, Q i t, ⟨trivial, by simpa using h.norm_place_lt_one i t⟩,
    (h.apply_eq i t).symm⟩

/-- The parallel on the boundary of the tube is no satellite in this tube. -/
theorem not_isSatellite_parallel (T : Tube K) (Q : Fin 1 → ℝ → ℝ × ℂ) :
    ¬ IsSatellite T Q (T.parallel 0) := fun h => by
  have h1 : (1 : ℂ) = (Q 0 0).2 := T.disc_eq_of_apply_eq (h.apply_eq 0 0)
  simpa [← h1] using h.norm_place_lt_one 0 0

/-- When the component `i` of the pattern is a closed braid that runs `n` times along the torus, the
component `i` of the satellite meets every meridian disc of the tube `n` times. -/
theorem ncard_meridianDisc {T : Tube K} {Q : Fin m → ℝ → ℝ × ℂ} {S : Link (𝓡 3) M m}
    (h : IsSatellite T Q S) {i : Fin m} {n : ℕ} (hn0 : 0 < n) {w : ℝ → ℂ}
    (hQ : ∀ t, Q i t = (n * t, w t)) {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    {t ∈ Set.Ico 0 (2 * Real.pi) | ∃ z, S i t = T 0 (θ, z)}.ncard = n := by
  have hp := Real.two_pi_pos
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have e : {t ∈ Set.Ico 0 (2 * Real.pi) | ∃ z, S i t = T 0 (θ, z)} =
      ((Finset.range n).image fun k : ℕ => (θ + k * (2 * Real.pi)) / n : Finset ℝ) := by
    ext t
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨ht, z, hz⟩
      obtain ⟨-, -, k, hk⟩ := T.injective ((hQ t ▸ h.apply_eq i t).symm.trans hz)
      have hk0 : (-1 : ℝ) < k := by
        nlinarith [mul_nonneg hn.le ht.1, hθ.2]
      have hk1 : (k : ℝ) < n := by
        nlinarith [mul_lt_mul_of_pos_left ht.2 hn, hθ.1]
      have hk0' : 0 ≤ k := by
        have : (-1 : ℤ) < k := by exact_mod_cast hk0
        omega
      lift k to ℕ using hk0'
      refine ⟨k, by exact_mod_cast hk1, ?_⟩
      rw [div_eq_iff hn.ne']
      push_cast at hk
      linarith
    · rintro ⟨k, hk, rfl⟩
      have hk1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      refine ⟨⟨div_nonneg (add_nonneg hθ.1 (by positivity)) hn.le, ?_⟩,
        w ((θ + k * (2 * Real.pi)) / n), ?_⟩
      · rw [div_lt_iff₀ hn]
        nlinarith [hθ.2]
      · have hT : Function.Periodic (fun s => T 0 (s, w ((θ + k * (2 * Real.pi)) / n)))
            (2 * Real.pi) := fun s => T.periodic 0 s _
        rw [h.apply_eq, hQ, mul_div_cancel₀ _ hn.ne']
        exact hT.nat_mul k θ
  rw [e, Set.ncard_coe_finset, Finset.card_image_of_injective, Finset.card_range]
  intro a b hab
  have := (div_left_inj' hn.ne').1 hab
  exact_mod_cast mul_right_cancel₀ hp.ne' (add_left_cancel this)

/-- In the 3-sphere the links that are isotopic to a satellite, in a tube with the given framing
that preserves the orientation, are the satellites in the sense of `Knot.IsSatelliteLink`. -/
theorem isSatelliteLink_iff {m : ℕ}
    {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {f : ℤ}
    {Q : Fin m → ℝ → ℝ × ℂ} {S : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} :
    IsSatelliteLink o K (fun _ => f) (fun _ => 0) Q S ↔
      ∃ T : Tube K, T.HasFraming 0 f ∧ T.PreservesOrientation o ∧
        ∃ S', IsSatellite T Q S' ∧ S.IsotopicB S' := by
  constructor
  · rintro ⟨hQ, hb, T, hf, ho, S', hS, h⟩
    exact ⟨T, hf 0, ho, S', ⟨hQ, hb, hS⟩, h⟩
  · rintro ⟨T, hf, ho, S', hS, h⟩
    exact ⟨hS.contDiff_pattern, hS.norm_place_lt_one, T, fun j => by rwa [Subsingleton.elim j 0],
      ho, S', hS.apply_eq, h⟩

/-- Around the round circle of space the satellites by closed braids are closed braids about the
vertical axis. -/
theorem isClosedBraidAboutAxis {n : Fin m → ℕ} (hn0 : ∀ i, 0 < n i) {w : Fin m → ℝ → ℂ}
    {S : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsSatellite FoamCat.KirbyColour.HandledUnknot.unknotTube (fun i t => (n i * t, w i t)) S) :
    S.IsClosedBraidAboutAxis := by
  intro i t
  have hw : HasDerivAt (w i) (deriv (w i) t) t :=
    ((h.contDiff_pattern i).snd.differentiable (by simp) t).hasDerivAt
  have hr : HasDerivAt (fun s => Real.exp (w i s).re)
      (Real.exp (w i t).re * (deriv (w i) t).re) t :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw).exp
  have ha : HasDerivAt (fun s : ℝ => n i * s) (n i) t := by
    simpa using (hasDerivAt_id t).const_mul (n i : ℝ)
  have hS : S i = fun s => !₂[Real.exp (w i s).re * Real.cos (n i * s),
      Real.exp (w i s).re * Real.sin (n i * s), (w i s).im] :=
    funext fun s => h.apply_eq i s
  have hd : HasDerivAt (S i) (deriv (S i) t) t :=
    (contMDiff_iff_contDiff.1 (S.contMDiff i)).differentiable (by simp) t |>.hasDerivAt
  have h0 : deriv (S i) t 0 = Real.exp (w i t).re * (deriv (w i) t).re * Real.cos (n i * t) +
      Real.exp (w i t).re * (-Real.sin (n i * t) * n i) := by
    refine ((hasDerivAt_euclidean_iff.1 hd 0).unique ?_)
    rw [hS]
    exact hr.mul ha.cos
  have h1 : deriv (S i) t 1 = Real.exp (w i t).re * (deriv (w i) t).re * Real.sin (n i * t) +
      Real.exp (w i t).re * (Real.cos (n i * t) * n i) := by
    refine ((hasDerivAt_euclidean_iff.1 hd 1).unique ?_)
    rw [hS]
    exact hr.mul ha.sin
  rw [h0, h1, hS]
  have hn : (0 : ℝ) < n i := Nat.cast_pos.2 (hn0 i)
  have : 0 < Real.exp (w i t).re ^ 2 * n i := by positivity
  convert this using 1
  simp
  linear_combination (Real.exp (w i t).re ^ 2 * n i) * Real.sin_sq_add_cos_sq (n i * t)

end Published2.BraidSatelliteTest
