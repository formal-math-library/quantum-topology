/-
Turnings of maps of solid tori along their longitudes.
-/
import Canon.Lemmas.HandleCalculus.LineField.LoopFamily
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Crosscut

/-!
# Turning of a map of the solid torus

A continuous map of the circle times the square into itself that keeps exactly the axis and is
injective on the second coordinates over the start of a loop has, along that loop, a turning of
any longitude off the axis.  Composed with a map that keeps the meridian discs and is the
identity over the start, it turns by the sum, the second turning counted with a sign.

## Main definitions

* `HandleCalculus.IsAxisMap`: the maps; `HandleCalculus.axisTurn`: the turning.

## Main results

* `HandleCalculus.IsAxisMap.exists_axisTurn_comp`: composition.
-/

noncomputable section

open Set Metric Topology Filter Canon Canon.MarkedSphere

open scoped Real

namespace HandleCalculus

/-- The map keeps the axis of the circle times the square, with the rest off it, and over the
point `q₀` its second coordinate is injective. -/
structure IsAxisMap (q₀ : Fin 2 → ℝ) (u : (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    Prop where
  continuousOn : ContinuousOn u (plSphere 1 ×ˢ plBall 2)
  snd_eq_zero : ∀ q ∈ plSphere 1, ∀ p ∈ plBall 2, (u (q, p)).2 = 0 ↔ p = 0
  injOn : InjOn (fun p ↦ (u (q₀, p)).2) (plBall 2)

/-- The turning round the axis of the image of the longitude at `p`. -/
def axisTurn (u : (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ) × (Fin 2 → ℝ)) (γ : ℝ → Fin 2 → ℝ)
    (p : Fin 2 → ℝ) : ℂ :=
  Complex.logChange fun t : unitInterval ↦ toComplex (u (γ t, p)).2

/-- The point of the square with the given complex coordinate. -/
theorem symm_mem_plBall {z : ℂ} (hz : ‖z‖ ≤ 1) : toComplex.symm z ∈ plBall 2 := fun i ↦ by
  fin_cases i
  · simpa [toComplex] using (Complex.abs_re_le_norm z).trans hz
  · simpa [toComplex] using (Complex.abs_im_le_norm z).trans hz

variable {q₀ : Fin 2 → ℝ} {u v : (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ) × (Fin 2 → ℝ)}
  {γ : ℝ → Fin 2 → ℝ}

namespace IsAxisMap

variable (hu : IsAxisMap q₀ u) (hγc : ContinuousOn γ (Icc 0 1))
  (hγm : MapsTo γ (Icc 0 1) (plSphere 1)) (hγ0 : γ 0 = q₀) (hγ1 : γ 1 = q₀)

include hu hγm in
/-- The image of a longitude off the axis misses it. -/
theorem toComplex_ne_zero {p : Fin 2 → ℝ} (hp : p ∈ plBall 2) (hp0 : p ≠ 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : toComplex (u (γ t, p)).2 ≠ 0 := fun e ↦
  hp0 ((hu.snd_eq_zero _ (hγm ht) p hp).1 (toComplex.injective (e.trans (map_zero _).symm)))

include hu hγc hγm in
/-- The image of a longitude is continuous. -/
theorem continuousOn_longitude {S : Set (ℝ × (Fin 2 → ℝ))} (hS : S ⊆ Icc 0 1 ×ˢ plBall 2) :
    ContinuousOn (fun w : ℝ × (Fin 2 → ℝ) ↦ toComplex (u (γ w.1, w.2)).2) S :=
  toComplex.continuous.comp_continuousOn (continuous_snd.comp_continuousOn
    (hu.continuousOn.comp ((hγc.comp continuousOn_fst fun _ hw ↦ (hS hw).1).prodMk continuousOn_snd)
      fun _ hw ↦ ⟨hγm (hS hw).1, (hS hw).2⟩))

include hu hγc hγm hγ0 hγ1 in
/-- Longitudes on one radius turn alike. -/
theorem axisTurn_smul {p : Fin 2 → ℝ} (hp : p ∈ plBall 2) (hp0 : p ≠ 0) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) : axisTurn u γ (s • p) = axisTurn u γ p := by
  let G : unitInterval × unitInterval → ℂ := fun w ↦
    toComplex (u (γ w.1, (s + w.2 * (1 - s)) • p)).2
  have hmem : ∀ w : unitInterval × unitInterval, (s + (w.2 : ℝ) * (1 - s)) ∈ Ioc (0 : ℝ) 1 :=
    fun w ↦ ⟨by nlinarith [hs.1, hs.2, w.2.2.1], by nlinarith [hs.1, hs.2, w.2.2.2]⟩
  have hball : ∀ c ∈ Ioc (0 : ℝ) 1, c • p ∈ plBall 2 := fun c hc i ↦ by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc.1]
    exact mul_le_one₀ hc.2 (abs_nonneg _) (hp i)
  have hG : Continuous G := (hu.continuousOn_longitude hγc hγm subset_rfl).comp_continuous
    (f := fun w : unitInterval × unitInterval ↦ ((w.1 : ℝ), (s + (w.2 : ℝ) * (1 - s)) • p))
    (by fun_prop) fun w ↦ ⟨w.1.2, hball _ (hmem w)⟩
  have key := Complex.logChange_boundary hG fun w ↦ hu.toComplex_ne_zero hγm (hball _ (hmem w))
    (smul_ne_zero (hmem w).1.ne' hp0) w.1.2
  have hside : (fun c ↦ G (1, c)) = fun c ↦ G (0, c) := funext fun c ↦ by simp [G, hγ0, hγ1]
  rw [hside] at key
  have e0 : (fun t ↦ G (t, 0)) = fun t : unitInterval ↦ toComplex (u (γ t, s • p)).2 :=
    funext fun t ↦ by simp [G]
  have e1 : (fun t ↦ G (t, 1)) = fun t : unitInterval ↦ toComplex (u (γ t, p)).2 :=
    funext fun t ↦ by simp [G]
  rw [e0, e1] at key
  unfold axisTurn
  linear_combination key

include hu hγc hγm hγ0 hγ1 in
/-- **The law along the loop.**  There are a sign and an integer, the latter the turning of every
longitude, by which the turning of closed curves near the axis changes. -/
theorem exists_law : ∃ m n : ℤ, (m = 1 ∨ m = -1) ∧
    ((∀ p ∈ plBall 2, (u (q₀, p)).2 = p) → m = 1) ∧
    (∀ p ∈ plBall 2, p ≠ 0 → axisTurn u γ p = n * (2 * π * Complex.I)) ∧
    ∀ a : unitInterval → ℂ, Continuous a → (∀ s, a s ∈ ball (0 : ℂ) 1 \ {0}) → a 1 = a 0 →
      Complex.logChange (fun s ↦ toComplex (u (γ s, toComplex.symm (a s))).2) =
        m * Complex.logChange a + n * (2 * π * Complex.I) := by
  have hball : ∀ z ∈ ball (0 : ℂ) 1, toComplex.symm z ∈ plBall 2 := fun z hz ↦
    symm_mem_plBall (mem_ball_zero_iff.1 hz).le
  obtain ⟨m, n, hm, hone, hlaw, -⟩ := Complex.exists_loop_law one_pos
    (F := fun w ↦ toComplex (u (γ w.1, toComplex.symm w.2)).2)
    ((hu.continuousOn_longitude hγc hγm subset_rfl).comp
      (continuous_fst.prodMk (toComplex.symm.continuous.comp continuous_snd)).continuousOn
      fun w hw ↦ ⟨hw.1, hball _ hw.2⟩)
    (fun t ht z hz ↦ hu.toComplex_ne_zero hγm (hball z hz.1)
      (fun e ↦ hz.2 (toComplex.symm.injective (e.trans (map_zero _).symm))) ht)
    (fun a ha b hb e ↦ toComplex.symm.injective
      (hu.injOn (hball a ha) (hball b hb) (toComplex.injective (by simpa [hγ0] using e))))
    (by simp [hγ0, (hu.snd_eq_zero _ (hγ0 ▸ hγm (left_mem_Icc.2 zero_le_one)) 0
      (fun i ↦ by simp)).2 rfl])
    fun z _ ↦ by simp [hγ0, hγ1]
  refine ⟨m, n, hm, fun hid ↦ hone ⟨0, left_mem_Icc.2 zero_le_one, fun z hz ↦ by
    simp [hγ0, hid _ (hball z hz)]⟩, fun p hp hp0 ↦ ?_, hlaw⟩
  obtain ⟨s, hs, hsn⟩ : ∃ s ∈ Ioc (0 : ℝ) 1, ‖toComplex (s • p)‖ < 1 := by
    refine ⟨(‖toComplex p‖ + 2)⁻¹, ⟨inv_pos.2 (by positivity),
      inv_le_one_of_one_le₀ (by linarith [norm_nonneg (toComplex p)])⟩, ?_⟩
    rw [map_smul, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_lt_iff₀ (by positivity), mul_one]
    linarith
  have hne : toComplex (s • p) ≠ 0 := fun e ↦
    smul_ne_zero hs.1.ne' hp0 (toComplex.injective (e.trans (map_zero _).symm))
  have := hlaw (fun _ ↦ toComplex (s • p)) continuous_const
    (fun _ ↦ ⟨mem_ball_zero_iff.2 hsn, hne⟩) rfl
  rw [Complex.logChange_const hne, mul_zero, zero_add] at this
  rw [← hu.axisTurn_smul hγc hγm hγ0 hγ1 hp hp0 hs, ← this]
  simp only [axisTurn, ContinuousLinearEquiv.symm_apply_apply]

include hu in
/-- A composite with a map that keeps the meridian discs and is the identity over `q₀`. -/
theorem comp (hv : IsAxisMap q₀ v)
    (hvm : MapsTo v (plSphere 1 ×ˢ plBall 2) (plSphere 1 ×ˢ plBall 2))
    (hvq : ∀ p ∈ plBall 2, v (q₀, p) = (q₀, p)) : IsAxisMap q₀ (u ∘ v) where
  continuousOn := hu.continuousOn.comp hv.continuousOn hvm
  snd_eq_zero q hq p hp := by
    obtain ⟨h1, h2⟩ := hvm (mk_mem_prod hq hp)
    rw [Function.comp_apply, show v (q, p) = ((v (q, p)).1, (v (q, p)).2) from rfl,
      hu.snd_eq_zero _ h1 _ h2, hv.snd_eq_zero q hq p hp]
  injOn a ha b hb e := by
    simp only [Function.comp_apply, hvq a ha, hvq b hb] at e
    exact hu.injOn ha hb e

include hu hγc hγm hγ0 hγ1 in
/-- **Composition.** -/
theorem exists_axisTurn_comp : ∃ m : ℤ, (m = 1 ∨ m = -1) ∧
    ((∀ p ∈ plBall 2, (u (q₀, p)).2 = p) → m = 1) ∧
    ∀ v, IsAxisMap q₀ v → MapsTo v (plSphere 1 ×ˢ plBall 2) (plSphere 1 ×ˢ plBall 2) →
      (∀ q ∈ plSphere 1, ∀ p ∈ plBall 2, (v (q, p)).1 = q) →
      (∀ p ∈ plBall 2, v (q₀, p) = (q₀, p)) →
      ∀ p ∈ plBall 2, p ≠ 0 →
        axisTurn (u ∘ v) γ p = m * axisTurn v γ p + axisTurn u γ p := by
  obtain ⟨m, n, hm, hone, hn, hlaw⟩ := hu.exists_law hγc hγm hγ0 hγ1
  refine ⟨m, hm, hone, fun v hv hvm hvf hvq p hp hp0 ↦ ?_⟩
  have hcont := hv.continuousOn_longitude hγc hγm (S := Icc 0 1 ×ˢ plBall 2) subset_rfl
  -- a short radius whose images stay near the axis
  have hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ w : ℝ × ℝ in 𝓝 (0, t),
      w.2 ∈ Icc (0 : ℝ) 1 → w.1 ∈ Icc (0 : ℝ) 1 → ‖toComplex (v (γ w.2, w.1 • p)).2‖ < 1 := by
    intro t ht
    have hball : ∀ c ∈ Icc (0 : ℝ) 1, c • p ∈ plBall 2 := fun c hc i ↦ by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc.1]
      exact mul_le_one₀ hc.2 (abs_nonneg _) (hp i)
    have h0 : toComplex (v (γ t, (0 : ℝ) • p)).2 = 0 := by
      rw [zero_smul, (hv.snd_eq_zero _ (hγm ht) 0 fun i ↦ by simp).2 rfl, map_zero]
    have hc : ContinuousOn (fun w : ℝ × ℝ ↦ toComplex (v (γ w.2, w.1 • p)).2)
        (Icc (0 : ℝ) 1 ×ˢ Icc 0 1) :=
      hcont.comp (f := fun w : ℝ × ℝ ↦ (w.2, w.1 • p)) (by fun_prop)
        fun w hw ↦ ⟨hw.2, hball _ hw.1⟩
    have hev := (hc (0, t) ⟨left_mem_Icc.2 zero_le_one, ht⟩).norm.eventually_lt_const
      (show ‖toComplex (v (γ t, (0 : ℝ) • p)).2‖ < 1 by rw [h0, norm_zero]; exact one_pos)
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with w hw h1 h2
    exact hw ⟨h2, h1⟩
  obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff.1
    (isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun s t ↦ t ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 →
        ‖toComplex (v (γ t, s • p)).2‖ < 1) hloc)
  obtain ⟨s, hs, hsδ⟩ : ∃ s ∈ Ioc (0 : ℝ) 1, s < δ :=
    ⟨min (δ / 2) 1, ⟨by positivity, min_le_right _ _⟩,
      (min_le_left _ _).trans_lt (half_lt_self hδ)⟩
  have hsmall : ∀ t : unitInterval, ‖toComplex (v (γ t, s • p)).2‖ < 1 := fun t ↦
    hev (by rw [dist_zero_right, Real.norm_of_nonneg hs.1.le]; exact hsδ) t t.2 t.2
      (Ioc_subset_Icc_self hs)
  have hsp : s • p ∈ plBall 2 := fun i ↦ by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs.1]
    exact mul_le_one₀ hs.2 (abs_nonneg _) (hp i)
  have hsp0 : s • p ≠ 0 := smul_ne_zero hs.1.ne' hp0
  have hkey := hlaw (fun t ↦ toComplex (v (γ t, s • p)).2)
    (hcont.comp_continuous (f := fun t : unitInterval ↦ ((t : ℝ), s • p)) (by fun_prop)
      fun t ↦ ⟨t.2, hsp⟩)
    (fun t ↦ ⟨mem_ball_zero_iff.2 (hsmall t), hv.toComplex_ne_zero hγm hsp hsp0 t.2⟩)
    (by simp [hγ0, hγ1])
  have he : axisTurn (u ∘ v) γ (s • p) =
      Complex.logChange fun t : unitInterval ↦
        toComplex (u (γ t, toComplex.symm (toComplex (v (γ t, s • p)).2))).2 :=
    congrArg Complex.logChange (funext fun t ↦ by
      rw [toComplex.symm_apply_apply, Function.comp_apply,
        ← Prod.mk.eta (p := v (γ t, s • p)), hvf _ (hγm t.2) _ hsp])
  rw [← (hu.comp hv hvm hvq).axisTurn_smul hγc hγm hγ0 hγ1 hp hp0 hs, he, hkey,
    ← hn p hp hp0, ← hv.axisTurn_smul hγc hγm hγ0 hγ1 hp hp0 hs]
  rfl

end IsAxisMap

end HandleCalculus

end
