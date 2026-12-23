import Canon.TangleGeneral.Generation.Proofs.StepLocal.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Bent points of families of curves

A curve is bent at a point, for a covector there and a horizontal one, when both are positive on
the same velocities and, if the derivative of the slope of the height vanishes there, its second
derivative is positive in this sense.  Bent points form an open set in every continuous family,
and near one of them each member has at most one inflection of the slope and, for each sign, at
most one level point at which the derivative of the slope has it or vanishes; where a member has a
level inflection there, its height is injective.

## Main definitions

* `TangleGeneral.Generation.IsBentAt A y w ξ`, `IsInflectionAt A y`, `IsLevelAt ε A y`.

## Main results

* `TangleGeneral.Generation.exists_bentWindow`: what holds near a bent point of a family.
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ}

/-- The curve is bent at the point: the covectors have the same sign on its velocities, and where
the derivative of the slope vanishes the second one is positive in this sense. -/
def IsBentAt (A : Set (Fin (k + 1) → ℝ)) (y w : Fin (k + 1) → ℝ) (ξ : Fin k → ℝ) : Prop :=
  ∀ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → c 0 = y → deriv c 0 ≠ 0 →
    (∀ᶠ t in 𝓝 0, c t ∈ A) → 0 < (w ⬝ᵥ deriv c 0) * (ξ ⬝ᵥ horizontalCoords (deriv c 0)) ∧
      (deriv (pathSlope c) 0 = 0 → 0 < (w ⬝ᵥ deriv c 0) * deriv (deriv (pathSlope c)) 0)

/-- The derivative of the slope vanishes at the point. -/
def IsInflectionAt (A : Set (Fin (k + 1) → ℝ)) (y : Fin (k + 1) → ℝ) : Prop :=
  ∀ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → c 0 = y → deriv c 0 ≠ 0 →
    (∀ᶠ t in 𝓝 0, c t ∈ A) → deriv (pathSlope c) 0 = 0

/-- The slope vanishes at the point and its derivative has the sign, or vanishes. -/
def IsLevelAt (ε : ℝ) (A : Set (Fin (k + 1) → ℝ)) (y : Fin (k + 1) → ℝ) : Prop :=
  ∀ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → c 0 = y → deriv c 0 ≠ 0 →
    (∀ᶠ t in 𝓝 0, c t ∈ A) → pathSlope c 0 = 0 ∧ 0 ≤ ε * deriv (pathSlope c) 0

section Congr

variable {A A' : Set (Fin (k + 1) → ℝ)} {y w : Fin (k + 1) → ℝ} {ξ : Fin k → ℝ} {ε : ℝ}

/-- Parameters in a set near a point are parameters in a set equal to it there. -/
theorem eventually_mem_of_congr_nhds (hA : ∀ᶠ z in 𝓝 y, z ∈ A' → z ∈ A)
    {c : ℝ → Fin (k + 1) → ℝ} (hc : ContDiffAt ℝ ∞ c 0) (h0 : c 0 = y)
    (hA' : ∀ᶠ t in 𝓝 0, c t ∈ A') : ∀ᶠ t in 𝓝 0, c t ∈ A := by
  filter_upwards [hA', (h0 ▸ hc.continuousAt.tendsto).eventually hA] with t ht hzA
  exact hzA ht

/-- Being bent only depends on the set near the point. -/
theorem IsBentAt.congr_nhds (h : IsBentAt A y w ξ) (hA : ∀ᶠ z in 𝓝 y, z ∈ A' → z ∈ A) :
    IsBentAt A' y w ξ :=
  fun c hc h0 hd hA' ↦ h c hc h0 hd (eventually_mem_of_congr_nhds hA hc h0 hA')

/-- Being an inflection only depends on the set near the point. -/
theorem IsInflectionAt.congr_nhds (h : IsInflectionAt A y)
    (hA : ∀ᶠ z in 𝓝 y, z ∈ A' → z ∈ A) : IsInflectionAt A' y :=
  fun c hc h0 hd hA' ↦ h c hc h0 hd (eventually_mem_of_congr_nhds hA hc h0 hA')

/-- Being level only depends on the set near the point. -/
theorem IsLevelAt.congr_nhds (h : IsLevelAt ε A y) (hA : ∀ᶠ z in 𝓝 y, z ∈ A' → z ∈ A) :
    IsLevelAt ε A' y :=
  fun c hc h0 hd hA' ↦ h c hc h0 hd (eventually_mem_of_congr_nhds hA hc h0 hA')

end Congr

/-- On an interval on which the derivative of a function is injective or does not vanish, it has
one zero at which this derivative has a given sign or vanishes. -/
theorem eq_of_deriv_sign {f : ℝ → ℝ} {a b a₀ δ ε : ℝ}
    (ha : a ∈ Ioo (a₀ - δ) (a₀ + δ)) (hb : b ∈ Ioo (a₀ - δ) (a₀ + δ))
    (hf : ∀ t ∈ Ioo (a₀ - δ) (a₀ + δ), DifferentiableAt ℝ f t)
    (hshape : (∀ t ∈ Ioo (a₀ - δ) (a₀ + δ), deriv f t ≠ 0) ∨
      StrictMonoOn (deriv f) (Ioo (a₀ - δ) (a₀ + δ)) ∨
      StrictAntiOn (deriv f) (Ioo (a₀ - δ) (a₀ + δ)))
    (h : f a = f b) (hε : ε ≠ 0) (hεa : 0 ≤ ε * deriv f a) (hεb : 0 ≤ ε * deriv f b) :
    a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha h.symm hεb hεa (le_of_not_ge hab)).symm
  by_contra hne
  have hlt := hab.lt_of_ne hne
  have hsub : Icc a b ⊆ Ioo (a₀ - δ) (a₀ + δ) := fun t ht ↦
    ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
  obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hlt
    (fun t ht ↦ (hf t (hsub ht)).continuousAt.continuousWithinAt) h
  have hcI := hsub (Ioo_subset_Icc_self hc)
  rcases hshape with hne' | hm | hm
  · exact hne' c hcI hc0
  · have h₁ : deriv f a < 0 := hc0 ▸ hm ha hcI hc.1
    have h₂ : 0 < deriv f b := hc0 ▸ hm hcI hb hc.2
    rcases hε.lt_or_gt with he | he
    · exact (mul_neg_of_neg_of_pos he h₂).not_ge hεb
    · exact (mul_neg_of_pos_of_neg he h₁).not_ge hεa
  · have h₁ : 0 < deriv f a := hc0 ▸ hm ha hcI hc.1
    have h₂ : deriv f b < 0 := hc0 ▸ hm hcI hb hc.2
    rcases hε.lt_or_gt with he | he
    · exact (mul_neg_of_neg_of_pos he h₁).not_ge hεa
    · exact (mul_neg_of_pos_of_neg he h₂).not_ge hεb

/-- On an interval on which the derivative of the slope is strictly monotone, a height whose slope
has a zero at which this derivative vanishes is injective. -/
theorem injOn_of_slope {h f f₁ r : ℝ → ℝ} {a₀ δ b : ℝ} (hb : b ∈ Ioo (a₀ - δ) (a₀ + δ))
    (hh : ∀ t ∈ Ioo (a₀ - δ) (a₀ + δ), HasDerivAt h (f t * r t) t)
    (hr : ∀ t ∈ Ioo (a₀ - δ) (a₀ + δ), 0 < r t)
    (hf : ∀ t ∈ Ioo (a₀ - δ) (a₀ + δ), HasDerivAt f (f₁ t) t) (h0 : f b = 0) (h1 : f₁ b = 0)
    (hm : StrictMonoOn f₁ (Ioo (a₀ - δ) (a₀ + δ)) ∨ StrictAntiOn f₁ (Ioo (a₀ - δ) (a₀ + δ))) :
    InjOn h (Ioo (a₀ - δ) (a₀ + δ)) := by
  set I := Ioo (a₀ - δ) (a₀ + δ)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, ∀ t ∈ I, t ≠ b → 0 < σ * f₁ t * (t - b) := by
    rcases hm with hm | hm
    · refine ⟨1, fun t ht hne ↦ ?_⟩
      rcases hne.lt_or_gt with hlt | hlt
      · exact mul_pos_of_neg_of_neg (by simpa [h1] using hm ht hb hlt) (sub_neg.2 hlt)
      · exact mul_pos (by simpa [h1] using hm hb ht hlt) (sub_pos.2 hlt)
    · refine ⟨-1, fun t ht hne ↦ ?_⟩
      rcases hne.lt_or_gt with hlt | hlt
      · exact mul_pos_of_neg_of_neg (by simpa [h1] using hm ht hb hlt) (sub_neg.2 hlt)
      · exact mul_pos (by simpa [h1] using hm hb ht hlt) (sub_pos.2 hlt)
  -- off the zero the slope has the sign
  have hpos : ∀ t ∈ I, t ≠ b → 0 < σ * f t := by
    intro t ht hne
    have key : ∀ u v, u ∈ I → v ∈ I → u < v → ∃ c ∈ Ioo u v, f v - f u = f₁ c * (v - u) :=
      fun u v hu hv huv ↦ by
        have hs : Icc u v ⊆ I := fun c hc ↦ ⟨hu.1.trans_le hc.1, hc.2.trans_lt hv.2⟩
        obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope f f₁ huv
          (fun c hc ↦ (hf c (hs hc)).continuousAt.continuousWithinAt)
          fun c hc ↦ hf c (hs (Ioo_subset_Icc_self hc))
        exact ⟨c, hc, by rw [hce, div_mul_cancel₀ _ (sub_pos.2 huv).ne']⟩
    rcases hne.lt_or_gt with hlt | hlt
    · obtain ⟨c, hc, hce⟩ := key t b ht hb hlt
      rw [h0, zero_sub] at hce
      have hneg := neg_of_mul_pos_left (hσ c ⟨ht.1.trans hc.1, hc.2.trans hb.2⟩ hc.2.ne)
        (sub_nonpos.2 hc.2.le)
      rw [← neg_neg (f t), hce, mul_neg, neg_pos, ← mul_assoc]
      exact mul_neg_of_neg_of_pos hneg (sub_pos.2 hlt)
    · obtain ⟨c, hc, hce⟩ := key b t hb ht hlt
      rw [h0, sub_zero] at hce
      rw [hce, ← mul_assoc]
      exact mul_pos (pos_of_mul_pos_left (hσ c ⟨hb.1.trans hc.1, hc.2.trans ht.2⟩ hc.1.ne')
        (sub_nonneg.2 hc.1.le)) (sub_pos.2 hlt)
  -- so the height is strictly monotone on either side
  have hmon : ∀ J ⊆ I, Convex ℝ J → b ∉ interior J → StrictMonoOn (fun t ↦ σ * h t) J :=
    fun J hJ hJc hbJ ↦ strictMonoOn_of_deriv_pos hJc
      (fun t ht ↦ ((hh t (hJ ht)).const_mul σ).continuousAt.continuousWithinAt) fun t ht ↦ by
        have htI := hJ (interior_subset ht)
        rw [((hh t htI).const_mul σ).deriv, ← mul_assoc]
        exact mul_pos (hpos t htI fun e ↦ hbJ (e ▸ ht)) (hr t htI)
  have hl := hmon (I ∩ Iic b) inter_subset_left ((convex_Ioo _ _).inter (convex_Iic b)) (by simp)
  have hr' := hmon (I ∩ Ici b) inter_subset_left ((convex_Ioo _ _).inter (convex_Ici b)) (by simp)
  have hmono : StrictMonoOn (fun t ↦ σ * h t) I := fun t ht u hu htu ↦ by
    rcases le_total u b with hub | hub
    · exact hl ⟨ht, htu.le.trans hub⟩ ⟨hu, hub⟩ htu
    rcases lt_or_ge t b with htb | htb
    · exact (hl ⟨ht, htb.le⟩ ⟨hb, self_mem_Iic⟩ htb).trans_le
        (hr'.monotoneOn ⟨hb, self_mem_Ici⟩ ⟨hu, hub⟩ hub)
    · exact hr' ⟨ht, htb⟩ ⟨hu, hub⟩ htu
  exact fun t ht u hu e ↦ hmono.injOn ht hu (congrArg (σ * ·) e)

/-- A translation of a parameter translates the slope and its derivatives. -/
theorem pathSlope_translate (G : ℝ → Fin (k + 1) → ℝ) (a : ℝ) :
    deriv (fun t ↦ G (a + t)) 0 = deriv G a ∧
      pathSlope (fun t ↦ G (a + t)) 0 = pathSlope G a ∧
      deriv (pathSlope fun t ↦ G (a + t)) 0 = deriv (pathSlope G) a ∧
      deriv (deriv (pathSlope fun t ↦ G (a + t))) 0 = deriv (deriv (pathSlope G)) a := by
  have hs : pathSlope (fun t ↦ G (a + t)) = fun t ↦ pathSlope G (a + t) :=
    funext fun t ↦ congrArg vectorSlope (deriv_comp_const_add G a t)
  have hs₁ : deriv (pathSlope fun t ↦ G (a + t)) = fun t ↦ deriv (pathSlope G) (a + t) :=
    funext fun t ↦ by rw [hs, deriv_comp_const_add (pathSlope G)]
  refine ⟨by rw [deriv_comp_const_add G, add_zero], by simp only [hs, add_zero],
    by simp only [hs₁, add_zero], ?_⟩
  rw [hs₁, deriv_comp_const_add (deriv (pathSlope G)), add_zero]

section Parameter

/-! ### Bent points, inflections and level points read in one parameter

`G` is a parameter of the set near `y = G a` through which every other one factors. -/

variable {A : Set (Fin (k + 1) → ℝ)} {y : Fin (k + 1) → ℝ} {G : ℝ → Fin (k + 1) → ℝ} {a : ℝ}
  (hG : ContDiffAt ℝ ∞ G a) (hy : G a = y) (hne : deriv G a ≠ 0)
  (hA : ∀ᶠ t in 𝓝 a, G t ∈ A)
  (hfac : ∀ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → c 0 = y → deriv c 0 ≠ 0 →
    (∀ᶠ t in 𝓝 0, c t ∈ A) → ∃ α : ℝ → ℝ,
      ContDiffAt ℝ ∞ α 0 ∧ α 0 = a ∧ deriv α 0 ≠ 0 ∧ c =ᶠ[𝓝 0] G ∘ α)

include hG hy hne hA in
/-- The translate of the parameter is one of those at the point. -/
theorem translate_param :
    ContDiffAt ℝ ∞ (fun t ↦ G (a + t)) 0 ∧ (fun t ↦ G (a + t)) 0 = y ∧
      deriv (fun t ↦ G (a + t)) 0 ≠ 0 ∧ ∀ᶠ t in 𝓝 0, G (a + t) ∈ A := by
  refine ⟨ContDiffAt.comp (g := G) (0 : ℝ) (by rwa [add_zero])
    (contDiffAt_const.add contDiffAt_id), by simpa using hy,
    by rwa [(pathSlope_translate G a).1], ?_⟩
  have hcont : Continuous fun t : ℝ ↦ a + t := by fun_prop
  exact (hcont.tendsto' 0 a (add_zero a)).eventually hA

include hG hy hne hA hfac in
/-- Being bent is read in one parameter. -/
theorem isBentAt_iff_of_param {w : Fin (k + 1) → ℝ} {ξ : Fin k → ℝ} :
    IsBentAt A y w ξ ↔ 0 < (w ⬝ᵥ deriv G a) * (ξ ⬝ᵥ horizontalCoords (deriv G a)) ∧
      (deriv (pathSlope G) a = 0 → 0 < (w ⬝ᵥ deriv G a) * deriv (deriv (pathSlope G)) a) := by
  refine ⟨fun h ↦ ?_, fun h c hc h0 hd hcA ↦ ?_⟩
  · obtain ⟨hc, h0, hd, hcA⟩ := translate_param hG hy hne hA
    obtain ⟨e, -, e₁, e₂⟩ := pathSlope_translate G a
    simpa only [e, e₁, e₂] using h _ hc h0 hd hcA
  · have hh : horizontalCoords (deriv G a) ≠ 0 := fun e ↦ lt_irrefl (0 : ℝ) <| by
      simpa [e] using h.1
    obtain ⟨α, hα, hαa, hα1, he⟩ := hfac c hc h0 hd hcA
    obtain ⟨e, -, e₁, e₂⟩ := pathSlope_data_of_comp hG hh hα hαa hα1 he
    set d := deriv α 0
    refine ⟨?_, fun hz ↦ ?_⟩
    · rw [e, dotProduct_smul,
        show horizontalCoords (d • deriv G a) = d • horizontalCoords (deriv G a) from rfl,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_mul_mul_comm]
      exact mul_pos (mul_self_pos.2 hα1) h.1
    · rw [e₁] at hz
      have hz' := (mul_eq_zero.1 hz).resolve_left (abs_ne_zero.2 hα1)
      rw [e, e₂ hz', dotProduct_smul, smul_eq_mul,
        show d * (w ⬝ᵥ deriv G a) * (|d| * d * deriv (deriv (pathSlope G)) a) =
          (d * d * |d|) * ((w ⬝ᵥ deriv G a) * deriv (deriv (pathSlope G)) a) by ring]
      exact mul_pos (mul_pos (mul_self_pos.2 hα1) (abs_pos.2 hα1)) (h.2 hz')

variable (hh : horizontalCoords (deriv G a) ≠ 0)

include hG hy hne hA hfac hh in
/-- Being an inflection is read in one parameter. -/
theorem isInflectionAt_iff_of_param : IsInflectionAt A y ↔ deriv (pathSlope G) a = 0 := by
  refine ⟨fun h ↦ ?_, fun h c hc h0 hd hcA ↦ ?_⟩
  · obtain ⟨hc, h0, hd, hcA⟩ := translate_param hG hy hne hA
    exact (pathSlope_translate G a).2.2.1 ▸ h _ hc h0 hd hcA
  · obtain ⟨α, hα, hαa, hα1, he⟩ := hfac c hc h0 hd hcA
    rw [(pathSlope_data_of_comp hG hh hα hαa hα1 he).2.2.1, h, mul_zero]

include hG hy hne hA hfac hh in
/-- Being level is read in one parameter. -/
theorem isLevelAt_iff_of_param {ε : ℝ} :
    IsLevelAt ε A y ↔ pathSlope G a = 0 ∧ 0 ≤ ε * deriv (pathSlope G) a := by
  refine ⟨fun h ↦ ?_, fun h c hc h0 hd hcA ↦ ?_⟩
  · obtain ⟨hc, h0, hd, hcA⟩ := translate_param hG hy hne hA
    obtain ⟨-, e, e₁, -⟩ := pathSlope_translate G a
    simpa only [e, e₁] using h _ hc h0 hd hcA
  · obtain ⟨α, hα, hαa, hα1, he⟩ := hfac c hc h0 hd hcA
    obtain ⟨-, e, e₁, -⟩ := pathSlope_data_of_comp hG hh hα hαa hα1 he
    rw [e, e₁, h.1, mul_zero, mul_left_comm]
    exact ⟨rfl, mul_nonneg (abs_nonneg _) h.2⟩

end Parameter

/-- On an interval on which the derivative of the slope is strictly monotone or does not vanish,
the height is injective if the slope and its derivative vanish together. -/
theorem injOn_height_of_slope {G : ℝ → Fin (k + 1) → ℝ} {a₀ δ b : ℝ}
    (hb : b ∈ Ioo (a₀ - δ) (a₀ + δ))
    (hG : ∀ t ∈ Ioo (a₀ - δ) (a₀ + δ),
      ContDiffAt ℝ ∞ G t ∧ horizontalCoords (deriv G t) ≠ 0)
    (hshape : (∀ t ∈ Ioo (a₀ - δ) (a₀ + δ), deriv (pathSlope G) t ≠ 0) ∨
      StrictMonoOn (deriv (pathSlope G)) (Ioo (a₀ - δ) (a₀ + δ)) ∨
      StrictAntiOn (deriv (pathSlope G)) (Ioo (a₀ - δ) (a₀ + δ)))
    (h0 : pathSlope G b = 0) (h1 : deriv (pathSlope G) b = 0) :
    InjOn (fun t ↦ G t (Fin.last k)) (Ioo (a₀ - δ) (a₀ + δ)) := by
  refine injOn_of_slope (f := pathSlope G)
    (r := fun t ↦ √(horizontalCoords (deriv G t) ⬝ᵥ horizontalCoords (deriv G t))) hb
    (fun t ht ↦ ?_) (fun t ht ↦ Real.sqrt_pos.2 (horizontalCoords_sq_pos (hG t ht).2))
    (fun t ht ↦ ((contDiffAt_pathSlope (hG t ht).1 (hG t ht).2).differentiableAt
      (by simp)).hasDerivAt) h0 h1 (hshape.resolve_left fun h ↦ h b hb h1)
  rw [pathSlope, vectorSlope,
    div_mul_cancel₀ _ (Real.sqrt_pos.2 (horizontalCoords_sq_pos (hG t ht).2)).ne']
  exact hasDerivAt_pi.1 ((hG t ht).1.differentiableAt (by simp)).hasDerivAt (Fin.last k)

/-- A positive value, and one that is positive where a third vanishes, persist. -/
theorem eventually_pos_and_imp_pos {X : Type*} [TopologicalSpace X] {x₀ : X} {u v z : X → ℝ}
    (hu : ContinuousAt u x₀) (hv : ContinuousAt v x₀) (hz : ContinuousAt z x₀) (h₁ : 0 < u x₀)
    (h₂ : z x₀ = 0 → 0 < v x₀) : ∀ᶠ x in 𝓝 x₀, 0 < u x ∧ (z x = 0 → 0 < v x) := by
  by_cases h : z x₀ = 0
  · filter_upwards [hu.eventually_const_lt h₁, hv.eventually_const_lt (h₂ h)] with x ha hb
    exact ⟨ha, fun _ ↦ hb⟩
  · filter_upwards [hu.eventually_const_lt h₁, hz.eventually_ne h] with x ha hb
    exact ⟨ha, fun e ↦ absurd e hb⟩

variable {P : Type} [TopologicalSpace P] {S : Set ((Fin (k + 1) → ℝ) × P)}

/-- The member of a family over a parameter. -/
def fibreSet (S : Set ((Fin (k + 1) → ℝ) × P)) (s : P) : Set (Fin (k + 1) → ℝ) :=
  {y | (y, s) ∈ S}

/-- Along a parameter of a family the velocity is continuous, and where it moves horizontally so
are the slope and its first two derivatives. -/
theorem continuousOn_pathSlope_derivs {O : Set (ℝ × P)} {g : ℝ × P → Fin (k + 1) → ℝ}
    (hO : IsOpen O) (hg : IsSmoothAlongFibres g O) :
    let O' := O ∩ {q | horizontalCoords (deriv (fun a ↦ g (a, q.2)) q.1) ≠ 0}
    IsOpen O' ∧ ContinuousOn (fun q ↦ deriv (fun a ↦ g (a, q.2)) q.1) O ∧
      ContinuousOn (fun q ↦ pathSlope (fun a ↦ g (a, q.2)) q.1) O' ∧
      ContinuousOn (fun q ↦ deriv (pathSlope fun a ↦ g (a, q.2)) q.1) O' ∧
      ContinuousOn (fun q ↦ deriv (deriv (pathSlope fun a ↦ g (a, q.2))) q.1) O' := by
  intro O'
  let v : ℝ × P → Fin (k + 1) → ℝ := fun q ↦ fibreDeriv g q 1
  have hv : IsSmoothAlongFibres v O :=
    (hg.fibreDeriv hO).comp_left (ContinuousLinearMap.apply ℝ _ (1 : ℝ))
  have hgv : ∀ q ∈ O, deriv (fun a ↦ g (a, q.2)) q.1 = v q := fun q hq ↦
    (hg.hasFDerivAt hq).hasDerivAt.deriv
  have hvc : ContinuousOn (fun q ↦ deriv (fun a ↦ g (a, q.2)) q.1) O := hv.continuousOn.congr hgv
  have hO' : IsOpen O' := hvc.isOpen_inter_preimage hO isOpen_horizontalCoords_ne_zero
  have hv' : ∀ q ∈ O', horizontalCoords (v q) ≠ 0 := fun q hq ↦ hgv q hq.1 ▸ hq.2
  let f : ℝ × P → ℝ := fun q ↦ vectorSlope (v q)
  have hf : IsSmoothAlongFibres f O' :=
    (IsSmoothAlongFibres.of_contDiffOn_fst (P := P) isOpen_horizontalCoords_ne_zero
      contDiffOn_vectorSlope
      (W := {u : Fin (k + 1) → ℝ | horizontalCoords u ≠ 0} ×ˢ univ) fun q hq ↦ hq.1).comp
        (hv.mono inter_subset_left) hO'
        (isOpen_horizontalCoords_ne_zero.prod isOpen_univ) fun q hq ↦ ⟨hv' q hq, trivial⟩
  let f₁ : ℝ × P → ℝ := fun q ↦ fibreDeriv f q 1
  have hf₁ : IsSmoothAlongFibres f₁ O' :=
    (hf.fibreDeriv hO').comp_left (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
  have hline : ∀ q ∈ O', ∀ᶠ a in 𝓝 q.1, (a, q.2) ∈ O' := fun q hq ↦
    (hO'.preimage (Continuous.prodMk_left q.2)).mem_nhds hq
  have e₀ : ∀ q ∈ O', pathSlope (fun a ↦ g (a, q.2)) =ᶠ[𝓝 q.1] fun a ↦ f (a, q.2) :=
    fun q hq ↦ (hline q hq).mono fun a ha ↦ congrArg vectorSlope (hgv (a, q.2) ha.1)
  have e₁ : ∀ q ∈ O', deriv (pathSlope fun a ↦ g (a, q.2)) q.1 = f₁ q := fun q hq ↦
    (e₀ q hq).deriv_eq.trans (hf.hasFDerivAt hq).hasDerivAt.deriv
  refine ⟨hO', hvc, hf.continuousOn.congr fun q hq ↦ (e₀ q hq).self_of_nhds,
    hf₁.continuousOn.congr e₁,
    ((hf₁.fibreDeriv hO').comp_left (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))).continuousOn.congr
      fun q hq ↦ ?_⟩
  have e : deriv (pathSlope fun a ↦ g (a, q.2)) =ᶠ[𝓝 q.1] fun a ↦ f₁ (a, q.2) :=
    (hline q hq).mono fun a ha ↦ e₁ (a, q.2) ha
  exact e.deriv_eq.trans (hf₁.hasFDerivAt hq).hasDerivAt.deriv

omit [TopologicalSpace P] in
/-- A derivative that does not vanish, or whose own derivative does not, on a product of an
interval and a set of parameters has no zero on the interval or is strictly monotone there. -/
theorem deriv_shape_of_sign {F : P → ℝ → ℝ} {J : Set ℝ} (hJ : Convex ℝ J) {T : Set (ℝ × P)}
    {s : P} (hin : ∀ t ∈ J, (t, s) ∈ T) (hd : ∀ q ∈ T, DifferentiableAt ℝ (deriv (F q.2)) q.1)
    (hT : (∀ q ∈ T, deriv (F q.2) q.1 ≠ 0) ∨ (∀ q ∈ T, 0 < deriv (deriv (F q.2)) q.1) ∨
      ∀ q ∈ T, deriv (deriv (F q.2)) q.1 < 0) :
    (∀ t ∈ J, deriv (F s) t ≠ 0) ∨ StrictMonoOn (deriv (F s)) J ∨
      StrictAntiOn (deriv (F s)) J := by
  have hc : ContinuousOn (deriv (F s)) J := fun t ht ↦
    (hd (t, s) (hin t ht)).continuousAt.continuousWithinAt
  exact hT.imp (fun h t ht ↦ h _ (hin t ht)) <| Or.imp
    (fun h ↦ strictMonoOn_of_deriv_pos hJ hc fun t ht ↦ h _ (hin t (interior_subset ht)))
    fun h ↦ strictAntiOn_of_deriv_neg hJ hc fun t ht ↦ h _ (hin t (interior_subset ht))

/-- Near a point at which the first or the second derivative does not vanish, the derivatives
have on one interval, for all nearby parameters, no zero or are strictly monotone. -/
theorem exists_deriv_shape {F : P → ℝ → ℝ} {O : Set (ℝ × P)} (hO : IsOpen O)
    (hd : ∀ q ∈ O, DifferentiableAt ℝ (deriv (F q.2)) q.1)
    (h₁ : ContinuousOn (fun q ↦ deriv (F q.2) q.1) O)
    (h₂ : ContinuousOn (fun q ↦ deriv (deriv (F q.2)) q.1) O) {a₀ : ℝ} {s₀ : P}
    (hq₀ : (a₀, s₀) ∈ O) (h : deriv (F s₀) a₀ = 0 → deriv (deriv (F s₀)) a₀ ≠ 0) :
    ∃ δ > 0, ∃ N ∈ 𝓝 s₀, ∀ s ∈ N, (∀ t ∈ Ioo (a₀ - δ) (a₀ + δ), (t, s) ∈ O) ∧
      ((∀ t ∈ Ioo (a₀ - δ) (a₀ + δ), deriv (F s) t ≠ 0) ∨
        StrictMonoOn (deriv (F s)) (Ioo (a₀ - δ) (a₀ + δ)) ∨
        StrictAntiOn (deriv (F s)) (Ioo (a₀ - δ) (a₀ + δ))) := by
  obtain ⟨T, hT, hTO, hsign⟩ : ∃ T ∈ 𝓝 (a₀, s₀), T ⊆ O ∧
      ((∀ q ∈ T, deriv (F q.2) q.1 ≠ 0) ∨ (∀ q ∈ T, 0 < deriv (deriv (F q.2)) q.1) ∨
        ∀ q ∈ T, deriv (deriv (F q.2)) q.1 < 0) := by
    by_cases h1 : deriv (F s₀) a₀ = 0
    · rcases (h h1).lt_or_gt with h2 | h2
      · exact ⟨_, (h₂.isOpen_inter_preimage hO isOpen_Iio).mem_nhds ⟨hq₀, h2⟩,
          inter_subset_left, Or.inr (Or.inr fun q hq ↦ hq.2)⟩
      · exact ⟨_, (h₂.isOpen_inter_preimage hO isOpen_Ioi).mem_nhds ⟨hq₀, h2⟩,
          inter_subset_left, Or.inr (Or.inl fun q hq ↦ hq.2)⟩
    · exact ⟨_, (h₁.isOpen_inter_preimage hO isOpen_ne).mem_nhds ⟨hq₀, h1⟩,
        inter_subset_left, Or.inl fun q hq ↦ hq.2⟩
  obtain ⟨I, hI, N, hN, hIN⟩ := mem_nhds_prod_iff.1 hT
  obtain ⟨δ, hδ, hδI⟩ := Metric.nhds_basis_ball.mem_iff.1 hI
  rw [Real.ball_eq_Ioo] at hδI
  refine ⟨δ, hδ, N, hN, fun s hs ↦ ?_⟩
  have hin : ∀ t ∈ Ioo (a₀ - δ) (a₀ + δ), (t, s) ∈ T := fun t ht ↦
    hIN (mk_mem_prod (hδI ht) hs)
  exact ⟨fun t ht ↦ hTO (hin t ht),
    deriv_shape_of_sign (convex_Ioo _ _) hin (fun q hq ↦ hd q (hTO hq)) hsign⟩

/-- **Near a bent point of a family** the points are bent for the same horizontal covector, the
inflections and the level points form closed sets, and each member has at most one inflection and,
for each sign, at most one level point; where one point is both, the height is injective. -/
theorem exists_bentWindow (hS : IsFibrewiseSubmanifold 1 S) {w : S → Fin (k + 1) → ℝ}
    (hw : Continuous w) {ξ : Fin k → ℝ} {p₀ : S}
    (h : IsBentAt (fibreSet S p₀.1.2) p₀.1.1 (w p₀) ξ) :
    ∃ V ∈ 𝓝 p₀.1,
      (∀ p : S, p.1 ∈ V → IsBentAt (fibreSet S p.1.2) p.1.1 (w p) ξ) ∧
      (¬ IsInflectionAt (fibreSet S p₀.1.2) p₀.1.1 →
        ∀ᶠ p in 𝓝 p₀.1, p ∈ S → ¬ IsInflectionAt (fibreSet S p.2) p.1) ∧
      (∀ ε, ¬ IsLevelAt ε (fibreSet S p₀.1.2) p₀.1.1 →
        ∀ᶠ p in 𝓝 p₀.1, p ∈ S → ¬ IsLevelAt ε (fibreSet S p.2) p.1) ∧
      (∀ p ∈ V, ∀ p' ∈ V, p ∈ S → p' ∈ S → p.2 = p'.2 →
        IsInflectionAt (fibreSet S p.2) p.1 → IsInflectionAt (fibreSet S p'.2) p'.1 → p = p') ∧
      (∀ ε, ε ≠ 0 → ∀ p ∈ V, ∀ p' ∈ V, p ∈ S → p' ∈ S → p.2 = p'.2 →
        IsLevelAt ε (fibreSet S p.2) p.1 → IsLevelAt ε (fibreSet S p'.2) p'.1 → p = p') ∧
      ∀ p ∈ V, p ∈ S → IsInflectionAt (fibreSet S p.2) p.1 → IsLevelAt 1 (fibreSet S p.2) p.1 →
        InjOn (fun y : Fin (k + 1) → ℝ ↦ y (Fin.last k))
          {y | (y, p.2) ∈ V ∧ (y, p.2) ∈ S} := by
  obtain ⟨O, W, g, τ, hO, hW, hpW, hg, hτ, hgS, hback, hfac⟩ := exists_lineChart hS p₀.2
  let G : P → ℝ → Fin (k + 1) → ℝ := fun s a ↦ g (a, s)
  let q : (Fin (k + 1) → ℝ) × P → ℝ × P := fun p ↦ (τ p.1, p.2)
  have hq : Continuous q := (hτ.comp continuous_fst).prodMk continuous_snd
  obtain ⟨hO', hv, hf, hf₁, hf₂⟩ := continuousOn_pathSlope_derivs hO hg
  set O' := O ∩ {z | horizontalCoords (deriv (fun a ↦ g (a, z.2)) z.1) ≠ 0}
  -- the chart gives each point a parameter through which the others factor
  have hpar : ∀ p ∈ W, p ∈ S → ContDiffAt ℝ ∞ (G p.2) (τ p.1) ∧ G p.2 (τ p.1) = p.1 ∧
      deriv (G p.2) (τ p.1) ≠ 0 ∧ (∀ᶠ a in 𝓝 (τ p.1), G p.2 a ∈ fibreSet S p.2) ∧
      ∀ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → c 0 = p.1 → deriv c 0 ≠ 0 →
        (∀ᶠ t in 𝓝 0, c t ∈ fibreSet S p.2) → ∃ α : ℝ → ℝ, ContDiffAt ℝ ∞ α 0 ∧
          α 0 = τ p.1 ∧ deriv α 0 ≠ 0 ∧ c =ᶠ[𝓝 0] G p.2 ∘ α := fun p hpW hpS ↦ by
    obtain ⟨hpO, hgp⟩ := hback p hpW hpS
    refine ⟨hg.1 _ hpO, hgp, ?_,
      Filter.mem_of_superset ((hO.preimage (Continuous.prodMk_left p.2)).mem_nhds hpO)
        fun a ha ↦ (hgS _ ha).1,
      fun c hc h0 hd hA ↦ ?_⟩
    · rw [(hg.hasFDerivAt hpO).hasDerivAt.deriv]
      exact (hgS _ hpO).2
    · obtain ⟨hα, hα1, he⟩ := hfac p hpW hpS c hc h0 hd hA
      exact ⟨_, hα, congrArg τ h0, hα1, he⟩
  have hBent : ∀ p ∈ W, p ∈ S → ∀ {w : Fin (k + 1) → ℝ}, IsBentAt (fibreSet S p.2) p.1 w ξ ↔
      _ := fun p hp hpS ↦ by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hpar p hp hpS
    exact isBentAt_iff_of_param h₁ h₂ h₃ h₄ h₅
  have hInfl : ∀ p ∈ W, p ∈ S → q p ∈ O' → (IsInflectionAt (fibreSet S p.2) p.1 ↔ _) :=
    fun p hp hpS hpO ↦ by
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hpar p hp hpS
      exact isInflectionAt_iff_of_param h₁ h₂ h₃ h₄ h₅ hpO.2
  have hLevel : ∀ p ∈ W, p ∈ S → q p ∈ O' → ∀ {ε}, IsLevelAt ε (fibreSet S p.2) p.1 ↔ _ :=
    fun p hp hpS hpO ↦ by
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hpar p hp hpS
      exact isLevelAt_iff_of_param h₁ h₂ h₃ h₄ h₅ hpO.2
  obtain ⟨hfor, hbend⟩ := (hBent _ hpW p₀.2).1 h
  have hq₀ : q p₀.1 ∈ O' := ⟨(hback _ hpW p₀.2).1, fun e ↦ by simp [G, q, e] at hfor⟩
  have hpc : ∀ {E : Type} [TopologicalSpace E] {φ : ℝ × P → E}, ContinuousOn φ O' →
      ContinuousAt (fun p : S ↦ φ (q p.1)) p₀ := fun hφ ↦
    (hφ.continuousAt (hO'.mem_nhds hq₀)).comp_of_eq (hq.comp continuous_subtype_val).continuousAt
      rfl
  have hvp : ContinuousAt (fun p : S ↦ deriv (G p.1.2) (τ p.1.1)) p₀ :=
    hpc (hv.mono inter_subset_left)
  have hwv : ContinuousAt (fun p : S ↦ w p ⬝ᵥ deriv (G p.1.2) (τ p.1.1)) p₀ :=
    ((continuous_fst.dotProduct continuous_snd).tendsto _).comp (hw.continuousAt.prodMk hvp)
  have hξv : ContinuousAt
      (fun p : S ↦ ξ ⬝ᵥ horizontalCoords (deriv (G p.1.2) (τ p.1.1))) p₀ :=
    ((Continuous.dotProduct (A := fun _ : Fin (k + 1) → ℝ ↦ ξ) (B := horizontalCoords)
      continuous_const (continuous_pi fun i ↦ continuous_apply i.castSucc)).tendsto _).comp hvp
  obtain ⟨V₀, hV₀, hV₀sub⟩ := mem_nhds_induced Subtype.val p₀ _ |>.1
    (eventually_pos_and_imp_pos (hwv.mul hξv) (hwv.mul (hpc hf₂)) (hpc hf₁) hfor hbend)
  obtain ⟨δ, hδ, N, hN, hwin⟩ := exists_deriv_shape (F := fun s ↦ pathSlope (G s)) hO'
    (fun z hz ↦ ((contDiffAt_pathSlope (hg.1 z hz.1) hz.2).derivWithin (m := ∞)
      le_rfl).differentiableAt (by simp)) hf₁ hf₂ hq₀
    fun h1 ↦ right_ne_zero_of_mul (hbend h1).ne'
  let B : Set ((Fin (k + 1) → ℝ) × P) :=
    {p | p ∈ W ∧ τ p.1 ∈ Ioo (τ p₀.1.1 - δ) (τ p₀.1.1 + δ) ∧ p.2 ∈ N}
  have hB : B ∈ 𝓝 p₀.1 := inter_mem (hW.mem_nhds hpW) <| inter_mem
    ((hτ.comp continuous_fst).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ)))
    (continuous_snd.continuousAt.preimage_mem_nhds hN)
  have hBO : ∀ p ∈ B, q p ∈ O' := fun p hp ↦ (hwin _ hp.2.2).1 _ hp.2.1
  -- two points of a member in the window with one time are equal
  have heq : ∀ p ∈ B, ∀ p' ∈ B, p ∈ S → p' ∈ S → p.2 = p'.2 → τ p.1 = τ p'.1 → p = p' :=
    fun p hp p' hp' hpS hpS' hs e ↦ Prod.ext ((hback p hp.1 hpS).2.symm.trans
      ((congrArg g (Prod.ext e hs)).trans (hback p' hp'.1 hpS').2)) hs
  refine ⟨B ∩ V₀, inter_mem hB hV₀, fun p hp ↦ (hBent _ hp.1.1 p.2).2 (hV₀sub hp.2),
    fun hn ↦ ?_, fun ε hn ↦ ?_, ?_, ?_, ?_⟩
  · rw [hInfl _ hpW p₀.2 hq₀] at hn
    filter_upwards [(hW.inter ((hf₁.isOpen_inter_preimage hO' isOpen_ne).preimage hq)).mem_nhds
      (show p₀.1 ∈ _ from ⟨hpW, hq₀, hn⟩)] with p hp hpS
    rw [hInfl p hp.1 hpS hp.2.1]
    exact hp.2.2
  · rw [hLevel _ hpW p₀.2 hq₀, not_and_or, not_le] at hn
    have hop := (hf.isOpen_inter_preimage hO' (isOpen_ne (x := (0 : ℝ)))).union
      (((continuousOn_const (c := ε)).mul hf₁).isOpen_inter_preimage hO'
        (isOpen_Iio (a := (0 : ℝ))))
    filter_upwards [(hW.inter (hop.preimage hq)).mem_nhds (show p₀.1 ∈ _ from
      ⟨hpW, hn.imp (And.intro hq₀) (And.intro hq₀)⟩)] with p hp hpS
    rw [hLevel p hp.1 hpS (hp.2.elim And.left And.left), not_and_or, not_le]
    exact hp.2.imp And.right And.right
  · rintro p ⟨hp, -⟩ p' ⟨hp', -⟩ hpS hpS' hs hi hi'
    have e := (hInfl p hp.1 hpS (hBO p hp)).1 hi
    have e' := (hInfl p' hp'.1 hpS' (hBO p' hp')).1 hi'
    rw [← hs] at e'
    refine heq p hp p' hp' hpS hpS' hs ?_
    rcases (hwin _ hp.2.2).2 with hm | hm | hm
    · exact absurd e (hm _ hp.2.1)
    · exact hm.injOn hp.2.1 hp'.2.1 (e.trans e'.symm)
    · exact hm.injOn hp.2.1 hp'.2.1 (e.trans e'.symm)
  · rintro ε hε p ⟨hp, -⟩ p' ⟨hp', -⟩ hpS hpS' hs hi hi'
    obtain ⟨e, ee⟩ := (hLevel p hp.1 hpS (hBO p hp)).1 hi
    obtain ⟨e', ee'⟩ := (hLevel p' hp'.1 hpS' (hBO p' hp')).1 hi'
    rw [← hs] at e' ee'
    refine heq p hp p' hp' hpS hpS' hs (eq_of_deriv_sign hp.2.1 hp'.2.1 (fun t ht ↦ ?_)
      (hwin _ hp.2.2).2 (e.trans e'.symm) hε ee ee')
    have ht' := (hwin _ hp.2.2).1 t ht
    exact (contDiffAt_pathSlope (hg.1 _ ht'.1) ht'.2).differentiableAt (by simp)
  · rintro p ⟨hp, -⟩ hpS hi hl y ⟨⟨hy, -⟩, hyS⟩ y' ⟨⟨hy', -⟩, hyS'⟩ hyy
    have hinj := injOn_height_of_slope (G := G p.2) hp.2.1
      (fun t ht ↦ ⟨hg.1 _ ((hwin _ hp.2.2).1 t ht).1, ((hwin _ hp.2.2).1 t ht).2⟩)
      (hwin _ hp.2.2).2 ((hLevel p hp.1 hpS (hBO p hp)).1 hl).1
      ((hInfl p hp.1 hpS (hBO p hp)).1 hi)
    have e₁ : G p.2 (τ y) = y := (hback (y, p.2) hy.1 hyS).2
    have e₂ : G p.2 (τ y') = y' := (hback (y', p.2) hy'.1 hyS').2
    have := hinj hy.2.1 hy'.2.1 (by simpa only [e₁, e₂] using hyy)
    exact congrArg Prod.fst (heq (y, p.2) hy (y', p.2) hy' hyS hyS' rfl this)

end TangleGeneral.Generation
