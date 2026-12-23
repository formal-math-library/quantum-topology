/-
Tests for the topology of the flattenings.
-/
import Canon.Lemmas.ExtendedBloch.FlatteningSpace
import Canon.Lemmas.FurtherTheory.FlattenedBloch.Components
import Canon.RingTheory.KTheory.FlattenedBloch.Sanity
import Mathlib.Topology.Covering.Basic

/-!
# Tests for the topology of the flattenings

The flattenings are homeomorphic to the pairs `(w₀, w₁)` with `±exp w₀ ± exp w₁ = 1`. The sheets are
glued as in Neumann's construction of the cover: `p` goes up by two across the negative real axis
and `q` across the ray from `1`. The shape is a covering map onto `ℂ ∖ {0, 1}`, and `ℤ × ℤ` acts by
covering transformations. There are four path components, told apart by the parities.
-/

namespace FlattenedBlochSanity

open Complex Filter FlattenedBloch

open scoped Real Topology

/-- The flattenings embed in `ℂ²` by `w₀` and the negative of their second log-parameter. -/
theorem isEmbedding_logParam :
    Topology.IsEmbedding fun F : Flattening => (F.logParam 0, -F.logParam 1) := by
  refine ((Homeomorph.refl ℂ).prodCongr (Homeomorph.neg ℂ)).isEmbedding.comp
    (g := fun w : ℂ × ℂ => (w.1, -w.2)) (f := fun F : Flattening => (F.logParam 0, F.logParam 1))
    ⟨⟨rfl⟩, fun F G h => logParam_injective ?_⟩
  have h₀ := congrArg Prod.fst h
  have h₁ := congrArg Prod.snd h
  funext k
  fin_cases k
  exacts [h₀, h₁, congrArg₂ (fun a b => -a - b) h₀ h₁]

/-- **The cover as a set of pairs.** The image consists of the pairs `(w₀, w₁)` for which
`exp w₀` and `exp w₁` have the sum one with some signs. -/
theorem range_pair : Set.range (fun F : Flattening => (F.logParam 0, -F.logParam 1)) =
    {w | ∃ ε₀ ε₁ : ℤˣ, (ε₀ : ℂ) * exp w.1 + ε₁ * exp w.2 = 1} := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨F, hF⟩
    have h₀ := (congrArg (fun w : ℂ × ℂ => exp w.1) hF).symm.trans (exp_logParam F 0)
    have h₁ := (congrArg (fun w : ℂ × ℂ => exp w.2) hF).symm.trans
      ((exp_neg _).trans (congrArg _ (exp_logParam F 1)))
    refine ⟨(-1) ^ (F.parity 0).val, (-1) ^ (F.parity 1).val, ?_⟩
    have hs : ∀ n : ℕ, (-1 : ℂ) ^ n * (-1) ^ n = 1 := fun n => by rw [← mul_pow]; simp
    simp only at h₀ h₁ ⊢
    rw [h₀, h₁, mul_inv, ← mul_assoc, ← inv_pow]
    simp only [Matrix.cons_val, inv_inv]
    push_cast
    rw [inv_neg_one, ← mul_assoc, hs, hs]
    ring
  · rintro ⟨ε₀, ε₁, h⟩
    have hs : ∀ (ε : ℤˣ) (w : ℂ), exp w = ε * exp w ∨ exp w = -(ε * exp w) := fun ε w => by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    have hn : ∀ (ε : ℤˣ) (w : ℂ), (ε : ℂ) * exp w ≠ 0 := fun ε w =>
      mul_ne_zero (by exact_mod_cast ε.ne_zero) (exp_ne_zero w)
    obtain ⟨p, hp⟩ := exists_log_add a _ (hs ε₀ a)
    obtain ⟨q, hq⟩ := exists_log_add b _ (hs ε₁ b)
    refine ⟨⟨⟨ε₀ * exp a, hn _ _, fun h' => hn ε₁ b (by linear_combination h - h')⟩, p, -q⟩, ?_⟩
    rw [eq_sub_of_add_eq' h] at hq
    refine Prod.ext hp.symm (Eq.trans ?_ hq.symm)
    simp [Flattening.logParam, add_comm]

/-- Across the negative real axis, from above, `p` goes up by two. -/
theorem tendsto_negative_axis (F : Flattening) (hF : F.z.1.im = 0) (hF' : F.z.1.re < 0)
    (G : ℕ → Flattening) (hG : Tendsto (fun n => (G n).z.1) atTop (𝓝 F.z.1))
    (hG' : ∀ n, (G n).z.1.im < 0 ∧ (G n).p = F.p + 2 ∧ (G n).q = F.q) :
    Tendsto G atTop (𝓝 F) := by
  have h : Tendsto (fun n => log (G n).z.1) atTop (𝓝 (Real.log ‖F.z.1‖ - π * I)) :=
    (tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hF' hF).comp
      (tendsto_nhdsWithin_iff.2 ⟨hG, .of_forall fun n => (hG' n).1⟩)
  have h' : Tendsto (fun n => log (1 - (G n).z.1)) atTop (𝓝 (log (1 - F.z.1))) :=
    (tendsto_const_nhds.sub hG).clog (mem_slitPlane_iff.2 (.inl (by simp; linarith)))
  have hlog : log F.z.1 = Real.log ‖F.z.1‖ + π * I := by
    rw [log, arg_eq_pi_iff.2 ⟨hF', hF⟩]
  rw [nhds_induced, tendsto_comap_iff]
  refine Tendsto.prodMk_nhds ?_ ?_
  · refine ((h.add_const ((F.p + 2 : ℤ) * π * I)).congr fun n => ?_).trans (le_of_eq ?_)
    · simp only [Flattening.logParam, Matrix.cons_val, (hG' n).2.1]
    · simp only [Flattening.logParam, Matrix.cons_val, hlog]
      push_cast
      ring_nf
  · exact (h'.neg.add_const (F.q * π * I)).congr fun n => by
      simp only [Flattening.logParam, Matrix.cons_val, (hG' n).2.2]

/-- Across the real axis beyond one, from above, `q` goes up by two. -/
theorem tendsto_axis_beyond_one (F : Flattening) (hF : F.z.1.im = 0) (hF' : 1 < F.z.1.re)
    (G : ℕ → Flattening) (hG : Tendsto (fun n => (G n).z.1) atTop (𝓝 F.z.1))
    (hG' : ∀ n, 0 < (G n).z.1.im ∧ (G n).p = F.p ∧ (G n).q + 2 = F.q) :
    Tendsto G atTop (𝓝 F) := by
  have hG₁ : Tendsto (fun n => 1 - (G n).z.1) atTop (𝓝 (1 - F.z.1)) := tendsto_const_nhds.sub hG
  have hre : (1 - F.z.1).re < 0 := by simpa using hF'
  have him : (1 - F.z.1).im = 0 := by simpa using hF
  have h : Tendsto (fun n => log (1 - (G n).z.1)) atTop (𝓝 (Real.log ‖1 - F.z.1‖ - π * I)) :=
    (tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him).comp
      (tendsto_nhdsWithin_iff.2 ⟨hG₁, .of_forall fun n => by simpa using (hG' n).1⟩)
  have h' : Tendsto (fun n => log (G n).z.1) atTop (𝓝 (log F.z.1)) :=
    hG.clog (mem_slitPlane_iff.2 (.inl (by linarith)))
  have hlog : log (1 - F.z.1) = Real.log ‖1 - F.z.1‖ + π * I := by
    rw [log, arg_eq_pi_iff.2 ⟨hre, him⟩]
  rw [nhds_induced, tendsto_comap_iff]
  refine Tendsto.prodMk_nhds ?_ ?_
  · exact (h'.add_const (F.p * π * I)).congr fun n => by
      simp only [Flattening.logParam, Matrix.cons_val, (hG' n).2.1]
  · refine ((h.neg.add_const ((F.q - 2 : ℤ) * π * I)).congr fun n => ?_).trans (le_of_eq ?_)
    · simp only [Flattening.logParam, Matrix.cons_val, ← (hG' n).2.2, add_sub_cancel_right]
    · simp only [Flattening.logParam, Matrix.cons_val, hlog]
      push_cast
      ring_nf

/-- The flattenings form a cover of `ℂ ∖ {0, 1}`. -/
theorem isCoveringMap_shape : IsCoveringMap fun F : Flattening => F.z := by
  intro c
  have hc₁ : 1 - c.1 ≠ 0 := sub_ne_zero.2 c.2.2.symm
  -- logarithms of `z` and `1 - z` that are continuous near `c`
  let A : ℂ → ℂ := fun z => log (z / c.1) + log c.1
  let B : ℂ → ℂ := fun z => log ((1 - z) / (1 - c.1)) + log (1 - c.1)
  have hA : ∀ z : PreBloch.Shape, ∃ n : ℤ, A z.1 = log z.1 + n * (2 * π * I) := fun z =>
    exp_eq_exp_iff_exists_int.1 (by
      simp only [A, exp_add, exp_log c.2.1, exp_log z.2.1, exp_log (div_ne_zero z.2.1 c.2.1)]
      exact div_mul_cancel₀ _ c.2.1)
  have hB : ∀ z : PreBloch.Shape, ∃ n : ℤ, B z.1 = log (1 - z.1) + n * (2 * π * I) := fun z => by
    have hz : 1 - z.1 ≠ 0 := sub_ne_zero.2 z.2.2.symm
    exact exp_eq_exp_iff_exists_int.1 (by
      simp only [B, exp_add, exp_log hc₁, exp_log hz, exp_log (div_ne_zero hz hc₁)]
      exact div_mul_cancel₀ _ hc₁)
  choose a ha using hA
  choose b hb using hB
  let U : Set PreBloch.Shape :=
    {z | z.1 / c.1 ∈ slitPlane ∧ (1 - z.1) / (1 - c.1) ∈ slitPlane}
  have hU : IsOpen U :=
    (isOpen_slitPlane.preimage (continuous_subtype_val.div_const _)).inter
      (isOpen_slitPlane.preimage ((continuous_const.sub continuous_subtype_val).div_const _))
  have hf : Continuous fun F : Flattening => F.z := continuous_shape.subtype_mk _
  have hAU : Continuous fun z : U => A z.1.1 :=
    (((continuous_subtype_val.comp continuous_subtype_val).div_const _).clog
      fun z => z.2.1).add continuous_const
  have hBU : Continuous fun z : U => B z.1.1 :=
    (((continuous_const.sub (continuous_subtype_val.comp continuous_subtype_val)).div_const _).clog
      fun z => z.2.2).add continuous_const
  have hlog : Continuous fun F : Flattening => (F.logParam 0, F.logParam 1) :=
    continuous_induced_dom
  have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  have hint : ∀ {X : Type} [TopologicalSpace X] (f : X → ℤ) (g : X → ℂ), Continuous g →
      (∀ x, g x = f x * (π * I)) → Continuous f := fun {X} _ f g hg h =>
    Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2
      ((continuous_re.comp (hg.div_const (π * I))).congr fun x => by simp [h, hπ])
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ℤ × ℤ)
    ⟨inferInstance, U, ⟨by simp [c.2.1], by simp [hc₁]⟩, hU, hU.preimage hf,
      { toFun := fun F => (⟨F.1.z, F.2⟩, F.1.p - 2 * a F.1.z, F.1.q + 2 * b F.1.z)
        invFun := fun x => ⟨⟨x.1.1, x.2.1 + 2 * a x.1.1, x.2.2 - 2 * b x.1.1⟩, x.1.2⟩
        left_inv := fun F => by simp
        right_inv := fun x => by simp
        continuous_toFun := ?_
        continuous_invFun := ?_ }, fun _ => rfl⟩
  · have h : Continuous fun F : (fun F : Flattening => F.z) ⁻¹' U => (⟨F.1.z, F.2⟩ : U) :=
      (hf.comp continuous_subtype_val).subtype_mk _
    refine h.prodMk ((hint _ _ (((continuous_fst.comp hlog).comp continuous_subtype_val).sub
      (hAU.comp h)) fun F => ?_).prodMk (hint _ _ (((continuous_snd.comp hlog).comp
        continuous_subtype_val).add (hBU.comp h)) fun F => ?_))
    · simp only [Pi.sub_apply, Function.comp_apply, Flattening.logParam, Matrix.cons_val, ha]
      push_cast
      ring
    · simp only [Pi.add_apply, Function.comp_apply, Flattening.logParam, Matrix.cons_val, hb]
      push_cast
      ring
  · refine Continuous.subtype_mk (continuous_induced_rng.2 ?_) _
    have hm : Continuous fun x : U × ℤ × ℤ => ((x.2.1 : ℂ), (x.2.2 : ℂ)) :=
      (continuous_of_discreteTopology (f := fun n : ℤ × ℤ => ((n.1 : ℂ), (n.2 : ℂ)))).comp
        continuous_snd
    refine (((hAU.comp continuous_fst).add ((continuous_fst.comp hm).mul_const (π * I))).prodMk
      (((hBU.comp continuous_fst).neg).add ((continuous_snd.comp hm).mul_const (π * I)))).congr
        fun x => ?_
    simp only [Pi.add_apply, Pi.neg_apply, Function.comp_apply, Flattening.logParam,
      Matrix.cons_val, ha, hb]
    refine Prod.ext ?_ ?_ <;> push_cast <;> ring

/-- The group `ℤ × ℤ` acts by covering transformations. -/
theorem continuous_shift (m n : ℤ) :
    Continuous fun F : Flattening => (⟨F.z, F.p + m, F.q + n⟩ : Flattening) := by
  have h : Continuous fun F : Flattening => (F.logParam 0, F.logParam 1) := continuous_induced_dom
  refine continuous_induced_rng.2
    ((h.add (continuous_const (y := ((m : ℂ) * π * I, (n : ℂ) * π * I)))).congr fun F => ?_)
  simp only [Pi.add_apply, Prod.mk_add_mk, Function.comp_apply, Flattening.logParam,
    Matrix.cons_val]
  refine Prod.ext ?_ ?_ <;> push_cast <;> ring

/-- There are four path components, one for each pair of parities. -/
theorem joined_iff (F G : Flattening) : Joined F G ↔ Even (G.p - F.p) ∧ Even (G.q - F.q) := by
  have h : ∀ m n : ℤ, Even (n - m) ↔ (m : ZMod 2) = n := fun m n => by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, even_iff_two_dvd]
    rfl
  rw [h, h, ← FurtherTheory.FlattenedBlochGroup.joinedIn_iff_parity, ← Set.image_univ,
    Topology.IsInducing.joinedIn_image (hf := ⟨rfl⟩) (Set.mem_univ _) (Set.mem_univ _),
    joinedIn_univ]

end FlattenedBlochSanity
