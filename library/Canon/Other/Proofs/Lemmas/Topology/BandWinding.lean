import Canon.Other.Proofs.Lemmas.Topology.LoopWinding
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Order.IntermediateValue

/-!
# Winding over a band sum

When a simple closed curve agrees outside a set `Q` with two disjoint simple closed curves, each
meeting `Q` in one arc, and a nowhere vanishing function has a logarithm on `Q`, then the winding
of the function along the curve is, up to signs, the sum of its windings along the two curves.
-/

noncomputable section

open Set Filter
open scoped Topology Real

namespace Canon

variable {E : Type*} [TopologicalSpace E]

/-- A closed curve of period one without double points. -/
structure IsSimpleLoop (γ : ℝ → E) : Prop where
  continuous : Continuous γ
  periodic : Function.Periodic γ 1
  eq_imp : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k

namespace IsSimpleLoop

variable {γ : ℝ → E} (hγ : IsSimpleLoop γ) {u : ℝ}

include hγ

lemma injOn_Ico (u : ℝ) : InjOn γ (Ico u (u + 1)) := by
  intro s hs t ht h
  obtain ⟨k, rfl⟩ := hγ.eq_imp s t h
  have h1 : (k : ℝ) < 1 := by linarith [hs.1, ht.2]
  have h2 : (-1 : ℝ) < k := by linarith [hs.2, ht.1]
  obtain rfl : k = 0 := by
    have := (by exact_mod_cast h1 : k < 1)
    have := (by exact_mod_cast h2 : -1 < k)
    omega
  simp

lemma injOn_Ioo (u : ℝ) : InjOn γ (Ioo u (u + 1)) :=
  (hγ.injOn_Ico u).mono Ioo_subset_Ico_self

lemma exists_mem_Ico (u : ℝ) {x : E} (hx : x ∈ range γ) : ∃ t ∈ Ico u (u + 1), γ t = x := by
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, ht, e⟩ := hγ.periodic.exists_mem_Ico one_pos s u
  exact ⟨t, ht, e.symm⟩

lemma exists_mem_Ioo {x : E} (hx : x ∈ range γ) (hu : x ≠ γ u) :
    ∃ t ∈ Ioo u (u + 1), γ t = x := by
  obtain ⟨t, ht, rfl⟩ := hγ.exists_mem_Ico u hx
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => hu (by rw [h]), ht.2⟩, rfl⟩

/-- Away from one of its points a simple loop has a continuous inverse. -/
lemma exists_inverse [T2Space E] (u : ℝ) :
    ∃ g : E → ℝ, ContinuousOn g (range γ \ {γ u}) ∧ ∀ t ∈ Ioo u (u + 1), g (γ t) = t := by
  let c : AddCircle (1 : ℝ) → E := hγ.periodic.lift
  have hc : Continuous c :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hγ.continuous
  have hinj : Function.Injective c := by
    intro x y
    induction x using QuotientAddGroup.induction_on with | H s => ?_
    induction y using QuotientAddGroup.induction_on with | H t => ?_
    intro h
    obtain ⟨k, rfl⟩ := hγ.eq_imp s t h
    exact QuotientAddGroup.eq.2 ⟨k, by simp⟩
  have hce := (hc.isClosedEmbedding hinj).isEmbedding
  let P := AddCircle.openPartialHomeomorphCoe (1 : ℝ) u
  refine ⟨fun x => P.symm (Function.invFun c x), ?_, fun t ht => ?_⟩
  · have hinv : ContinuousOn (Function.invFun c) (range c) := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert hce.toHomeomorph.symm.continuous using 1
      funext ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := hx
      refine (Function.leftInverse_invFun hinj a).trans ?_
      exact (hce.toHomeomorph.symm_apply_apply a).symm
    have hr : range γ \ {γ u} ⊆ range c := fun x ⟨⟨s, hs⟩, _⟩ => ⟨s, hs⟩
    refine P.continuousOn_symm.comp (hinv.mono hr) fun x ⟨⟨s, hs⟩, hx⟩ => ?_
    show Function.invFun c x ≠ (u : AddCircle (1 : ℝ))
    intro h
    apply hx
    have := Function.invFun_eq (f := c) ⟨(s : AddCircle (1 : ℝ)), hs⟩
    rw [h] at this
    exact this.symm
  · show P.symm (Function.invFun c (c (t : AddCircle (1 : ℝ)))) = t
    rw [Function.leftInverse_invFun hinj]
    exact P.left_inv ht

/-- A preconnected relatively open part of the curve is the image of an open interval. -/
lemma exists_arc [T2Space E] {O U : Set E} (hU : IsOpen U) (hO : O = range γ ∩ U)
    (hc : IsConnected O) (hu : γ u ∉ O) :
    ∃ p q, u ≤ p ∧ p < q ∧ q ≤ u + 1 ∧ γ '' Ioo p q = O ∧ γ p ∉ O ∧ γ q ∉ O ∧
      Ioo u (u + 1) ∩ γ ⁻¹' O = Ioo p q := by
  obtain ⟨g, hg, hgi⟩ := hγ.exists_inverse u
  have hsub : O ⊆ range γ \ {γ u} := fun x hx =>
    ⟨(hO ▸ hx).1, fun h => hu (mem_singleton_iff.1 h ▸ hx)⟩
  set J := Ioo u (u + 1) ∩ γ ⁻¹' O with hJd
  have hJim : γ '' J = O := by
    refine Subset.antisymm (image_subset_iff.2 fun t ht => ht.2) fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := hγ.exists_mem_Ioo (hsub hx).1 (hsub hx).2
    exact ⟨t, ⟨ht, hx⟩, rfl⟩
  have hgJ : g '' O = J := by
    rw [← hJim, image_image]
    exact (image_congr fun t ht => hgi t ht.1).trans (image_id' J)
  have hJ : IsConnected J := hgJ ▸ hc.image g (hg.mono hsub)
  have hJo : IsOpen J := by
    have : J = Ioo u (u + 1) ∩ γ ⁻¹' U := by
      rw [hJd, hO]; ext t; simp
    rw [this]
    exact isOpen_Ioo.inter (hU.preimage hγ.continuous)
  have hb : BddBelow J := ⟨u, fun t ht => ht.1.1.le⟩
  have ha : BddAbove J := ⟨u + 1, fun t ht => ht.1.2.le⟩
  have hJe : J = Ioo (sInf J) (sSup J) := by
    refine Subset.antisymm (fun t ht => ?_) (hJ.Ioo_csInf_csSup_subset hb ha)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJo t ht
    have h1 := csInf_le hb (hball (show t - ε / 2 ∈ Metric.ball t ε by
      simp [abs_of_pos hε, hε]))
    have h2 := le_csSup ha (hball (show t + ε / 2 ∈ Metric.ball t ε by
      simp [abs_of_pos hε, hε]))
    exact ⟨by linarith, by linarith⟩
  have hlt : sInf J < sSup J := by
    obtain ⟨t, ht⟩ := hJ.nonempty
    rw [hJe] at ht
    exact ht.1.trans ht.2
  have hend : ∀ p, u ≤ p → p ≤ u + 1 → p ∉ J → γ p ∉ O := by
    intro p hp hp' hpJ hpO
    rcases hp.eq_or_lt with rfl | hp
    · exact hu hpO
    rcases hp'.eq_or_lt with rfl | hp'
    · exact hu (hγ.periodic u ▸ hpO)
    exact hpJ ⟨⟨hp, hp'⟩, hpO⟩
  have hp1 : u ≤ sInf J := le_csInf hJ.nonempty fun t ht => ht.1.1.le
  have hq1 : sSup J ≤ u + 1 := csSup_le hJ.nonempty fun t ht => ht.1.2.le
  exact ⟨sInf J, sSup J, hp1, hlt, hq1, (congrArg (γ '' ·) hJe).symm.trans hJim,
    hend _ hp1 (hlt.le.trans hq1) fun hm => lt_irrefl _ (hJe.subset hm).1,
    hend _ (hp1.trans hlt.le) hq1 fun hm => lt_irrefl _ (hJe.subset hm).2, hJe⟩

end IsSimpleLoop

variable {h Λ : E → ℂ}

/-- How much more a logarithm `θ` grows between two times than `Λ` between the two points. -/
def logExcess (Λ : E → ℂ) (γ : ℝ → E) (θ : ℝ → ℂ) (p q : ℝ) : ℂ :=
  θ q - θ p - (Λ (γ q) - Λ (γ p))

/-- A function whose exponential is constant on a connected set of reals is constant there. -/
lemma eqOn_const_of_exp_eq {f : ℝ → ℂ} {S : Set ℝ} (hS : IsPreconnected S)
    (hf : ContinuousOn f S) {c : ℂ} (he : ∀ t ∈ S, Complex.exp (f t) = c) :
    ∀ s ∈ S, ∀ t ∈ S, f s = f t := by
  intro s hs t ht
  have hconst : ∀ x ∈ S, ∃ n : ℤ, (f x - f s) / (2 * π * Complex.I) = n := fun x hx => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((he x hx).trans (he s hs).symm)
    exact ⟨n, by rw [hn]; simp [Real.pi_ne_zero, Complex.I_ne_zero]⟩
  have hcn : ContinuousOn (fun x => ((f x - f s) / (2 * π * Complex.I)).re) S :=
    Complex.continuous_re.comp_continuousOn ((hf.sub continuousOn_const).div_const _)
  have hN : ContinuousOn (fun x => round ((f x - f s) / (2 * π * Complex.I)).re) S := by
    refine Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.continuousOn_iff.2 (hcn.congr ?_)
    intro x hx
    obtain ⟨n, hn⟩ := hconst x hx
    simp [hn]
  obtain ⟨n, hn⟩ := hconst t ht
  have hre := hS.constant hN hs ht
  simp only [hn, Complex.intCast_re, round_intCast, sub_self, zero_div, Complex.zero_re,
    round_zero] at hre
  rw [← hre, Int.cast_zero] at hn
  rcases div_eq_zero_iff.1 hn with h | h
  · exact (sub_eq_zero.1 h).symm
  · simp [Real.pi_ne_zero, Complex.I_ne_zero] at h

/-- Along a piece of the curve inside `Q` the excess vanishes. -/
lemma logExcess_eq_zero {γ : ℝ → E} {θ : ℝ → ℂ} {Q : Set E} (hγ : Continuous γ)
    (hθ : Continuous θ) (heθ : ∀ t, Complex.exp (θ t) = h (γ t)) (hΛ : ContinuousOn Λ Q)
    (heΛ : ∀ x ∈ Q, Complex.exp (Λ x) = h x) {p q : ℝ} (hpq : p ≤ q)
    (hin : ∀ t ∈ Icc p q, γ t ∈ Q) : logExcess Λ γ θ p q = 0 := by
  have hc : ContinuousOn (fun t => θ t - Λ (γ t)) (Icc p q) :=
    hθ.continuousOn.sub (hΛ.comp hγ.continuousOn hin)
  have := eqOn_const_of_exp_eq (c := 1) isPreconnected_Icc hc (fun t ht => by
    rw [Complex.exp_sub, heθ, heΛ _ (hin t ht), div_self]
    exact heθ t ▸ Complex.exp_ne_zero _) p (left_mem_Icc.2 hpq) q (right_mem_Icc.2 hpq)
  unfold logExcess
  linear_combination -this

/-- A strictly increasing map of an open interval onto another tends to the lower end. -/
lemma tendsto_nhdsGT_of_strictMonoOn {σ : ℝ → ℝ} {p q a b : ℝ} (hpq : p < q) (hab : a < b)
    (hσ : StrictMonoOn σ (Ioo p q)) (him : σ '' Ioo p q = Ioo a b) :
    Tendsto σ (𝓝[>] p) (𝓝 a) ∧ Tendsto σ (𝓝[<] q) (𝓝 b) := by
  refine ⟨tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩,
    tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
  · filter_upwards [Ioo_mem_nhdsGT hpq] with t ht
    exact hc.trans (him ▸ mem_image_of_mem σ ht : σ t ∈ Ioo a b).1
  · obtain ⟨x, hx, hxc⟩ := exists_between (lt_min hc hab)
    obtain ⟨t₁, ht₁, rfl⟩ := (him ▸ ⟨hx, (lt_min_iff.1 hxc).2⟩ : x ∈ σ '' Ioo p q)
    filter_upwards [Ioo_mem_nhdsGT ht₁.1] with t ht
    exact (hσ ⟨ht.1, ht.2.trans ht₁.2⟩ ht₁ ht.2).trans (lt_min_iff.1 hxc).1
  · obtain ⟨x, hxc, hx⟩ := exists_between (max_lt hc hab)
    obtain ⟨t₁, ht₁, rfl⟩ := (him ▸ ⟨(max_lt_iff.1 hxc).2, hx⟩ : x ∈ σ '' Ioo p q)
    filter_upwards [Ioo_mem_nhdsLT ht₁.2] with t ht
    exact (max_lt_iff.1 hxc).1.trans (hσ ht₁ ⟨ht₁.1.trans ht.1, ht.2⟩ ht.1)
  · filter_upwards [Ioo_mem_nhdsLT hpq] with t ht
    exact (him ▸ mem_image_of_mem σ ht : σ t ∈ Ioo a b).2.trans hc

/-- Two parametrisations of one open arc have the same excess up to a sign of their own, which
tells the end the first starts at. -/
lemma logExcess_congr [T2Space E] {f g : ℝ → E} (hf : Continuous f)
    (hg : IsSimpleLoop g) {p q a b : ℝ} (hpq : p < q) (hab : a < b) (hb : b ≤ a + 1)
    (hinj : InjOn f (Ioo p q)) (him : f '' Ioo p q = g '' Ioo a b) :
    ∃ s : ℤˣ, f p = (if s = 1 then g a else g b) ∧
      ∀ {h Λ : E → ℂ} {θ η : ℝ → ℂ}, Continuous θ → Continuous η →
      (∀ t, Complex.exp (θ t) = h (f t)) → (∀ t, Complex.exp (η t) = h (g t)) →
      logExcess Λ f θ p q = (s : ℤ) * logExcess Λ g η a b := by
  obtain ⟨G, hG, hGi⟩ := hg.exists_inverse a
  have hsub : Ioo a b ⊆ Ioo a (a + 1) := Ioo_subset_Ioo_right hb
  have hmaps : ∀ t ∈ Ioo p q, f t ∈ range g \ {g a} := fun t ht => by
    obtain ⟨s, hs, e⟩ := (him ▸ mem_image_of_mem f ht : f t ∈ g '' Ioo a b)
    refine ⟨⟨s, e⟩, fun h0 => ?_⟩
    have : g s = g a := e.trans (mem_singleton_iff.1 h0)
    have := hg.injOn_Ico a (Ioo_subset_Ico_self (hsub hs))
      (left_mem_Ico.2 (by linarith)) this
    linarith [hs.1]
  set σ : ℝ → ℝ := fun t => G (f t) with hσd
  have hσc : ContinuousOn σ (Ioo p q) := hG.comp hf.continuousOn hmaps
  have hσ : ∀ t ∈ Ioo p q, σ t ∈ Ioo a b ∧ g (σ t) = f t := fun t ht => by
    obtain ⟨s, hs, e⟩ := (him ▸ mem_image_of_mem f ht : f t ∈ g '' Ioo a b)
    rw [hσd]
    simp only [← e, hGi s (hsub hs)]
    exact ⟨hs, trivial⟩
  have hσim : σ '' Ioo p q = Ioo a b := by
    refine Subset.antisymm (image_subset_iff.2 fun t ht => (hσ t ht).1) fun s hs => ?_
    obtain ⟨t, ht, e⟩ := (him ▸ mem_image_of_mem g hs : g s ∈ f '' Ioo p q)
    exact ⟨t, ht, by simp only [hσd, e, hGi s (hsub hs)]⟩
  have hσinj : InjOn σ (Ioo p q) := fun s hs t ht e =>
    hinj hs ht (by rw [← (hσ s hs).2, ← (hσ t ht).2, e])
  have lim₀ : ∀ {h : E → ℂ} {θ η : ℝ → ℂ}, Continuous θ → Continuous η →
      (∀ t, Complex.exp (θ t) = h (f t)) → (∀ t, Complex.exp (η t) = h (g t)) → ∃ c : ℂ,
      ∀ {l : Filter ℝ} {r x : ℝ} [l.NeBot], l ≤ 𝓝 r → Ioo p q ∈ l → Tendsto σ l (𝓝 x) →
        f r = g x ∧ θ r = η x + c := by
    intro h θ η hθ hη heθ heη
    have hd := eqOn_const_of_exp_eq (c := 1) isPreconnected_Ioo
      (hθ.continuousOn.sub (hη.comp_continuousOn hσc) : ContinuousOn (fun t => θ t - η (σ t)) _)
      fun t ht => by
        rw [Pi.sub_apply, Complex.exp_sub, heθ, heη, (hσ t ht).2, div_self]
        exact heθ t ▸ Complex.exp_ne_zero _
    obtain ⟨t₀, ht₀⟩ := nonempty_Ioo.2 hpq
    refine ⟨θ t₀ - η (σ t₀), fun {l r x} _ hl hm ht => ?_⟩
    constructor
    · refine tendsto_nhds_unique ((hf.tendsto r).mono_left hl) ?_
      refine ((hg.continuous.tendsto x).comp ht).congr' ?_
      filter_upwards [hm] with t ht using (hσ t ht).2
    · refine tendsto_nhds_unique ((hθ.tendsto r).mono_left hl) ?_
      refine (((hη.tendsto x).comp ht).add_const _).congr' ?_
      filter_upwards [hm] with t ht
      have := hd t ht t₀ ht₀
      simp only [Pi.sub_apply] at this
      simp only [Function.comp]
      linear_combination -this
  have hmp : Ioo p q ∈ 𝓝[>] p := Ioo_mem_nhdsGT hpq
  have hmq : Ioo p q ∈ 𝓝[<] q := Ioo_mem_nhdsLT hpq
  rcases hσc.strictMonoOn_of_injOn_Ioo hpq hσinj with hm | hm
  · obtain ⟨h1, h2⟩ := tendsto_nhdsGT_of_strictMonoOn hpq hab hm hσim
    refine ⟨1, ?_, fun {h Λ θ η} hθ hη heθ heη => ?_⟩
    · obtain ⟨c, lim⟩ := lim₀ (h := fun _ => 1) (θ := fun _ => 0) (η := fun _ => 0)
        continuous_const continuous_const (fun _ => Complex.exp_zero) fun _ => Complex.exp_zero
      simpa using (lim nhdsWithin_le_nhds hmp h1).1
    obtain ⟨c, lim⟩ := lim₀ hθ hη heθ heη
    obtain ⟨e1, e2⟩ := lim nhdsWithin_le_nhds hmp h1
    obtain ⟨e3, e4⟩ := lim nhdsWithin_le_nhds hmq h2
    rw [logExcess, logExcess, e1, e2, e3, e4, Units.val_one]
    push_cast
    ring
  · have hneg : (fun t => -σ t) '' Ioo p q = Ioo (-b) (-a) := by
      rw [← image_image (fun x => -x) σ, hσim]; simp
    obtain ⟨h1, h2⟩ := tendsto_nhdsGT_of_strictMonoOn hpq (neg_lt_neg hab)
      (fun s hs t ht hst => neg_lt_neg (hm hs ht hst)) hneg
    refine ⟨-1, ?_, fun {h Λ θ η} hθ hη heθ heη => ?_⟩
    · obtain ⟨c, lim⟩ := lim₀ (h := fun _ => 1) (θ := fun _ => 0) (η := fun _ => 0)
        continuous_const continuous_const (fun _ => Complex.exp_zero) fun _ => Complex.exp_zero
      simpa using (lim nhdsWithin_le_nhds hmp (by simpa using h1.neg)).1
    obtain ⟨c, lim⟩ := lim₀ hθ hη heθ heη
    obtain ⟨e1, e2⟩ := lim nhdsWithin_le_nhds hmp (by simpa using h1.neg)
    obtain ⟨e3, e4⟩ := lim nhdsWithin_le_nhds hmq (by simpa using h2.neg)
    rw [logExcess, logExcess, e1, e2, e3, e4, Units.val_neg, Units.val_one]
    push_cast
    ring

variable {Q : Set E}

/-- A loop that meets the closed set `Q` in one arc leaves it along one arc, whose excess is the
winding. -/
lemma exists_outer_arc [T2Space E] {γ : ℝ → E} (hγ : IsSimpleLoop γ) (hQ : IsClosed Q)
    (hc : IsConnected (range γ ∩ Q)) (hout : ¬ range γ ⊆ Q) :
    ∃ b c, b < c ∧ c ≤ b + 1 ∧ γ '' Ioo b c = range γ \ Q ∧ IsConnected (range γ \ Q) ∧
      γ b ∈ Q ∧ γ c ∈ Q ∧ ∀ {h Λ : E → ℂ} {θ : ℝ → ℂ} {k : ℤ}, Continuous θ →
        (∀ t, Complex.exp (θ t) = h (γ t)) → ContinuousOn Λ Q →
        (∀ x ∈ Q, Complex.exp (Λ x) = h x) →
        (∀ t, θ (t + 1) = θ t + k * (2 * π * Complex.I)) →
        logExcess Λ γ θ b c = k * (2 * π * Complex.I) := by
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := not_subset.1 hout
  obtain ⟨g, hg, hgi⟩ := hγ.exists_inverse u
  set K := Icc u (u + 1) ∩ γ ⁻¹' Q with hKd
  have hu1 : γ (u + 1) ∉ Q := by rwa [hγ.periodic u]
  have hKsub : ∀ t ∈ K, t ∈ Ioo u (u + 1) := fun t ⟨ht, htQ⟩ =>
    ⟨lt_of_le_of_ne ht.1 fun e => hu (e ▸ htQ), lt_of_le_of_ne ht.2 fun e => hu1 (e ▸ htQ)⟩
  have hKim : g '' (range γ ∩ Q) = K := by
    ext t
    constructor
    · rintro ⟨x, ⟨hx, hxQ⟩, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hγ.exists_mem_Ioo hx fun e => hu (e ▸ hxQ)
      rw [hgi s hs]
      exact ⟨Ioo_subset_Icc_self hs, hxQ⟩
    · intro ht
      exact ⟨γ t, ⟨mem_range_self t, ht.2⟩, hgi t (hKsub t ht)⟩
  have hK : IsConnected K := hKim ▸ hc.image g (hg.mono fun x hx =>
    ⟨hx.1, fun e => hu (mem_singleton_iff.1 e ▸ hx.2)⟩)
  have hKe := eq_Icc_csInf_csSup_of_connected_bdd_closed hK (bddBelow_Icc.inter_of_left)
    (bddAbove_Icc.inter_of_left) (isClosed_Icc.inter (hQ.preimage hγ.continuous))
  set a := sInf K
  set b := sSup K
  have hab : a ≤ b := by
    obtain ⟨t, ht⟩ := hK.nonempty
    rw [hKe] at ht
    exact ht.1.trans ht.2
  have haK : a ∈ K := hKe ▸ left_mem_Icc.2 hab
  have hbK : b ∈ K := hKe ▸ right_mem_Icc.2 hab
  have ha := hKsub a haK
  have hb := hKsub b hbK
  have hin : ∀ t ∈ Icc a b, γ t ∈ Q := fun t ht => (hKe ▸ ht : t ∈ K).2
  have hmem : ∀ t ∈ Ioo b (a + 1), γ t ∉ Q := fun t ht hQt => by
    rcases le_or_gt t (u + 1) with h1 | h1
    · have : t ∈ K := ⟨⟨by linarith [hb.1, ht.1], h1⟩, hQt⟩
      rw [hKe] at this
      linarith [this.2, ht.1]
    · have : t - 1 ∈ K := ⟨⟨by linarith, by linarith [ht.2, ha.2]⟩,
        show γ (t - 1) ∈ Q by rwa [hγ.periodic.sub_eq t]⟩
      rw [hKe] at this
      linarith [this.1, ht.2]
  have himage : γ '' Ioo b (a + 1) = range γ \ Q := by
    refine Subset.antisymm (image_subset_iff.2 fun t ht => ⟨mem_range_self t, hmem t ht⟩)
      fun x ⟨hx, hxQ⟩ => ?_
    obtain ⟨t, ht, rfl⟩ := hγ.exists_mem_Ico a hx
    refine ⟨t, ⟨lt_of_not_ge fun hle => hxQ (hin t ⟨ht.1, hle⟩), ht.2⟩, rfl⟩
  have hba : b < a + 1 := by linarith [ha.1, hb.2]
  refine ⟨b, a + 1, hba, by linarith [hab], himage,
    himage ▸ (isConnected_Ioo hba).image γ hγ.continuous.continuousOn, hbK.2,
    by rw [hγ.periodic a]; exact haK.2, fun {h Λ θ k} hθ heθ hΛ heΛ hk => ?_⟩
  have h0 := logExcess_eq_zero (h := h) hγ.continuous hθ heθ hΛ heΛ hab hin
  unfold logExcess at h0 ⊢
  rw [hγ.periodic a, hk a]
  linear_combination -h0

/-- The winding over a band sum is the sum of the two windings, with signs that do not depend on
the function. -/
theorem exists_eq_add_of_bandSum [T2Space E] {γ₁ γ₂ γ : ℝ → E} (h₁ : IsSimpleLoop γ₁)
    (h₂ : IsSimpleLoop γ₂) (hγ : IsSimpleLoop γ) (hQ : IsClosed Q)
    (hdisj : Disjoint (range γ₁) (range γ₂))
    (hc₁ : IsConnected (range γ₁ ∩ Q)) (hc₂ : IsConnected (range γ₂ ∩ Q))
    (ho₁ : ¬ range γ₁ ⊆ Q) (ho₂ : ¬ range γ₂ ⊆ Q)
    (hout : range γ \ Q = (range γ₁ ∪ range γ₂) \ Q) :
    ∃ s₁ s₂ : ℤˣ, ∀ {h Λ : E → ℂ} {k₁ k₂ k : ℤ}, ContinuousOn Λ Q →
      (∀ x ∈ Q, Complex.exp (Λ x) = h x) → HasLogShift (fun t => h (γ₁ t)) k₁ →
      HasLogShift (fun t => h (γ₂ t)) k₂ → HasLogShift (fun t => h (γ t)) k →
      k = s₁ * k₁ + s₂ * k₂ := by
  obtain ⟨b₁, c₁, hb₁, hc₁', him₁, hO₁, hb₁Q, hc₁Q, hx₁⟩ := exists_outer_arc h₁ hQ hc₁ ho₁
  obtain ⟨b₂, c₂, hb₂, hc₂', him₂, hO₂, hb₂Q, hc₂Q, hx₂⟩ := exists_outer_arc h₂ hQ hc₂ ho₂
  have hclosed : ∀ {f : ℝ → E}, IsSimpleLoop f → IsClosed (range f) := fun {f} hf => by
    have : range f = f '' Icc 0 1 := (hf.periodic.image_Icc one_pos 0).symm.trans (by norm_num)
    rw [this]
    exact (isCompact_Icc.image hf.continuous).isClosed
  have hsub₁ : range γ₁ \ Q ⊆ range γ := fun x hx =>
    (hout ▸ ⟨.inl hx.1, hx.2⟩ : x ∈ range γ \ Q).1
  have hsub₂ : range γ₂ \ Q ⊆ range γ := fun x hx =>
    (hout ▸ ⟨.inr hx.1, hx.2⟩ : x ∈ range γ \ Q).1
  obtain ⟨u, hu⟩ : γ₁ b₁ ∈ range γ := by
    have h0 : γ₁ b₁ ∈ closure (γ₁ '' Ioo b₁ c₁) :=
      image_closure_subset_closure_image h₁.continuous
        ⟨b₁, by rw [closure_Ioo hb₁.ne]; exact left_mem_Icc.2 hb₁.le, rfl⟩
    rw [him₁] at h0
    exact (hclosed hγ).closure_subset (closure_mono hsub₁ h0)
  have huQ : γ u ∈ Q := hu ▸ hb₁Q
  have key : ∀ {f f' : ℝ → E} (_ : IsSimpleLoop f) (_ : IsSimpleLoop f'),
      Disjoint (range f) (range f') → range γ \ Q = (range f ∪ range f') \ Q →
      IsConnected (range f \ Q) →
      ∃ p q, u ≤ p ∧ p < q ∧ q ≤ u + 1 ∧ γ '' Ioo p q = range f \ Q ∧ γ p ∈ Q ∧ γ q ∈ Q ∧
        Ioo u (u + 1) ∩ γ ⁻¹' (range f \ Q) = Ioo p q := by
    intro f f' hf hf' hd hout hcf
    have hsub : range f \ Q ⊆ range γ := fun x hx =>
      (hout ▸ ⟨.inl hx.1, hx.2⟩ : x ∈ range γ \ Q).1
    have hO : range f \ Q = range γ ∩ (Qᶜ ∩ (range f')ᶜ) := by
      ext x
      refine ⟨fun hx => ⟨hsub hx, hx.2, fun hx' => disjoint_left.1 hd hx.1 hx'⟩,
        fun ⟨hx, hxQ, hx'⟩ => ?_⟩
      exact ⟨((hout ▸ ⟨hx, hxQ⟩ : x ∈ (range f ∪ range f') \ Q).1).resolve_right hx', hxQ⟩
    obtain ⟨p, q, hp, hpq, hq, him, hpO, hqO, hJ⟩ :=
      hγ.exists_arc (hQ.isOpen_compl.inter (hclosed hf').isOpen_compl) hO hcf
        (fun h => h.2 huQ)
    have hcl : ∀ r ∈ Icc p q, γ r ∈ range f := fun r hr => by
      have h0 : γ r ∈ closure (γ '' Ioo p q) :=
        image_closure_subset_closure_image hγ.continuous
          ⟨r, by rwa [closure_Ioo hpq.ne], rfl⟩
      rw [him] at h0
      exact (hclosed hf).closure_subset (closure_mono sdiff_subset h0)
    exact ⟨p, q, hp, hpq, hq, him,
      by_contra fun hn => hpO ⟨hcl p (left_mem_Icc.2 hpq.le), hn⟩,
      by_contra fun hn => hqO ⟨hcl q (right_mem_Icc.2 hpq.le), hn⟩, hJ⟩
  obtain ⟨x, y, hux, hxy, hyu, hxim, hxQ, hyQ, hJ₁⟩ := key h₁ h₂ hdisj hout hO₁
  obtain ⟨z, w, huz, hzw, hwu, hzim, hzQ, hwQ, hJ₂⟩ :=
    key h₂ h₁ hdisj.symm (by rw [hout, union_comm]) hO₂
  obtain ⟨s₁, -, E₁⟩ := logExcess_congr hγ.continuous h₁ hxy hb₁ hc₁'
    ((hγ.injOn_Ioo u).mono (Ioo_subset_Ioo hux hyu)) (hxim.trans him₁.symm)
  obtain ⟨s₂, -, E₂⟩ := logExcess_congr hγ.continuous h₂ hzw hb₂ hc₂'
    ((hγ.injOn_Ioo u).mono (Ioo_subset_Ioo huz hwu)) (hzim.trans him₂.symm)
  have hgap : ∀ t ∈ Icc u (u + 1), t ∉ Ioo x y → t ∉ Ioo z w → γ t ∈ Q := by
    intro t ht hn₁ hn₂
    rcases eq_or_lt_of_le ht.1 with rfl | h1
    · exact huQ
    rcases eq_or_lt_of_le ht.2 with rfl | h2
    · rwa [hγ.periodic u]
    by_contra hn
    rcases (hout ▸ ⟨mem_range_self t, hn⟩ : γ t ∈ (range γ₁ ∪ range γ₂) \ Q).1 with h | h
    · exact hn₁ (hJ₁ ▸ ⟨⟨h1, h2⟩, h, hn⟩)
    · exact hn₂ (hJ₂ ▸ ⟨⟨h1, h2⟩, h, hn⟩)
  have hne : y ≤ z ∨ w ≤ x := by
    by_contra hn
    push Not at hn
    obtain ⟨t, ht, ht'⟩ := exists_between (max_lt (lt_min hxy hn.2) (lt_min hn.1 hzw) :
      max x z < min y w)
    have t1 : t ∈ Ioo x y := ⟨(max_lt_iff.1 ht).1, (lt_min_iff.1 ht').1⟩
    have t2 : t ∈ Ioo z w := ⟨(max_lt_iff.1 ht).2, (lt_min_iff.1 ht').2⟩
    exact disjoint_left.1 hdisj ((hJ₁.symm ▸ t1 : t ∈ Ioo u (u + 1) ∩ γ ⁻¹' _).2).1
      ((hJ₂.symm ▸ t2 : t ∈ Ioo u (u + 1) ∩ γ ⁻¹' _).2).1
  refine ⟨s₁, s₂, fun {h Λ k₁ k₂ k} hΛ heΛ ⟨θ₁, hθ₁, e₁, p₁⟩ ⟨θ₂, hθ₂, e₂, p₂⟩ ⟨θ, hθ, e, p⟩ =>
    ?_⟩
  have zero : ∀ {s t : ℝ}, s ≤ t → u ≤ s → t ≤ u + 1 →
      (∀ r ∈ Icc s t, r ∉ Ioo x y ∧ r ∉ Ioo z w) → logExcess Λ γ θ s t = 0 :=
    fun hst hs ht hr => logExcess_eq_zero (h := h) hγ.continuous hθ e hΛ heΛ hst fun r hr' =>
      hgap r ⟨hs.trans hr'.1, hr'.2.trans ht⟩ (hr r hr').1 (hr r hr').2
  have tot : logExcess Λ γ θ x y + logExcess Λ γ θ z w = k * (2 * π * Complex.I) := by
    rcases hne with hn | hn
    · have z1 := zero hux le_rfl (hxy.le.trans hyu) fun r hr =>
        ⟨fun h => by linarith [h.1, hr.2], fun h => by linarith [h.1, hr.2]⟩
      have z2 := zero hn (hux.trans hxy.le) (hzw.le.trans hwu) fun r hr =>
        ⟨fun h => by linarith [h.2, hr.1], fun h => by linarith [h.1, hr.2]⟩
      have z3 := zero hwu (huz.trans hzw.le) le_rfl fun r hr =>
        ⟨fun h => by linarith [h.2, hr.1], fun h => by linarith [h.2, hr.1]⟩
      simp only [logExcess, hγ.periodic u, p u] at z1 z2 z3 ⊢
      linear_combination -z1 - z2 - z3
    · have z1 := zero huz le_rfl (hzw.le.trans hwu) fun r hr =>
        ⟨fun h => by linarith [h.1, hr.2], fun h => by linarith [h.1, hr.2]⟩
      have z2 := zero hn (huz.trans hzw.le) (hxy.le.trans hyu) fun r hr =>
        ⟨fun h => by linarith [h.1, hr.2], fun h => by linarith [h.2, hr.1]⟩
      have z3 := zero hyu (hux.trans hxy.le) le_rfl fun r hr =>
        ⟨fun h => by linarith [h.2, hr.1], fun h => by linarith [h.2, hr.1]⟩
      simp only [logExcess, hγ.periodic u, p u] at z1 z2 z3 ⊢
      linear_combination -z1 - z2 - z3
  rw [E₁ hθ hθ₁ e e₁, E₂ hθ hθ₂ e e₂, hx₁ hθ₁ e₁ hΛ heΛ p₁, hx₂ hθ₂ e₂ hΛ heΛ p₂] at tot
  refine Int.cast_injective (α := ℂ)
    (mul_right_cancel₀ (b := 2 * π * Complex.I) (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) ?_)
  push_cast
  linear_combination -tot

end Canon
