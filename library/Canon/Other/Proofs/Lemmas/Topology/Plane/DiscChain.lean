import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscModels

/-!
# Chains of discs glued along arcs

Two discs in a space that meet exactly in an arc of both rims form a disc, whose rim is the two
rims less the inside of the arc. Hence a chain of discs, each glued to the previous ones along one
arc, is a disc, and a parametrisation of it can be chosen that takes the upper half of the circle
onto a given arc of the rim.

## Main results

* `Canon.exists_disc_lowerHalf`: a disc reparametrised along an arc of its rim.
* `Canon.exists_disc_union`: two discs meeting in an arc of both rims.
* `Canon.exists_disc_of_chain`: a chain of discs along an arc.
-/

noncomputable section

open Complex Set Metric Function
open scoped ComplexConjugate Real

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A point of the circle below the real axis is determined by its real part. -/
lemma eq_of_re_eq_of_im_nonpos {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hzi : z.im ≤ 0)
    (hwi : w.im ≤ 0) (h : z.re = w.re) : z = w := by
  refine Complex.ext h ?_
  have e : z.im ^ 2 = w.im ^ 2 := by
    have h₁ := Complex.sq_norm z
    have h₂ := Complex.sq_norm w
    rw [hz, normSq_apply] at h₁
    rw [hw, normSq_apply, ← h] at h₂
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with e | e <;> linarith

/-- The real part of a point of the circle, moved to `[0, 1]`. -/
lemma half_re_mem_Icc {z : ℂ} (hz : ‖z‖ ≤ 1) : (1 + z.re) / 2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 ((abs_re_le_norm z).trans hz)
  constructor <;> linarith

/-- The point of the lower half circle over a point of the interval. -/
def lowerSemicirclePoint (t : ℝ) : ℂ := ⟨2 * t - 1, -Real.sqrt (1 - (2 * t - 1) ^ 2)⟩

lemma lowerSemicirclePoint_spec {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖lowerSemicirclePoint t‖ = 1 ∧ (lowerSemicirclePoint t).im ≤ 0 ∧
      (1 + (lowerSemicirclePoint t).re) / 2 = t := by
  refine ⟨?_, neg_nonpos.2 (Real.sqrt_nonneg _), by simp [lowerSemicirclePoint]⟩
  have h : normSq (lowerSemicirclePoint t) = 1 := by
    rw [normSq_apply]
    simp only [lowerSemicirclePoint, neg_mul_neg]
    rw [Real.mul_self_sqrt (by nlinarith [ht.1, ht.2])]
    ring
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, h, one_pow]

/-- A disc reparametrised so that a given arc of its rim is run along the lower half circle. -/
theorem exists_disc_lowerHalf {f : ℂ → X} (hf : ContinuousOn f (closedBall 0 1))
    (hfi : InjOn f (closedBall 0 1)) {γ : ℝ → X} (hγ : ContinuousOn γ (Icc 0 1))
    (hγi : InjOn γ (Icc 0 1)) (hγf : γ '' Icc 0 1 ⊆ f '' sphere 0 1) :
    ∃ f' : ℂ → X, ContinuousOn f' (closedBall 0 1) ∧ InjOn f' (closedBall 0 1) ∧
      f' '' closedBall 0 1 = f '' closedBall 0 1 ∧ f' '' sphere 0 1 = f '' sphere 0 1 ∧
      ∀ z, ‖z‖ = 1 → z.im ≤ 0 → f' z = γ ((1 + z.re) / 2) := by
  set K : Set ℂ := sphere 0 1
  have hKD : K ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hinv : ContinuousOn (invFunOn f K) (f '' K) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨f '' (K ∩ C),
      (((isCompact_sphere _ _).inter_right hC).image_of_continuousOn
        ((hf.mono hKD).mono inter_subset_left)).isClosed, ?_⟩
    ext x
    constructor
    · rintro ⟨hx, z, hz, rfl⟩
      rw [mem_preimage, (hfi.mono hKD).leftInvOn_invFunOn hz] at hx
      exact ⟨⟨z, ⟨hz, hx⟩, rfl⟩, z, hz, rfl⟩
    · rintro ⟨⟨z, ⟨hz, hzC⟩, rfl⟩, hx⟩
      exact ⟨by rwa [mem_preimage, (hfi.mono hKD).leftInvOn_invFunOn hz], hx⟩
  have hmem : ∀ z ∈ lowerArc, γ ((1 + z.re) / 2) ∈ f '' K := fun z hz =>
    hγf (mem_image_of_mem γ (half_re_mem_Icc (mem_lowerArc_iff.1 hz).1.le))
  set α : ℂ → ℂ := fun z => invFunOn f K (γ ((1 + z.re) / 2))
  have hαc : ContinuousOn α lowerArc :=
    hinv.comp (hγ.comp (by fun_prop) fun z hz => half_re_mem_Icc (mem_lowerArc_iff.1 hz).1.le)
      fun z hz => hmem z hz
  have hαi : InjOn α lowerArc := fun z hz w hw h => by
    have e : γ ((1 + z.re) / 2) = γ ((1 + w.re) / 2) := by
      rw [← invFunOn_eq (hmem z hz), ← invFunOn_eq (hmem w hw)]
      exact congrArg f h
    have := hγi (half_re_mem_Icc (mem_lowerArc_iff.1 hz).1.le)
      (half_re_mem_Icc (mem_lowerArc_iff.1 hw).1.le) e
    exact eq_of_re_eq_of_im_nonpos (mem_lowerArc_iff.1 hz).1 (mem_lowerArc_iff.1 hw).1
      (mem_lowerArc_iff.1 hz).2 (mem_lowerArc_iff.1 hw).2 (by linarith)
  obtain ⟨R, hR, hRα⟩ := exists_homeomorph_extend_lowerArc hαc hαi fun z hz =>
    mem_sphere_zero_iff_norm.1 (invFunOn_mem (hmem z hz))
  have hRs : ∀ z, ‖R.symm z‖ = ‖z‖ := fun z => by
    conv_rhs => rw [← R.apply_symm_apply z]
    exact (hR _).symm
  have hRD : ∀ r : ℝ, R '' closedBall 0 r = closedBall 0 r ∧ R '' sphere 0 r = sphere 0 r :=
    fun r => by constructor <;> · rw [R.image_eq_preimage_symm]; ext x; simp [hRs]
  refine ⟨f ∘ R, hf.comp R.continuous.continuousOn fun z hz => by simpa [hR] using hz,
    hfi.comp R.injective.injOn fun z hz => by simpa [hR] using hz,
    by rw [image_comp, (hRD 1).1], by rw [image_comp, (hRD 1).2], fun z hz hi => ?_⟩
  have hzl := mem_lowerArc_iff.2 ⟨hz, hi⟩
  rw [comp_apply, hRα hzl]
  exact invFunOn_eq (hmem z hzl)

/-- The stretching of the upper half disc onto the disc along vertical lines. -/
def stretchUp (z : ℂ) : ℂ := ⟨z.re, 2 * z.im - Real.sqrt (1 - z.re ^ 2)⟩

@[fun_prop]
lemma continuous_stretchUp : Continuous stretchUp := by
  unfold stretchUp
  have h : (fun z : ℂ => (⟨z.re, 2 * z.im - Real.sqrt (1 - z.re ^ 2)⟩ : ℂ)) =
      fun z => (z.re : ℂ) + ((2 * z.im - Real.sqrt (1 - z.re ^ 2) : ℝ) : ℂ) * I :=
    funext fun z => (mk_eq_add_mul_I _ _)
  rw [h]
  fun_prop

lemma stretchUp_injective : Injective stretchUp := fun z w h => by
  obtain ⟨h₁, h₂⟩ := Complex.mk.inj h
  rw [h₁] at h₂
  exact Complex.ext h₁ (by linarith)

lemma norm_stretchUp_le {z : ℂ} (hz : ‖z‖ ≤ 1) (hi : 0 ≤ z.im) : ‖stretchUp z‖ ≤ 1 := by
  rw [norm_le_one_iff] at hz ⊢
  have hs : 0 ≤ 1 - z.re ^ 2 := by nlinarith [sq_nonneg z.im]
  have h := Real.sq_sqrt hs
  have h' := Real.sqrt_nonneg (1 - z.re ^ 2)
  have : z.im ≤ Real.sqrt (1 - z.re ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  simp only [stretchUp]
  nlinarith

/-- Every point of the disc is the stretching of a point of the upper half disc. -/
lemma exists_stretchUp_eq {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ 0 ≤ z.im ∧ stretchUp z = w := by
  rw [norm_le_one_iff] at hw
  have hs : 0 ≤ 1 - w.re ^ 2 := by nlinarith [sq_nonneg w.im]
  have h := Real.sq_sqrt hs
  have h' := Real.sqrt_nonneg (1 - w.re ^ 2)
  obtain ⟨h₁, h₂⟩ := abs_le.1 (Real.abs_le_sqrt (show w.im ^ 2 ≤ 1 - w.re ^ 2 by linarith))
  refine ⟨⟨w.re, (w.im + Real.sqrt (1 - w.re ^ 2)) / 2⟩, ?_, by dsimp only; linarith, ?_⟩
  · rw [norm_le_one_iff]
    dsimp only
    nlinarith
  · exact Complex.ext rfl (by simp only [stretchUp]; ring)

/-- The diameter goes onto the lower half circle. -/
lemma stretchUp_of_im_eq_zero {z : ℂ} (hz : ‖z‖ ≤ 1) (hi : z.im = 0) :
    ‖stretchUp z‖ = 1 ∧ (stretchUp z).im ≤ 0 := by
  rw [norm_le_one_iff, hi] at hz
  rw [norm_eq_one_iff_sq]
  simp only [stretchUp, hi]
  refine ⟨?_, by linarith [Real.sqrt_nonneg (1 - z.re ^ 2)]⟩
  linear_combination Real.sq_sqrt (show 0 ≤ 1 - z.re ^ 2 by linarith)

/-- The upper half circle is fixed. -/
lemma stretchUp_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (hi : 0 ≤ z.im) : stretchUp z = z := by
  rw [norm_eq_one_iff_sq] at hz
  refine Complex.ext rfl ?_
  simp only [stretchUp]
  rw [show 1 - z.re ^ 2 = z.im ^ 2 by linarith, Real.sqrt_sq hi]
  ring

/-- Two discs that meet exactly in an arc of both rims form a disc, whose rim is the two rims less
the inside of the arc. -/
theorem exists_disc_union {f g : ℂ → X} (hf : ContinuousOn f (closedBall 0 1))
    (hfi : InjOn f (closedBall 0 1)) (hg : ContinuousOn g (closedBall 0 1))
    (hgi : InjOn g (closedBall 0 1)) {γ : ℝ → X} (hγ : ContinuousOn γ (Icc 0 1))
    (hγi : InjOn γ (Icc 0 1)) (hγf : γ '' Icc 0 1 ⊆ f '' sphere 0 1)
    (hγg : γ '' Icc 0 1 ⊆ g '' sphere 0 1)
    (hint : f '' closedBall 0 1 ∩ g '' closedBall 0 1 ⊆ γ '' Icc 0 1) :
    ∃ F : ℂ → X, ContinuousOn F (closedBall 0 1) ∧ InjOn F (closedBall 0 1) ∧
      F '' closedBall 0 1 = f '' closedBall 0 1 ∪ g '' closedBall 0 1 ∧
      F '' sphere 0 1 = (f '' sphere 0 1 ∪ g '' sphere 0 1) \ γ '' Ioo 0 1 := by
  obtain ⟨f₁, hf₁, hfi₁, hfD, hfS, hfγ⟩ := exists_disc_lowerHalf hf hfi hγ hγi hγf
  obtain ⟨g₁, hg₁, hgi₁, hgD, hgS, hgγ⟩ := exists_disc_lowerHalf hg hgi hγ hγi hγg
  rw [← hfD, ← hgD] at hint
  rw [← hfD, ← hgD, ← hfS, ← hgS]
  set F : ℂ → X := fun z => if 0 ≤ z.im then f₁ (stretchUp z) else g₁ (stretchUp (conj z))
  have hmem : ∀ {z : ℂ}, ‖z‖ ≤ 1 → 0 ≤ z.im → stretchUp z ∈ closedBall (0 : ℂ) 1 :=
    fun hz hi => mem_closedBall_zero_iff.2 (norm_stretchUp_le hz hi)
  have hzero : ∀ {z : ℂ}, ‖z‖ ≤ 1 → z.im = 0 → f₁ (stretchUp z) = g₁ (stretchUp (conj z)) :=
    fun {z} hz hi => by
      rw [conj_eq_iff_im.2 hi, hfγ _ (stretchUp_of_im_eq_zero hz hi).1
        (stretchUp_of_im_eq_zero hz hi).2, hgγ _ (stretchUp_of_im_eq_zero hz hi).1
        (stretchUp_of_im_eq_zero hz hi).2]
  have hFu : ∀ {z : ℂ}, 0 ≤ z.im → F z = f₁ (stretchUp z) := fun hi => if_pos hi
  have hFl : ∀ {z : ℂ}, ‖z‖ ≤ 1 → z.im ≤ 0 → F z = g₁ (stretchUp (conj z)) := fun {z} hz hi => by
    by_cases h : 0 ≤ z.im
    · rw [hFu h, hzero hz (le_antisymm hi h)]
    · exact if_neg h
  have hconj : ∀ {z : ℂ}, ‖z‖ ≤ 1 → z.im ≤ 0 → stretchUp (conj z) ∈ closedBall (0 : ℂ) 1 :=
    fun hz hi => hmem (by rwa [norm_conj]) (by simpa using hi)
  -- points where the halves agree
  have hmix : ∀ {z w : ℂ}, ‖z‖ ≤ 1 → 0 ≤ z.im → ‖w‖ ≤ 1 → w.im < 0 →
      f₁ (stretchUp z) ≠ g₁ (stretchUp (conj w)) := fun {z w} hz hi hw hwi e => by
    obtain ⟨t, ht, ht'⟩ := hint ⟨⟨_, hmem hz hi, rfl⟩, ⟨_, hconj hw hwi.le, e.symm⟩⟩
    obtain ⟨hp, hpi, hpt⟩ := lowerSemicirclePoint_spec ht
    have h₂ : stretchUp (conj w) = lowerSemicirclePoint t := hgi₁ (hconj hw hwi.le)
      (mem_closedBall_zero_iff.2 hp.le) (by rw [hgγ _ hp hpi, hpt, ht', e])
    obtain ⟨u, hu, hui, hue⟩ : ∃ u : ℂ, ‖u‖ ≤ 1 ∧ u.im = 0 ∧
      stretchUp u = lowerSemicirclePoint t := by
      refine ⟨((lowerSemicirclePoint t).re : ℂ), ?_, by simp, Complex.ext (by simp [stretchUp]) ?_⟩
      · rw [norm_real, Real.norm_eq_abs]
        exact (abs_re_le_norm _).trans hp.le
      · simp [stretchUp, lowerSemicirclePoint]
    have := congrArg Complex.im (stretchUp_injective (h₂.trans hue.symm))
    rw [conj_im, hui] at this
    linarith
  have hFD : F '' closedBall 0 1 = f₁ '' closedBall 0 1 ∪ g₁ '' closedBall 0 1 := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_closedBall_zero_iff] at hz
      rcases le_total 0 z.im with hi | hi
      · exact .inl ⟨_, hmem hz hi, (hFu hi).symm⟩
      · exact .inr ⟨_, hconj hz hi, (hFl hz hi).symm⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, hz, hi, rfl⟩ := exists_stretchUp_eq (mem_closedBall_zero_iff.1 hw)
      exact ⟨z, mem_closedBall_zero_iff.2 hz, hFu hi⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, hz, hi, rfl⟩ := exists_stretchUp_eq (mem_closedBall_zero_iff.1 hw)
      refine ⟨conj z, by simpa using hz, ?_⟩
      rw [hFl (by rwa [norm_conj]) (by simpa using hi), conj_conj]
  refine ⟨F, ?_, ?_, hFD, ?_⟩
  · have hsplit : closedBall (0 : ℂ) 1 =
        (closedBall 0 1 ∩ {z | 0 ≤ z.im}) ∪ (closedBall 0 1 ∩ {z | z.im ≤ 0}) := by
      rw [← inter_union_distrib_left]
      exact (inter_eq_left.2 fun z _ => le_total 0 z.im).symm
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_im))
      (isClosed_closedBall.inter (isClosed_le continuous_im continuous_const))
    · exact (hf₁.comp (by fun_prop) fun z hz => hmem (mem_closedBall_zero_iff.1 hz.1) hz.2).congr
        fun z hz => hFu hz.2
    · exact (hg₁.comp (by fun_prop) fun z hz => hconj (mem_closedBall_zero_iff.1 hz.1) hz.2).congr
        fun z hz => hFl (mem_closedBall_zero_iff.1 hz.1) hz.2
  · intro z hz w hw e
    rw [mem_closedBall_zero_iff] at hz hw
    rcases le_or_gt 0 z.im with hi | hi <;> rcases le_or_gt 0 w.im with hi' | hi'
    · rw [hFu hi, hFu hi'] at e
      exact stretchUp_injective (hfi₁ (hmem hz hi) (hmem hw hi') e)
    · rw [hFu hi, hFl hw hi'.le] at e
      exact absurd e (hmix hz hi hw hi')
    · rw [hFu hi', hFl hz hi.le] at e
      exact absurd e.symm (hmix hw hi' hz hi)
    · rw [hFl hz hi.le, hFl hw hi'.le] at e
      exact (starRingEnd ℂ).injective (stretchUp_injective
        (hgi₁ (hconj hz hi.le) (hconj hw hi'.le) e))
  · -- the rim
    have hup : ∀ {h : ℂ → X} {z : ℂ}, InjOn h (closedBall 0 1) →
        (∀ z, ‖z‖ = 1 → z.im ≤ 0 → h z = γ ((1 + z.re) / 2)) → ‖z‖ = 1 → 0 ≤ z.im →
        h z ∉ γ '' Ioo 0 1 := fun {h z} hh hγ' hz hi => by
      rintro ⟨t, ht, e⟩
      obtain ⟨hp, hpi, hpt⟩ := lowerSemicirclePoint_spec (Ioo_subset_Icc_self ht)
      have h₁ := hh (mem_closedBall_zero_iff.2 hz.le) (mem_closedBall_zero_iff.2 hp.le)
        (by rw [hγ' _ hp hpi, hpt, e])
      have h₀ : z.im = 0 := le_antisymm (h₁ ▸ hpi) hi
      rw [norm_eq_one_iff_sq, h₀] at hz
      have h₂ := congrArg Complex.re h₁
      simp only [lowerSemicirclePoint] at h₂
      rw [h₂] at hz
      nlinarith [ht.1, ht.2]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      rcases le_total 0 z.im with hi | hi
      · rw [hFu hi, stretchUp_of_norm_eq_one hz hi]
        exact ⟨.inl ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩, hup hfi₁ hfγ hz hi⟩
      · have hz' : ‖conj z‖ = 1 := by rwa [norm_conj]
        have hi' : 0 ≤ (conj z).im := by simpa using hi
        rw [hFl hz.le hi, stretchUp_of_norm_eq_one hz' hi']
        exact ⟨.inr ⟨_, mem_sphere_zero_iff_norm.2 hz', rfl⟩, hup hgi₁ hgγ hz' hi'⟩
    · rintro x ⟨hx, hxγ⟩
      have hends : ∀ {h : ℂ → X} {w : ℂ},
          (∀ z, ‖z‖ = 1 → z.im ≤ 0 → h z = γ ((1 + z.re) / 2)) → ‖w‖ = 1 → w.im < 0 →
          h w ∈ γ '' Ioo 0 1 := fun {h w} hγ' hw hi => by
        refine ⟨_, ?_, (hγ' w hw hi.le).symm⟩
        rw [norm_eq_one_iff_sq] at hw
        constructor <;> nlinarith
      rcases hx with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;> rw [mem_sphere_zero_iff_norm] at hw
      · have hi : 0 ≤ w.im := le_of_not_gt fun h => hxγ (hends hfγ hw h)
        exact ⟨w, mem_sphere_zero_iff_norm.2 hw, by rw [hFu hi, stretchUp_of_norm_eq_one hw hi]⟩
      · have hi : 0 ≤ w.im := le_of_not_gt fun h => hxγ (hends hgγ hw h)
        refine ⟨conj w, by simpa using hw, ?_⟩
        rw [hFl (by rw [norm_conj, hw]) (by simpa using hi), conj_conj,
          stretchUp_of_norm_eq_one hw hi]

/-- A chain of discs along an arc, each meeting the earlier ones exactly in the arc by which it
is glued to the previous one, is a disc with the arc on the upper half circle, the rest of whose
rim lies in a given set when the free parts of the rims do. -/
theorem exists_disc_of_chain {L : ℕ} {D : ℕ → ℂ → X} {c : ℕ → ℝ → X} {γ : ℝ → X} {t : ℕ → ℝ}
    {B : Set X} (ht : Monotone t) (ht0 : t 0 = 0) (htL : t (L + 1) = 1)
    (hγ : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγB : γ 0 ∈ B ∧ γ 1 ∈ B)
    (hD : ∀ j ≤ L, ContinuousOn (D j) (closedBall 0 1) ∧ InjOn (D j) (closedBall 0 1))
    (hc : ∀ j < L, ContinuousOn (c j) (Icc 0 1) ∧ InjOn (c j) (Icc 0 1) ∧
      c j '' Icc 0 1 ⊆ D j '' sphere 0 1 ∧ c j '' Icc 0 1 ⊆ D (j + 1) '' sphere 0 1 ∧
      Disjoint (c j '' Ioo 0 1) (γ '' Icc 0 1) ∧
      ({c j 0, c j 1} : Set X) ⊆ γ '' Icc 0 1 ∪ B)
    (hc2 : ∀ j, j + 1 < L → Disjoint (c j '' Ioo 0 1) (c (j + 1) '' Icc 0 1))
    (harc : ∀ j ≤ L, γ '' Icc (t j) (t (j + 1)) ⊆ D j '' sphere 0 1)
    (hrim : ∀ j ≤ L, ∀ x ∈ D j '' sphere 0 1, x ∈ γ '' Icc 0 1 ∪ B ∨
      (∃ i, i + 1 = j ∧ x ∈ c i '' Icc 0 1) ∨ j < L ∧ x ∈ c j '' Icc 0 1)
    (hint : ∀ i k, i ≤ k → k < L →
      D i '' closedBall 0 1 ∩ D (k + 1) '' closedBall 0 1 ⊆ c k '' Icc 0 1) :
    ∃ f : closedBall (0 : ℂ) 1 → X, Topology.IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im} = γ '' Icc 0 1 ∧
      f '' {z | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} ⊆ B ∧
      range f = ⋃ j ≤ L, D j '' closedBall 0 1 := by
  have hle : ∀ {b}, b ≤ L + 1 → Icc (t 0) (t b) ⊆ Icc (0 : ℝ) 1 :=
    fun hb => Icc_subset_Icc ht0.ge (htL ▸ ht hb)
  have key : ∀ j ≤ L, ∃ F : ℂ → X, ContinuousOn F (closedBall 0 1) ∧ InjOn F (closedBall 0 1) ∧
      F '' closedBall 0 1 = ⋃ i ≤ j, D i '' closedBall 0 1 ∧
      γ '' Icc (t 0) (t (j + 1)) ⊆ F '' sphere 0 1 ∧
      (j < L → c j '' Icc 0 1 ⊆ F '' sphere 0 1) ∧
      ∀ x ∈ F '' sphere 0 1, x ∈ γ '' Icc 0 1 ∪ B ∨ j < L ∧ x ∈ c j '' Icc 0 1 := by
    intro j
    induction j with
    | zero =>
      intro h0
      refine ⟨D 0, (hD 0 h0).1, (hD 0 h0).2, by simp, harc 0 h0, fun h => (hc 0 h).2.2.1,
        fun x hx => ?_⟩
      rcases hrim 0 h0 x hx with h | ⟨i, hi, -⟩ | h
      exacts [.inl h, absurd hi (Nat.succ_ne_zero i), .inr h]
    | succ j ih =>
      intro hj
      obtain ⟨f, hf, hfi, hfD, hfγ, hfc, hfrim⟩ := ih (by omega)
      obtain ⟨hcc, hci, -, hcr, hcγ, hcB⟩ := hc j (by omega)
      obtain ⟨F, hF, hFi, hFD, hFS⟩ := exists_disc_union hf hfi (hD _ hj).1 (hD _ hj).2 hcc hci
        (hfc (by omega)) hcr (by
          rw [hfD, iUnion₂_inter]
          exact iUnion₂_subset fun i hi => hint i j hi (by omega))
      refine ⟨F, hF, hFi, ?_, ?_, fun hj' => ?_, fun x hx => ?_⟩
      · rw [hFD, hfD]
        exact (biUnion_le_succ (fun i => D i '' closedBall 0 1) j).symm
      · rintro _ ⟨s, hs, rfl⟩
        rw [hFS]
        refine ⟨?_, fun h => hcγ.notMem_of_mem_left h
          (mem_image_of_mem γ (hle (by omega) hs))⟩
        rcases le_total s (t (j + 1)) with h | h
        · exact .inl (hfγ ⟨s, ⟨hs.1, h⟩, rfl⟩)
        · exact .inr (harc _ hj ⟨s, ⟨h, hs.2⟩, rfl⟩)
      · rw [hFS]
        exact fun x hx => ⟨.inr ((hc _ hj').2.2.1 hx),
          fun h => (hc2 j hj').notMem_of_mem_left h hx⟩
      · rw [hFS] at hx
        obtain ⟨hx, hxo⟩ := hx
        have hglue : x ∈ c j '' Icc 0 1 → x ∈ γ '' Icc 0 1 ∪ B := by
          rintro ⟨s, hs, rfl⟩
          rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h
          exacts [hcB (.inl rfl), hcB (.inr rfl), absurd (mem_image_of_mem _ h) hxo]
        rcases hx with hx | hx
        · rcases hfrim x hx with h | ⟨-, h⟩
          exacts [.inl h, .inl (hglue h)]
        · rcases hrim _ hj x hx with h | ⟨i, hi, h⟩ | h
          · exact .inl h
          · obtain rfl : i = j := by omega
            exact .inl (hglue h)
          · exact .inr h
  obtain ⟨F, hF, hFi, hFD, hFγ, -, hFrim⟩ := key L le_rfl
  rw [ht0, htL] at hFγ
  obtain ⟨f, hf, hfi, hfD, hfS, hfγ⟩ := exists_disc_lowerHalf hF hFi hγ hγi hFγ
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hm : ∀ z : closedBall (0 : ℂ) 1, conj (z : ℂ) ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, norm_conj]
    exact mem_closedBall_zero_iff.1 z.2
  set h : closedBall (0 : ℂ) 1 → X := fun z => f (conj (z : ℂ))
  have hh : Topology.IsEmbedding h := ((hf.comp_continuous
    (continuous_conj.comp continuous_subtype_val) hm).isClosedEmbedding fun z w e =>
      Subtype.ext ((starRingEnd ℂ).injective (hfi (hm z) (hm w) e))).isEmbedding
  refine ⟨h, hh, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨z, ⟨hz, hi⟩, rfl⟩
      exact ⟨_, half_re_mem_Icc (le_of_eq (by rwa [norm_conj])),
        (hfγ (conj (z : ℂ)) (by rwa [norm_conj]) (by simpa using hi)).symm⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hp, hpi, hpt⟩ := lowerSemicirclePoint_spec hs
      refine ⟨⟨conj (lowerSemicirclePoint s), by simpa using hp.le⟩,
        ⟨by rwa [norm_conj], by simpa using hpi⟩, ?_⟩
      show f (conj (conj (lowerSemicirclePoint s))) = γ s
      rw [conj_conj, hfγ _ hp hpi, hpt]
  · rintro _ ⟨z, ⟨hz, hi⟩, rfl⟩
    have hzS : h z ∈ F '' sphere 0 1 :=
      hfS.subset ⟨conj (z : ℂ), by simpa using hz, rfl⟩
    rcases hFrim _ hzS with (⟨s, hs, e⟩ | hB) | ⟨hlt, -⟩
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
      · exact e ▸ hγB.1
      · exact e ▸ hγB.2
      · obtain ⟨hp, hpi, hpt⟩ := lowerSemicirclePoint_spec hs
        have he : conj (z : ℂ) = lowerSemicirclePoint s :=
          hfi (hm z) (mem_closedBall_zero_iff.2 hp.le)
          (by rw [hfγ _ hp hpi, hpt, e])
        have h₀ : (conj (z : ℂ)).im = 0 := le_antisymm (he ▸ hpi) (by simpa using hi)
        have h₁ : ‖conj (z : ℂ)‖ = 1 := by rwa [norm_conj]
        rw [norm_eq_one_iff_sq, h₀, he] at h₁
        simp only [lowerSemicirclePoint] at h₁
        nlinarith [hs'.1, hs'.2]
    · exact hB
    · exact absurd hlt (lt_irrefl L)
  · rw [← hFD, ← hfD]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact mem_image_of_mem f (hm z)
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨conj z, by simpa using hz⟩, congrArg f (conj_conj z)⟩

end Canon

end
