import Canon.Other.Proofs.Lemmas.Analysis.PlaneShear
import Canon.Other.Proofs.Lemmas.TQFT.Extended.CurveMatch
import Canon.Other.Proofs.Lemmas.TQFT.Extended.DiffeoIso
import Canon.Other.Proofs.TQFT.Extended.Bicategory

/-!
# Bordisms without circles have rigid cylinders

A diffeomorphism of a bordism made of arcs which keeps the positions far out moves each arc along
itself, so it is isotopic to the identity through such diffeomorphisms by interpolating times. The
isotopy is a diffeomorphism of the cylinder along the identity and the given map. Hence two
2-bordisms swept out by diffeomorphisms onto a bordism of arcs are equivalent.

## Main results

* `TwoBordism.isDiffeomorphicAlong_id_of_isArcs`: the isotopy.
* `TwoCell.mk_eq_mk_of_isArcs`: the sweeps onto a bordism of arcs are equal as 2-morphisms.
-/

open Set Filter Topology Function CategoryTheory
open scoped ContDiff

noncomputable section

namespace Canon

open SignedSubmanifold

variable {ε : Type*} [InvolutiveNeg ε] {X Y : BordismPoints ε}

namespace MooreBordism

variable {M N : MooreBordism X Y} {γ : ℝ → ℝ × BordismAmbient}

/-- A bordism is made of arcs if none of its curves is periodic. -/
def IsArcs (N : MooreBordism X Y) : Prop :=
  ∀ γ, N.IsCurve γ → Injective γ

/-- For large times an arc runs along a line over a point with velocity `±1` in time. -/
theorem IsCurve.exists_endLine (hγ : N.IsCurve γ) (hi : Injective γ) :
    ∃ x e c T, (e = 1 ∨ e = -1) ∧ ∀ t ≥ T, γ t = (c + e * t, x) := by
  rcases hγ.endsAt hi with ⟨x, -, c, hc⟩ | ⟨x, -, c, hc⟩ <;>
    obtain ⟨T, hT⟩ := eventually_atTop.1 hc
  · exact ⟨x, -1, c, T, Or.inr rfl, fun t ht ↦ by simp [hT t ht, sub_eq_add_neg]⟩
  · exact ⟨x, 1, c, T, Or.inl rfl, fun t ht ↦ by simp [hT t ht, add_comm]⟩

/-- For small times an arc runs along a line over a point with velocity `±1` in time. -/
theorem IsCurve.exists_startLine (hγ : N.IsCurve γ) (hi : Injective γ) :
    ∃ x e c T, (e = 1 ∨ e = -1) ∧ ∀ t ≤ T, γ t = (c + e * t, x) := by
  obtain ⟨x, e, c, T, he, hT⟩ := hγ.comp_neg.exists_endLine (hi.comp neg_injective)
  refine ⟨x, -e, c, -T, ?_, fun t ht ↦ ?_⟩
  · rcases he with rfl | rfl <;> simp
  · simpa using hT (-t) (by linarith)

/-- For large times a diffeomorphism keeping positions far out shifts the times of an arc. -/
theorem IsCurve.exists_shift (hγ : N.IsCurve γ) (hi : Injective γ) (φ : N.Diffeo N)
    (hfix : ∃ R, ∀ p ∈ N.toSubmanifold.carrier, R < |p.1| → (φ.toFun p).2 = p.2) :
    ∃ d T, ∀ t ≥ T, φ.toFun (γ t) = γ (t + d) := by
  obtain ⟨x, e, c, T, he, hT⟩ := hγ.exists_endLine hi
  obtain ⟨R, hR⟩ := hfix
  obtain ⟨R', hR'⟩ := φ.shift_toFun 0
  set t₀ := |c| + |R| + |R'| + |T| + 1
  have hT0 : T ≤ t₀ := by linarith [le_abs_self T, abs_nonneg c, abs_nonneg R, abs_nonneg R']
  have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hfar : R < |c + e * t₀| ∧ R' < |c + e * t₀| := by
    have : |t₀| ≤ |c + e * t₀| + |c| := by
      have h2 := abs_add_le (c + e * t₀) (-c)
      rw [add_neg_cancel_comm, abs_neg, abs_mul] at h2
      rcases he with rfl | rfl <;> simpa using h2
    rw [abs_of_pos (show 0 < t₀ by positivity)] at this
    constructor <;> linarith [le_abs_self R, le_abs_self R', abs_nonneg R, abs_nonneg R',
      abs_nonneg T]
  have hpos : (φ.toFun (γ t₀)).2 = x := by
    rw [hR _ (hγ.mem t₀) (by rw [hT t₀ hT0]; exact hfar.1), hT t₀ hT0]
  set τ := (φ.toFun (γ t₀)).1
  refine ⟨e * (τ - c) - t₀, max t₀ (T - (e * (τ - c) - t₀)), fun t ht ↦ ?_⟩
  have ht0 : t₀ ≤ t := (le_max_left _ _).trans ht
  have hline : γ t = γ t₀ + (e * (t - t₀)) • ((1 : ℝ), (0 : BordismAmbient)) := by
    rw [hT t (hT0.trans ht0), hT t₀ hT0]
    simp [Prod.ext_iff]
    ring
  have hφ : φ.toFun (γ t) = (τ + e * (t - t₀), x) := by
    have hp := hR' _ (hγ.mem t₀)
    have hone : e = 1 ∧ R' < (γ t₀).1 ∨ e = -1 ∧ (γ t₀).1 < -R' := by
      rw [hT t₀ hT0]
      have hc := abs_le.1 (le_refl |c|)
      rcases he with rfl | rfl
      · refine Or.inl ⟨rfl, ?_⟩
        linarith [le_abs_self R', abs_nonneg R, abs_nonneg T]
      · refine Or.inr ⟨rfl, ?_⟩
        linarith [le_abs_self R', abs_nonneg R, abs_nonneg T]
    have hmove : φ.toFun (γ t) = φ.toFun (γ t₀) + (e * (t - t₀)) • ((1 : ℝ), 0) := by
      rw [hline]
      rcases hone with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact (hp.1 h).2 _ (by linarith)
      · exact (hp.2 h).2 _ (by linarith)
    rw [hmove, Prod.ext_iff]
    simp [τ, hpos]
  rw [hφ, hT _ (by linarith [(le_max_right t₀ _).trans ht])]
  congr 1
  linear_combination -(τ - c) * he2

/-- A diffeomorphism keeping positions far out changes the time along each arc by a smooth map,
which is a shift far out on either side. -/
theorem IsCurve.exists_time (hγ : N.IsCurve γ) (hi : Injective γ) (φ : N.Diffeo N)
    (hfix : ∃ R, ∀ p ∈ N.toSubmanifold.carrier, R < |p.1| → (φ.toFun p).2 = p.2) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, φ.toFun (γ t) = γ (h t)) ∧
      ∃ a b T, (∀ t ≥ T, h t = t + a) ∧ ∀ t ≤ -T, h t = t + b := by
  obtain ⟨a, T₁, ha⟩ := hγ.exists_shift hi φ hfix
  obtain ⟨b, T₂, hb⟩ := hγ.comp_neg.exists_shift (hi.comp neg_injective) φ hfix
  have hmaps : ∀ t, φ.toFun (γ t) ∈ range γ := by
    have hcont : Continuous fun t ↦ φ.toFun (γ t) :=
      φ.isSignedMap_toFun.2.1.continuousOn.comp_continuous hγ.contDiff.continuous hγ.mem
    intro t
    have hT : φ.toFun (γ T₁) = γ (T₁ + a) := ha T₁ le_rfl
    have hsub := (isPreconnected_range hcont).subset_connectedComponentIn (mem_range_self T₁)
      (range_subset_iff.2 fun s ↦ φ.isSignedMap_toFun.1 (hγ.mem s))
    rw [hT, ← hγ.range_eq_connectedComponentIn] at hsub
    exact hsub (mem_range_self t)
  choose h hh using hmaps
  refine ⟨h, contDiff_iff_contDiffAt.2 fun t ↦ ?_, fun t ↦ (hh t).symm, a, -b, max T₁ T₂,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨U, τ, hU, htU, hτ, -, hinv⟩ := IsUnitCurve.exists_local_inverse
      (N.toSubmanifold.isSubmanifold.image_equiv timeSpaceEquiv) hγ (h t) one_pos
    set g : ℝ → WithLp 2 (ℝ × BordismAmbient) := fun s ↦ timeSpaceEquiv (φ.toFun (γ s))
    have hg : ContDiff ℝ ∞ g := timeSpaceEquiv.contDiff.comp
      (contDiffOn_univ.1 (φ.isSignedMap_toFun.2.1.comp hγ.contDiff.contDiffOn
        fun s _ ↦ hγ.mem s))
    have hgt : g t ∈ U := by simpa [g, ← hh t] using htU
    refine ((hτ.contDiffAt (hU.mem_nhds hgt)).comp t hg.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hg.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hgt)] with s hs
    refine hi (timeSpaceEquiv.injective (?_ : _ = timeSpaceEquiv (γ (τ (g s)))))
    rw [show timeSpaceEquiv (γ (h s)) = g s by simp [g, hh s]]
    exact ((hinv _ ⟨mem_image_of_mem _ (φ.isSignedMap_toFun.1 (hγ.mem s)), hs⟩).2).symm
  · exact hi ((hh t).trans (ha t ((le_max_left _ _).trans ht)))
  · refine hi ((hh t).trans ?_)
    have := hb (-t) (by linarith [le_max_right T₁ T₂])
    simpa [neg_add, add_comm] using this

/-- The interpolation between the identity and a change of time along an arc, as a
diffeomorphism of the plane of height and time. -/
theorem IsCurve.exists_interpolation (hγ : N.IsCurve γ) (hi : Injective γ) (φ : N.Diffeo N)
    (hfix : ∃ R, ∀ p ∈ N.toSubmanifold.carrier, R < |p.1| → (φ.toFun p).2 = p.2) :
    ∃ θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ θ.symm ∧
      (∀ p, (θ p).1 = p.1) ∧ (∀ p, 0 < (fderiv ℝ θ p (0, 1)).2) ∧
      (∀ p, 0 < (fderiv ℝ θ.symm p (0, 1)).2) ∧ (∀ p, p.1 ≤ 0 → θ p = p) ∧
      (∀ s t, 1 ≤ s → φ.toFun (γ t) = γ (θ (s, t)).2) ∧
      ∃ (a b : ℝ → ℝ) (D T : ℝ), (∀ s, |a s| ≤ D ∧ |b s| ≤ D) ∧
          (∀ s t, T ≤ t → (θ (s, t)).2 = t + a s) ∧
        ∀ s t, t ≤ -T → (θ (s, t)).2 = t + b s := by
  obtain ⟨h, hh, hφh, a, b, T, ha, hb⟩ := hγ.exists_time hi φ hfix
  obtain ⟨k, hk, hφk, -⟩ := hγ.exists_time hi φ.symm (φ.exists_invFun_position hfix)
  have hkh : ∀ t, k (h t) = t := fun t ↦ hi (by
    rw [← hφk (h t), ← hφh t]
    exact φ.left_inv (hγ.mem t))
  have hne : ∀ t, deriv h t ≠ 0 := fun t h0 ↦ by
    have h1 : HasDerivAt (k ∘ h) (deriv k (h t) * deriv h t) t :=
      (hk.differentiable (by simp) _).hasDerivAt.comp t (hh.differentiable (by simp) t).hasDerivAt
    rw [h0, mul_zero, show k ∘ h = id from funext hkh] at h1
    exact one_ne_zero ((hasDerivAt_id t).unique h1)
  have hone : deriv h (T + 1) = 1 := by
    have he : h =ᶠ[𝓝 (T + 1)] fun t ↦ t + a :=
      eventually_of_mem (Ioi_mem_nhds (lt_add_one T)) fun t ht ↦ ha t (le_of_lt ht)
    rw [he.deriv_eq]
    simp
  have hpos : ∀ t, 0 < deriv h t := by
    intro t
    by_contra! hneg
    obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ (T + 1))
      (hh.continuous_deriv (by simp)).continuousOn (show (0 : ℝ) ∈ Icc _ _ from
        ⟨hneg, by rw [hone]; exact zero_le_one⟩)
    exact hne u hu
  set g : ℝ × ℝ → ℝ := fun p ↦ Real.smoothTransition p.1 * (h p.2 - p.2)
  have hg : ContDiff ℝ ∞ g := (Real.smoothTransition.contDiff.comp contDiff_fst).mul
    ((hh.comp contDiff_snd).sub contDiff_snd)
  have hlam : ∀ s, 0 ≤ Real.smoothTransition s ∧ Real.smoothTransition s ≤ 1 := fun s ↦
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -|T|) (b := |T|)).exists_bound_of_continuousOn
    (hh.continuous.sub continuous_id).continuousOn
  set C := |B| + |a| + |b|
  have hbound : ∀ p, |g p| ≤ C := by
    rintro ⟨s, t⟩
    have : |h t - t| ≤ C := by
      rcases le_or_gt T t with ht | ht
      · rw [ha t ht, add_sub_cancel_left]
        linarith [abs_nonneg B, abs_nonneg b]
      rcases le_or_gt t (-T) with ht' | ht'
      · rw [hb t ht', add_sub_cancel_left]
        linarith [abs_nonneg B, abs_nonneg a]
      · have := hB t ⟨by linarith [le_abs_self T], by linarith [le_abs_self T]⟩
        simp only [Pi.sub_apply, id, Real.norm_eq_abs] at this
        linarith [le_abs_self B, abs_nonneg a, abs_nonneg b]
    show |Real.smoothTransition s * (h t - t)| ≤ C
    rw [abs_mul, abs_of_nonneg (hlam s).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hlam s).2).trans this
  have hgd : ∀ s t, fderiv ℝ g (s, t) (0, 1) = Real.smoothTransition s * (deriv h t - 1) := by
    intro s t
    have h1 : HasDerivAt (fun t ↦ g (s, t)) (fderiv ℝ g (s, t) (0, 1)) t :=
      (hg.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    have h2 : HasDerivAt (fun t ↦ g (s, t)) (Real.smoothTransition s * (deriv h t - 1)) t :=
      ((hh.differentiable (by simp) t).hasDerivAt.fun_sub (hasDerivAt_id' t)).const_mul
        (Real.smoothTransition s)
    exact h1.unique h2
  have hd : ∀ p, -1 < fderiv ℝ g p (0, 1) := by
    rintro ⟨s, t⟩
    rw [hgd]
    nlinarith [hlam s, hpos t, mul_nonneg (hlam s).1 (hpos t).le]
  obtain ⟨θ, hθ, hθ', hθsymm, hθx⟩ := exists_homeomorph_shear hg hbound hd
  refine ⟨θ, hθ, hθ', fun p ↦ by rw [hθx], fun p ↦ ?_, hθsymm, fun p hp ↦ ?_, fun s t hs ↦ ?_,
    fun s ↦ Real.smoothTransition s * a, fun s ↦ Real.smoothTransition s * b, C, T,
    fun s ↦ ⟨?_, ?_⟩, fun s t ht ↦ ?_, fun s t ht ↦ ?_⟩
  · have he : (θ : ℝ × ℝ → ℝ × ℝ) = fun p ↦ (p.1, p.2 + g p) := funext hθx
    have h2 := (hasFDerivAt_fst (p := p)).prodMk
      ((hasFDerivAt_snd (p := p)).add (hg.differentiable (by simp) p).hasFDerivAt)
    rw [he, HasFDerivAt.fderiv (f := fun p : ℝ × ℝ ↦ (p.1, p.2 + g p)) h2]
    simpa using by linarith [hd p]
  · rw [hθx]
    simp [g, Real.smoothTransition.zero_of_nonpos hp]
  · rw [hθx, hφh t]
    simp [g, Real.smoothTransition.one_of_one_le hs]
  · rw [abs_mul, abs_of_nonneg (hlam s).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hlam s).2).trans
      (by linarith [abs_nonneg B, abs_nonneg b])
  · rw [abs_mul, abs_of_nonneg (hlam s).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hlam s).2).trans
      (by linarith [abs_nonneg B, abs_nonneg a])
  · rw [hθx]
    simp [g, ha t ht]
  · rw [hθx]
    simp [g, hb t ht]

/-- A map along an arc which is a shift by bounded amounts far out commutes with translation in
time far out. -/
theorem IsCurve.exists_far (hγ : N.IsCurve γ) (hi : Injective γ) {Θ : ℝ × ℝ → ℝ}
    {a b : ℝ → ℝ} {D T : ℝ} (hD : ∀ s, |a s| ≤ D ∧ |b s| ≤ D)
    (ha : ∀ s t, T ≤ t → Θ (s, t) = t + a s) (hb : ∀ s t, t ≤ -T → Θ (s, t) = t + b s)
    (R' σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ R, ∀ s t, R < σ * (γ t).1 → R' < σ * (γ (Θ (s, t))).1 ∧
      ∀ r : ℝ, 0 ≤ r → ∃ t', γ t' = γ t + (σ * r) • ((1 : ℝ), (0 : BordismAmbient)) ∧
        γ (Θ (s, t')) = γ (Θ (s, t)) + (σ * r) • ((1 : ℝ), (0 : BordismAmbient)) := by
  obtain ⟨x₁, e₁, c₁, T₁, he₁, h₁⟩ := hγ.exists_endLine hi
  obtain ⟨x₂, e₂, c₂, T₂, he₂, h₂⟩ := hγ.exists_startLine hi
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0).1
  set T' := max T (max (T₁ + D) (D - T₂))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -|T'|) (b := |T'|)).exists_bound_of_continuousOn
    hγ.contDiff.continuous.fst.continuousOn
  have hT' : T ≤ T' ∧ T₁ + D ≤ T' ∧ D - T₂ ≤ T' := ⟨le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨|B| + 2 * |c₁| + 2 * |c₂| + |T'| + |R'| + D, fun s t ht ↦ ?_⟩
  obtain ⟨hDa, hDb⟩ := hD s
  rw [abs_le] at hDa hDb
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσc : ∀ c, σ * c ≤ |c| ∧ -|c| ≤ σ * c := fun c ↦ by
    rcases hσ with rfl | rfl <;> constructor <;> linarith [le_abs_self c, neg_abs_le c]
  rcases le_or_gt T' t with hbig | hbig
  · have e := h₁ t (by linarith [hT'.2.1])
    have hval : Θ (s, t) = t + a s := ha s t (hT'.1.trans hbig)
    have e' := h₁ (t + a s) (by linarith [hT'.2.1])
    rw [e] at ht
    simp only at ht
    have hs : e₁ = σ := by
      by_contra hne
      have : σ * (e₁ * t) = -t := by
        rcases he₁ with rfl | rfl <;> rcases hσ with rfl | rfl <;> simp at hne ⊢
      nlinarith [hσc c₁, abs_nonneg B, abs_nonneg c₂, abs_nonneg R', neg_abs_le T', abs_nonneg T']
    subst hs
    have hm : ∀ u, e₁ * (e₁ * u) = u := fun u ↦ by rw [← mul_assoc, hσ2, one_mul]
    rw [mul_add, hm] at ht
    refine ⟨?_, fun r hr ↦ ⟨t + r, ?_, ?_⟩⟩
    · rw [hval, e']
      simp only [mul_add, hm]
      linarith [hσc c₁, abs_nonneg B, abs_nonneg c₂, le_abs_self R', abs_nonneg T']
    · rw [e, h₁ (t + r) (by linarith [hT'.2.1])]
      simp [Prod.ext_iff]
      ring
    · rw [hval, ha s (t + r) (by linarith [hT'.1]), e', h₁ (t + r + a s) (by linarith [hT'.2.1])]
      simp [Prod.ext_iff]
      ring
  rcases le_or_gt t (-T') with hsmall | hsmall
  · have e := h₂ t (by linarith [hT'.2.2])
    have hval : Θ (s, t) = t + b s := hb s t (by linarith [hT'.1])
    have e' := h₂ (t + b s) (by linarith [hT'.2.2])
    rw [e] at ht
    simp only at ht
    have hs : e₂ = -σ := by
      by_contra hne
      have : σ * (e₂ * t) = t := by
        rcases he₂ with rfl | rfl <;> rcases hσ with rfl | rfl <;> simp at hne ⊢
      nlinarith [hσc c₂, abs_nonneg B, abs_nonneg c₁, abs_nonneg R', neg_abs_le T', abs_nonneg T']
    subst hs
    have hm : ∀ u, σ * (-σ * u) = -u := fun u ↦ by
      rw [neg_mul, mul_neg, ← mul_assoc, hσ2, one_mul]
    rw [mul_add, hm] at ht
    refine ⟨?_, fun r hr ↦ ⟨t - r, ?_, ?_⟩⟩
    · rw [hval, e']
      simp only [mul_add, hm]
      linarith [hσc c₂, abs_nonneg B, abs_nonneg c₁, le_abs_self R', abs_nonneg T']
    · rw [e, h₂ (t - r) (by linarith [hT'.2.2])]
      simp [Prod.ext_iff]
      ring
    · rw [hval, hb s (t - r) (by linarith [hT'.1]), e', h₂ (t - r + b s) (by linarith [hT'.2.2])]
      simp [Prod.ext_iff]
      ring
  · exfalso
    have := hB t ⟨by linarith [le_abs_self T'], by linarith [le_abs_self T']⟩
    rw [Real.norm_eq_abs, abs_le] at this
    rcases hσ with rfl | rfl <;>
      linarith [le_abs_self B, abs_nonneg c₁, abs_nonneg c₂, abs_nonneg R', abs_nonneg T']

open Classical in
/-- The map of the cylinder which moves each point along its curve as prescribed in the plane of
height and time. -/
def planeAlong {ι : Type*} (γ : ι → ℝ → ℝ × BordismAmbient) (Θ : ι → ℝ × ℝ → ℝ)
    (q : SurfaceAmbient) : SurfaceAmbient :=
  if h : ∃ i t, γ i t = q.2 then
    (q.1, γ h.choose (Θ h.choose (q.1, h.choose_spec.choose)))
  else q

variable {ι : Type*} {γs : ι → ℝ → ℝ × BordismAmbient} {Θ : ι → ℝ × ℝ → ℝ}

/-- The value of the map on a curve. -/
theorem planeAlong_apply (hinj : ∀ i j s t, γs i s = γs j t → i = j ∧ s = t) (i : ι) (s t : ℝ) :
    planeAlong γs Θ (s, γs i t) = (s, γs i (Θ i (s, t))) := by
  have h : ∃ j u, γs j u = ((s, γs i t) : SurfaceAmbient).2 := ⟨i, t, rfl⟩
  rw [planeAlong, dif_pos h]
  obtain ⟨h1, h2⟩ := hinj _ _ _ _ h.choose_spec.choose_spec
  simp only at h2 ⊢
  rw [h2, h1]

/-- The map is smooth and keeps signs if time increases along each curve. -/
theorem isSignedMap_planeAlong (hinj : ∀ i j s t, γs i s = γs j t → i = j ∧ s = t)
    (hcurve : ∀ i, N.IsCurve (γs i))
    (hcover : ∀ p ∈ N.toSubmanifold.carrier, ∃ i t, γs i t = p) (hΘ : ∀ i, ContDiff ℝ ∞ (Θ i))
    (hpos : ∀ i p, 0 < fderiv ℝ (Θ i) p (0, 1)) :
    IsSignedMap (planeAlong γs Θ) N.toSubmanifold.cylinder N.toSubmanifold.cylinder := by
  set A := N.toSubmanifold.cylinder
  have hmaps : MapsTo (planeAlong γs Θ) A.carrier A.carrier := by
    rintro ⟨s, p⟩ hq
    obtain ⟨i, t, rfl⟩ := hcover p hq.2
    rw [planeAlong_apply hinj]
    exact ⟨trivial, (hcurve i).mem _⟩
  have hsmooth : ∀ i s t, ContDiffWithinAt ℝ ∞ (planeAlong γs Θ) A.carrier (s, γs i t) := by
    intro i s t
    obtain ⟨U, τ, hU, htU, hτ, hτt, hinv⟩ := IsUnitCurve.exists_local_inverse
      (N.toSubmanifold.isSubmanifold.image_equiv timeSpaceEquiv) (hcurve i) t one_pos
    have hg : ContDiffAt ℝ ∞ (fun q : SurfaceAmbient ↦
        (q.1, γs i (Θ i (q.1, τ (timeSpaceEquiv q.2))))) (s, γs i t) := by
      refine contDiffAt_fst.prodMk ((hcurve i).contDiff.contDiffAt.comp _
        ((hΘ i).contDiffAt.comp _ (contDiffAt_fst.prodMk ?_)))
      exact (hτ.contDiffAt (hU.mem_nhds htU)).comp (s, γs i t)
        (timeSpaceEquiv.contDiff.contDiffAt.comp _ contDiffAt_snd)
    refine hg.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (((hU.preimage timeSpaceEquiv.continuous).preimage continuous_snd).mem_nhds htU)]
        with q hq hqU
      have := (hinv _ ⟨mem_image_of_mem _ hq.2, hqU⟩).2
      have e : γs i (τ (timeSpaceEquiv q.2)) = q.2 := timeSpaceEquiv.injective this
      conv_lhs => rw [← Prod.mk.eta (p := q), ← e]
      exact planeAlong_apply hinj i _ _
    · rw [planeAlong_apply hinj]
      exact congrArg (fun u ↦ (s, γs i (Θ i (s, u)))) hτt.symm
  refine ⟨hmaps, ?_, ?_⟩
  · rintro ⟨s, p⟩ hq
    obtain ⟨i, t, rfl⟩ := hcover p hq.2
    exact hsmooth i s t
  rintro ⟨s, p⟩ w b hw
  obtain ⟨i, t, rfl⟩ := hcover p (A.isTangentFrame hw).1.2
  set γ := γs i
  have hγd : ∀ x, HasDerivAt γ (deriv γ x) x := fun x ↦
    ((hcurve i).contDiff.differentiable (by simp) x).hasDerivAt
  set u := Θ i (s, t)
  obtain ⟨a, ha, -⟩ := N.toSubmanifold.existsUnique_hasSign
    (isTangentFrame_velocity ((hcurve i).contDiff.differentiable (by simp)) (hcurve i).mem
      (CurveMatch.deriv_source_ne_zero (hcurve i)) t)
  have hu := N.toSubmanifold.hasSign_of_hasSign_curve (hcurve i).contDiff (hcurve i).mem
    (CurveMatch.deriv_source_ne_zero (hcurve i)) ha u
  have hs₁ := N.toSubmanifold.hasSign_cylinderFrame ha s
  have hs₂ := N.toSubmanifold.hasSign_cylinderFrame hu s
  set L := fderivWithin ℝ (planeAlong γs Θ) A.carrier (s, γ t)
  set K := fderiv ℝ (Θ i) (s, t)
  have hΦ : HasFDerivWithinAt (planeAlong γs Θ) L A.carrier (s, γ t) :=
    ((hsmooth i s t).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hΘd := ((hΘ i).differentiable (by simp) (s, t)).hasFDerivAt
  have hL0 : L (1, 0) = (1, K (1, 0) • deriv γ u) := by
    have hc : HasDerivAt (fun x : ℝ ↦ ((x, γ t) : SurfaceAmbient)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s (γ t))
    have h1 : HasDerivAt (fun x ↦ planeAlong γs Θ (x, γ t)) (L (1, 0)) s :=
      HasFDerivWithinAt.comp_hasDerivAt (f := fun x : ℝ ↦ ((x, γ t) : SurfaceAmbient)) s hΦ hc
        (Eventually.of_forall fun x ↦ show ((x, γ t) : SurfaceAmbient) ∈ A.carrier from
          ⟨trivial, (hcurve i).mem t⟩)
    have h2 : HasDerivAt (fun x ↦ ((x, γ (Θ i (x, t))) : SurfaceAmbient))
        (1, K (1, 0) • deriv γ u) s :=
      (hasDerivAt_id s).prodMk ((hγd u).scomp s
        (hΘd.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))))
    exact h1.unique (h2.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ planeAlong_apply hinj i x t))
  have hL1 : L (0, deriv γ t) = (0, K (0, 1) • deriv γ u) := by
    have hc : HasDerivAt (fun x : ℝ ↦ ((s, γ x) : SurfaceAmbient)) (0, deriv γ t) t :=
      (hasDerivAt_const t s).prodMk (hγd t)
    have h1 : HasDerivAt (fun x ↦ planeAlong γs Θ (s, γ x)) (L (0, deriv γ t)) t :=
      HasFDerivWithinAt.comp_hasDerivAt (f := fun x : ℝ ↦ ((s, γ x) : SurfaceAmbient)) t hΦ hc
        (Eventually.of_forall fun x ↦ show ((s, γ x) : SurfaceAmbient) ∈ A.carrier from
          ⟨trivial, (hcurve i).mem x⟩)
    have h2 : HasDerivAt (fun x ↦ ((s, γ (Θ i (s, x))) : SurfaceAmbient))
        (0, K (0, 1) • deriv γ u) t :=
      (hasDerivAt_const t s).prodMk ((hγd u).scomp t
        (hΘd.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))))
    exact h1.unique (h2.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ planeAlong_apply hinj i s x))
  set J : Matrix (Fin 2) (Fin 2) ℝ := !![1, K (1, 0); 0, K (0, 1)]
  have hJ : 0 < J.det := by simpa [J, Matrix.det_fin_two] using hpos i (s, t)
  have himage : L ∘ cylinderFrame (fun _ : Fin 1 ↦ deriv γ t) =
      frameComb J (cylinderFrame fun _ : Fin 1 ↦ deriv γ u) := by
    funext j
    fin_cases j <;>
      simp [cylinderFrame, frameComb, J, Fin.sum_univ_two, hL0, hL1]
  obtain ⟨C, hC, rfl⟩ := A.isSubmanifold.exists_frameComb (A.isTangentFrame hs₁)
    (A.isTangentFrame hw)
  have he : L ∘ frameComb C (cylinderFrame fun _ : Fin 1 ↦ deriv γ t) =
      frameComb (C * J) (cylinderFrame fun _ : Fin 1 ↦ deriv γ u) := by
    rw [frameComb_mul, ← himage]
    exact map_frameComb L.toLinearMap C _
  rw [he, planeAlong_apply hinj]
  rcases hC.lt_or_gt with h | h
  · rw [hasSign_unique hw (A.hasSign_of_det_neg hs₁ h)]
    exact A.hasSign_of_det_neg hs₂ (by rw [Matrix.det_mul]; exact mul_neg_of_neg_of_pos h hJ)
  · rw [hasSign_unique hw (A.hasSign_of_det_pos hs₁ h)]
    exact A.hasSign_of_det_pos hs₂ (by rw [Matrix.det_mul]; exact mul_pos h hJ)

/-- The map commutes with translation in time far out if it is a bounded shift far out on each
curve. -/
theorem isShiftAtEnds_planeAlong [Finite ι]
    (hinj : ∀ i j s t, γs i s = γs j t → i = j ∧ s = t) (hcurve : ∀ i, N.IsCurve (γs i))
    (hcover : ∀ p ∈ N.toSubmanifold.carrier, ∃ i t, γs i t = p)
    (hend : ∀ i, ∃ (a b : ℝ → ℝ) (D T : ℝ), (∀ s, |a s| ≤ D ∧ |b s| ≤ D) ∧
      (∀ s t, T ≤ t → Θ i (s, t) = t + a s) ∧ ∀ s t, t ≤ -T → Θ i (s, t) = t + b s) :
    IsShiftAtEnds (fun q : SurfaceAmbient ↦ q.2.1) (0, (1, 0)) (planeAlong γs Θ)
      N.toSubmanifold.cylinder.carrier := by
  intro R'
  have hi : ∀ i, Injective (γs i) := fun i s t h ↦ (hinj i i s t h).2
  choose a b D T hD ha hb using hend
  choose R₁ hR₁ using fun i ↦
    (hcurve i).exists_far (hi i) (hD i) (ha i) (hb i) R' 1 (Or.inl rfl)
  choose R₂ hR₂ using fun i ↦
    (hcurve i).exists_far (hi i) (hD i) (ha i) (hb i) R' (-1) (Or.inr rfl)
  obtain ⟨R, hR⟩ := Finite.exists_le fun i ↦ max (R₁ i) (R₂ i)
  refine ⟨R, fun ⟨s, p⟩ hq ↦ ?_⟩
  obtain ⟨i, t, rfl⟩ := hcover p hq.2
  have hRi := max_le_iff.1 (hR i)
  simp only [planeAlong_apply hinj]
  constructor <;> intro h
  · obtain ⟨h1, h2⟩ := hR₁ i s t (by linarith)
    refine ⟨by linarith, fun r hr ↦ ?_⟩
    obtain ⟨t', e, e'⟩ := h2 r hr
    simp only [one_mul] at e e'
    simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero]
    rw [← show ((r, 0) : ℝ × BordismAmbient) = r • (1, 0) by simp] at e e'
    rw [← e, planeAlong_apply hinj, e']
  · obtain ⟨h1, h2⟩ := hR₂ i s t (by linarith)
    refine ⟨by linarith, fun r hr ↦ ?_⟩
    obtain ⟨t', e, e'⟩ := h2 (-r) (by linarith)
    simp only [neg_mul, one_mul, neg_neg] at e e'
    simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero]
    rw [← show ((r, 0) : ℝ × BordismAmbient) = r • (1, 0) by simp] at e e'
    rw [← e, planeAlong_apply hinj, e']

/-- A bordism of arcs is covered by finitely many arcs which meet only if equal. -/
theorem IsArcs.exists_arcs (hN : N.IsArcs) :
    ∃ (ι : Type) (_ : Finite ι) (γs : ι → ℝ → ℝ × BordismAmbient),
      (∀ i, N.IsCurve (γs i)) ∧ (∀ i j s t, γs i s = γs j t → i = j ∧ s = t) ∧
        ∀ p ∈ N.toSubmanifold.carrier, ∃ i t, γs i t = p := by
  set C := connectedComponentIn N.toSubmanifold.carrier '' N.toSubmanifold.carrier
  have hC : ∀ c : C, ∃ γ, N.IsCurve γ ∧ range γ = c.1 := by
    rintro ⟨_, p, hp, rfl⟩
    obtain ⟨γ, hγ, -, hr, -⟩ := exists_isCurve hp
    exact ⟨γ, hγ, hr⟩
  choose γs hγ hr using hC
  refine ⟨C, N.finite_components.to_subtype, γs, hγ, fun i j s t h ↦ ?_, fun p hp ↦ ?_⟩
  · have hij : i = j := Subtype.ext (by
      rw [← hr i, ← hr j, (hγ i).range_eq_connectedComponentIn s,
        (hγ j).range_eq_connectedComponentIn t, h])
    subst hij
    exact ⟨rfl, hN _ (hγ i) h⟩
  · have : p ∈ range (γs ⟨_, mem_image_of_mem _ hp⟩) := by
      rw [hr]
      exact mem_connectedComponentIn hp
    obtain ⟨t, ht⟩ := this
    exact ⟨_, t, ht⟩

end MooreBordism

open MooreBordism

variable {M N : MooreBordism X Y}

/-- A diffeomorphism of a bordism of arcs keeping positions far out is isotopic to the identity:
the cylinder is diffeomorphic to itself along the identity and the diffeomorphism. -/
theorem TwoBordism.isDiffeomorphicAlong_id_of_isArcs (hN : N.IsArcs) (φ : N.Diffeo N)
    (hfix : ∃ R, ∀ p ∈ N.toSubmanifold.carrier, R < |p.1| → (φ.toFun p).2 = p.2) :
    IsDiffeomorphicAlong (MooreBordism.Diffeo.refl N) φ (TwoBordism.id N) (TwoBordism.id N) := by
  obtain ⟨ι, hι, γs, hcurve, hinj, hcover⟩ := hN.exists_arcs
  choose θ hθ hθ' hfst hd hd' hlow hhigh a b D T hD ha hb using fun i ↦
    (hcurve i).exists_interpolation (fun s t h ↦ (hinj i i s t h).2) φ hfix
  set Θ : ι → ℝ × ℝ → ℝ := fun i p ↦ (θ i p).2
  set Θ' : ι → ℝ × ℝ → ℝ := fun i p ↦ ((θ i).symm p).2
  have hfst' : ∀ i p, ((θ i).symm p).1 = p.1 := fun i p ↦ by
    conv_rhs => rw [← (θ i).apply_symm_apply p, hfst]
  have hθmk : ∀ i s t, θ i (s, t) = (s, Θ i (s, t)) := fun i s t ↦ Prod.ext (hfst i _) rfl
  have hθmk' : ∀ i s t, (θ i).symm (s, t) = (s, Θ' i (s, t)) := fun i s t ↦
    Prod.ext (hfst' i _) rfl
  have hF := isSignedMap_planeAlong hinj hcurve hcover (Θ := Θ) (fun i ↦ (hθ i).snd) fun i p ↦ by
    rw [((hθ i).differentiable (by simp) p).hasFDerivAt.snd.fderiv]
    exact hd i p
  have hG := isSignedMap_planeAlong hinj hcurve hcover (Θ := Θ') (fun i ↦ (hθ' i).snd) fun i p ↦ by
    rw [((hθ' i).differentiable (by simp) p).hasFDerivAt.snd.fderiv]
    exact hd' i p
  have hend : ∀ i, ∃ (a b : ℝ → ℝ) (D T : ℝ), (∀ s, |a s| ≤ D ∧ |b s| ≤ D) ∧
      (∀ s t, T ≤ t → Θ' i (s, t) = t + a s) ∧ ∀ s t, t ≤ -T → Θ' i (s, t) = t + b s := by
    intro i
    refine ⟨fun s ↦ -a i s, fun s ↦ -b i s, D i, T i + D i, fun s ↦ by simpa using hD i s,
      fun s t ht ↦ ?_, fun s t ht ↦ ?_⟩
    · have : θ i (s, t + -a i s) = (s, t) := by
        rw [hθmk, show Θ i (s, t + -a i s) = t + -a i s + a i s from
          ha i s _ (by linarith [le_abs_self (a i s), (hD i s).1])]
        simp
      simp only [Θ', ← this, Homeomorph.symm_apply_apply]
    · have : θ i (s, t + -b i s) = (s, t) := by
        rw [hθmk, show Θ i (s, t + -b i s) = t + -b i s + b i s from
          hb i s _ (by linarith [neg_abs_le (b i s), (hD i s).2])]
        simp
      simp only [Θ', ← this, Homeomorph.symm_apply_apply]
  have hsΘ : ∀ i s t, Θ' i (s, Θ i (s, t)) = t := fun i s t ↦ by
    simp [Θ', ← hθmk]
  have hΘs : ∀ i s t, Θ i (s, Θ' i (s, t)) = t := fun i s t ↦ by
    simp [Θ, ← hθmk']
  refine ⟨planeAlong γs Θ, planeAlong γs Θ', hF, hG, ?_, ?_, ⟨⟨0, ?_⟩, ⟨1, ?_⟩, ?_, ?_⟩,
    ⟨⟨0, ?_⟩, ⟨1, ?_⟩, ?_, ?_⟩⟩
  · rintro ⟨s, p⟩ hq
    obtain ⟨i, t, rfl⟩ := hcover p hq.2
    simp [planeAlong_apply hinj, hsΘ]
  · rintro ⟨s, p⟩ hq
    obtain ⟨i, t, rfl⟩ := hcover p hq.2
    simp [planeAlong_apply hinj, hΘs]
  · rintro ⟨s, p⟩ ⟨hq, hs⟩
    obtain ⟨i, t, rfl⟩ := hcover p hq.2
    simp [planeAlong_apply hinj, Θ, hlow i (s, t) (le_of_lt hs)]
  · rintro ⟨s, p⟩ ⟨hq, hs⟩
    obtain ⟨i, t, rfl⟩ := hcover p hq.2
    simp [planeAlong_apply hinj, Θ, hhigh i s t (le_of_lt hs)]
  · refine ⟨0, fun ⟨s, p⟩ hq _ ↦ ?_⟩
    obtain ⟨i, t, rfl⟩ := hcover p hq.2
    simp [planeAlong_apply hinj]
  · exact isShiftAtEnds_planeAlong hinj hcurve hcover fun i ↦
      ⟨a i, b i, D i, T i, hD i, ha i, hb i⟩
  · rintro ⟨s, p⟩ ⟨hq, hs⟩
    obtain ⟨i, t, rfl⟩ := hcover p hq.2
    have : Θ' i (s, t) = t := by
      simp only [Θ']
      conv_lhs => rw [← hlow i (s, t) (le_of_lt hs), Homeomorph.symm_apply_apply]
    simp [planeAlong_apply hinj, this]
  · rintro ⟨s, p⟩ ⟨hq, hs⟩
    obtain ⟨i, t, rfl⟩ := hcover p hq.2
    rw [planeAlong_apply hinj]
    refine Prod.ext rfl ?_
    show γs i (Θ' i (s, t)) = φ.invFun (γs i t)
    conv_rhs => rw [← hΘs i s t, ← hhigh i s _ (le_of_lt hs)]
    exact (φ.left_inv ((hcurve i).mem _)).symm
  · refine ⟨0, fun ⟨s, p⟩ hq _ ↦ ?_⟩
    obtain ⟨i, t, rfl⟩ := hcover p hq.2
    simp [planeAlong_apply hinj]
  · exact isShiftAtEnds_planeAlong hinj hcurve hcover hend

/-- Two sweeps of diffeomorphisms onto a bordism of arcs which keep positions far out are equal as
2-morphisms. -/
theorem TwoCell.mk_eq_mk_of_isArcs (hN : N.IsArcs) {φ φ' : M.Diffeo N}
    (hfix : ∃ R, ∀ p ∈ M.toSubmanifold.carrier, R < |p.1| → (φ.toFun p).2 = p.2)
    (hfix' : ∃ R, ∀ p ∈ M.toSubmanifold.carrier, R < |p.1| → (φ'.toFun p).2 = p.2)
    {S S' : TwoBordism M N}
    (h : TwoBordism.IsDiffeomorphicAlong (MooreBordism.Diffeo.refl M) φ (TwoBordism.id M) S)
    (h' : TwoBordism.IsDiffeomorphicAlong (MooreBordism.Diffeo.refl M) φ' (TwoBordism.id M) S') :
    TwoCell.mk S = TwoCell.mk S' := by
  have hA := (h.symm.trans h').congr (φ₁ := MooreBordism.Diffeo.refl M) (ψ₁ := φ.symm.trans φ')
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  set ψ := φ.symm.trans φ'
  have hψ : ∃ R, ∀ p ∈ N.toSubmanifold.carrier, R < |p.1| → (ψ.symm.toFun p).2 = p.2 := by
    obtain ⟨R, hR⟩ := hfix
    obtain ⟨R', hR'⟩ := φ'.exists_invFun_position hfix'
    obtain ⟨R'', hR''⟩ := φ'.shift_invFun R
    refine ⟨max R' R'', fun p hp hpR ↦ ?_⟩
    show (φ.toFun (φ'.invFun p)).2 = p.2
    rw [hR _ (φ'.isSignedMap_invFun.1 hp) ?_, hR' p hp ((le_max_left _ _).trans_lt hpR)]
    rcases lt_abs.1 ((le_max_right _ _).trans_lt hpR) with hlt | hlt
    · exact lt_abs.2 (Or.inl ((hR'' p hp).1 hlt).1)
    · exact lt_abs.2 (Or.inr (by linarith [((hR'' p hp).2 (by linarith)).1]))
  have hB := ((TwoBordism.isDiffeomorphicAlong_id ψ).trans
    (TwoBordism.isDiffeomorphicAlong_id_of_isArcs hN ψ.symm hψ)).congr (φ₁ := ψ)
      (ψ₁ := MooreBordism.Diffeo.refl N) (fun _ _ ↦ rfl) fun p hp ↦ ψ.left_inv hp
  obtain ⟨U, hU⟩ := TwoBordism.exists_isVertComp S (TwoBordism.id N)
  obtain ⟨U', hU'⟩ := TwoBordism.exists_isVertComp S' (TwoBordism.id N)
  have he := TwoCell.mk_eq_mk_iff.2
    ((hA.vcomp hB hU hU').isEquivalent (fun _ _ ↦ rfl) fun _ _ ↦ rfl)
  have hid : ∀ f : M ⟶ N, f ≫ 𝟙 N = f := fun f ↦ Category.comp_id f
  calc TwoCell.mk S = TwoCell.mk S ≫ 𝟙 N := (hid _).symm
    _ = TwoCell.mk U := TwoCell.vcomp_mk hU
    _ = TwoCell.mk U' := he
    _ = TwoCell.mk S' ≫ 𝟙 N := (TwoCell.vcomp_mk hU').symm
    _ = TwoCell.mk S' := hid _

end Canon
