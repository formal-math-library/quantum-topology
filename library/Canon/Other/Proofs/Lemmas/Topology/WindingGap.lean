import Canon.Other.Proofs.Lemmas.Topology.ContinuousLog
import Canon.Other.Proofs.Lemmas.Topology.TangentTurning
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The winding of one plane path against another

Two nowhere vanishing paths with common ends differ by a number of turns about zero, their
winding gap. It is unchanged along homotopies, it vanishes for paths that avoid one ray, and for
two embedded arcs with common ends and end velocities the gap of the velocities is the sum of the
gaps of the chords from the first end and to the last.

## Main definitions

* `Canon.HasWindingGap`

## Main results

* `Canon.exists_hasWindingGap`, `Canon.HasWindingGap.unique`, `Canon.hasWindingGap_of_ray`,
  `Canon.hasWindingGap_square`, `Canon.hasWindingGap_deriv`.
-/

noncomputable section

open Set Function Complex
open scoped Real

namespace Canon

/-- On `[a, b]` the path `g` makes `n` turns about zero more than `f`, which has the same ends:
a continuous logarithm of `g / f` goes from `0` to `2πin`. -/
def HasWindingGap (f g : ℝ → ℂ) (a b : ℝ) (n : ℤ) : Prop :=
  ∃ ℓ : ℝ → ℂ, ContinuousOn ℓ (Icc a b) ∧ (∀ t ∈ Icc a b, exp (ℓ t) * f t = g t) ∧
    ℓ a = 0 ∧ ℓ b = n * (2 * π * I)

/-- Continuous logarithms of one function on a preconnected set differ by a constant. -/
theorem sub_eq_sub_of_exp_eqOn {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {θ η : X → ℂ} (hθ : ContinuousOn θ s) (hη : ContinuousOn η s)
    (he : ∀ x ∈ s, exp (θ x) = exp (η x)) {a b : X} (ha : a ∈ s) (hb : b ∈ s) :
    θ b - θ a = η b - η a := by
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs
  have h := isCoveringMap_exp.eq_of_comp_eq (g₁ := fun x : s ↦ θ x - η x)
    (g₂ := fun _ : s ↦ θ a - η a) (hθ.domRestrict.sub hη.domRestrict) continuous_const
    (funext fun x ↦ Subtype.ext (by simp [exp_sub, he x x.2, he a ha, exp_ne_zero]))
    ⟨a, ha⟩ rfl
  linear_combination congrFun h ⟨b, hb⟩

/-- Nowhere vanishing paths with common ends have a gap. -/
theorem exists_hasWindingGap {f g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf0 : ∀ t ∈ Icc a b, f t ≠ 0) (hg0 : ∀ t ∈ Icc a b, g t ≠ 0) (ha : f a = g a)
    (hb : f b = g b) : ∃ n, HasWindingGap f g a b n := by
  have := (convex_Icc a b).contractibleSpace ⟨a, left_mem_Icc.2 hab⟩
  have := (convex_Icc a b).locallyPathConnectedSpace
  obtain ⟨θ, hθ, hθe⟩ := exists_continuous_log (X := ↥(Icc a b))
    (f := fun t ↦ g t / f t) (hg.domRestrict.div hf.domRestrict fun t ↦ hf0 t t.2)
    fun t ↦ div_ne_zero (hg0 t t.2) (hf0 t t.2)
  let ℓ : ℝ → ℂ := fun t ↦ θ (projIcc a b hab t) - θ ⟨a, left_mem_Icc.2 hab⟩
  have hθa : exp (θ ⟨a, left_mem_Icc.2 hab⟩) = 1 := by
    rw [hθe]; show g a / f a = 1; rw [← ha, div_self (hf0 a (left_mem_Icc.2 hab))]
  have hℓ : ∀ t ∈ Icc a b, exp (ℓ t) * f t = g t := fun t ht ↦ by
    simp only [ℓ, exp_sub, hθa, div_one, projIcc_of_mem hab ht, hθe]
    exact div_mul_cancel₀ _ (hf0 t ht)
  have hℓa : ℓ a = 0 := by simp [ℓ, projIcc_left]
  have hone : exp (ℓ b) = 1 := mul_right_cancel₀ (hf0 b (right_mem_Icc.2 hab))
    ((hℓ b (right_mem_Icc.2 hab)).trans (hb.symm.trans (one_mul _).symm))
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 hone
  exact ⟨n, ℓ, ((hθ.comp continuous_projIcc).sub continuous_const).continuousOn, hℓ, hℓa, hn⟩

namespace HasWindingGap

variable {f g h : ℝ → ℂ} {a b c : ℝ} {m n : ℤ}

theorem unique (hab : a ≤ b) (hf0 : ∀ t ∈ Icc a b, f t ≠ 0) (hm : HasWindingGap f g a b m)
    (hn : HasWindingGap f g a b n) : m = n := by
  obtain ⟨θ, hθ, eθ, θa, θb⟩ := hm
  obtain ⟨η, hη, eη, ηa, ηb⟩ := hn
  have := sub_eq_sub_of_exp_eqOn isPreconnected_Icc hθ hη
    (fun t ht ↦ mul_right_cancel₀ (hf0 t ht) ((eθ t ht).trans (eη t ht).symm))
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  rw [θa, θb, ηa, ηb, sub_zero, sub_zero] at this
  exact_mod_cast mul_right_cancel₀ (by simp [Real.pi_ne_zero, I_ne_zero]) this

protected theorem refl : HasWindingGap f f a b 0 :=
  ⟨fun _ ↦ 0, continuousOn_const, fun t _ ↦ by simp, rfl, by simp⟩

protected theorem symm (h : HasWindingGap f g a b n) : HasWindingGap g f a b (-n) := by
  obtain ⟨ℓ, hℓ, e, ea, eb⟩ := h
  refine ⟨fun t ↦ -ℓ t, hℓ.neg, fun t ht ↦ ?_, by simp [ea], by simp [eb]⟩
  rw [← e t ht, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]

protected theorem trans (h₁ : HasWindingGap f g a b m) (h₂ : HasWindingGap g h a b n) :
    HasWindingGap f h a b (m + n) := by
  obtain ⟨θ, hθ, eθ, θa, θb⟩ := h₁
  obtain ⟨η, hη, eη, ηa, ηb⟩ := h₂
  refine ⟨fun t ↦ η t + θ t, hη.add hθ, fun t ht ↦ ?_, by simp [θa, ηa], ?_⟩
  · rw [exp_add, mul_assoc, eθ t ht, eη t ht]
  · simp only [θb, ηb]; push_cast; ring

/-- Pairs of paths in one ratio have one gap. -/
theorem of_ratio {f' g' : ℝ → ℂ} (h : HasWindingGap f g a b n)
    (hf0 : ∀ t ∈ Icc a b, f t ≠ 0) (hr : ∀ t ∈ Icc a b, f' t * g t = g' t * f t) :
    HasWindingGap f' g' a b n := by
  obtain ⟨ℓ, hℓ, e, ea, eb⟩ := h
  refine ⟨ℓ, hℓ, fun t ht ↦ mul_right_cancel₀ (hf0 t ht) ?_, ea, eb⟩
  rw [← hr t ht, ← e t ht]; ring

/-- The gap only depends on the paths on the interval. -/
theorem congr {f' g' : ℝ → ℂ} (h : HasWindingGap f g a b n) (hf : EqOn f' f (Icc a b))
    (hg : EqOn g' g (Icc a b)) : HasWindingGap f' g' a b n := by
  obtain ⟨ℓ, hℓ, e, ea, eb⟩ := h
  exact ⟨ℓ, hℓ, fun t ht ↦ by rw [hf ht, hg ht, e t ht], ea, eb⟩

/-- A further interval on which the paths agree does not change the gap. -/
theorem extend_right (hab : a ≤ b) (hbc : b ≤ c) (h : HasWindingGap f g a b n)
    (he : EqOn f g (Icc b c)) : HasWindingGap f g a c n := by
  obtain ⟨ℓ, hℓ, e, ea, eb⟩ := h
  refine ⟨fun t ↦ ℓ (min t b), hℓ.comp (continuous_id.min continuous_const).continuousOn
    fun t ht ↦ ⟨le_min ht.1 hab, min_le_right _ _⟩, fun t ht ↦ ?_, by simp [hab, ea],
    by simp [hbc, eb]⟩
  show exp (ℓ (min t b)) * f t = g t
  rcases le_total t b with htb | htb
  · rw [min_eq_left htb]
    exact e t ⟨ht.1, htb⟩
  · rw [min_eq_right htb, eb, exp_int_mul_two_pi_mul_I, one_mul]
    exact he ⟨htb, ht.2⟩

end HasWindingGap

/-- The gaps round a rectangle sum to zero. -/
theorem hasWindingGap_square {F G : ℝ × ℝ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) (hG : ContinuousOn G (Icc a b ×ˢ Icc c d))
    (hF0 : ∀ p ∈ Icc a b ×ˢ Icc c d, F p ≠ 0) (hG0 : ∀ p ∈ Icc a b ×ˢ Icc c d, G p ≠ 0)
    {nB nT nL nR : ℤ} (hB : HasWindingGap (fun s ↦ F (s, c)) (fun s ↦ G (s, c)) a b nB)
    (hT : HasWindingGap (fun s ↦ F (s, d)) (fun s ↦ G (s, d)) a b nT)
    (hL : HasWindingGap (fun t ↦ F (a, t)) (fun t ↦ G (a, t)) c d nL)
    (hR : HasWindingGap (fun t ↦ F (b, t)) (fun t ↦ G (b, t)) c d nR) : nB + nR = nL + nT := by
  set R := Icc a b ×ˢ Icc c d
  have hRc : Convex ℝ R := (convex_Icc a b).prod (convex_Icc c d)
  have hne : R.Nonempty := ⟨(a, c), left_mem_Icc.2 hab, left_mem_Icc.2 hcd⟩
  have := hRc.contractibleSpace hne
  have := hRc.locallyPathConnectedSpace
  obtain ⟨θ, hθ, hθe⟩ := exists_continuous_log (X := ↥R)
    (f := fun p ↦ G p / F p) (hG.domRestrict.div hF.domRestrict fun p ↦ hF0 p p.2)
    fun p ↦ div_ne_zero (hG0 p p.2) (hF0 p p.2)
  classical
  let Θ : ℝ × ℝ → ℂ := fun p ↦ if hp : p ∈ R then θ ⟨p, hp⟩ else 0
  have hΘ : ContinuousOn Θ R := continuousOn_iff_continuous_domRestrict.2 (by
    rw [show R.domRestrict Θ = θ from funext fun p ↦ dif_pos p.2]; exact hθ)
  have key : ∀ (γ : ℝ → ℝ × ℝ) (u v : ℝ) (n : ℤ), u ≤ v → Continuous γ →
      MapsTo γ (Icc u v) R → HasWindingGap (F ∘ γ) (G ∘ γ) u v n →
        Θ (γ v) - Θ (γ u) = n * (2 * π * I) := fun γ u v n huv hγ hm h ↦ by
    obtain ⟨ℓ, hℓ, e, ea, eb⟩ := h
    have he : ∀ t ∈ Icc u v, exp (Θ (γ t)) = exp (ℓ t) := fun t ht ↦ by
      show exp (dite _ _ _) = _
      rw [dif_pos (hm ht), hθe]
      refine (eq_div_iff (hF0 _ (hm ht))).2 (e t ht) |>.symm
    have := sub_eq_sub_of_exp_eqOn isPreconnected_Icc (hΘ.comp hγ.continuousOn hm) hℓ he
      (left_mem_Icc.2 huv) (right_mem_Icc.2 huv)
    simpa [ea, eb] using this
  have h1 := key (fun s ↦ (s, c)) a b nB hab (by fun_prop)
    (fun s hs ↦ ⟨hs, left_mem_Icc.2 hcd⟩) hB
  have h2 := key (fun s ↦ (s, d)) a b nT hab (by fun_prop)
    (fun s hs ↦ ⟨hs, right_mem_Icc.2 hcd⟩) hT
  have h3 := key (fun t ↦ (a, t)) c d nL hcd (by fun_prop)
    (fun t ht ↦ ⟨left_mem_Icc.2 hab, ht⟩) hL
  have h4 := key (fun t ↦ (b, t)) c d nR hcd (by fun_prop)
    (fun t ht ↦ ⟨right_mem_Icc.2 hab, ht⟩) hR
  have : ((nB + nR : ℤ) : ℂ) * (2 * π * I) = ((nL + nT : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    linear_combination h3 + h2 - h1 - h4
  exact_mod_cast mul_right_cancel₀ (by simp [Real.pi_ne_zero, I_ne_zero]) this

/-- Paths deformed into one another with fixed ends have no gap. -/
theorem hasWindingGap_of_homotopy {H : ℝ × ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hH : ContinuousOn H (Icc 0 1 ×ˢ Icc a b)) (hH0 : ∀ p ∈ Icc 0 1 ×ˢ Icc a b, H p ≠ 0)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, H (s, a) = H (0, a))
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, H (s, b) = H (0, b)) :
    HasWindingGap (fun t ↦ H (0, t)) (fun t ↦ H (1, t)) a b 0 := by
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (fun t : ℝ ↦ (s, t)) (Icc a b) (Icc 0 1 ×ˢ Icc a b) :=
    fun s hs t ht ↦ ⟨hs, ht⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨n, hn⟩ := exists_hasWindingGap hab (f := fun t ↦ H (0, t)) (g := fun t ↦ H (1, t))
    (hH.comp (by fun_prop) (hm 0 h0)) (hH.comp (by fun_prop) (hm 1 h1))
    (fun t ht ↦ hH0 _ (hm 0 h0 ht)) (fun t ht ↦ hH0 _ (hm 1 h1 ht)) (ha 1 h1).symm (hb 1 h1).symm
  have e := hasWindingGap_square (F := fun p ↦ H (0, p.2)) (G := H) zero_le_one hab
    (hH.comp (by fun_prop) fun p hp ↦ hm 0 h0 hp.2) hH (fun p hp ↦ hH0 _ (hm 0 h0 hp.2)) hH0
    (HasWindingGap.refl.congr (g := fun _ ↦ H (0, a)) (fun s _ ↦ rfl) fun s hs ↦ ha s hs)
    (HasWindingGap.refl.congr (g := fun _ ↦ H (0, b)) (fun s _ ↦ rfl) fun s hs ↦ hb s hs)
    HasWindingGap.refl hn
  simp at e
  rwa [← e]

/-- Paths with common ends that avoid one ray from zero have no gap. -/
theorem hasWindingGap_of_ray {f g : ℝ → ℂ} {a b : ℝ} {d : ℂ} (hd : d ≠ 0)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hfd : ∀ t ∈ Icc a b, ∀ r : ℝ, 0 ≤ r → f t ≠ r • d)
    (hgd : ∀ t ∈ Icc a b, ∀ r : ℝ, 0 ≤ r → g t ≠ r • d) (ha : f a = g a) (hb : f b = g b) :
    HasWindingGap f g a b 0 := by
  have hs : ∀ z : ℂ, (∀ r : ℝ, 0 ≤ r → z ≠ r • d) → -(z / d) ∈ slitPlane := fun z hz ↦ by
    rw [mem_slitPlane_iff]
    by_contra h
    simp only [neg_re, neg_im, not_or, not_lt, ne_eq, not_not, neg_eq_zero, neg_nonpos] at h
    refine hz _ h.1 ?_
    rw [real_smul, ← div_eq_iff hd]
    exact Complex.ext (by simp) (by simp [h.2])
  refine ⟨fun t ↦ log (-(g t / d)) - log (-(f t / d)), ?_, fun t ht ↦ ?_, by simp [ha],
    by simp [hb]⟩
  · exact ((hg.div_const d).neg.clog fun t ht ↦ hs _ (hgd t ht)).sub
      ((hf.div_const d).neg.clog fun t ht ↦ hs _ (hfd t ht))
  · rw [exp_sub, exp_log (slitPlane_ne_zero (hs _ (hgd t ht))),
      exp_log (slitPlane_ne_zero (hs _ (hfd t ht)))]
    have : f t ≠ 0 := fun h ↦ hfd t ht 0 le_rfl (by simp [h])
    field_simp

/-- The velocities of two embedded arcs with common ends and common end velocities have the gap
of the chords from the first end plus that of the chords to the last, each extended at its end by
the velocity. -/
theorem hasWindingGap_deriv {p q p' q' : ℝ → ℂ} (hp : ∀ t, HasDerivAt p (p' t) t)
    (hq : ∀ t, HasDerivAt q (q' t) t) (hp' : Continuous p') (hq' : Continuous q')
    (hpi : InjOn p (Icc 0 1)) (hqi : InjOn q (Icc 0 1))
    (hpn : ∀ t ∈ Icc (0 : ℝ) 1, p' t ≠ 0) (hqn : ∀ t ∈ Icc (0 : ℝ) 1, q' t ≠ 0) {m n : ℤ}
    (hm : HasWindingGap (meanSlope p' 0) (meanSlope q' 0) 0 1 m)
    (hn : HasWindingGap (fun s ↦ meanSlope p' s 1) (fun s ↦ meanSlope q' s 1) 0 1 n) :
    HasWindingGap p' q' 0 1 (m + n) := by
  let σ : ℝ × ℝ → ℝ × ℝ := fun u ↦ (min u.1 u.2, max u.1 u.2)
  have hne : ∀ (c c' : ℝ → ℂ), (∀ t, HasDerivAt c (c' t) t) → Continuous c' →
      InjOn c (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, c' t ≠ 0) →
        ∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, meanSlope c' (σ u).1 (σ u).2 ≠ 0 :=
    fun c c' hc hc' hci hcn u hu h0 ↦ by
    have h1 : min u.1 u.2 ∈ Icc (0 : ℝ) 1 := ⟨le_min hu.1.1 hu.2.1, min_le_of_left_le hu.1.2⟩
    have h2 : max u.1 u.2 ∈ Icc (0 : ℝ) 1 := ⟨le_max_of_le_left hu.1.1, max_le hu.1.2 hu.2.2⟩
    rcases (min_le_max : min u.1 u.2 ≤ max u.1 u.2).eq_or_lt with e | e
    · simp only [σ, ← e, meanSlope_self] at h0
      exact hcn _ h1 h0
    · have := sub_mul_meanSlope hc hc' (σ u).1 (σ u).2
      rw [h0, mul_zero] at this
      exact e.ne' (hci h2 h1 (sub_eq_zero.1 this.symm))
  obtain ⟨nd, hd⟩ : ∃ k, HasWindingGap p' q' 0 1 k := by
    obtain ⟨ℓ, -, e, ea, -⟩ := hm
    obtain ⟨η, -, eη, -, eb⟩ := hn
    refine exists_hasWindingGap zero_le_one hp'.continuousOn hq'.continuousOn hpn hqn ?_ ?_
    · simpa [ea, meanSlope_self] using e 0 (left_mem_Icc.2 zero_le_one)
    · simpa [eb, meanSlope_self, exp_int_mul_two_pi_mul_I] using
        eη 1 (right_mem_Icc.2 zero_le_one)
  -- the diagonal of the triangle is the velocity, its other sides the two families of chords
  let F : ℝ × ℝ → ℂ := fun u ↦ meanSlope p' (σ (u.1 * u.2, u.2)).1 (σ (u.1 * u.2, u.2)).2
  let G : ℝ × ℝ → ℂ := fun u ↦ meanSlope q' (σ (u.1 * u.2, u.2)).1 (σ (u.1 * u.2, u.2)).2
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (u.1 * u.2, u.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun u hu ↦
    ⟨⟨mul_nonneg hu.1.1 hu.2.1, mul_le_one₀ hu.1.2 hu.2.1 hu.2.2⟩, hu.2⟩
  have hle : ∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, u.1 * u.2 ≤ u.2 := fun u hu ↦
    mul_le_of_le_one_left hu.2.1 hu.1.2
  have e := hasWindingGap_square (F := F) (G := G) (a := 0) (b := 1) (c := 0) (d := 1)
    zero_le_one zero_le_one
    ((continuous_meanSlope hp').comp (by fun_prop : Continuous fun u : ℝ × ℝ ↦
      ((σ (u.1 * u.2, u.2)).1, (σ (u.1 * u.2, u.2)).2))).continuousOn
    ((continuous_meanSlope hq').comp (by fun_prop : Continuous fun u : ℝ × ℝ ↦
      ((σ (u.1 * u.2, u.2)).1, (σ (u.1 * u.2, u.2)).2))).continuousOn
    (fun u hu ↦ hne p p' hp hp' hpi hpn _ (hmem u hu))
    (fun u hu ↦ hne q q' hq hq' hqi hqn _ (hmem u hu)) (nB := 0) (nT := n) (nL := m) (nR := nd)
    ?_ ?_ ?_ ?_
  · rw [zero_add] at e
    rwa [← e]
  · obtain ⟨ℓ, -, eℓ, ea, -⟩ := hm
    refine HasWindingGap.refl.congr (fun s _ ↦ rfl) fun s _ ↦ ?_
    have := eℓ 0 (left_mem_Icc.2 zero_le_one)
    simp [F, G, σ, ea] at this ⊢
    exact this.symm
  · exact hn.congr (fun s hs ↦ by simp [F, σ, hs.2]) fun s hs ↦ by simp [G, σ, hs.2]
  · exact hm.congr (fun t ht ↦ by simp [F, σ, ht.1]) fun t ht ↦ by simp [G, σ, ht.1]
  · exact hd.congr (fun t _ ↦ by simp [F, σ, meanSlope_self]) fun t _ ↦ by
      simp [G, σ, meanSlope_self]

end Canon

end
