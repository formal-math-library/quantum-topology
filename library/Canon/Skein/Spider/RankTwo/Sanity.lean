import Canon.Lemmas.Skein.SpiderMorphisms
import Canon.Skein.Spider.RankTwo
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

open Set Metric LinearSpiderData Kuperberg B2G2Label FreeMonoid
open scoped Topology

namespace Kuperberg.Sanity

variable {R : Type} [CommRing R]

/-- `q^{1/2} q^{1/2} = q` in the ground field.
Catalogue: qt-not-ground-field-for-the-rank-2-combinatorial-spiders. -/
theorem fracQPow_half_mul_half : fracQPow (1 / 2) * fracQPow (1 / 2) = fracQPow 1 := by
  simp only [fracQPow]
  rw [← map_mul, AddMonoidAlgebra.single_mul_single]; norm_num

/-- The indeterminate is not specialised: `q ≠ 1` in the ground field.
Catalogue: qt-not-ground-field-for-the-rank-2-combinatorial-spiders. -/
theorem fracQPow_one_ne_one : fracQPow 1 ≠ 1 := by
  intro h
  rw [fracQPow, ← map_one (algebraMap (AddMonoidAlgebra ℂ ℚ) RankTwoField)] at h
  have h' := IsFractionRing.injective (AddMonoidAlgebra ℂ ℚ) RankTwoField h
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_left_inj one_ne_zero] at h'
  exact one_ne_zero h'

/-- The source's example of A2 duality: `(+--++)* = --++-`.
Catalogue: qt-def-a2-spider-strand-set-and-duality. -/
theorem a2_star_test : star (a2Word [1, -1, -1, 1, 1]) = a2Word [-1, -1, 1, 1, -1] := rfl

/-- `V(λ₁)* = V(λ₂)`: the dual of `+` is `-`.
Catalogue: qt-def-a2-spider-strand-set-and-duality. -/
theorem a2_star_plus : star (a2Word [1]) = a2Word [-1] := rfl

/-- `+` is `V(λ₁)`, `-` is `V(λ₂)`, as in the weights of sign strings: `wt(++-) = 2λ₁ + λ₂`.
Catalogue: qt-def-a2-spider-strand-set-and-duality. -/
theorem a2Word_weight : a2Weight (FreeMonoid.toList (α := ℤˣ) (a2Word [1, 1, -1])) = ![2, 1] := by
  funext i; fin_cases i <;> rfl

/-- B2, G2 duality is string reversal: `(12)* = 21`.
Catalogue: qt-def-b2-g2-spider-strand-set-and-duality. -/
theorem b2g2_star_reverse : star (ofList [one, two] : B2G2Strand) = ofList [two, one] := rfl

/-- The symbol `2` is self-dual.
Catalogue: qt-def-b2-g2-spider-strand-set-and-duality. -/
theorem b2g2_star_two : star (of two : B2G2Strand) = of two := rfl

/-- There are exactly the two strand symbols `1`, `2`.
Catalogue: qt-def-b2-g2-spider-strand-set-and-duality. -/
theorem b2g2Label_cases (l : B2G2Label) : l = one ∨ l = two := by
  cases l
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The empty web is a trivalent graph in the disc.
Catalogue: qt-def-trivalent-graph-properly-embedded-in-a-disk. -/
theorem isTrivalentDiskGraph_empty : IsTrivalentDiskGraph ∅ :=
  ⟨empty_subset _, fun _ _ => Or.inl ⟨univ, Filter.univ_mem, empty_inter _⟩⟩

/-- An isolated point is not a trivalent graph (no `0`-valent vertices).
Catalogue: qt-def-trivalent-graph-properly-embedded-in-a-disk. -/
theorem not_isTrivalentDiskGraph_singleton_zero : ¬ IsTrivalentDiskGraph {0} := by
  rintro ⟨-, h⟩
  rcases h 0 (by simp only [mem_closedBall, dist_self, zero_le_one]) with
    ⟨U, hU, hGU⟩ | ⟨-, Γ, hΓ, e, hx, h0, -, hG⟩ | ⟨h1, -⟩
  · simpa only [mem_empty_iff_false] using hGU.subset ⟨rfl, mem_of_mem_nhds hU⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target 0 (h0 ▸ e.map_source hx)
    have hz : ((ε / 2 : ℝ) : ℂ) ∈ Γ ∩ e.target := by
      refine ⟨?_, hball ?_⟩
      · rcases hΓ with rfl | rfl <;>
          simp only [diskTripod, Complex.ofReal_div, Complex.ofReal_ofNat, mem_union, mem_ofPred_eq,
            Complex.div_ofNat_im, Complex.ofReal_im, zero_div, Complex.div_ofNat_re,
            Complex.ofReal_re, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false, Std.le_refl,
            and_true, true_or]
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    rw [← hG] at hz
    obtain ⟨y, ⟨rfl, -⟩, hy⟩ := hz
    rw [h0] at hy
    have : (ε / 2 : ℝ) = 0 := by exact_mod_cast hy.symm
    linarith
  · simp only [norm_zero, zero_ne_one] at h1

/-- A set leaving the disc is not a trivalent graph in the disc.
Catalogue: qt-def-trivalent-graph-properly-embedded-in-a-disk. -/
theorem not_isTrivalentDiskGraph_two : ¬ IsTrivalentDiskGraph {2} := by
  intro h
  have h2 := h.1 (mem_singleton 2)
  rw [mem_closedBall_zero_iff] at h2
  norm_num at h2

/-- The empty web is bipartite with empty boundary.
Catalogue: qt-def-bipartite-trivalent-graph-in-a-disk. -/
theorem isA2BipartiteWeb_empty : IsA2BipartiteWeb 1 ∅ := by
  refine ⟨isTrivalentDiskGraph_empty, ?_, 0, fun k => k.elim0, ?_⟩
  · rw [empty_inter]; exact (range_eq_empty_iff.2 ⟨fun k => k.elim0⟩).symm
  · rintro C ⟨x, hx, -⟩
    simp only [empty_sdiff, mem_empty_iff_false] at hx

/-- The empty web has no boundary point, so it is not a web with boundary `+`.
Catalogue: qt-def-bipartite-trivalent-graph-in-a-disk. -/
theorem not_isA2BipartiteWeb_empty_plus : ¬ IsA2BipartiteWeb (a2Word [1]) ∅ := by
  rintro ⟨-, h, -⟩
  rw [empty_inter] at h
  exact (range_eq_empty_iff.1 h.symm).false ⟨0, Nat.one_pos⟩

/-- The empty web is non-elliptic: its only face touches the boundary.
Catalogue: qt-def-non-elliptic-bipartite-trivalent-graph. -/
theorem isA2NonEllipticWeb_empty : IsA2NonEllipticWeb 1 ∅ := by
  refine ⟨isA2BipartiteWeb_empty, fun x hx hdisj => absurd hdisj ?_⟩
  rw [sdiff_empty] at hx ⊢
  rw [isPreconnected_ball.connectedComponentIn hx, closure_ball _ one_ne_zero]
  exact not_disjoint_iff.2
    ⟨1, by simp only [mem_closedBall, dist_zero_right, norm_one, Std.le_refl],
      by simp only [mem_sphere_iff_norm, sub_zero, norm_one]⟩

/-- The ray of `diskTripod` a nonzero point lies on: `0` left, `1` right, `2` up. -/
noncomputable def tripodRay (z : ℂ) : ℕ := if z.re < 0 then 0 else if 0 < z.re then 1 else 2

/-- The ray index is locally constant on the tripod minus its vertex. -/
theorem tripodRay_continuousOn : ContinuousOn tripodRay (diskTripod \ {0}) := by
  intro z hz
  refine (tendsto_const_nhds (x := tripodRay z)).congr' ?_
  rcases lt_trichotomy z.re 0 with h | h | h
  · filter_upwards [nhdsWithin_le_nhds
      ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds h)] with w hw
    simp only [tripodRay, h, ↓reduceIte, hw]
  · have him : 0 < z.im := by
      rcases hz with ⟨hz | hz, hz0⟩
      · exact absurd (Complex.ext_iff.2 ⟨h, show z.im = 0 from hz⟩) hz0
      · exact lt_of_le_of_ne hz.2 fun h' => hz0 (Complex.ext_iff.2 ⟨h, h'.symm⟩)
    filter_upwards [inter_mem_nhdsWithin _
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds him)] with w hw'
    obtain ⟨⟨hwT, -⟩, hw⟩ := hw'
    have hw0 : w.re = 0 := by
      rcases hwT with hwT | hwT
      · exact absurd (hwT : w.im = 0) (ne_of_gt hw)
      · exact hwT.1
    simp only [tripodRay, h, lt_self_iff_false, ↓reduceIte, hw0]
  · filter_upwards [nhdsWithin_le_nhds
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds h)] with w hw
    simp only [tripodRay, not_lt_of_gt h, ↓reduceIte, h, not_lt_of_gt hw, hw]

/-- No point of the circle of radius `1 / 2` is a trivalent vertex of it: an arc of the circle
through the point is carried by the chart into two rays of the tripod, missing the third. -/
theorem sphere_not_hasDiskModel_tripod {x : ℂ} (hx : x ∈ sphere (0 : ℂ) (1 / 2)) :
    ¬ HasDiskModel (sphere 0 (1 / 2)) univ diskTripod x := by
  rintro ⟨e, hxs, hx0, -, hG⟩
  have hxn : ‖x‖ = 1 / 2 := mem_sphere_zero_iff_norm.1 hx
  have hx' : x ≠ 0 := by rintro rfl; norm_num at hxn
  set γ : ℝ → ℂ := fun θ => x * Complex.exp (θ * Complex.I) with hγ
  have hγc : Continuous γ := by fun_prop
  have hγG : ∀ θ, γ θ ∈ sphere (0 : ℂ) (1 / 2) := fun θ => by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, hxn]
  obtain ⟨δ, hδ, hδs⟩ : ∃ δ > 0, ∀ θ : ℝ, |θ| < δ → γ θ ∈ e.source := by
    have : γ ⁻¹' e.source ∈ 𝓝 (0 : ℝ) := hγc.continuousAt.preimage_mem_nhds (by
      simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, γ] using
        e.open_source.mem_nhds hxs)
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 this
    exact ⟨δ, hδ, fun θ hθ => h (by
      simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using hθ)⟩
  set δ' := min δ Real.pi with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ Real.pi_pos
  have hsrc : ∀ θ : ℝ, |θ| < δ' → γ θ ∈ e.source := fun θ h =>
    hδs θ (h.trans_le (min_le_left _ _))
  have hfT : ∀ θ : ℝ, |θ| < δ' → e (γ θ) ∈ diskTripod := fun θ h =>
    (hG ▸ mem_image_of_mem e ⟨hγG θ, hsrc θ h⟩ : e (γ θ) ∈ diskTripod ∩ e.target).1
  have hf0 : ∀ θ : ℝ, |θ| < δ' → θ ≠ 0 → e (γ θ) ≠ 0 := by
    intro θ hθ hθ0 h
    have hγx : γ θ = x := e.injOn (hsrc θ hθ) hxs (h.trans hx0.symm)
    have h1 : Complex.exp (θ * Complex.I) = 1 := by
      have := hγx; simp only [γ] at this
      exact (mul_eq_left₀ hx').1 this
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
    have hθn : θ = 2 * Real.pi * n := by
      have := congrArg Complex.im hn
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero, Complex.intCast_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, sub_zero, zero_mul, Complex.intCast_im, sub_self] at this
      linarith
    have hn0 : n = 0 := by
      have h2 : |(2 * Real.pi * n : ℝ)| < Real.pi := hθn ▸ hθ.trans_le (min_le_right _ _)
      rw [abs_lt] at h2
      have : (n : ℝ) < 1 / 2 := by nlinarith [Real.pi_pos]
      have : (-1 / 2 : ℝ) < n := by nlinarith [Real.pi_pos]
      have : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
      have : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
      omega
    exact hθ0 (by simp only [hθn, hn0, Int.cast_zero, mul_zero])
  have hconst : ∀ I : Set ℝ, IsPreconnected I → I ⊆ {θ | |θ| < δ' ∧ θ ≠ 0} →
      ∀ θ₁ ∈ I, ∀ θ₂ ∈ I, tripodRay (e (γ θ₁)) = tripodRay (e (γ θ₂)) := by
    intro I hI hIs θ₁ h₁ θ₂ h₂
    refine hI.constant (f := tripodRay ∘ e ∘ γ) ?_ h₁ h₂
    refine tripodRay_continuousOn.comp (e.continuousOn.comp hγc.continuousOn fun θ h =>
      hsrc θ (hIs h).1) fun θ h => ⟨hfT θ (hIs h).1, hf0 θ (hIs h).1 (hIs h).2⟩
  have hhit : ∀ ρ : ℝ → ℂ, Continuous ρ → ρ 0 = 0 → ∀ j,
      (∀ s > 0, ρ s ∈ diskTripod ∧ ρ s ≠ 0 ∧ tripodRay (ρ s) = j) →
      ∃ θ : ℝ, |θ| < δ' ∧ θ ≠ 0 ∧ tripodRay (e (γ θ)) = j := by
    intro ρ hρ hρ0 j hρj
    have htgt : (0 : ℂ) ∈ e.target := hx0 ▸ e.map_source hxs
    have hsymm0 : e.symm 0 = x := by rw [← hx0, e.left_inv hxs]
    have harg : ContinuousAt (fun z => Complex.arg (e.symm z / x)) 0 := by
      refine ContinuousAt.comp (g := Complex.arg) ?_ ((e.continuousAt_symm htgt).div_const x)
      rw [hsymm0, div_self hx']
      exact Complex.continuousAt_arg Complex.one_mem_slitPlane
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ), |Complex.arg (e.symm z / x)| < δ' ∧ z ∈ e.target := by
      refine (harg.eventually (Metric.ball_mem_nhds _ hδ'0)).and
        (e.open_target.mem_nhds htgt) |>.mono fun z ⟨h1, h2⟩ => ⟨?_, h2⟩
      simpa only [hsymm0, div_self hx', Complex.arg_one, dist_zero_right, Real.norm_eq_abs]
        using h1
    have hev' := (hρ.tendsto' 0 0 hρ0).eventually hev
    obtain ⟨s, ⟨h1, h2⟩, hs⟩ :=
      ((hev'.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
    obtain ⟨hT, hne, hj⟩ := hρj s hs
    obtain ⟨y, ⟨hyG, hys⟩, hy⟩ : ρ s ∈ e '' (sphere 0 (1 / 2) ∩ e.source) := hG ▸ ⟨hT, h2⟩
    have hyy : e.symm (ρ s) = y := by rw [← hy, e.left_inv hys]
    rw [hyy] at h1
    have hγy : γ (Complex.arg (y / x)) = y := by
      have hn : ‖y / x‖ = 1 := by
        rw [norm_div, mem_sphere_zero_iff_norm.1 hyG, hxn]; norm_num
      have := Complex.norm_mul_exp_arg_mul_I (y / x)
      rw [hn, Complex.ofReal_one, one_mul] at this
      simp only [this, mul_div_cancel₀ _ hx', γ]
    refine ⟨_, h1, fun h0 => hne ?_, by rw [hγy, hy, hj]⟩
    rw [← hy, ← hγy, h0]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, hx0, γ]
  have hpos := hconst (Ioo 0 δ') isPreconnected_Ioo fun θ h =>
    ⟨abs_lt.2 ⟨by linarith [h.1], h.2⟩, h.1.ne'⟩
  have hneg := hconst (Ioo (-δ') 0) isPreconnected_Ioo fun θ h =>
    ⟨abs_lt.2 ⟨h.1, by linarith [h.2]⟩, h.2.ne⟩
  have hab : ∀ j, (∃ θ : ℝ, |θ| < δ' ∧ θ ≠ 0 ∧ tripodRay (e (γ θ)) = j) →
      j = tripodRay (e (γ (δ' / 2))) ∨ j = tripodRay (e (γ (-δ' / 2))) := by
    rintro j ⟨θ, hθ, hθ0, rfl⟩
    rcases hθ0.lt_or_gt with h | h
    · exact Or.inr (hneg θ ⟨(abs_lt.1 hθ).1, h⟩ _ ⟨by linarith, by linarith⟩)
    · exact Or.inl (hpos θ ⟨h, (abs_lt.1 hθ).2⟩ _ ⟨by linarith, by linarith⟩)
  have h0 := hab 0 (hhit (fun s => -(s : ℂ)) (by fun_prop)
    (by simp only [Complex.ofReal_zero, neg_zero]) 0 fun s hs =>
      ⟨Or.inl (by simp only [mem_ofPred_eq, Complex.neg_im, Complex.ofReal_im, neg_zero]),
        by simpa only [ne_eq, neg_eq_zero, Complex.ofReal_eq_zero] using hs.ne',
        by simp only [tripodRay, Complex.neg_re, Complex.ofReal_re, Left.neg_neg_iff, hs,
          ↓reduceIte]⟩)
  have h1 := hab 1 (hhit (fun s => (s : ℂ)) (by fun_prop)
    (by simp only [Complex.ofReal_zero]) 1 fun s hs =>
      ⟨Or.inl (by simp only [mem_ofPred_eq, Complex.ofReal_im]),
        by simpa only [ne_eq, Complex.ofReal_eq_zero] using hs.ne',
        by simp only [tripodRay, Complex.ofReal_re, not_lt_of_gt hs, ↓reduceIte, hs]⟩)
  have h2 := hab 2 (hhit (fun s => (s : ℂ) * Complex.I) (by fun_prop)
    (by simp only [Complex.ofReal_zero, zero_mul]) 2 fun s hs =>
      ⟨Or.inr ⟨by simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self],
        by simpa only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] using hs.le⟩,
        by simpa only [ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, Complex.I_ne_zero, or_false]
          using hs.ne',
        by simp only [tripodRay, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, lt_self_iff_false, ↓reduceIte]⟩)
  omega

/-- No interior point of the real diameter is a trivalent vertex of it: a segment of the diameter
through the point is carried by the chart into two rays of the tripod, missing the third. -/
theorem diameter_not_hasDiskModel_tripod {a : ℝ} (ha : |a| < 1) :
    ¬ HasDiskModel ((fun r : ℝ => (r : ℂ)) '' Icc (-1) 1) univ diskTripod a := by
  rintro ⟨e, hxs, hx0, -, hG⟩
  set γ : ℝ → ℂ := fun θ => ((a + θ : ℝ) : ℂ) with hγ
  have hγc : Continuous γ := by fun_prop
  obtain ⟨δ, hδ, hδs⟩ : ∃ δ > 0, ∀ θ : ℝ, |θ| < δ → γ θ ∈ e.source := by
    have : γ ⁻¹' e.source ∈ 𝓝 (0 : ℝ) := hγc.continuousAt.preimage_mem_nhds (by
      simpa only [add_zero, γ] using e.open_source.mem_nhds hxs)
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 this
    exact ⟨δ, hδ, fun θ hθ => h (by
      simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using hθ)⟩
  set δ' := min δ (1 - |a|) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by linarith)
  have hγG : ∀ θ : ℝ, |θ| < δ' → γ θ ∈ (fun r : ℝ => (r : ℂ)) '' Icc (-1) 1 := by
    intro θ h
    have h' : |θ| < 1 - |a| := h.trans_le (min_le_right _ _)
    have h'' : |a + θ| < 1 := (abs_add_le a θ).trans_lt (by linarith)
    exact ⟨a + θ, ⟨by linarith [neg_abs_le (a + θ)], by linarith [le_abs_self (a + θ)]⟩, rfl⟩
  have hsrc : ∀ θ : ℝ, |θ| < δ' → γ θ ∈ e.source := fun θ h =>
    hδs θ (h.trans_le (min_le_left _ _))
  have hfT : ∀ θ : ℝ, |θ| < δ' → e (γ θ) ∈ diskTripod := fun θ h =>
    (hG ▸ mem_image_of_mem e ⟨hγG θ h, hsrc θ h⟩ : e (γ θ) ∈ diskTripod ∩ e.target).1
  have hf0 : ∀ θ : ℝ, |θ| < δ' → θ ≠ 0 → e (γ θ) ≠ 0 := by
    intro θ hθ hθ0 h
    have hγx : γ θ = a := e.injOn (hsrc θ hθ) hxs (h.trans hx0.symm)
    have : a + θ = a := by exact_mod_cast (show ((a + θ : ℝ) : ℂ) = a from hγx)
    exact hθ0 (by linarith)
  have hconst : ∀ I : Set ℝ, IsPreconnected I → I ⊆ {θ | |θ| < δ' ∧ θ ≠ 0} →
      ∀ θ₁ ∈ I, ∀ θ₂ ∈ I, tripodRay (e (γ θ₁)) = tripodRay (e (γ θ₂)) := by
    intro I hI hIs θ₁ h₁ θ₂ h₂
    refine hI.constant (f := tripodRay ∘ e ∘ γ) ?_ h₁ h₂
    refine tripodRay_continuousOn.comp (e.continuousOn.comp hγc.continuousOn fun θ h =>
      hsrc θ (hIs h).1) fun θ h => ⟨hfT θ (hIs h).1, hf0 θ (hIs h).1 (hIs h).2⟩
  have hhit : ∀ ρ : ℝ → ℂ, Continuous ρ → ρ 0 = 0 → ∀ j,
      (∀ s > 0, ρ s ∈ diskTripod ∧ ρ s ≠ 0 ∧ tripodRay (ρ s) = j) →
      ∃ θ : ℝ, |θ| < δ' ∧ θ ≠ 0 ∧ tripodRay (e (γ θ)) = j := by
    intro ρ hρ hρ0 j hρj
    have htgt : (0 : ℂ) ∈ e.target := hx0 ▸ e.map_source hxs
    have hsymm0 : e.symm 0 = a := by rw [← hx0, e.left_inv hxs]
    have hre : ContinuousAt (fun z => (e.symm z - a).re) 0 :=
      Complex.continuous_re.continuousAt.comp ((e.continuousAt_symm htgt).sub continuousAt_const)
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ), |(e.symm z - a).re| < δ' ∧ z ∈ e.target := by
      refine (hre.eventually (Metric.ball_mem_nhds _ hδ'0)).and
        (e.open_target.mem_nhds htgt) |>.mono fun z ⟨h1, h2⟩ => ⟨?_, h2⟩
      simpa only [hsymm0, sub_self, Complex.zero_re, dist_zero_right, Real.norm_eq_abs]
        using h1
    have hev' := (hρ.tendsto' 0 0 hρ0).eventually hev
    obtain ⟨s, ⟨h1, h2⟩, hs⟩ :=
      ((hev'.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
    obtain ⟨hT, hne, hj⟩ := hρj s hs
    obtain ⟨y, ⟨hyG, hys⟩, hy⟩ :
        ρ s ∈ e '' ((fun r : ℝ => (r : ℂ)) '' Icc (-1) 1 ∩ e.source) := hG ▸ ⟨hT, h2⟩
    have hyy : e.symm (ρ s) = y := by rw [← hy, e.left_inv hys]
    rw [hyy] at h1
    have hγy : γ (y - a).re = y := by
      obtain ⟨r, -, rfl⟩ := hyG
      simp only [γ, Complex.sub_re, Complex.ofReal_re, add_sub_cancel]
    refine ⟨_, h1, fun h0 => hne ?_, by rw [hγy, hy, hj]⟩
    rw [← hy, ← hγy, h0]
    simp only [γ, add_zero, hx0]
  have hpos := hconst (Ioo 0 δ') isPreconnected_Ioo fun θ h =>
    ⟨abs_lt.2 ⟨by linarith [h.1], h.2⟩, h.1.ne'⟩
  have hneg := hconst (Ioo (-δ') 0) isPreconnected_Ioo fun θ h =>
    ⟨abs_lt.2 ⟨h.1, by linarith [h.2]⟩, h.2.ne⟩
  have hab : ∀ j, (∃ θ : ℝ, |θ| < δ' ∧ θ ≠ 0 ∧ tripodRay (e (γ θ)) = j) →
      j = tripodRay (e (γ (δ' / 2))) ∨ j = tripodRay (e (γ (-δ' / 2))) := by
    rintro j ⟨θ, hθ, hθ0, rfl⟩
    rcases hθ0.lt_or_gt with h | h
    · exact Or.inr (hneg θ ⟨(abs_lt.1 hθ).1, h⟩ _ ⟨by linarith, by linarith⟩)
    · exact Or.inl (hpos θ ⟨h, (abs_lt.1 hθ).2⟩ _ ⟨by linarith, by linarith⟩)
  have h0 := hab 0 (hhit (fun s => -(s : ℂ)) (by fun_prop)
    (by simp only [Complex.ofReal_zero, neg_zero]) 0 fun s hs =>
      ⟨Or.inl (by simp only [mem_ofPred_eq, Complex.neg_im, Complex.ofReal_im, neg_zero]),
        by simpa only [ne_eq, neg_eq_zero, Complex.ofReal_eq_zero] using hs.ne',
        by simp only [tripodRay, Complex.neg_re, Complex.ofReal_re, Left.neg_neg_iff, hs,
          ↓reduceIte]⟩)
  have h1 := hab 1 (hhit (fun s => (s : ℂ)) (by fun_prop)
    (by simp only [Complex.ofReal_zero]) 1 fun s hs =>
      ⟨Or.inl (by simp only [mem_ofPred_eq, Complex.ofReal_im]),
        by simpa only [ne_eq, Complex.ofReal_eq_zero] using hs.ne',
        by simp only [tripodRay, Complex.ofReal_re, not_lt_of_gt hs, ↓reduceIte, hs]⟩)
  have h2 := hab 2 (hhit (fun s => (s : ℂ) * Complex.I) (by fun_prop)
    (by simp only [Complex.ofReal_zero, zero_mul]) 2 fun s hs =>
      ⟨Or.inr ⟨by simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self],
        by simpa only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] using hs.le⟩,
        by simpa only [ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, Complex.I_ne_zero, or_false]
          using hs.ne',
        by simp only [tripodRay, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, lt_self_iff_false, ↓reduceIte]⟩)
  omega

/-- The diameter with boundary `++` is not bipartite: it is one edge, and both its ends `1`, `-1`
carry the charge `-1`, so it cannot be oriented from a `-1` end to a `+1` end.
Catalogue: qt-def-bipartite-trivalent-graph-in-a-disk. -/
theorem not_isA2BipartiteWeb_diameter_plus_plus :
    ¬ IsA2BipartiteWeb (a2Word [1, 1]) ((fun r : ℝ => (r : ℂ)) '' Icc (-1) 1) := by
  rintro ⟨-, hrim, χ, hχ, hC⟩
  set D := (fun r : ℝ => (r : ℂ)) '' Icc (-1) 1 with hD
  have hDc : IsClosed D := (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  have hDp : IsPreconnected D :=
    isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
  have h1D : (1 : ℂ) ∈ D := ⟨1, ⟨by norm_num, le_rfl⟩, Complex.ofReal_one⟩
  have h1S : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by
    simp only [mem_sphere_iff_norm, sub_zero, norm_one]
  have hV : D \ {x | ‖x‖ < 1 ∧ HasDiskModel D univ diskTripod x} = D := by
    refine sdiff_eq_left.2 (disjoint_left.2 fun z hz hz' => ?_)
    obtain ⟨r, -, rfl⟩ := hz
    exact diameter_not_hasDiskModel_tripod
      (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hz'.1) hz'.2
  have hCD : D ∈ diskEdges D :=
    ⟨1, by simp only [hV]; exact h1D, by simp only [hV, hDp.connectedComponentIn h1D]⟩
  have hχ' : ∀ r ∈ D ∩ sphere 0 1, χ r = -1 := by
    rw [hrim]
    rintro _ ⟨k, rfl⟩
    rw [hχ k]
    fin_cases k <;> rfl
  obtain ⟨r, hr, h⟩ := hC D hCD 1 (Or.inr ⟨h1D, h1S⟩)
  rw [hDc.closure_eq, Set.sdiff_self, empty_union] at hr
  rw [hχ' 1 ⟨h1D, h1S⟩, hχ' r hr] at h
  exact absurd h (by decide)

/-- A closed loop is elliptic: its inner face has one side, not six.
Catalogue: qt-def-non-elliptic-bipartite-trivalent-graph. -/
theorem not_isA2NonEllipticWeb_loop : ¬ IsA2NonEllipticWeb 1 (sphere 0 (1 / 2)) := by
  rintro ⟨-, h⟩
  have hsub : ball (0 : ℂ) (1 / 2) ⊆ ball 0 1 \ sphere 0 (1 / 2) := fun z hz =>
    ⟨ball_subset_ball (by norm_num) hz, fun h' => (mem_ball_zero_iff.1 hz).ne
      (mem_sphere_zero_iff_norm.1 h')⟩
  have h0 : (0 : ℂ) ∈ ball 0 (1 / 2) := mem_ball_self (by norm_num)
  have hF : connectedComponentIn (ball 0 1 \ sphere 0 (1 / 2)) 0 = ball (0 : ℂ) (1 / 2) := by
    refine Subset.antisymm ?_ (isPreconnected_ball.subset_connectedComponentIn h0 hsub)
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_ball
      (isOpen_lt continuous_const continuous_norm : IsOpen {z : ℂ | 1 / 2 < ‖z‖}) ?_ ?_
      ⟨0, mem_connectedComponentIn (hsub h0), h0⟩
    · exact disjoint_left.2 fun z hz hz' => (mem_ball_zero_iff.1 hz).not_gt hz'
    · intro z hz
      obtain ⟨-, hz⟩ := connectedComponentIn_subset _ _ hz
      rcases lt_trichotomy ‖z‖ (1 / 2) with h | h | h
      · exact Or.inl (mem_ball_zero_iff.2 h)
      · exact absurd (mem_sphere_zero_iff_norm.2 h) hz
      · exact Or.inr h
  have h6 := h 0 (hsub h0) (by
    rw [hF, closure_ball _ (by norm_num)]
    exact disjoint_left.2 fun z hz hz' => by
      rw [mem_closedBall_zero_iff] at hz; rw [mem_sphere_zero_iff_norm] at hz'; linarith)
  rw [hF, frontier_ball _ (by norm_num)] at h6
  have hE : {C ∈ diskEdges (sphere (0 : ℂ) (1 / 2)) | C ⊆ sphere 0 (1 / 2)} ⊆
      {sphere 0 (1 / 2)} := by
    rintro C ⟨⟨y, hy, rfl⟩, -⟩
    have hV : sphere (0 : ℂ) (1 / 2) \
        {x | ‖x‖ < 1 ∧ HasDiskModel (sphere 0 (1 / 2)) univ diskTripod x} = sphere 0 (1 / 2) :=
      sdiff_eq_left.2 (disjoint_left.2 fun z hz hz' => sphere_not_hasDiskModel_tripod hz hz'.2)
    simp only [hV] at hy ⊢
    exact (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 _)
      |>.connectedComponentIn hy
  have := (ncard_le_ncard hE (finite_singleton _)).trans (ncard_singleton _).le
  omega

/-- `B(∅)` is nonempty: it contains the empty web.
Catalogue: qt-def-a2-basis-web-set. -/
theorem a2BasisWeb_nonempty : Nonempty (A2BasisWeb 1) :=
  ⟨Quot.mk _ ⟨∅, isA2NonEllipticWeb_empty⟩⟩

/-- Every graph in the disc is isotopic to itself rel boundary (the constant isotopy).
Catalogue: qt-def-a2-basis-web-set. -/
theorem isIsotopicRelBoundary_refl (G : Set ℂ) (hG : G ⊆ closedBall 0 1) :
    IsIsotopicRelBoundary G G := by
  refine ⟨ContinuousMap.snd, fun _ => Function.bijective_id, fun _ => rfl, fun _ _ _ => rfl, ?_⟩
  ext z
  refine ⟨fun hz => ⟨⟨z, hG hz⟩, hz, rfl⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  exact hx

/-- Isotopy rel boundary cannot move a rim point: `H₁` fixes `1`, so it carries `{1}` to `{1}`,
never to `{-1}` (rotation by `π` would, were the rim not fixed).
Catalogue: qt-def-a2-basis-web-set. -/
theorem not_isIsotopicRelBoundary_one_neg_one : ¬ IsIsotopicRelBoundary {1} {-1} := by
  rintro ⟨H, -, -, hrim, hG⟩
  obtain ⟨x, hx, hHx⟩ : (-1 : ℂ) ∈
      (fun x => (H (1, x) : ℂ)) '' {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈ ({1} : Set ℂ)} :=
    hG ▸ mem_singleton _
  have hx1 : (x : ℂ) = 1 := hx
  have h1 : (H (1, x) : ℂ) = 1 := by
    rw [hrim 1 x (by rw [hx1, norm_one]), hx1]
  have h2 : (1 : ℂ) = -1 := h1.symm.trans hHx
  norm_num at h2

/-- `W(s)` is free on `B(s)`.
Catalogue: qt-def-a2-web-space. -/
theorem a2DiskWebSpace_basis (s : A2Strand) :
    Nonempty (Module.Basis (A2BasisWeb s) R (A2DiskWebSpace R s)) :=
  ⟨Finsupp.basisSingleOne⟩

/-- `W(∅) ≠ 0` over a nonzero ring.
Catalogue: qt-def-a2-web-space. -/
theorem a2DiskWebSpace_nontrivial [Nontrivial R] : Nontrivial (A2DiskWebSpace R 1) := by
  have := a2BasisWeb_nonempty
  infer_instance

/-- Isotopic non-elliptic webs give the same basis vector of `W(s)`.
Catalogue: qt-def-a2-web-space. -/
theorem a2DiskWebSpace_single_isotopic (s : A2Strand) (G G' : {G // IsA2NonEllipticWeb s G})
    (h : IsIsotopicRelBoundary G G') :
    (Finsupp.single (Quot.mk _ G : A2BasisWeb s) 1 : A2DiskWebSpace R s) =
      Finsupp.single (Quot.mk _ G' : A2BasisWeb s) 1 :=
  congrArg (fun b : A2BasisWeb s => Finsupp.single b (1 : R)) (Quot.sound h)

/-- In a presented spider every relator vanishes. -/
theorem presented_mk_eq_zero {S : Type} [Monoid S] [StarMul S] {L : S → Type}
    {T : ∀ s, Set ((free R L).W s)} {s : S} {x : (free R L).W s} (hx : x ∈ T s) :
    (Submodule.Quotient.mk x : (presented R L T).W s) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 <| by
    simp only [idealSpan, LinearSpiderData.Ideal.sInf, Submodule.mem_iInf]
    exact fun J => J.2 s hx

/-- The `+++` vertex of the A2 spider. -/
noncomputable def a2P (t : Rˣ) : (a2Spider R t).W (a2Word [1, 1, 1]) :=
  Submodule.Quotient.mk (LinearSpiderData.generator R ⟨.inl rfl⟩)

/-- The `---` vertex of the A2 spider. -/
noncomputable def a2M (t : Rˣ) : (a2Spider R t).W (a2Word [-1, -1, -1]) :=
  Submodule.Quotient.mk (LinearSpiderData.generator R ⟨.inr rfl⟩)

/-- The empty web of the A2 spider. -/
noncomputable def a2Empty (t : Rˣ) : (a2Spider R t).W 1 := (a2Spider R t).bare 1

/-- The `+-` arc of the A2 spider. -/
noncomputable def a2Arc (t : Rˣ) : (a2Spider R t).W (a2Word [1, -1]) :=
  (a2Spider R t).bare (a2Word [1])

/-- The two arc pairings of `+-+-` in the A2 spider: adjacent and nested. -/
noncomputable def a2Arcs (t : Rˣ) :
    (a2Spider R t).W (a2Word [1, -1, 1, -1]) × (a2Spider R t).W (a2Word [1, -1, 1, -1]) :=
  ((a2Spider R t).join (a2Word [1, -1]) (a2Word [1, -1]) (a2Arc t) (a2Arc t),
    (a2Spider R t).rotate (a2Word [-1]) (a2Word [1, -1, 1]) ((a2Spider R t).join (a2Word [-1, 1])
      (a2Word [-1, 1]) ((a2Spider R t).bare (a2Word [-1])) ((a2Spider R t).bare (a2Word [-1]))))

/-- A closed `+` loop is `[3] = q + 1 + q⁻¹` in the A2 spider.
Catalogue: qt-def-a2-elliptic-face-reduction-rules. -/
theorem a2Spider_loop_plus (t : Rˣ) :
    (a2Spider R t).stitch (a2Word [1]) 1 (a2Arc t) = ((t : R) ^ 2 + 1 + ↑t⁻¹ ^ 2) • a2Empty t := by
  have h : (a2Spider R t).stitch (a2Word [1]) 1 (a2Arc t) - ((t : R) ^ 2 + 1 + ↑t⁻¹ ^ 2) •
      a2Empty t = 0 := presented_mk_eq_zero (T := a2EllipticRelators R t) (Or.inl rfl)
  exact sub_eq_zero.1 h

/-- A closed `-` loop is also `[3]` in the A2 spider.
Catalogue: qt-def-a2-elliptic-face-reduction-rules. -/
theorem a2Spider_loop_minus (t : Rˣ) :
    (a2Spider R t).stitch (a2Word [-1]) 1 ((a2Spider R t).bare (a2Word [-1])) =
      ((t : R) ^ 2 + 1 + ↑t⁻¹ ^ 2) • a2Empty t := by
  have h : (a2Spider R t).stitch (a2Word [-1]) 1 ((a2Spider R t).bare (a2Word [-1])) -
      ((t : R) ^ 2 + 1 + ↑t⁻¹ ^ 2) • a2Empty t = 0 :=
    presented_mk_eq_zero (T := a2EllipticRelators R t) (Or.inr (Or.inl rfl))
  exact sub_eq_zero.1 h

/-- The bigon is `-[2] = -(q^{1/2} + q^{-1/2})` times the arc in the A2 spider.
Catalogue: qt-con-a2-spider-by-generators-and-relations. -/
theorem a2Spider_bigon (t : Rˣ) :
    (a2Webs (a2Spider R t) (a2P t) (a2M t)).1 = -((t : R) + ↑t⁻¹) • a2Arc t := by
  have h : (a2Webs (a2Spider R t) (a2P t) (a2M t)).1 + ((t : R) + ↑t⁻¹) • a2Arc t = 0 :=
    presented_mk_eq_zero (T := a2EllipticRelators R t) (Or.inr (Or.inr (Or.inl rfl)))
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left h

/-- The square is the sum of its two resolutions by arcs in the A2 spider.
Catalogue: qt-con-a2-spider-by-generators-and-relations. -/
theorem a2Spider_square (t : Rˣ) :
    (a2Webs (a2Spider R t) (a2P t) (a2M t)).2 = (a2Arcs t).1 + (a2Arcs t).2 := by
  have h : (a2Webs (a2Spider R t) (a2P t) (a2M t)).2 - (a2Arcs t).1 - (a2Arcs t).2 = 0 :=
    presented_mk_eq_zero (T := a2EllipticRelators R t) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  rwa [sub_sub, sub_eq_zero] at h

/-- The `+++` vertex equals its rotation by one leg in the A2 spider.
Catalogue: qt-con-a2-spider-by-generators-and-relations. -/
theorem a2Spider_rotate_p (t : Rˣ) : (show (a2Spider R t).W (a2Word [1, 1, 1]) from
    (a2Spider R t).rotate (a2Word [1]) (a2Word [1, 1]) (a2P t)) = a2P t := by
  have h : (show (a2Spider R t).W (a2Word [1, 1, 1]) from
      (a2Spider R t).rotate (a2Word [1]) (a2Word [1, 1]) (a2P t)) - a2P t = 0 :=
    presented_mk_eq_zero (T := a2EllipticRelators R t)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  exact sub_eq_zero.1 h

/-- The `---` vertex equals its rotation by one leg in the A2 spider.
Catalogue: qt-con-a2-spider-by-generators-and-relations. -/
theorem a2Spider_rotate_m (t : Rˣ) : (show (a2Spider R t).W (a2Word [-1, -1, -1]) from
    (a2Spider R t).rotate (a2Word [-1]) (a2Word [-1, -1]) (a2M t)) = a2M t := by
  have h : (show (a2Spider R t).W (a2Word [-1, -1, -1]) from
      (a2Spider R t).rotate (a2Word [-1]) (a2Word [-1, -1]) (a2M t)) - a2M t = 0 :=
    presented_mk_eq_zero (T := a2EllipticRelators R t)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  exact sub_eq_zero.1 h

/-- Stitching the bigon's legs gives the theta web, `-[2][3]` times the empty web.
Catalogue: qt-con-rotation-join-and-stitch-for-the-a2-spider. -/
theorem a2Spider_theta (t : Rˣ) :
    (a2Spider R t).stitch (a2Word [1]) 1 (a2Webs (a2Spider R t) (a2P t) (a2M t)).1 =
      (-(((t : R) + ↑t⁻¹) * ((t : R) ^ 2 + 1 + ↑t⁻¹ ^ 2))) • a2Empty t := by
  calc (a2Spider R t).stitch (a2Word [1]) 1 (a2Webs (a2Spider R t) (a2P t) (a2M t)).1
      = (a2Spider R t).stitch (a2Word [1]) 1 (-((t : R) + ↑t⁻¹) • a2Arc t) := by
        rw [a2Spider_bigon]
    _ = -((t : R) + ↑t⁻¹) • (a2Spider R t).stitch (a2Word [1]) 1 (a2Arc t) := map_smul _ _ _
    _ = _ := by rw [a2Spider_loop_plus, smul_smul, neg_mul]

/-- Rotating the `+-` arc gives the `-+` arc.
Catalogue: qt-con-rotation-join-and-stitch-for-the-a2-spider. -/
theorem a2Spider_rotate_arc (t : Rˣ) :
    (a2Spider R t).rotate (a2Word [1]) (a2Word [-1]) (a2Arc t) =
      (a2Spider R t).bare (a2Word [-1]) := by
  have hfree : (free R A2Vertex).rotate (a2Word [1]) (a2Word [-1])
      ((free R A2Vertex).bare (a2Word [1])) = (free R A2Vertex).bare (a2Word [-1]) :=
    eq_of_heq ((free_isPreSpider R A2Vertex).rotate_bare (a2Word [1]))
  exact congrArg Submodule.Quotient.mk hfree

/-- The `1 1 2` vertex of the B2 spider. -/
noncomputable def b2V (q : Rˣ) : (b2Spider R q).W (ofList [one, one, two]) :=
  Submodule.Quotient.mk (LinearSpiderData.generator R ⟨rfl⟩)

/-- The empty web of the B2 spider. -/
noncomputable def b2Empty (q : Rˣ) : (b2Spider R q).W 1 := (b2Spider R q).bare 1

/-- The double strand of the B2 spider. -/
noncomputable def b2Double (q : Rˣ) : (b2Spider R q).W (ofList [two, two]) :=
  (b2Spider R q).bare (of two)

/-- The rotated H-web and the two arc pairings of `1111` in the B2 spider. -/
noncomputable def b2Square (q : Rˣ) : (b2Spider R q).W (ofList [one, one, one, one]) ×
    (b2Spider R q).W (ofList [one, one, one, one]) ×
      (b2Spider R q).W (ofList [one, one, one, one]) :=
  ((b2Spider R q).rotate (of one) (ofList [one, one, one]) (b2Webs (b2Spider R q) (b2V q)).2.2,
    (b2Spider R q).join (ofList [one, one]) (ofList [one, one]) ((b2Spider R q).bare (of one))
      ((b2Spider R q).bare (of one)), (b2Spider R q).bare (ofList [one, one]))

/-- A closed single (`1`) loop is `-(q² + q + q⁻¹ + q⁻²)` in the B2 spider.
Catalogue: qt-con-b2-spider-by-generators-and-relations. -/
theorem b2Spider_loop_one (q : Rˣ) :
    (b2Spider R q).stitch (of one) 1 ((b2Spider R q).bare (of one)) =
      -((q : R) ^ 2 + q + ↑q⁻¹ + ↑q⁻¹ ^ 2) • b2Empty q := by
  have h : (b2Spider R q).stitch (of one) 1 ((b2Spider R q).bare (of one)) +
      ((q : R) ^ 2 + q + ↑q⁻¹ + ↑q⁻¹ ^ 2) • b2Empty q = 0 :=
    presented_mk_eq_zero (T := b2Relators R q) (Or.inl rfl)
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left h

/-- The needle (a single loop on a double strand) is `0` in the B2 spider.
Catalogue: qt-con-b2-spider-by-generators-and-relations. -/
theorem b2Spider_needle (q : Rˣ) : (b2Spider R q).stitch (of one) (of two) (b2V q) = 0 :=
  presented_mk_eq_zero (T := b2Relators R q) (Or.inr (Or.inr (Or.inl rfl)))

/-- The bigon of single edges is `-(q + 2 + q⁻¹)` times the double strand in the B2 spider.
Catalogue: qt-con-b2-spider-by-generators-and-relations. -/
theorem b2Spider_bigon (q : Rˣ) :
    (b2Webs (b2Spider R q) (b2V q)).1 = -((q : R) + 2 + ↑q⁻¹) • b2Double q := by
  have h : (b2Webs (b2Spider R q) (b2V q)).1 + ((q : R) + 2 + ↑q⁻¹) • b2Double q = 0 :=
    presented_mk_eq_zero (T := b2Relators R q) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left h

/-- The square relation `H - ρH = A - ρA` in the B2 spider.
Catalogue: qt-con-b2-spider-by-generators-and-relations. -/
theorem b2Spider_square (q : Rˣ) :
    (b2Webs (b2Spider R q) (b2V q)).2.2 - (b2Square q).1 = (b2Square q).2.1 - (b2Square q).2.2 := by
  have h : (b2Webs (b2Spider R q) (b2V q)).2.2 - (b2Square q).1 - (b2Square q).2.1 +
      (b2Square q).2.2 = 0 :=
    presented_mk_eq_zero (T := b2Relators R q) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  rw [← sub_eq_zero, ← h]
  abel

end Kuperberg.Sanity
