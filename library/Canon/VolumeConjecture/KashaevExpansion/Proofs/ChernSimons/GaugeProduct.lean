/-
The Chern–Simons integral of a product of a gauge and an invariant map.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.FormBridge
import Canon.Lemmas.Hyperbolic.CuspEnds

/-!
# The integral of a product

A map `g` that the group moves by constant matrices on the left has an invariant density.  For a
map `f` that the group moves up to sign, the integral of the density of `g f` over a fundamental
domain is the sum of the two integrals and half of the one of the differential of the mixed form.
On a compact manifold the last term is zero by Stokes' theorem, so two gauges differ in their
integrals by the integral of the density of their quotient.

## Main results

* `VolumeConjecture.Expansion.setIntegral_chernSimonsDensity_mul`
* `VolumeConjecture.Expansion.chernSimonsIntegral_eq_add_of_compactSpace`
* `VolumeConjecture.Expansion.chernSimonsIntegral_congr_domain`
-/

noncomputable section

open MeasureTheory Set Filter Topology Matrix
open scoped MatrixGroups ContDiff

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace
open SpineCalculus.InfinitesimalRigidity (IsUnfolding tangentBasis)

variable {g f : UpperHalfSpace → SL(2, ℂ)} {n : WithTop ℕ∞}

/-- The entries of a product are as smooth as the entries of the factors. -/
theorem contDiffOn_gaugeEntries_mul (hg : ContDiffOn ℝ n (gaugeEntries g) {x | 0 < x.2})
    (hf : ContDiffOn ℝ n (gaugeEntries f) {x | 0 < x.2}) :
    ContDiffOn ℝ n (gaugeEntries fun p => g p * f p) {x | 0 < x.2} := by
  rw [gaugeEntries_mul]
  exact (mulEntries.contDiff.comp_contDiffOn hg).clm_apply hf

/-- The entries of the inverse are as smooth as the entries. -/
theorem contDiffOn_gaugeEntries_inv (hg : ContDiffOn ℝ n (gaugeEntries g) {x | 0 < x.2}) :
    ContDiffOn ℝ n (gaugeEntries fun p => (g p)⁻¹) {x | 0 < x.2} := by
  refine (adjugateEntries.contDiff.comp_contDiffOn hg).congr fun x hx => ?_
  funext i j
  simp only [gaugeEntries, dif_pos (show 0 < x.2 from hx), Matrix.SpecialLinearGroup.coe_inv,
    Function.comp_apply]
  rfl

/-- A density continuous on the half-space gives a continuous function. -/
theorem continuous_hyperbolicDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℂ × ℝ → E} (hd : ContinuousOn d {x | 0 < x.2}) : Continuous (hyperbolicDensity d) :=
  ((continuous_snd.comp continuous_coords).pow 3).smul
    (hd.comp_continuous continuous_coords fun p => p.t_pos)

/-- The density of a map of class one is continuous. -/
theorem continuousOn_chernSimonsDensity (hg : ContDiffOn ℝ 1 (gaugeEntries g) {x | 0 < x.2}) :
    ContinuousOn (chernSimonsDensity g) {x | 0 < x.2} := by
  have hl : ∀ v, ContinuousOn (fun x => leftMap g x v) {x : ℂ × ℝ | 0 < x.2} := fun v =>
    ((mulEntries.comp adjugateEntries).continuous.comp_continuousOn hg.continuousOn).clm_apply
      ((hg.continuousOn_fderiv_of_isOpen isOpen_upperHalf le_rfl).clm_apply continuousOn_const)
  refine ContinuousOn.congr ?_ fun x hx => chernSimonsDensity_eq_tripleTrace g hx
  simp only [tripleTrace, ← of_leftMap]
  have hm : ∀ u v, ContinuousOn (fun x => mulEntries (leftMap g x u) (leftMap g x v))
      {x : ℂ × ℝ | 0 < x.2} := fun u v =>
    (mulEntries.continuous.comp_continuousOn (hl u)).clm_apply (hl v)
  exact continuousOn_const.mul ((traceMulEntries.continuous.comp_continuousOn (hl _)).clm_apply
    ((hm _ _).sub (hm _ _)))

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- The density of a map that the group moves by constants on the left is invariant. -/
theorem hyperbolicDensity_chernSimonsDensity_moved
    (hg : ContDiffOn ℝ 1 (gaugeEntries g) {x | 0 < x.2})
    (hgγ : ∀ (γ : Γ) (p : UpperHalfSpace), ∃ a c : SL(2, ℂ), moebius a = γ ∧
      ∀ᶠ q in 𝓝 p, g q = c * g (moebius a q)) (γ : Γ) (p : UpperHalfSpace) :
    hyperbolicDensity (chernSimonsDensity g) (γ • p) =
      hyperbolicDensity (chernSimonsDensity g) p := by
  obtain ⟨a, c, ha, hev⟩ := hgγ γ p
  rw [show γ • p = moebius a p by rw [ha]; rfl]
  exact (hyperbolicDensity_chernSimonsDensity_moebius a c
    ((hg.contDiffAt (isOpen_upperHalf.mem_nhds (moebius a p).t_pos)).differentiableAt one_ne_zero)
    hev).symm

/-- A map moved up to sign is moved by constants. -/
theorem exists_moved_of_sign (hor : ∀ γ ∈ Γ, ∃ a, moebius a = γ)
    (hf : ContinuousOn (gaugeEntries f) {x | 0 < x.2})
    (hfγ : ∀ (γ : Γ) (p : UpperHalfSpace), f (γ • p) = f p ∨ f (γ • p) = -f p) (γ : Γ)
    (p : UpperHalfSpace) :
    ∃ a c : SL(2, ℂ), moebius a = γ ∧ (c = 1 ∨ c = -1) ∧
      ∀ᶠ q in 𝓝 p, f q = c * f (moebius a q) := by
  obtain ⟨a, ha⟩ := hor γ γ.2
  obtain ⟨c, hc, hev⟩ := exists_sign_eventually_eq hf γ.1 p (hfγ γ)
  exact ⟨a, c, ha, hc, by rwa [ha]⟩

/-- The product of a map moved by constants and a map moved up to sign is moved by constants. -/
theorem exists_moved_mul (hf : ContinuousOn (gaugeEntries f) {x | 0 < x.2})
    (hgγ : ∀ (γ : Γ) (p : UpperHalfSpace), ∃ a c : SL(2, ℂ), moebius a = γ ∧
      ∀ᶠ q in 𝓝 p, g q = c * g (moebius a q))
    (hfγ : ∀ (γ : Γ) (p : UpperHalfSpace), f (γ • p) = f p ∨ f (γ • p) = -f p) (γ : Γ)
    (p : UpperHalfSpace) :
    ∃ a c : SL(2, ℂ), moebius a = γ ∧
      ∀ᶠ q in 𝓝 p, g q * f q = c * (g (moebius a q) * f (moebius a q)) := by
  obtain ⟨a, c, ha, hev⟩ := hgγ γ p
  obtain ⟨c', hc', hev'⟩ := exists_sign_eventually_eq hf γ.1 p (hfγ γ)
  rw [← ha] at hev'
  refine ⟨a, c * c', ha, ?_⟩
  filter_upwards [hev, hev'] with q h h'
  rw [h, h']
  rcases hc' with rfl | rfl
  · simp [mul_assoc]
  · simp only [mul_neg, neg_mul, one_mul, mul_one, mul_assoc]

variable {U : Set UpperHalfSpace} {F : Set UpperHalfSpace}

/-- **The integral of a product**: the two integrals and half of the one of the differential of
the mixed form. -/
theorem setIntegral_chernSimonsDensity_mul (hu : IsUnfolding Γ U)
    (hor : ∀ γ ∈ Γ, ∃ a, moebius a = γ) (hF : IsFundamentalDomain Γ F volume)
    (hg : ContDiffOn ℝ 2 (gaugeEntries g) {x | 0 < x.2})
    (hf : ContDiffOn ℝ 2 (gaugeEntries f) {x | 0 < x.2})
    (hgγ : ∀ (γ : Γ) (p : UpperHalfSpace), ∃ a c : SL(2, ℂ), moebius a = γ ∧
      ∀ᶠ q in 𝓝 p, g q = c * g (moebius a q))
    (hfγ : ∀ (γ : Γ) (p : UpperHalfSpace), f (γ • p) = f p ∨ f (γ • p) = -f p)
    {K : Set UpperHalfSpace} (hK : IsCompact K)
    (hsupp : ∀ p, (∀ γ : Γ, γ • p ∉ K) → hyperbolicDensity (chernSimonsDensity g) p = 0 ∧
      hyperbolicDensity (chernSimonsDensity f) p = 0 ∧
      hyperbolicDensity (chernSimonsDensity fun q => g q * f q) p = 0) :
    ∫ p in F, hyperbolicDensity (chernSimonsDensity fun q => g q * f q) p =
      (∫ p in F, hyperbolicDensity (chernSimonsDensity g) p) +
        (∫ p in F, hyperbolicDensity (chernSimonsDensity f) p) +
        1 / 2 * ∫ p in F,
          hyperbolicDensity (fun y => extDeriv (mixedTwoForm g f) y tangentBasis) p := by
  have := hu.countable
  set e := fun y => extDeriv (mixedTwoForm g f) y tangentBasis with he
  have hpt : ∀ p, hyperbolicDensity (chernSimonsDensity fun q => g q * f q) p =
      hyperbolicDensity (chernSimonsDensity g) p + hyperbolicDensity (chernSimonsDensity f) p +
        1 / 2 * hyperbolicDensity e p := fun p => by
    simp only [hyperbolicDensity, he, coordinateCurl_mixedForm hg hf (x := coords p) p.t_pos,
      chernSimonsDensity_mul (x := coords p) p.t_pos
        (hg.contDiffAt (isOpen_upperHalf.mem_nhds p.t_pos))
        (hf.contDiffAt (isOpen_upperHalf.mem_nhds p.t_pos)), Complex.real_smul]
    ring
  have hη := contDiffOn_mixedTwoForm hg hf
  have hinv := (isInvariantForm_mixedTwoForm (hg.of_le one_le_two) (hf.of_le one_le_two) hgγ
    hfγ).extDeriv hη
  have hec : Continuous (hyperbolicDensity e) := by
    refine continuous_hyperbolicDensity ?_
    refine ((ContinuousAlternatingMap.apply ℝ (ℂ × ℝ) ℂ tangentBasis).continuous.comp_continuousOn
      ?_)
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ _ _).continuous.comp_continuousOn
      (hη.continuousOn_fderiv_of_isOpen isOpen_upperHalf le_rfl)
  have ig := integrableOn_of_invariant hF
    (continuous_hyperbolicDensity (continuousOn_chernSimonsDensity (hg.of_le one_le_two)))
    (hyperbolicDensity_chernSimonsDensity_moved (hg.of_le one_le_two) hgγ) hK
    fun p hp => (hsupp p hp).1
  have hfm : ∀ (γ : Γ) (p : UpperHalfSpace), ∃ a c : SL(2, ℂ), moebius a = γ ∧
      ∀ᶠ q in 𝓝 p, f q = c * f (moebius a q) := fun γ p =>
    let ⟨a, c, ha, _, h⟩ := exists_moved_of_sign hor hf.continuousOn hfγ γ p
    ⟨a, c, ha, h⟩
  have if' := integrableOn_of_invariant hF
    (continuous_hyperbolicDensity (continuousOn_chernSimonsDensity (hf.of_le one_le_two)))
    (hyperbolicDensity_chernSimonsDensity_moved (hf.of_le one_le_two) hfm) hK
    fun p hp => (hsupp p hp).2.1
  have ie := integrableOn_of_invariant hF hec (hinv.hyperbolicDensity_smul hor) hK fun p hp => by
    obtain ⟨h1, h2, h3⟩ := hsupp p hp
    have h := hpt p
    rw [h1, h2, h3, zero_add, zero_add, zero_eq_mul] at h
    exact h.resolve_left (by norm_num)
  simp only [hpt]
  rw [integral_add, integral_add, integral_const_mul]
  exacts [ig, if', ig.add if', ie.const_mul _]

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- The integral of a density with invariant function does not depend on the fundamental
domain. -/
theorem chernSimonsIntegral_congr_domain (hg : S.IsGauge g) {F F' : Set UpperHalfSpace}
    (hF : IsFundamentalDomain S.Γ F) (hF' : IsFundamentalDomain S.Γ F') :
    chernSimonsIntegral g F = chernSimonsIntegral g F' := by
  have := countable_group S
  have := smulInvariantMeasure_subgroup (Γ := S.Γ)
  have := measurableConstSMul_subgroup (Γ := S.Γ)
  unfold chernSimonsIntegral
  rw [show (fun p : UpperHalfSpace => (p.z, p.t)) = coords from rfl,
    setIntegral_image_coords _ hF.nullMeasurableSet,
    setIntegral_image_coords _ hF'.nullMeasurableSet]
  exact hF.setIntegral_eq hF' (hyperbolicDensity_chernSimonsDensity_smul hg)

/-- **Two gauges of a compact manifold** differ in their integrals by the integral of the density
of their quotient, a map that the group moves up to sign. -/
theorem chernSimonsIntegral_eq_add_of_compactSpace [CompactSpace X]
    {g₀ g₁ : UpperHalfSpace → SL(2, ℂ)} (h₀ : S.IsGauge g₀) (h₁ : S.IsGauge g₁)
    {F : Set UpperHalfSpace} (hF : IsFundamentalDomain S.Γ F) :
    (∀ (γ : S.Γ) (p : UpperHalfSpace), (g₀ (γ • p))⁻¹ * g₁ (γ • p) = (g₀ p)⁻¹ * g₁ p ∨
      (g₀ (γ • p))⁻¹ * g₁ (γ • p) = -((g₀ p)⁻¹ * g₁ p)) ∧
    chernSimonsIntegral g₁ F = chernSimonsIntegral g₀ F +
      ∫ p in F, hyperbolicDensity (chernSimonsDensity fun q => (g₀ q)⁻¹ * g₁ q) p := by
  obtain ⟨U, hu⟩ := SpineCalculus.InfinitesimalRigidity.exists_isUnfolding S
  obtain ⟨K, hK, hcov⟩ := S.exists_isCompact_forall_exists_mem
  set f := fun q => (g₀ q)⁻¹ * g₁ q with hf
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hg₀ : ContDiffOn ℝ 2 (gaugeEntries g₀) {x | 0 < x.2} := h₀.1.of_le h2
  have hf2 : ContDiffOn ℝ 2 (gaugeEntries f) {x | 0 < x.2} :=
    contDiffOn_gaugeEntries_mul (contDiffOn_gaugeEntries_inv hg₀) (h₁.1.of_le h2)
  have hgγ : ∀ (γ : S.Γ) (p : UpperHalfSpace), ∃ a c : SL(2, ℂ), moebius a = γ ∧
      ∀ᶠ q in 𝓝 p, g₀ q = c * g₀ (moebius a q) := fun γ p =>
    let ⟨a, ha, h⟩ := exists_moebius_eventually_eq h₀ γ p
    ⟨a, a⁻¹, ha, h⟩
  have hor : ∀ γ ∈ S.Γ, ∃ a, moebius a = γ := fun γ hγ =>
    let ⟨a, ha, _⟩ := exists_moebius_eventually_eq h₀ ⟨γ, hγ⟩ (UpperHalfSpace.mk 0 1 one_pos)
    ⟨a, ha⟩
  have hfγ : ∀ (γ : S.Γ) (p : UpperHalfSpace), f (γ • p) = f p ∨ f (γ • p) = -f p := by
    intro γ p
    refine eq_or_eq_neg_of_moebius_eq ?_
    simp only [hf, map_mul, map_inv]
    rw [show moebius (g₀ (γ • p)) = _ from h₀.2.1 γ γ.2 p,
      show moebius (g₁ (γ • p)) = _ from h₁.2.1 γ γ.2 p]
    group
  refine ⟨hfγ, ?_⟩
  have hsupp : ∀ p : UpperHalfSpace, ¬∀ γ : S.Γ, γ • p ∉ K := fun p h =>
    let ⟨γ, hγ, hp⟩ := hcov p
    h ⟨γ, hγ⟩ hp
  have h := setIntegral_chernSimonsDensity_mul hu hor hF hg₀ hf2 hgγ hfγ hK
    fun p hp => absurd hp (hsupp p)
  have hmix := setIntegral_extDeriv_eq_zero hu hor hF
    (isInvariantForm_mixedTwoForm (hg₀.of_le one_le_two) (hf2.of_le one_le_two) hgγ hfγ)
    (contDiffOn_mixedTwoForm hg₀ hf2) hK fun p hp => absurd hp (hsupp p)
  rw [hmix, mul_zero, add_zero] at h
  simp only [hf, mul_inv_cancel_left] at h
  unfold chernSimonsIntegral
  rw [show (fun p : UpperHalfSpace => (p.z, p.t)) = coords from rfl,
    setIntegral_image_coords _ hF.nullMeasurableSet,
    setIntegral_image_coords _ hF.nullMeasurableSet]
  exact h

end VolumeConjecture.Expansion

end
