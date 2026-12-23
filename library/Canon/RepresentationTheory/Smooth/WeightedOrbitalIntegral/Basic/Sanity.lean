import Canon.RepresentationTheory.Smooth.WeightedOrbitalIntegral.Basic

noncomputable section

open MeasureTheory Set

namespace WeightedOrbitalIntegralSanity

variable {G : Type*} [Group G]

/-- Against a point mass at `g₀`, `K(x,y) = f₁(g₀) f₂(x⁻¹g₀y)`. -/
theorem localTraceKernel_dirac [MeasurableSpace G] [MeasurableSingletonClass G] (f₁ f₂ : G → ℂ) (g₀ x y : G) :
    (Measure.dirac g₀).localTraceKernel f₁ f₂ x y = f₁ g₀ * f₂ (x⁻¹ * g₀ * y) := by
  simp [Measure.localTraceKernel, integral_dirac]

/-- On a commutative group conjugation is trivial: `K(x) = ∫ f₁ f₂ dg` for every `x`. -/
theorem localTraceKernelDiag_of_comm {C : Type*} [CommGroup C] [MeasurableSpace C]
    (dg : Measure C) (f₁ f₂ : C → ℂ) (x : C) :
    dg.localTraceKernelDiag f₁ f₂ x = ∫ g, f₁ g * f₂ g ∂dg := by
  unfold Measure.localTraceKernelDiag Measure.localTraceKernel
  congr 1
  funext g
  rw [mul_comm x⁻¹ g, mul_assoc, inv_mul_cancel, mul_one]

/-- Against a point mass at `g₀`, the diagonal is `K(x) = f₁(g₀) f₂(x⁻¹g₀x)` (conjugation by `x`). -/
theorem localTraceKernelDiag_dirac [MeasurableSpace G] [MeasurableSingletonClass G] (f₁ f₂ : G → ℂ)
    (g₀ x : G) : (Measure.dirac g₀).localTraceKernelDiag f₁ f₂ x = f₁ g₀ * f₂ (x⁻¹ * g₀ * x) := by
  simp [Measure.localTraceKernelDiag, Measure.localTraceKernel, integral_dirac]

/-- Against a point mass at `Y₀`, `K(x) = f₁(Y₀) f₂(x⁻¹ • Y₀)` (`x⁻¹Y₀x`, not `xY₀x⁻¹`). -/
theorem lieLocalTraceKernel_dirac {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V]
    [MulAction G V] (f₁ f₂ : V → ℂ) (Y₀ : V) (x : G) :
    (Measure.dirac Y₀).lieLocalTraceKernel f₁ f₂ x = f₁ Y₀ * f₂ (x⁻¹ • Y₀) := by
  simp [Measure.lieLocalTraceKernel, integral_dirac]

/-- At `x = 1` the kernel is the pairing `∫ f₁ f₂ dY`. -/
theorem lieLocalTraceKernel_one {V : Type*} [MeasurableSpace V] [MulAction G V] (dY : Measure V)
    (f₁ f₂ : V → ℂ) : dY.lieLocalTraceKernel f₁ f₂ (1 : G) = ∫ Y, f₁ Y * f₂ Y ∂dY := by
  simp [Measure.lieLocalTraceKernel]

section Truncation

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  (b : P.Base) (K : Subgroup G) (ϖ : Multiplicative N →* G)

/-- The dominance order is reflexive (the empty sum of positive coroots). -/
theorem cocharacterLE_refl (μ : N) : b.CocharacterLE μ μ := by
  unfold RootPairing.Base.CocharacterLE RootPairing.Base.CoweightDominanceLE AlgebraicGroup.BruhatLE
  simp

/-- For dominant `µ`, the double coset `K π^µ K` lies in `G_µ` (`ν = µ` is allowed). -/
theorem doubleCoset_subset_truncationSet {μ : N} (hμ : b.IsDominantCocharacter μ) :
    DoubleCoset.doubleCoset (ϖ (Multiplicative.ofAdd μ)) (K : Set G) (K : Set G) ⊆
      b.truncationSet K ϖ μ :=
  subset_biUnion_of_mem (u := fun ν => DoubleCoset.doubleCoset (ϖ (Multiplicative.ofAdd ν))
    (K : Set G) (K : Set G)) (x := μ) ⟨hμ, cocharacterLE_refl b μ⟩

/-- Every element of `G_µ` lies in `K π^ν K` for some dominant `ν ≤ µ`. -/
theorem exists_of_mem_truncationSet {μ : N} {g : G} (hg : g ∈ b.truncationSet K ϖ μ) :
    ∃ ν, b.IsDominantCocharacter ν ∧ b.CocharacterLE ν μ ∧
      g ∈ DoubleCoset.doubleCoset (ϖ (Multiplicative.ofAdd ν)) (K : Set G) (K : Set G) := by
  simp only [RootPairing.Base.truncationSet, mem_iUnion] at hg
  obtain ⟨ν, hν, hg⟩ := hg
  exact ⟨ν, hν.1, hν.2, hg⟩

/-- `G_µ` grows with `µ`: `µ ≤ µ'` gives `G_µ ⊆ G_µ'`. -/
theorem truncationSet_mono {μ μ' : N} (h : b.CocharacterLE μ μ') :
    b.truncationSet K ϖ μ ⊆ b.truncationSet K ϖ μ' := by
  intro g hg
  obtain ⟨ν, hd, hle, hg⟩ := exists_of_mem_truncationSet b K ϖ hg
  simp only [RootPairing.Base.truncationSet, mem_iUnion]
  refine ⟨ν, ⟨hd, ?_⟩, hg⟩
  unfold RootPairing.Base.CocharacterLE RootPairing.Base.CoweightDominanceLE
    AlgebraicGroup.BruhatLE at *
  have := add_mem h hle
  rwa [sub_add_sub_cancel] at this

/-- `G_µ` is bi-`K`-invariant. -/
theorem mul_mem_truncationSet {μ : N} {g k k' : G} (hg : g ∈ b.truncationSet K ϖ μ) (hk : k ∈ K)
    (hk' : k' ∈ K) : k * g * k' ∈ b.truncationSet K ϖ μ := by
  obtain ⟨ν, hd, hle, hg⟩ := exists_of_mem_truncationSet b K ϖ hg
  obtain ⟨x, hx, y, hy, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hg
  simp only [RootPairing.Base.truncationSet, mem_iUnion]
  refine ⟨ν, ⟨hd, hle⟩, DoubleCoset.mem_doubleCoset.2 ⟨k * x, K.mul_mem hk hx, y * k',
    K.mul_mem hy hk', by group⟩⟩

/-- `u_µ(π^µ) = 1` for dominant `µ`. -/
theorem truncationFunction_apply_self {μ : N} (hμ : b.IsDominantCocharacter μ) :
    b.truncationFunction K ϖ μ (ϖ (Multiplicative.ofAdd μ)) = 1 := by
  unfold RootPairing.Base.truncationFunction
  rw [indicator_of_mem (doubleCoset_subset_truncationSet b K ϖ hμ
    (DoubleCoset.mem_doubleCoset_self K K _)), Pi.one_apply]

/-- `u_µ` vanishes off `G_µ`. -/
theorem truncationFunction_of_notMem {μ : N} {g : G} (hg : g ∉ b.truncationSet K ϖ μ) :
    b.truncationFunction K ϖ μ g = 0 :=
  indicator_of_notMem hg _

/-- Against a point mass at `g₀`, `K^µ(f₁,f₂) = u_µ(g₀) K(g₀)`. -/
theorem truncatedKernel_dirac [MeasurableSpace G] [MeasurableSingletonClass G] {V : Type*} [MeasurableSpace V]
    [MulAction G V] (μ : N) (dY : Measure V) (f₁ f₂ : V → ℂ) (g₀ : G) :
    b.truncatedKernel K ϖ μ (Measure.dirac g₀) dY f₁ f₂ =
      b.truncationFunction K ϖ μ g₀ * dY.lieLocalTraceKernel f₁ f₂ g₀ := by
  simp [RootPairing.Base.truncatedKernel, integral_dirac]

/-- For dominant `µ`, against a point mass at `π^µ ∈ G_µ` the truncation is invisible:
`K^µ(f₁,f₂) = K(π^µ)`. -/
theorem truncatedKernel_dirac_self [MeasurableSpace G] [MeasurableSingletonClass G] {V : Type*}
    [MeasurableSpace V] [MulAction G V] {μ : N} (hμ : b.IsDominantCocharacter μ) (dY : Measure V)
    (f₁ f₂ : V → ℂ) :
    b.truncatedKernel K ϖ μ (Measure.dirac (ϖ (Multiplicative.ofAdd μ))) dY f₁ f₂ =
      dY.lieLocalTraceKernel f₁ f₂ (ϖ (Multiplicative.ofAdd μ)) := by
  rw [truncatedKernel_dirac, truncationFunction_apply_self b K ϖ hμ]
  simp

/-- Against a point mass at `a₀ ∈ A_M`, `u_M(h,g;µ) = u_µ(h⁻¹a₀g)`. -/
theorem truncatedWeightFactor_dirac [MeasurableSpace G] (μ : N) (A : Subgroup G) [MeasurableSingletonClass A]
    (a₀ : A) (h g : G) :
    b.truncatedWeightFactor K ϖ μ A (Measure.dirac a₀) h g =
      b.truncationFunction K ϖ μ (h⁻¹ * a₀ * g) := by
  simp [RootPairing.Base.truncatedWeightFactor, integral_dirac]

/-- `u_M` is left `A_M`-invariant in `h` for a left-invariant `da`. -/
theorem truncatedWeightFactor_mul_left [MeasurableSpace G] (μ : N) (A : Subgroup G) [MeasurableMul A] (da : Measure A)
    [da.IsMulLeftInvariant] (a' : A) (h g : G) :
    b.truncatedWeightFactor K ϖ μ A da (a' * h) g = b.truncatedWeightFactor K ϖ μ A da h g := by
  unfold RootPairing.Base.truncatedWeightFactor
  have := integral_mul_left_eq_self (μ := da)
    (fun a : A => b.truncationFunction K ϖ μ (h⁻¹ * (a : G) * g)) a'⁻¹
  simp only [Subgroup.coe_mul, Subgroup.coe_inv] at this
  rw [← this]
  congr 1
  funext a
  congr 1
  group

/-- `u_M` is left `A_M`-invariant in `g` for a right-invariant `da`. -/
theorem truncatedWeightFactor_mul_right [MeasurableSpace G] (μ : N) (A : Subgroup G) [MeasurableMul A]
    (da : Measure A) [da.IsMulRightInvariant] (a' : A) (h g : G) :
    b.truncatedWeightFactor K ϖ μ A da h (a' * g) = b.truncatedWeightFactor K ϖ μ A da h g := by
  unfold RootPairing.Base.truncatedWeightFactor
  have := integral_mul_right_eq_self (μ := da)
    (fun a : A => b.truncationFunction K ϖ μ (h⁻¹ * (a : G) * g)) a'
  simp only [Subgroup.coe_mul] at this
  rw [← this]
  congr 1
  funext a
  congr 1
  group

/-- With `H_M` trivial all `m` have the same `ν = H_M(m)`, so `ū_M ≤ 1` (it counts `ν`, not `m`). -/
theorem truncatedWeightMajorant_one_le (μ : N) (Mₗ : Subgroup G) {Λ : Type*} [AddCommGroup Λ]
    (h g : G) : b.truncatedWeightMajorant K ϖ μ Mₗ (1 : Mₗ →* Multiplicative Λ) h g ≤ 1 := by
  unfold RootPairing.Base.truncatedWeightMajorant
  refine encard_le_one_iff.2 fun x y hx hy => ?_
  obtain ⟨m, -, rfl⟩ := hx
  obtain ⟨m', -, rfl⟩ := hy
  rfl

open Classical in
/-- For `M = 1`: `ū_M(h,g;µ) = 1` if `h⁻¹g ∈ G_µ` and `0` otherwise. -/
theorem truncatedWeightMajorant_bot (μ : N) {Λ : Type*} [AddCommGroup Λ]
    (H : (⊥ : Subgroup G) →* Multiplicative Λ) (h g : G) :
    b.truncatedWeightMajorant K ϖ μ ⊥ H h g =
      if h⁻¹ * g ∈ b.truncationSet K ϖ μ then 1 else 0 := by
  unfold RootPairing.Base.truncatedWeightMajorant
  have hm : ∀ m : (⊥ : Subgroup G), m = 1 := fun m => Subtype.ext (Subgroup.mem_bot.1 m.2)
  by_cases hs : h⁻¹ * g ∈ b.truncationSet K ϖ μ
  · have e : {m : (⊥ : Subgroup G) | h⁻¹ * m * g ∈ b.truncationSet K ϖ μ} = {1} := by
      ext m
      rw [hm m]
      simp [hs]
    rw [if_pos hs, e, image_singleton, encard_singleton]
  · have e : {m : (⊥ : Subgroup G) | h⁻¹ * m * g ∈ b.truncationSet K ϖ μ} = ∅ := by
      ext m
      rw [hm m]
      simp [hs]
    rw [if_neg hs, e, image_empty, encard_empty]

end Truncation

section Weighted

variable [MeasurableSpace G] [TopologicalSpace G] [BorelSpace G] {V : Type*} [MulAction G V]
  {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) (L : Set ι)
  (Mₗ K : Subgroup G) (U : Set ι → Subgroup G)
  (H : Mₗ →* Multiplicative (N ⧸ Submodule.span ℤ (P.coroot '' L))) {κ : Type*} [Fintype κ]
  (e : Module.Basis κ ℤ (P.leviCorootKernel L)) {A : Subgroup G} (μ : QuotientHaarData G A)

/-- If `v_M ≡ 1` (`T` elliptic, `M = G`), `WO_X(f)` is the orbital integral `O_X(f)` over
`A_M\G`. -/
theorem weightedOrbitalIntegral_of_weight_eq_one
    (hv : ∀ g, P.leviWeightFactor L Mₗ K U H e g = 1) (X : V) (f : V → ℂ) :
    μ.weightedOrbitalIntegral P L Mₗ K U H e X f = μ.orbitalIntegral X f := by
  simp [QuotientHaarData.weightedOrbitalIntegral, QuotientHaarData.orbitalIntegral, hv]

/-- A constant weight `v_M ≡ c` scales: `WO_X(f) = c · O_X(f)` (so the weight is not dropped). -/
theorem weightedOrbitalIntegral_of_weight_const {c : ENNReal}
    (hv : ∀ g, P.leviWeightFactor L Mₗ K U H e g = c) (X : V) (f : V → ℂ) :
    μ.weightedOrbitalIntegral P L Mₗ K U H e X f = (c.toReal : ℂ) * μ.orbitalIntegral X f := by
  simp only [QuotientHaarData.weightedOrbitalIntegral, QuotientHaarData.orbitalIntegral, hv]
  rw [integral_mul_const, mul_comm]

end Weighted

end WeightedOrbitalIntegralSanity
