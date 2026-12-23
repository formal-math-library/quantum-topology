import Canon.RepresentationTheory.Smooth.Unramified.Macdonald
import Mathlib.Tactic.LinearCombination

open Polynomial

namespace MacdonaldSanity

section Whittaker

variable {G : Type*} [Group G] (K N : Subgroup G)

/-- `Φ(ch_K) = φ₀`: `Φ(ch_K)(uk) = Ψ(u)` for `u ∈ N`, `k ∈ K`, when `Ψ` is trivial on
`N ∩ K` (FGKV §5.3: `φ₀` is `1` at `1` and `(N, Ψ)`-equivariant).
Catalogue: rt-con-jacquet-integral. -/
theorem jacquetIntegral_indicator_mul {R : Type*} [CommRing R] (Ψ : N →* Rˣ)
    (hΨ : ∀ u : N, (u : G) ∈ K → Ψ u = 1) (u : N) {k : G} (hk : k ∈ K) :
    K.jacquetIntegral N Ψ ((K : Set G).indicator 1) (u * k) = (Ψ u : R) := by
  classical
  unfold Subgroup.jacquetIntegral
  have hkey : ∀ y : Quotient (QuotientGroup.rightRel (K.subgroupOf N)),
      ((y.out : G) * u ∈ K ↔ y = Quotient.mk _ u⁻¹) := by
    intro y
    constructor
    · intro h
      rw [← Quotient.out_eq y]
      apply Quotient.sound
      exact QuotientGroup.rightRel_apply.2
        (by rw [Subgroup.mem_subgroupOf]; simpa [mul_inv_rev] using K.inv_mem h)
    · rintro rfl
      have h0 := QuotientGroup.rightRel_apply.mp
        (Quotient.mk_out (s := QuotientGroup.rightRel (K.subgroupOf N)) u⁻¹)
      rw [Subgroup.mem_subgroupOf] at h0
      simpa [mul_inv_rev] using K.inv_mem h0
  rw [finsum_eq_single _ (Quotient.mk _ u⁻¹)]
  · have hmem := (hkey (Quotient.mk _ u⁻¹)).2 rfl
    have h1 := hΨ (Quotient.out (Quotient.mk (QuotientGroup.rightRel (K.subgroupOf N)) u⁻¹) * u)
      (by simpa using hmem)
    rw [map_mul] at h1
    rw [eq_inv_of_mul_eq_one_left h1, inv_inv, Set.indicator_apply,
      if_pos (show _ ∈ (K : Set G) by rw [← mul_assoc]; exact K.mul_mem hmem hk), Pi.one_apply,
      one_mul]
  · intro y hy
    have : (y.out : G) * (u * k) ∉ (K : Set G) := fun h =>
      hy ((hkey y).1 (by simpa [mul_assoc] using K.mul_mem h (K.inv_mem hk)))
    rw [Set.indicator_apply, if_neg this, zero_mul]

/-- `φ₀ = Φ(ch_K)` vanishes off `NK` (its support is the double coset `N · 1 · K`).
Catalogue: rt-con-jacquet-integral. -/
theorem jacquetIntegral_indicator_eq_zero {R : Type*} [CommRing R] (Ψ : N →* Rˣ) {g : G}
    (hg : ∀ u : N, ∀ k ∈ K, g ≠ u * k) :
    K.jacquetIntegral N Ψ ((K : Set G).indicator 1) g = 0 := by
  classical
  refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
  have hy : (y.out : G) * g ∉ (K : Set G) := fun h => hg y.out⁻¹ _ h (by simp)
  rw [Set.indicator_apply, if_neg hy, zero_mul]

/-- Degenerate case `N = ⊥` (no unipotent radical, `G` a torus): `Φ` is the identity, `Φ f = f`.
Catalogue: rt-con-jacquet-integral. -/
theorem jacquetIntegral_bot {R : Type*} [CommRing R] (Ψ : (⊥ : Subgroup G) →* Rˣ)
    (f : G → R) (g : G) : K.jacquetIntegral ⊥ Ψ f g = f g := by
  classical
  have hu : ∀ y : Quotient (QuotientGroup.rightRel (K.subgroupOf (⊥ : Subgroup G))),
      y.out = 1 := fun y => Subsingleton.elim _ _
  have : Unique (Quotient (QuotientGroup.rightRel (K.subgroupOf (⊥ : Subgroup G)))) :=
    ⟨⟨Quotient.mk _ 1⟩, fun y => Quotient.inductionOn y fun a =>
      congrArg _ (Subsingleton.elim _ _)⟩
  unfold Subgroup.jacquetIntegral
  rw [finsum_unique, hu, map_one]
  simp

/-- Test (6.17) in rank `0` (`N = ⊥`, `Δ = ∅`, `Q = 1`): `a = ch_K`, the unit of `H(G, K)`.
Catalogue: rt-con-hecke-algebra-element. -/
theorem averagedBasicWhittaker_bot {R : Type*} [Field R] (Ψ : (⊥ : Subgroup G) →* Rˣ)
    (g : G) : K.averagedBasicWhittaker ⊥ Ψ g = (K : Set G).indicator 1 g := by
  classical
  have hφ : ∀ x, K.jacquetIntegral ⊥ Ψ ((K : Set G).indicator 1) x =
      (K : Set G).indicator 1 x :=
    jacquetIntegral_bot K Ψ _
  unfold Subgroup.averagedBasicWhittaker
  simp only [hφ]
  by_cases hg : g ∈ K
  · have h : DoubleCoset.doubleCoset g (K : Set G) K = K := by
      ext x
      rw [DoubleCoset.mem_doubleCoset]
      constructor
      · rintro ⟨a, ha, c, hc, rfl⟩
        exact K.mul_mem (K.mul_mem ha hg) hc
      · intro hx
        exact ⟨1, K.one_mem, g⁻¹ * x, K.mul_mem (K.inv_mem hg) hx, by group⟩
    have hin : ∀ y : {y : G ⧸ K // y.out ∈ DoubleCoset.doubleCoset g K K},
        (K : Set G).indicator (1 : G → R) y.1.out = 1 := fun y => by
      rw [Set.indicator_of_mem (by simpa [h] using y.2)]; rfl
    simp only [hin]
    have y0 : {y : G ⧸ K // y.out ∈ DoubleCoset.doubleCoset g K K} :=
      ⟨(1 : G), by rw [h]; obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (1 : G)
                   simp [hk]⟩
    have hU : Subsingleton {y : G ⧸ K // y.out ∈ DoubleCoset.doubleCoset g K K} := by
      constructor
      rintro ⟨y, hy⟩ ⟨z, hz⟩
      apply Subtype.ext
      change y = z
      rw [← QuotientGroup.out_eq' y, ← QuotientGroup.out_eq' z]
      rw [h] at hy hz
      exact QuotientGroup.eq.2 (K.mul_mem (K.inv_mem hy) hz)
    have : Unique {y : G ⧸ K // y.out ∈ DoubleCoset.doubleCoset g K K} := ⟨⟨y0⟩, fun _ =>
      Subsingleton.elim _ _⟩
    rw [Nat.card_unique, finsum_unique, Set.indicator_of_mem hg]
    simp
  · have hin : ∀ y : {y : G ⧸ K // y.out ∈ DoubleCoset.doubleCoset g K K},
        (K : Set G).indicator (1 : G → R) y.1.out = 0 := fun y => by
      apply Set.indicator_of_notMem
      intro hy
      obtain ⟨a, ha, c, hc, he⟩ := DoubleCoset.mem_doubleCoset.1 y.2
      apply hg
      have : g = a⁻¹ * y.1.out * c⁻¹ := by rw [he]; group
      rw [this]
      exact K.mul_mem (K.mul_mem (K.inv_mem ha) hy) (K.inv_mem hc)
    simp only [hin, finsum_zero, mul_zero, Set.indicator_of_notMem hg]

variable {R : Type*} [Field R] (Ψ : N →* Rˣ)

/-- `a(1) = (Θ(φ₀))(1) = 1` (FGKV §6.2: `(Θ(φ_λ))(1) = δ_{λ,0}`).
Catalogue: rt-con-hecke-algebra-element. -/
theorem averagedBasicWhittaker_one (hΨ : ∀ u : N, (u : G) ∈ K → Ψ u = 1) :
    K.averagedBasicWhittaker N Ψ 1 = 1 := by
  classical
  have hmem : ∀ y : G ⧸ K, y.out ∈ DoubleCoset.doubleCoset (1 : G) K K ↔ y.out ∈ K := by
    intro y
    rw [DoubleCoset.mem_doubleCoset]
    constructor
    · rintro ⟨a, ha, b, hb, h⟩
      rw [h, mul_one]
      exact K.mul_mem ha hb
    · intro h
      exact ⟨1, K.one_mem, y.out, h, by simp⟩
  have h1 : ((1 : G) : G ⧸ K).out ∈ K := by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K (1 : G)
    rw [hh, one_mul]
    exact h.2
  let y₀ : {y : G ⧸ K // y.out ∈ DoubleCoset.doubleCoset (1 : G) K K} := ⟨(1 : G), (hmem _).2 h1⟩
  have hS : ∀ y : {y : G ⧸ K // y.out ∈ DoubleCoset.doubleCoset (1 : G) K K}, y = y₀ := by
    rintro ⟨y, hy⟩
    apply Subtype.ext
    change y = ((1 : G) : G ⧸ K)
    rw [← QuotientGroup.out_eq' y]
    exact QuotientGroup.eq.2 (by simpa using K.inv_mem ((hmem y).1 hy))
  have : Unique {y : G ⧸ K // y.out ∈ DoubleCoset.doubleCoset (1 : G) K K} := ⟨⟨y₀⟩, hS⟩
  unfold Subgroup.averagedBasicWhittaker
  rw [Nat.card_unique, finsum_eq_single _ y₀ (fun y hy => absurd (hS y) hy)]
  have e : (y₀.1.out : G) = ((1 : N) : G) * y₀.1.out := by simp
  rw [e, jacquetIntegral_indicator_mul K N Ψ hΨ 1 h1, map_one]
  simp

/-- `a` is left `K`-invariant (it lies in `H(G, K)`).
Catalogue: rt-con-hecke-algebra-element. -/
theorem averagedBasicWhittaker_mul_left {k : G} (hk : k ∈ K) (g : G) :
    K.averagedBasicWhittaker N Ψ (k * g) = K.averagedBasicWhittaker N Ψ g := by
  have h : DoubleCoset.doubleCoset (k * g) (K : Set G) K = DoubleCoset.doubleCoset g K K :=
    DoubleCoset.doubleCoset_eq_of_mem (DoubleCoset.mem_doubleCoset.2 ⟨k, hk, 1, K.one_mem, by simp⟩)
  unfold Subgroup.averagedBasicWhittaker
  rw [h]

/-- `Θ` is an average (`vol(K) = 1`): if `NK = G` and `Ψ = 1`, then `φ₀ = 1` and `a(g) = 1` at
every `g` with `KgK/K` finite.
Catalogue: rt-con-hecke-algebra-element. -/
theorem averagedBasicWhittaker_eq_one [CharZero R] (hΨ : ∀ u, Ψ u = 1)
    (hNK : ∀ g : G, ∃ u : N, ∃ k ∈ K, g = u * k) (g : G)
    (hfin : Finite {y : G ⧸ K // y.out ∈ DoubleCoset.doubleCoset g K K}) :
    K.averagedBasicWhittaker N Ψ g = 1 := by
  classical
  have hφ : ∀ x : G, K.jacquetIntegral N Ψ ((K : Set G).indicator 1) x = 1 := by
    intro x
    obtain ⟨u, k, hk, rfl⟩ := hNK x
    rw [jacquetIntegral_indicator_mul K N Ψ (fun u _ => hΨ u) u hk, hΨ, Units.val_one]
  have hne : Nonempty {y : G ⧸ K // y.out ∈ DoubleCoset.doubleCoset g K K} := by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K g
    exact ⟨⟨(g : G ⧸ K), DoubleCoset.mem_doubleCoset.2 ⟨1, K.one_mem, h, h.2, by rw [hh, one_mul]⟩⟩⟩
  have hcard : (Nat.card {y : G ⧸ K // y.out ∈ DoubleCoset.doubleCoset g K K} : R) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.card_ne_zero.2 ⟨hne, hfin⟩)
  have := Fintype.ofFinite {y : G ⧸ K // y.out ∈ DoubleCoset.doubleCoset g K K}
  unfold Subgroup.averagedBasicWhittaker
  simp only [hφ]
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_one,
    ← Nat.card_eq_fintype_card]
  exact inv_mul_cancel₀ hcard

/-- `vol(N\NgK) = 1` for `g ∈ K` (the double coset `NK`, `vol(N ∩ K) = 1`).
Catalogue: rt-con-linear-functional-s. -/
theorem doubleCosetVolume_of_mem {g : G} (hg : g ∈ K) : K.doubleCosetVolume N g = (1 : R) := by
  have h : K.map (MulAut.conj g).toMonoidHom = K := by
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact K.mul_mem (K.mul_mem hg hy) (K.inv_mem hg)
    · intro hx
      exact ⟨g⁻¹ * x * g, K.mul_mem (K.mul_mem (K.inv_mem hg) hx) hg, by group⟩
  unfold Subgroup.doubleCosetVolume
  rw [h, Subgroup.relIndex_self]
  simp

/-- FGKV's `meas(N\N λ(π) K) = q^{2(λ,ρ)} = [N(O) : λ(π) N(O) λ(π)⁻¹]`: when `N ∩ gKg⁻¹ ⊆ N ∩ K`,
`vol(N\NgK)` is the index `[N ∩ K : N ∩ gKg⁻¹]`.
Catalogue: rt-con-linear-functional-s. -/
theorem doubleCosetVolume_of_le {g : G} (h : N ⊓ K.map (MulAut.conj g).toMonoidHom ≤ N ⊓ K) :
    K.doubleCosetVolume N g =
      ((N ⊓ K.map (MulAut.conj g).toMonoidHom).relIndex (N ⊓ K) : R) := by
  unfold Subgroup.doubleCosetVolume
  rw [Subgroup.relIndex_eq_one.2 h, Nat.cast_one, div_one]

/-- For commutative `N`, `vol(N\NgK)` depends only on the double coset `NgK`.
Catalogue: rt-con-linear-functional-s. -/
theorem doubleCosetVolume_mul_mul (hN : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) {n k : G} (hn : n ∈ N)
    (hk : k ∈ K) (g : G) : K.doubleCosetVolume N (n * g * k) = (K.doubleCosetVolume N g : R) := by
  have h : N ⊓ K.map (MulAut.conj (n * g * k)).toMonoidHom =
      N ⊓ K.map (MulAut.conj g).toMonoidHom := by
    ext x
    simp only [Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨hx, y, hy, rfl⟩
      refine ⟨hx, k * y * k⁻¹, K.mul_mem (K.mul_mem hk hy) (K.inv_mem hk), ?_⟩
      have hc := hN _ hx n hn
      have e : g * (k * y * k⁻¹) * g⁻¹ = n⁻¹ * (n * g * k * y * (n * g * k)⁻¹ * n) := by group
      rw [e, hc, inv_mul_cancel_left]
    · rintro ⟨hx, y, hy, rfl⟩
      refine ⟨hx, k⁻¹ * y * k, K.mul_mem (K.mul_mem (K.inv_mem hk) hy) hk, ?_⟩
      have hc := hN _ hx n hn
      have e : n * g * k * (k⁻¹ * y * k) * (n * g * k)⁻¹ = n * (g * y * g⁻¹) * n⁻¹ := by group
      rw [e, ← hc, mul_inv_cancel_right]
  unfold Subgroup.doubleCosetVolume
  rw [h]

/-- FGKV's computation of `s_γ(φ_λ)`: for `N` commutative and `Wφ` supported on one double coset
`NgK`, `s(φ) = W(g) φ(g) vol(N\NgK)`.
Catalogue: rt-con-linear-functional-s. -/
theorem whittakerFunctional_of_support (hN : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) (W φ : G → R)
    (g : G) (hinv : ∀ n ∈ N, ∀ k ∈ K, ∀ x, W (n * x * k) * φ (n * x * k) = W x * φ x)
    (hsupp : ∀ x, x ∉ DoubleCoset.doubleCoset g N K → φ x = 0) :
    K.whittakerFunctional N W φ = W g * φ g * K.doubleCosetVolume N g := by
  classical
  unfold Subgroup.whittakerFunctional
  rw [finsum_eq_single _ (DoubleCoset.mk N K g)]
  · obtain ⟨n, k, hn, hk, he⟩ := DoubleCoset.mk_out_eq_mul N K g
    rw [he, hinv n hn k hk g, doubleCosetVolume_mul_mul K N hN hn hk]
  · intro q hq
    have : q.out ∉ DoubleCoset.doubleCoset g N K := fun h => hq
      ((DoubleCoset.out_eq' N K q).symm.trans
        (DoubleCoset.mk_eq_of_doubleCoset_eq (DoubleCoset.doubleCoset_eq_of_mem h)))
    rw [hsupp _ this, mul_zero, zero_mul]

/-- At `λ = 0`: `s(φ₀) = 1` for any `W` with `Subgroup.IsWhittakerFunction χ W`
(`N` commutative, e.g. `GL₂`). FGKV's `W_γ` is that predicate for `f ↦ χ_γ(f^∨)`, with
`f^∨(x) = f(x⁻¹)`, not for `χ_γ`; as `H_0 = ch_K = H_0^∨`, this is `s_γ(φ₀) = Tr(γ, V(0)) = 1`
in either reading (it does not see the convention; see `whittakerFunctional_delta_eq_chi_inv`).
Catalogue: rt-con-linear-functional-s. -/
theorem whittakerFunctional_basic (hN : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x)
    (hΨ : ∀ u : N, (u : G) ∈ K → Ψ u = 1) {χ : (G → R) → R} {W : G → R}
    (hW : K.IsWhittakerFunction N Ψ χ W) :
    K.whittakerFunctional N W (K.jacquetIntegral N Ψ ((K : Set G).indicator 1)) = 1 := by
  classical
  have hφ1 : K.jacquetIntegral N Ψ ((K : Set G).indicator 1) 1 = 1 := by
    have := jacquetIntegral_indicator_mul K N Ψ hΨ 1 K.one_mem
    simpa using this
  rw [whittakerFunctional_of_support K N hN W _ 1, hW.2.1, hφ1,
    doubleCosetVolume_of_mem K N K.one_mem]
  · simp
  · intro n hn k hk x
    have hWx : W (n * x * k) = ((Ψ ⟨n, hn⟩)⁻¹ : Rˣ) * W x :=
      (hW.1 k hk _).trans (hW.2.2.1 ⟨n, hn⟩ x)
    by_cases hx : ∃ u : N, ∃ k' ∈ K, x = u * k'
    · obtain ⟨u, k', hk', rfl⟩ := hx
      have e : n * (u * k') * k = ((⟨n, hn⟩ * u : N) : G) * (k' * k) := by simp [mul_assoc]
      rw [hWx, e, jacquetIntegral_indicator_mul K N Ψ hΨ _ (K.mul_mem hk' hk),
        jacquetIntegral_indicator_mul K N Ψ hΨ u hk', map_mul, Units.val_mul]
      have := Units.inv_mul (Ψ ⟨n, hn⟩)
      linear_combination (W (u * k') * (Ψ u : R)) * this
    · simp only [not_exists, not_and] at hx
      have hx' : ∀ u : N, ∀ k' ∈ K, n * x * k ≠ u * k' := by
        intro u k' hk' he
        refine hx (⟨n, hn⟩⁻¹ * u) (k' * k⁻¹) (K.mul_mem hk' (K.inv_mem hk)) ?_
        calc x = n⁻¹ * (n * x * k) * k⁻¹ := by group
          _ = _ := by rw [he]; simp [mul_assoc]
      rw [jacquetIntegral_indicator_eq_zero K N Ψ hx', jacquetIntegral_indicator_eq_zero K N Ψ hx]
      simp
  · intro x hx
    apply jacquetIntegral_indicator_eq_zero
    intro u k hk he
    exact hx (DoubleCoset.mem_doubleCoset.2 ⟨u, u.2, k, hk, by simp [he]⟩)

end Whittaker

section Rank0

variable {G : Type*} [Group G] {R : Type*} [Field R]

/-- For `K = ⊥` the chosen representative of the coset of `g` is `g`.
Catalogue: rt-con-linear-functional-s. -/
lemma out_bot (g : G) : ((g : G ⧸ (⊥ : Subgroup G))).out = g := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (⊥ : Subgroup G) g
  rw [hh, Subgroup.mem_bot.1 h.2, mul_one]

open Classical in
/-- The point mass `δ_g` (`H_λ` in rank `0` with `K = ⊥`, `g = λ(π)`).
Catalogue: rt-con-linear-functional-s. -/
noncomputable def delta (g : G) : G → R := fun x => if x = g then 1 else 0

/-- `δ_g` lies in the Hecke algebra `H(G, ⊥)`.
Catalogue: rt-con-linear-functional-s. -/
lemma delta_mem (g : G) : delta (R := R) g ∈ (⊥ : Subgroup G).heckeAlgebra R := by
  refine ⟨fun k hk x => ?_, fun k hk x => ?_, ?_⟩
  · rw [Subgroup.mem_bot.1 hk, one_mul]
  · rw [Subgroup.mem_bot.1 hk, mul_one]
  · refine (Set.finite_singleton (g : G ⧸ (⊥ : Subgroup G))).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    by_contra hne
    exact hx (by simp only [delta]; rw [if_neg]; rintro rfl; exact hne rfl)

/-- Rank `0`, `χ` side: `χ(δ_g) = W(g⁻¹)` for `W` with `Subgroup.IsWhittakerFunction χ W`.
Catalogue: rt-con-linear-functional-s. -/
lemma chi_delta {Ψ : (⊥ : Subgroup G) →* Rˣ} {χ : (G → R) → R} {W : G → R}
    (hW : (⊥ : Subgroup G).IsWhittakerFunction ⊥ Ψ χ W) (g : G) :
    χ (delta g) = W g⁻¹ := by
  classical
  have h1 := congrFun (hW.2.2.2 _ (delta_mem g)) 1
  simp only [Subgroup.heckeConv, Pi.smul_apply, smul_eq_mul, hW.2.1, mul_one] at h1
  rw [← h1, finsum_eq_single _ ((g⁻¹ : G) : G ⧸ (⊥ : Subgroup G))]
  · rw [out_bot]
    simp [delta]
  · intro y hy
    have : (y.out)⁻¹ ≠ g := by
      intro he
      apply hy
      rw [← QuotientGroup.out_eq' y, ← he, inv_inv]
    simp [delta, this]

/-- Rank `0`, `s` side: `s(Φ(δ_g)) = W(g)`.
Catalogue: rt-con-linear-functional-s. -/
lemma whittakerFunctional_delta (Ψ : (⊥ : Subgroup G) →* Rˣ) (W : G → R) (g : G) :
    (⊥ : Subgroup G).whittakerFunctional ⊥ W
      ((⊥ : Subgroup G).jacquetIntegral ⊥ Ψ (delta g)) = W g := by
  classical
  have hΦ : (⊥ : Subgroup G).jacquetIntegral ⊥ Ψ (delta g) = delta g :=
    funext (jacquetIntegral_bot ⊥ Ψ (delta g))
  have hvol : (⊥ : Subgroup G).doubleCosetVolume ⊥ g = (1 : R) := by
    unfold Subgroup.doubleCosetVolume
    simp only [bot_inf_eq, Subgroup.relIndex_self, Nat.cast_one, div_one]
  rw [hΦ, whittakerFunctional_of_support ⊥ ⊥
    (fun x hx y hy => by rw [Subgroup.mem_bot.1 hx, Subgroup.mem_bot.1 hy]) W (delta g) g]
  · simp [delta, hvol]
  · intro n hn k hk x
    rw [Subgroup.mem_bot.1 hn, Subgroup.mem_bot.1 hk, one_mul, mul_one]
  · intro x hx
    have : x ≠ g := by
      rintro rfl
      exact hx (DoubleCoset.mem_doubleCoset_self _ _ x)
    simp [delta, this]

/-- `s_γ(φ_λ) = Tr(γ, V(λ))` in rank `0` (`K = N = ⊥`), for every `λ`, in the library's
convention: for `W` with `Subgroup.IsWhittakerFunction χ W`, `s(Φ(δ_g)) = χ(δ_{g⁻¹}) = χ(δ_g^∨)`,
with `f^∨(x) = f(x⁻¹)`. FGKV's `W_γ` is that predicate for `f ↦ χ_γ(f^∨)`, so this reads
`s_γ(φ_λ) = χ_γ(H_λ)`. The literal `s(Φ(δ_g)) = χ(δ_g)` is false (`W(n) = 2ⁿ` on `ℤ`).
Catalogue: rt-con-linear-functional-s. -/
theorem whittakerFunctional_delta_eq_chi_inv {Ψ : (⊥ : Subgroup G) →* Rˣ}
    {χ : (G → R) → R} {W : G → R} (hW : (⊥ : Subgroup G).IsWhittakerFunction ⊥ Ψ χ W)
    (g : G) :
    (⊥ : Subgroup G).whittakerFunctional ⊥ W
      ((⊥ : Subgroup G).jacquetIntegral ⊥ Ψ (delta g)) = χ (delta g⁻¹) := by
  rw [whittakerFunctional_delta, chi_delta hW, inv_inv]

end Rank0

/-- Convergence of `L_γ` is not automatic: with every `H_λ` nonzero at `1` (here `G` trivial,
`H_λ = 1`, `χ(f) = f(1)`), the series of terms is not summable.
Catalogue: rt-con-series-l. -/
theorem not_summable_heckeTraceSeries :
    ¬ Summable (heckeTraceSeries (G := Unit) (fun f => f ()) (fun _ : ℕ => fun _ => (1 : ℝ))) := by
  rw [Pi.summable, not_forall]
  refine ⟨(), ?_⟩
  simp only [heckeTraceSeries, Pi.smul_apply, smul_eq_mul, mul_one]
  rw [summable_const_iff]
  norm_num

/-- A series with one nonzero `H_λ` sums to `χ_γ(H_λ) H_λ`.
Catalogue: rt-con-series-l. -/
theorem tsum_heckeTraceSeries_single {G : Type*} (χ : (G → ℝ) → ℝ) (h : G → ℝ) :
    ∑' l : ℕ, heckeTraceSeries χ (fun l => if l = 0 then h else 0) l = χ h • h := by
  rw [tsum_eq_single 0]
  · simp [heckeTraceSeries]
  · intro l hl
    simp [heckeTraceSeries, hl]

open Classical in
/-- Test of `L_γ` (Proposition 6.2) in rank `0` (`Δ = ∅`, `Q = 1`): for commutative `G` and
`H_y = ch_y` on the cosets `y ∈ G ⧸ K`, `L_γ` sums pointwise to `S_γ` (library convention
`S(x⁻¹)`), through the Hecke eigen-equation of the spherical function.
Catalogue: rt-con-series-l. -/
theorem hasSum_heckeTraceSeries_rank_zero {G : Type*} [CommGroup G] (K : Subgroup G)
    {R : Type*} [Field R] [TopologicalSpace R] {χ : (G → R) → R} {S : G → R}
    (hS : K.IsSphericalFunction χ S) (x : G) :
    HasSum (fun y : G ⧸ K =>
      heckeTraceSeries χ (fun y : G ⧸ K => fun g : G => if (g : G ⧸ K) = y then 1 else 0) y x)
      (S x⁻¹) := by
  set H : G ⧸ K → G → R := fun y g => if (g : G ⧸ K) = y then 1 else 0 with hH
  have hmem : ∀ y, H y ∈ K.heckeAlgebra R := by
    intro y
    refine ⟨fun k hk g => ?_, fun k hk g => ?_, ?_⟩
    · have : ((k * g : G) : G ⧸ K) = (g : G ⧸ K) :=
        QuotientGroup.eq.2 (by simpa [mul_comm] using K.inv_mem hk)
      simp only [hH, this]
    · have : ((g * k : G) : G ⧸ K) = (g : G ⧸ K) :=
        QuotientGroup.eq.2 (by simpa using hk)
      simp only [hH, this]
    · refine (Set.finite_singleton y).subset ?_
      rintro _ ⟨g, hg, rfl⟩
      by_contra hne
      exact hg (by simp only [hH, if_neg (show ¬ (g : G ⧸ K) = y from hne)])
  have hχ : ∀ y : G ⧸ K, χ (H y) = S (y.out⁻¹) := by
    intro y
    have h1 := congrFun (hS.2.2.2 _ (hmem y)) 1
    simp only [Subgroup.heckeConv, Pi.smul_apply, smul_eq_mul, hS.2.2.1, mul_one] at h1
    rw [← h1, finsum_eq_single _ y]
    · simp [hH]
    · intro z hz
      simp [hH, hz]
  have hv : heckeTraceSeries χ H (x : G ⧸ K) x = S x⁻¹ := by
    simp only [heckeTraceSeries, Pi.smul_apply, smul_eq_mul, hH, if_true, mul_one]
    rw [hχ]
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K x
    rw [hk, mul_inv_rev, hS.1 _ (K.inv_mem k.2)]
  rw [← hv]
  refine hasSum_single (x : G ⧸ K) fun y hy => ?_
  simp only [heckeTraceSeries, Pi.smul_apply, smul_eq_mul, hH, if_neg (Ne.symm hy), mul_zero]

/-- `Q(q) = #GL₂/B(F₂) = #P¹(F₂) = 3` (exponents `0, 1`).
Catalogue: rt-con-expansion-spherical-function-polynomial-q. -/
theorem exponentPoincare_gl2 : (Polynomial.exponentPoincare ![0, 1]).eval 2 = 3 := by
  simp [Polynomial.exponentPoincare, Fin.prod_univ_two, Finset.sum_range_succ]

/-- `Q(q) = #SL₃/B(F₂) = 21` (exponents `1, 2`: `(1 + q)(1 + q + q²)`).
Catalogue: rt-con-expansion-spherical-function-polynomial-q. -/
theorem exponentPoincare_sl3 : (Polynomial.exponentPoincare ![1, 2]).eval 2 = 21 := by
  simp [Polynomial.exponentPoincare, Fin.prod_univ_two, Finset.sum_range_succ]

/-- FGKV's formula: `Q(t) (1 - t)^l = ∏_i (1 - t^{m_i+1})`.
Catalogue: rt-con-expansion-spherical-function-polynomial-q. -/
theorem exponentPoincare_mul {ι : Type*} [Fintype ι] (m : ι → ℕ) :
    Polynomial.exponentPoincare m * (1 - X) ^ Fintype.card ι = ∏ i, (1 - X ^ (m i + 1)) := by
  rw [Polynomial.exponentPoincare, ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => geom_sum_mul_neg X (m i + 1)

/-- `S_γ = Σ_μ s^μ_γ c_μ`: a `K`-bi-invariant `S` takes the value `s^μ` on all of `K μ(ϖ) K`.
Catalogue: rt-con-expansion-spherical-function-polynomial-q. -/
theorem sphericalCoefficient_eq {G R F : Type*} [Group G] [Monoid F] (K : Subgroup G) (S : G → R)
    (hl : ∀ k ∈ K, ∀ g, S (k * g) = S g) (hr : ∀ k ∈ K, ∀ g, S (g * k) = S g) (μ : Fˣ →* G)
    (ϖ : Fˣ) {k k' : G} (hk : k ∈ K) (hk' : k' ∈ K) :
    S (k * μ ϖ * k') = sphericalCoefficient S μ ϖ := by
  rw [hr k' hk', hl k hk]
  rfl

/-- `s^0_γ = S_γ(1) = 1` for the spherical function.
Catalogue: rt-con-expansion-spherical-function-polynomial-q. -/
theorem sphericalCoefficient_one {G R F : Type*} [Group G] [CommRing R] [Monoid F]
    (K : Subgroup G) {χ : (G → R) → R} {S : G → R} (hS : K.IsSphericalFunction χ S) (ϖ : Fˣ) :
    sphericalCoefficient S (1 : Fˣ →* G) ϖ = 1 := by
  simpa [sphericalCoefficient] using hS.2.2.1

/-- `s^μ_γ = Q(q⁻¹) s̃^μ_γ` (FGKV (6.14)).
Catalogue: rt-con-expansion-spherical-function-polynomial-q. -/
theorem normalizedSphericalCoefficient_mul {G R F ι : Type*} [Monoid G] [Field R] [Monoid F]
    [Fintype ι] (m : ι → ℕ) (q : R) (S : G → R) (μ : Fˣ →* G) (ϖ : Fˣ)
    (hQ : aeval q⁻¹ (Polynomial.exponentPoincare m) ≠ 0) :
    normalizedSphericalCoefficient m q S μ ϖ * aeval q⁻¹ (Polynomial.exponentPoincare m) =
      sphericalCoefficient S μ ϖ :=
  div_mul_cancel₀ _ hQ

/-- Rank `0` (no exponents): `Q = 1` and `s̃^μ_γ = s^μ_γ`.
Catalogue: rt-con-expansion-spherical-function-polynomial-q. -/
theorem normalizedSphericalCoefficient_rank_zero {G R F : Type*} [Monoid G] [Field R] [Monoid F]
    (q : R) (S : G → R) (μ : Fˣ →* G) (ϖ : Fˣ) :
    normalizedSphericalCoefficient (Fin.elim0 : Fin 0 → ℕ) q S μ ϖ =
      sphericalCoefficient S μ ϖ := by
  simp [normalizedSphericalCoefficient, Polynomial.exponentPoincare]

section Lusztig

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)

/-- `W p₀ W = W`.
Catalogue: rt-con-group-algebra-symmetrization-antisymmetrization-elements-sub. -/
theorem translationDoubleCoset_zero :
    P.translationDoubleCoset 0 = Set.range SemidirectProduct.inr := by
  ext x
  rw [RootPairing.translationDoubleCoset, DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, _, ⟨w', rfl⟩, rfl⟩
    exact ⟨w * w', by rw [ofAdd_zero, map_one, mul_one, map_mul]⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, ⟨w, rfl⟩, _, ⟨1, rfl⟩, by rw [ofAdd_zero, map_one, map_one, mul_one, mul_one]⟩

/-- `(Σ_{w ∈ W} w)² = |W| Σ_{w ∈ W} w` in `ℤ[Ŵ]`.
Catalogue: rt-con-group-algebra-symmetrization-antisymmetrization-elements-sub. -/
theorem weylSymmetrizer_mul_self [Fintype P.weylGroup] :
    (∑ᶠ w : P.weylGroup, MonoidAlgebra.of ℤ P.ExtendedAffineWeylGroup (.inr w)) *
        (∑ᶠ w : P.weylGroup, MonoidAlgebra.of ℤ P.ExtendedAffineWeylGroup (.inr w)) =
      (Nat.card P.weylGroup : ℤ) •
        ∑ᶠ w : P.weylGroup, MonoidAlgebra.of ℤ P.ExtendedAffineWeylGroup (.inr w) := by
  have h : ∀ w : P.weylGroup,
      ∑ w', MonoidAlgebra.of ℤ P.ExtendedAffineWeylGroup (SemidirectProduct.inr (w' * w)) =
        ∑ u, MonoidAlgebra.of ℤ P.ExtendedAffineWeylGroup (SemidirectProduct.inr u) :=
    fun w => Equiv.sum_comp (Equiv.mulRight w)
      (fun u => MonoidAlgebra.of ℤ P.ExtendedAffineWeylGroup (SemidirectProduct.inr u))
  simp only [finsum_eq_sum_of_fintype, Finset.sum_mul, Finset.mul_sum, ← map_mul]
  simp only [h, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, natCast_zsmul]

/-- `e₀ = Σ_{w ∈ W} w`: each element of `W p₀ W = W` once.
Catalogue: rt-con-group-algebra-symmetrization-antisymmetrization-elements-sub. -/
theorem weylDoubleCosetSum_zero :
    P.weylDoubleCosetSum 0 =
      ∑ᶠ w : P.weylGroup, MonoidAlgebra.of ℤ P.ExtendedAffineWeylGroup (.inr w) := by
  rw [RootPairing.weylDoubleCosetSum, translationDoubleCoset_zero,
    finsum_mem_range SemidirectProduct.inr_injective]

/-- `Σ_{w ∈ W} w ∈ K¹`.
Catalogue: rt-con-group-algebra-symmetrization-antisymmetrization-elements-sub. -/
theorem weylSymmetrizer_mem [Fintype P.weylGroup] :
    (∑ᶠ w : P.weylGroup, MonoidAlgebra.of ℤ P.ExtendedAffineWeylGroup (.inr w)) ∈
      P.weylSymmetricLattice := by
  simp only [RootPairing.weylSymmetricLattice, Submodule.mem_inf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]
  exact ⟨weylSymmetrizer_mul_self P, weylSymmetrizer_mul_self P⟩

/-- `e₀ ∈ K¹`.
Catalogue: rt-con-group-algebra-symmetrization-antisymmetrization-elements-sub. -/
theorem weylDoubleCosetSum_zero_mem [Fintype P.weylGroup] :
    P.weylDoubleCosetSum 0 ∈ P.weylSymmetricLattice := by
  rw [weylDoubleCosetSum_zero]
  exact weylSymmetrizer_mem P

variable {P} (b : P.Base)

/-- `ε_λ (Σ_{w ∈ W} w) = |W| ε_λ`: the right half of `ε_λ ∈ J¹`.
Catalogue: rt-con-group-algebra-symmetrization-antisymmetrization-elements-sub. -/
theorem weylAlternatingElement_mul_symmetrizer [Fintype P.weylGroup] (l : M) :
    b.weylAlternatingElement l *
        ∑ᶠ w : P.weylGroup, MonoidAlgebra.of ℤ P.ExtendedAffineWeylGroup (.inr w) =
      (Nat.card P.weylGroup : ℤ) • b.weylAlternatingElement l := by
  rw [RootPairing.Base.weylAlternatingElement, mul_assoc, weylSymmetrizer_mul_self,
    mul_smul_comm]

/-- `ε_λ ∈ J¹` given `(Σ (-1)^{ℓ(w)} w)² = |W| Σ (-1)^{ℓ(w)} w` (multiplicativity of the sign).
Catalogue: rt-con-group-algebra-symmetrization-antisymmetrization-elements-sub. -/
theorem weylAlternatingElement_mem [Fintype P.weylGroup] (l : M)
    (hε : (∑ᶠ w : P.weylGroup, ((-1) ^ (b.inversionSet w).ncard : ℤ) •
          MonoidAlgebra.of ℤ P.ExtendedAffineWeylGroup (.inr w)) *
        (∑ᶠ w : P.weylGroup, ((-1) ^ (b.inversionSet w).ncard : ℤ) •
          MonoidAlgebra.of ℤ P.ExtendedAffineWeylGroup (.inr w)) =
      (Nat.card P.weylGroup : ℤ) • ∑ᶠ w : P.weylGroup, ((-1) ^ (b.inversionSet w).ncard : ℤ) •
        MonoidAlgebra.of ℤ P.ExtendedAffineWeylGroup (.inr w)) :
    b.weylAlternatingElement l ∈ b.weylAlternatingLattice := by
  simp only [RootPairing.Base.weylAlternatingLattice, Submodule.mem_inf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]
  refine ⟨?_, weylAlternatingElement_mul_symmetrizer b l⟩
  rw [RootPairing.Base.weylAlternatingElement, ← mul_assoc, ← mul_assoc, hε, smul_mul_assoc,
    smul_mul_assoc]

/-- `J¹` is a right `K¹`-module.
Catalogue: rt-con-group-algebra-symmetrization-antisymmetrization-elements-sub. -/
theorem mul_mem_weylAlternatingLattice {y k : MonoidAlgebra ℤ P.ExtendedAffineWeylGroup}
    (hy : y ∈ b.weylAlternatingLattice) (hk : k ∈ P.weylSymmetricLattice) :
    y * k ∈ b.weylAlternatingLattice := by
  simp only [RootPairing.Base.weylAlternatingLattice, RootPairing.weylSymmetricLattice,
    Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hy hk ⊢
  exact ⟨by rw [← mul_assoc, hy.1, smul_mul_assoc], by rw [mul_assoc, hk.2, mul_smul_comm]⟩

/-- At `q = 1` in `ℤ[Ŵ]` (`T_x = x`), `K_λ = e_λ`.
Catalogue: rt-con-q-analog-hecke-algebra-elements-k-j-subrings-k-j. -/
theorem qDoubleCosetSum_group_algebra (l : M) :
    P.qDoubleCosetSum (MonoidAlgebra.of ℤ P.ExtendedAffineWeylGroup).toHomUnits l =
      P.weylDoubleCosetSum l := by
  simp [RootPairing.qDoubleCosetSum, RootPairing.weylDoubleCosetSum]

/-- `K₀ = Σ_{w ∈ W} T_w`; `P⁻¹ K₀` is the unit element of `K` over `ℚ(q^{1/2})`.
Catalogue: rt-con-q-analog-hecke-algebra-elements-k-j-subrings-k-j. -/
theorem qDoubleCosetSum_zero {H : Type*} [Ring H] (T : P.ExtendedAffineWeylGroup → Hˣ) :
    P.qDoubleCosetSum T 0 = ∑ᶠ w : P.weylGroup, (T (.inr w) : H) := by
  rw [RootPairing.qDoubleCosetSum, translationDoubleCoset_zero,
    finsum_mem_range SemidirectProduct.inr_injective]

/-- At `q = 1` in `ℤ[Ŵ]`, `K = K¹`.
Catalogue: rt-con-q-analog-hecke-algebra-elements-k-j-subrings-k-j. -/
theorem qSymmetricSubmodule_group_algebra [Fintype P.weylGroup]
    (x : MonoidAlgebra ℤ P.ExtendedAffineWeylGroup) :
    x ∈ b.qSymmetricSubmodule (1 : ℤ) (MonoidAlgebra.of ℤ P.ExtendedAffineWeylGroup).toHomUnits ↔
      x ∈ P.weylSymmetricLattice := by
  have hP : (∑ᶠ _w : P.weylGroup, (1 : ℤ)) = Nat.card P.weylGroup := by
    rw [finsum_eq_sum_of_fintype]
    simp
  simp only [RootPairing.Base.qSymmetricSubmodule, RootPairing.weylSymmetricLattice,
    Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero, one_pow,
    MonoidHom.coe_toHomUnits, hP]

variable {A H : Type*} [CommRing A] [Ring H] [Algebra A H] (v : A)
  (T : P.ExtendedAffineWeylGroup → Hˣ)

/-- `K₀ ∈ K` given the Hecke relation `(Σ T_w)² = P Σ T_w`.
Catalogue: rt-con-q-analog-hecke-algebra-elements-k-j-subrings-k-j. -/
theorem qDoubleCosetSum_zero_mem
    (hε : (∑ᶠ w : P.weylGroup, (T (.inr w) : H)) * (∑ᶠ w : P.weylGroup, (T (.inr w) : H)) =
      (∑ᶠ w : P.weylGroup, v ^ (2 * (b.inversionSet w).ncard)) •
        ∑ᶠ w : P.weylGroup, (T (.inr w) : H)) :
    P.qDoubleCosetSum T 0 ∈ b.qSymmetricSubmodule v T := by
  simp only [RootPairing.Base.qSymmetricSubmodule, Submodule.mem_inf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero, qDoubleCosetSum_zero]
  exact ⟨hε, hε⟩

/-- `J` is a right `K`-module.
Catalogue: rt-con-q-analog-hecke-algebra-elements-k-j-subrings-k-j. -/
theorem mul_mem_qAlternatingSubmodule {y k : H} (hy : y ∈ b.qAlternatingSubmodule v T)
    (hk : k ∈ b.qSymmetricSubmodule v T) : y * k ∈ b.qAlternatingSubmodule v T := by
  simp only [RootPairing.Base.qAlternatingSubmodule, RootPairing.Base.qSymmetricSubmodule,
    Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hy hk ⊢
  exact ⟨by rw [← mul_assoc, hy.1, smul_mul_assoc], by rw [mul_assoc, hk.2, mul_smul_comm]⟩

/-- `J₀ = 0` (`0` is not regular) when there is a simple root.
Catalogue: rt-con-q-analog-hecke-algebra-elements-k-j-subrings-k-j. -/
theorem qAlternatingElement_zero (hb : b.support.Nonempty) : b.qAlternatingElement v T 0 = 0 := by
  rw [RootPairing.Base.qAlternatingElement, dif_neg]
  rintro ⟨w, hw⟩
  obtain ⟨i, hi⟩ := hb
  have := hw i hi
  simp at this

/-- `J_λ ∈ J` given the Hecke relations `ε'² = P ε'` and `ε² = P ε`.
Catalogue: rt-con-q-analog-hecke-algebra-elements-k-j-subrings-k-j. -/
theorem qAlternatingElement_mem (l : M)
    (hε' : (∑ᶠ w : P.weylGroup, (-v ^ 2) ^ (b.inversionSet w).ncard • (((T (.inr w))⁻¹ : Hˣ) : H)) *
        (∑ᶠ w : P.weylGroup, (-v ^ 2) ^ (b.inversionSet w).ncard • (((T (.inr w))⁻¹ : Hˣ) : H)) =
      (∑ᶠ w : P.weylGroup, v ^ (2 * (b.inversionSet w).ncard)) •
        ∑ᶠ w : P.weylGroup, (-v ^ 2) ^ (b.inversionSet w).ncard • (((T (.inr w))⁻¹ : Hˣ) : H))
    (hε : (∑ᶠ w : P.weylGroup, (T (.inr w) : H)) * (∑ᶠ w : P.weylGroup, (T (.inr w) : H)) =
      (∑ᶠ w : P.weylGroup, v ^ (2 * (b.inversionSet w).ncard)) •
        ∑ᶠ w : P.weylGroup, (T (.inr w) : H)) :
    b.qAlternatingElement v T l ∈ b.qAlternatingSubmodule v T := by
  rw [RootPairing.Base.qAlternatingElement]
  split_ifs with h
  · refine Submodule.smul_mem _ _ ?_
    simp only [RootPairing.Base.qAlternatingSubmodule, Submodule.mem_inf, LinearMap.mem_ker,
      LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    exact ⟨by rw [← mul_assoc, ← mul_assoc, hε', smul_mul_assoc, smul_mul_assoc],
      by rw [mul_assoc, hε, mul_smul_comm]⟩
  · exact Submodule.zero_mem _

end Lusztig

end MacdonaldSanity
