import Canon.Algebra.Lie.Restricted
import Canon.RingTheory.HopfAlgebra.Structure
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.FieldTheory.Finite.Basic

open TensorProduct Polynomial HopfAlgebra

namespace HopfAlgebraStructureSanity

/-- A nonzero element `y` with `y^p = 0` (e.g. a nonzero primitive `x` with `x^p = 0`) has
height exactly `1`.
Catalogue: ht-def-height-of-an-element-hopf-algebra. -/
theorem height_eq_one {A : Type*} [MonoidWithZero A] (p : ℕ) {y : A} (hy : y ≠ 0)
    (hp : y ^ p = 0) : height p y = 1 := by
  unfold height
  apply le_antisymm
  · exact (iInf₂_le 1 (by rwa [pow_one])).trans_eq Nat.cast_one
  · refine le_iInf₂ fun t ht => ?_
    rcases t with _ | t
    · rw [pow_zero, pow_one] at ht
      exact absurd ht hy
    · exact_mod_cast Nat.le_add_left 1 t

/-- Degenerate case: the zero element has height `0` (`0^{p^0} = 0`).
Catalogue: ht-def-height-of-an-element-hopf-algebra. -/
theorem height_zero {A : Type*} [MonoidWithZero A] (p : ℕ) : height p (0 : A) = 0 := by
  unfold height
  exact le_antisymm ((iInf₂_le 0 (by rw [pow_zero, pow_one])).trans_eq Nat.cast_zero) zero_le

/-- Non-instance of finite height: the unit of a nonzero ring is not nilpotent, so its height
is `⊤`.
Catalogue: ht-def-height-of-an-element-hopf-algebra. -/
theorem height_one {A : Type*} [MonoidWithZero A] [Nontrivial A] (p : ℕ) :
    height p (1 : A) = ⊤ := by
  unfold height
  exact le_antisymm le_top (le_iInf₂ fun t ht => absurd ((one_pow _).symm.trans ht) one_ne_zero)

/-- Agreement: the height of `y` is its height in the restricted Lie algebra underlying `A`, with
restriction `z ↦ z^p` (May–Ponto, p. 475), since `(z ↦ z^p)^[t] y = y^{p^t}`.
Catalogue: ht-def-height-of-an-element-hopf-algebra. -/
theorem height_eq_restrictedLieAlgebra_height {A : Type*} [MonoidWithZero A] (p : ℕ) (y : A) :
    height p y = RestrictedLieAlgebra.height (fun z => z ^ p) y := by
  simp only [height, RestrictedLieAlgebra.height, pow_iterate]

section Xi

variable (p : ℕ) [Fact p.Prime]

/-- The degree grading of `𝔽_p[X]`, `X` in degree `1`. -/
noncomputable def degGrading (n : ℕ) : Submodule (ZMod p) (ZMod p)[X] :=
  Submodule.span (ZMod p) {X ^ n}

/-- `X^p ∈ ξ(𝔽_p[X])`.
Catalogue: ht-con-the-pth-power-subalgebra-xi-a-of-a-commutative-associative-q. -/
theorem X_pow_mem_pthPowerSubalgebra :
    (X ^ p : (ZMod p)[X]) ∈ pthPowerSubalgebra (degGrading p) p :=
  Algebra.subset_adjoin ⟨1, one_pos, X, by
    rw [degGrading, pow_one]; exact Submodule.mem_span_singleton_self X, rfl⟩

/-- Non-instance: `X ∉ ξ(𝔽_p[X])`; `ξ(𝔽_p[X]) = 𝔽_p[X^p]`, inside the image of `expand p`.
Catalogue: ht-con-the-pth-power-subalgebra-xi-a-of-a-commutative-associative-q. -/
theorem X_not_mem_pthPowerSubalgebra :
    (X : (ZMod p)[X]) ∉ pthPowerSubalgebra (degGrading p) p := by
  intro h
  have hle : pthPowerSubalgebra (degGrading p) p ≤ (expand (ZMod p) p).range := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨n, -, x, -, rfl⟩
    exact (AlgHom.mem_range _).2 ⟨x, ZMod.expand_card x⟩
  obtain ⟨g, hg⟩ := (AlgHom.mem_range _).1 (hle h)
  have hp : p.Prime := Fact.out
  have h1 := congrArg (coeff · 1) hg
  simp only [coeff_expand hp.pos, Nat.dvd_one, hp.ne_one, ↓reduceIte, coeff_X_one,
    zero_ne_one] at h1

end Xi

/-- Degenerate case: for `A` concentrated in degree `0` and `p > 0`, `ξA = R·1`.
Catalogue: ht-con-the-pth-power-subalgebra-xi-a-of-a-commutative-associative-q. -/
theorem pthPowerSubalgebra_eq_bot {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) {p : ℕ} (hp : 0 < p) (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥) :
    pthPowerSubalgebra 𝒜 p = ⊥ := by
  refine eq_bot_iff.2 (Algebra.adjoin_le ?_)
  rintro _ ⟨n, hn, x, hx, rfl⟩
  rw [h𝒜 n hn, Submodule.mem_bot] at hx
  rw [hx, zero_pow hp.ne']
  exact zero_mem _

section Restricted

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [GradedAlgebra 𝒜]

/-- `R(A; σ)` is closed under the restriction: `σ(q)^p ∈ R(A; σ)` when `σ(q)` has even degree.
Catalogue: ht-con-the-abelian-restricted-lie-subalgebra-r-a-sigma-generated-by. -/
theorem pow_mem_splittingRestrictedLieSubalgebra (H : GradedQuasiHopfAlgebra 𝒜) (p : ℕ)
    (σ : (LinearMap.ker H.counit.toLinearMap ⧸ (LinearMap.ker H.counit.toLinearMap *
      LinearMap.ker H.counit.toLinearMap).comap (LinearMap.ker H.counit.toLinearMap).subtype)
      →ₗ[R] LinearMap.ker H.counit.toLinearMap) (q) {n : ℕ}
    (hn : Even n) (hq : (σ q : A) ∈ 𝒜 n) :
    (σ q : A) ^ p ∈ splittingRestrictedLieSubalgebra H p σ :=
  Submodule.mem_sInf.2 fun _ hL => hL.2.2 n (Or.inr hn) _ hq (hL.1 ⟨q, rfl⟩)

/-- In characteristic `2` the restriction applies in every degree: `σ(q)^2 ∈ R(A; σ)`.
Catalogue: ht-con-the-abelian-restricted-lie-subalgebra-r-a-sigma-generated-by. -/
theorem sq_mem_splittingRestrictedLieSubalgebra (H : GradedQuasiHopfAlgebra 𝒜)
    (σ : (LinearMap.ker H.counit.toLinearMap ⧸ (LinearMap.ker H.counit.toLinearMap *
      LinearMap.ker H.counit.toLinearMap).comap (LinearMap.ker H.counit.toLinearMap).subtype)
      →ₗ[R] LinearMap.ker H.counit.toLinearMap) (q) {n : ℕ}
    (hq : (σ q : A) ∈ 𝒜 n) : (σ q : A) ^ 2 ∈ splittingRestrictedLieSubalgebra H 2 σ :=
  Submodule.mem_sInf.2 fun _ hL => hL.2.2 n (Or.inl rfl) _ hq (hL.1 ⟨q, rfl⟩)

omit [GradedAlgebra 𝒜] in
/-- Degenerate case: for `p > 0` the restricted Lie subalgebra generated by `∅` is `0` (a Lie
closure contains no `1`).
Catalogue: ht-con-the-abelian-restricted-lie-subalgebra-r-a-sigma-generated-by. -/
theorem restrictedLieClosure_empty {p : ℕ} (hp : 0 < p) :
    restrictedLieClosure 𝒜 p (∅ : Set A) = ⊥ := by
  refine eq_bot_iff.2 (sInf_le ⟨Set.empty_subset _, ?_, ?_⟩)
  · intro m n x _ y _ hx hy
    rw [Submodule.mem_bot] at hx hy ⊢
    rw [hx, hy, zero_mul, smul_zero, sub_zero]
  · intro n _ x _ hx
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx, zero_pow hp.ne']

/-- The grading of `𝔽_3[X]` with `X` in degree `2` (graded commutative). -/
noncomputable def evenGrading (n : ℕ) : Submodule (ZMod 3) (ZMod 3)[X] :=
  if n % 2 = 0 then Submodule.span (ZMod 3) {X ^ (n / 2)} else ⊥

/-- The polynomials supported on the powers `3^k`. -/
def powThreeSupported : Submodule (ZMod 3) (ZMod 3)[X] where
  carrier := {f | ∀ m, f.coeff m ≠ 0 → ∃ k, m = 3 ^ k}
  add_mem' {f g} hf hg m hm := by
    by_cases h : f.coeff m = 0
    · exact hg m (by rwa [coeff_add, h, zero_add] at hm)
    · exact hf m h
  zero_mem' m hm := absurd (coeff_zero m) hm
  smul_mem' c f hf m hm := hf m fun h => hm (by rw [coeff_smul, h, smul_zero])

/-- Non-instance: on `𝔽_3[X]`, `X` in degree `2`, the restricted Lie subalgebra generated by `X`
is spanned by the `X^{3^k}`, so it does not contain `X²`.
Catalogue: ht-con-the-abelian-restricted-lie-subalgebra-r-a-sigma-generated-by. -/
theorem sq_X_not_mem_restrictedLieClosure :
    (X ^ 2 : (ZMod 3)[X]) ∉ restrictedLieClosure evenGrading 3 {X} := by
  intro h
  have hle : restrictedLieClosure evenGrading 3 {(X : (ZMod 3)[X])} ≤ powThreeSupported := by
    refine sInf_le ⟨?_, ?_, ?_⟩
    · rintro _ rfl m hm
      rw [coeff_X] at hm
      split_ifs at hm with h1
      · exact ⟨0, by rw [pow_zero]; exact h1.symm⟩
      · exact absurd rfl hm
    · intro m n x hx y _ _ _
      have : x * y - ((-1 : ZMod 3) ^ (m * n)) • (y * x) = 0 := by
        unfold evenGrading at hx
        split_ifs at hx with hm
        · rw [Even.neg_one_pow (Nat.even_mul.2 (Or.inl (Nat.even_iff.2 hm))), one_smul,
            mul_comm, sub_self]
        · rw [(Submodule.mem_bot _).1 hx, zero_mul, mul_zero, smul_zero, sub_zero]
      rw [this]
      exact zero_mem _
    · intro n _ x hx hxL m hm
      unfold evenGrading at hx
      split_ifs at hx with hn
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
        rw [smul_pow, ← pow_mul, coeff_smul, coeff_X_pow] at hm
        split_ifs at hm with hmj
        · obtain ⟨k, hk⟩ := hxL (n / 2) (by
            rw [coeff_smul, coeff_X_pow, if_pos rfl, smul_eq_mul, mul_one]
            intro hc
            apply hm
            rw [hc, zero_pow (by norm_num), zero_smul])
          exact ⟨k + 1, by rw [hmj, hk, pow_succ]⟩
        · exact absurd (smul_zero _) hm
      · rw [(Submodule.mem_bot _).1 hx] at hm
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, coeff_zero,
          not_true_eq_false] at hm
  obtain ⟨k, hk⟩ := hle h 2 (by rw [coeff_X_pow, if_pos rfl]; exact one_ne_zero)
  rcases k with _ | k
  · norm_num at hk
  · have : 3 ∣ 2 := hk ▸ dvd_pow_self 3 k.succ_ne_zero
    omega

/-- On `𝔽_3[X]`, `X` in degree `2`, the restriction applied twice: `X⁹ = (X³)³` lies in the
restricted Lie subalgebra generated by `X`, since `X³` has degree `6`.
Catalogue: ht-con-the-abelian-restricted-lie-subalgebra-r-a-sigma-generated-by. -/
theorem X_pow_nine_mem_restrictedLieClosure :
    (X ^ 9 : (ZMod 3)[X]) ∈ restrictedLieClosure evenGrading 3 {X} := by
  refine Submodule.mem_sInf.2 fun L hLS => ?_
  obtain ⟨hS, -, hL⟩ := hLS
  have h1 : (X : (ZMod 3)[X]) ∈ evenGrading 2 := by
    rw [evenGrading, if_pos rfl, Nat.div_self two_pos, pow_one]
    exact Submodule.mem_span_singleton_self X
  have h3 : (X ^ 3 : (ZMod 3)[X]) ∈ evenGrading 6 := by
    rw [evenGrading, if_pos rfl]
    exact Submodule.mem_span_singleton_self _
  have hX3 := hL 2 (Or.inr even_two) X h1 (hS rfl)
  have h9 := hL 6 (Or.inr (by decide)) _ h3 hX3
  rwa [← pow_mul] at h9

end Restricted

section Dual

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- A primitive element of positive degree (`Δx = x ⊗ 1 + 1 ⊗ x`, `εx = 0`) is annihilated by
every `f^p`, `p ≥ 2`: it lies in the annihilator of `ξ(A*)`.
Catalogue: ht-con-the-dual-frobenius-quotient-hopf-algebra-lambda-a. -/
theorem primitive_mem_frobeniusDualKernel (Δ : A →ₗ[R] A ⊗[R] A) (ε : A →ₗ[R] R)
    (𝒜 : ℕ → Submodule R A) (p : ℕ) (hp : 2 ≤ p) (one : A) (h1 : one ∈ 𝒜 0)
    (hΔ1 : Δ one = one ⊗ₜ[R] one) {x : A} (hx : Δ x = x ⊗ₜ[R] one + one ⊗ₜ[R] x)
    (hεx : ε x = 0) : x ∈ frobeniusDualKernel Δ ε 𝒜 p := by
  refine Submodule.mem_inf.2 ⟨hεx, ?_⟩
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  intro n hn f hf
  have hf1 : f one = 0 := hf 0 (by omega) one h1
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 + 1 := ⟨p - 2, by omega⟩
  simp only [dualPow, LinearMap.comp_apply, hx, hΔ1, map_add, TensorProduct.map_tmul,
    LinearMap.mul'_apply, hf1, mul_zero, zero_mul, add_zero, zero_add]

/-- Degenerate case: the unit (counit `1`) never lies in the annihilator, so `λ` of the trivial
Hopf algebra `R` is `R`, not `0`.
Catalogue: ht-con-the-dual-frobenius-quotient-hopf-algebra-lambda-a. -/
theorem not_mem_frobeniusDualKernel_of_counit (Δ : A →ₗ[R] A ⊗[R] A) (ε : A →ₗ[R] R)
    (𝒜 : ℕ → Submodule R A) (p : ℕ) {a : A} (ha : ε a ≠ 0) :
    a ∉ frobeniusDualKernel Δ ε 𝒜 p :=
  fun h => ha (Submodule.mem_inf.1 h).1

/-- The coproduct `Δ(X^n) = Σ_{i+j=n} X^i ⊗ X^j` on `R[X]`: the coalgebra of the divided power
algebra `Γ[x]` in the basis `X^n ↔ γ_n`. -/
noncomputable def dividedPowerComul (R : Type*) [CommRing R] : R[X] →ₗ[R] R[X] ⊗[R] R[X] :=
  (basisMonomials R).constr R fun n =>
    ∑ ij ∈ Finset.antidiagonal n, (X ^ ij.1 : R[X]) ⊗ₜ[R] (X ^ ij.2 : R[X])

/-- Non-instance: not everything of positive degree dies in `λA`. For the divided-power coproduct
on `𝔽_p[X]` (`X` in degree `1`, `ε = coeff 0`), `X^p` is outside the annihilator of `ξ(A*)`: the
form `f = coeff 1` vanishes off degree `1` and `f^p(X^p) = 1` (so `λ(Γ[x]) ∋ γ_p ≠ 0`).
Catalogue: ht-con-the-dual-frobenius-quotient-hopf-algebra-lambda-a. -/
theorem X_pow_not_mem_frobeniusDualKernel (p : ℕ) [Fact p.Prime] :
    (X ^ p : (ZMod p)[X]) ∉ frobeniusDualKernel (dividedPowerComul (ZMod p))
      (lcoeff (ZMod p) 0) (degGrading p) p := by
  have hpow : ∀ k n, dualPow (dividedPowerComul (ZMod p)) (lcoeff (ZMod p) 0)
      (lcoeff (ZMod p) 1) k (X ^ n) = if n = k then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro n
      simp only [dualPow, lcoeff_apply, coeff_X_pow]
      exact if_congr eq_comm rfl rfl
    | succ k ih =>
      intro n
      have hΔ : dividedPowerComul (ZMod p) (X ^ n) =
          ∑ ij ∈ Finset.antidiagonal n, (X ^ ij.1 : (ZMod p)[X]) ⊗ₜ[ZMod p] (X ^ ij.2) := by
        rw [dividedPowerComul, ← monomial_one_right_eq_X_pow,
          ← show basisMonomials (ZMod p) n = monomial n 1 by rw [coe_basisMonomials],
          Module.Basis.constr_basis]
      simp only [dualPow, LinearMap.comp_apply, hΔ, map_sum, TensorProduct.map_tmul,
        LinearMap.mul'_apply, ih, lcoeff_apply, coeff_X_pow]
      split_ifs with hn
      · rw [Finset.sum_eq_single (k, 1) (fun ij hij hne => ?_)
          (fun h => absurd (Finset.mem_antidiagonal.2 hn.symm) h), if_pos rfl, if_pos rfl, one_mul]
        rw [Finset.mem_antidiagonal] at hij
        by_cases hi : ij.1 = k
        · rw [if_pos hi, if_neg fun hj => hne (Prod.ext hi hj.symm), mul_zero]
        · rw [if_neg hi, zero_mul]
      · refine Finset.sum_eq_zero fun ij hij => ?_
        rw [Finset.mem_antidiagonal] at hij
        by_cases hi : ij.1 = k
        · rw [if_pos hi, if_neg fun hj => hn (by omega), mul_zero]
        · rw [if_neg hi, zero_mul]
  intro h
  have hf : ∀ m ≠ 1, ∀ a ∈ degGrading p m, lcoeff (ZMod p) 1 a = 0 := by
    intro m hm a ha
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    rw [map_smul, lcoeff_apply, coeff_X_pow, if_neg (Ne.symm hm), smul_zero]
  have h2 := Submodule.mem_iInf _ |>.1 (Submodule.mem_inf.1 h).2 1
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at h2
  have := h2 one_pos _ hf
  rw [hpow, if_pos rfl] at this
  exact one_ne_zero this

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [GradedAlgebra 𝒜]

/-- In `λA` every primitive element of positive degree dies.
Catalogue: ht-con-the-dual-frobenius-quotient-hopf-algebra-lambda-a. -/
theorem mk_primitive_eq_zero (H : GradedQuasiHopfAlgebra 𝒜) (p : ℕ) (hp : 2 ≤ p) {x : A}
    (hx : GradedQuasiHopfAlgebra.linearComul 𝒜 H.comul x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x)
    (hεx : H.counit x = 0) : Ideal.Quotient.mk (frobeniusDualIdeal H p).asIdeal x = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
  refine TwoSidedIdeal.subset_span (primitive_mem_frobeniusDualKernel _ _ 𝒜 p hp 1
    SetLike.GradedOne.one_mem ?_ hx hεx)
  show (GradedTensorProduct.of R 𝒜 𝒜).symm (H.comul 1) = 1 ⊗ₜ 1
  rw [map_one, GradedTensorProduct.of_symm_one, Algebra.TensorProduct.one_def]

end Dual

end HopfAlgebraStructureSanity
