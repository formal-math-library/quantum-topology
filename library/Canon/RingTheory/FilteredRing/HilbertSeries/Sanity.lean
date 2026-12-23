import Canon.RingTheory.FilteredRing.HilbertSeries
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown

open Polynomial GradedModule

noncomputable section

namespace HilbertSeriesSanity

/-- `λ = dim_ℚ`, additive on finite-dimensional `ℚ`-vector spaces (`ℕ`-valued; it enters the
`ℤ`-valued definitions through the coercion). -/
def finrankFn : Module.AdditiveFunction.{0, 0} ℚ where
  toFun N := Module.finrank ℚ N
  map_exact f g hf hg hfg := by
    rw [← LinearMap.finrank_range_add_finrank_ker g, LinearMap.range_eq_top.2 hg, finrank_top,
      LinearMap.exact_iff.1 hfg, LinearMap.finrank_range_of_inj hf, add_comm]

/-- `λ = -dim_ℚ`: a `ℤ`-valued additive function taking negative values. -/
def negFinrankFn : Module.IntAdditiveFunction.{0, 0} ℚ where
  toFun N _ _ := -(Module.finrank ℚ N : ℤ)
  map_exact {N₁ N₂ N₃} _ _ _ _ _ _ _ f g hf hg hfg := by
    have h : Module.finrank ℚ N₂ = Module.finrank ℚ N₁ + Module.finrank ℚ N₃ :=
      finrankFn.map_exact f g hf hg hfg
    show -(Module.finrank ℚ N₂ : ℤ) = -(Module.finrank ℚ N₁ : ℤ) + -(Module.finrank ℚ N₃ : ℤ)
    omega

/-- `λ = dim_ℚ` as a `ℤ`-valued additive function on `ℚ`-vector spaces: the source's own example
(`λ = dim_k`; Miličić, *Lectures on algebraic theory of D-modules*, p. 1). -/
def intFinrankFn : Module.IntAdditiveFunction.{0, 0} ℚ where
  toFun N _ _ := (Module.finrank ℚ N : ℤ)
  map_exact {N₁ N₂ N₃} _ _ _ _ _ _ _ f g hf hg hfg := by
    have h : Module.finrank ℚ N₂ = Module.finrank ℚ N₁ + Module.finrank ℚ N₃ :=
      finrankFn.map_exact f g hf hg hfg
    show (Module.finrank ℚ N₂ : ℤ) = (Module.finrank ℚ N₁ : ℤ) + (Module.finrank ℚ N₃ : ℤ)
    omega

/-- `ℚ[X]` graded by degree: `Mⁿ = ℚ Xⁿ` (`n ≥ 0`), `0` (`n < 0`). -/
def polyGrading (n : ℤ) : Submodule ℚ ℚ[X] := if n < 0 then ⊥ else ℚ ∙ (X ^ n.toNat : ℚ[X])

theorem polyGrading_bot : ∃ n₀ : ℤ, ∀ n < n₀, polyGrading n = ⊥ := ⟨0, fun _ hn => if_pos hn⟩

/-- `ℚ[X²]` graded by degree (generator of degree `2`): `Mⁿ = ℚ Xⁿ` for `n ≥ 0` even, else `0`. -/
def evenGrading (n : ℤ) : Submodule ℚ ℚ[X] :=
  if 0 ≤ n ∧ Even n then ℚ ∙ (X ^ n.toNat : ℚ[X]) else ⊥

theorem evenGrading_bot : ∃ n₀ : ℤ, ∀ n < n₀, evenGrading n = ⊥ :=
  ⟨0, fun _ hn => if_neg fun h => absurd h.1 (not_le.2 hn)⟩

/-- Pieces of dimension `n + 1` (`n ≥ 0`), those of `ℚ[X, Y]` graded by total degree. -/
def degreeGrading (n : ℤ) : Submodule ℚ ℚ[X] := if n < 0 then ⊥ else degreeLT ℚ (n.toNat + 1)

/-- `∑_{n ≥ 0, n even} tⁿ = 1 / (1 - t²)`. -/
def evenSeries : PowerSeries ℤ := PowerSeries.mk fun n => if Even n then 1 else 0

/-- The ideal `(X) ⊆ ℚ[X]`. -/
def IX : Ideal ℚ[X] := Ideal.span {X}

theorem mem_IX_pow {r : ℕ} {a : ℚ[X]} : a ∈ IX ^ r • (⊤ : Submodule ℚ[X] ℚ[X]) ↔ X ^ r ∣ a := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, IX, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem X_mem_IX : (X : ℚ[X]) ∈ IX ^ 1 • (⊤ : Submodule ℚ[X] ℚ[X]) := mem_IX_pow.2 ⟨1, by ring⟩

theorem finrank_span_X_pow (m : ℕ) : Module.finrank ℚ (ℚ ∙ (X ^ m : ℚ[X])) = 1 :=
  finrank_span_singleton (pow_ne_zero _ X_ne_zero)

theorem hilbertPolynomial_eq_of_eventually {R₀ M : Type} [Ring R₀] [AddCommGroup M]
    [Module R₀ M] {ℓ : Module.IntAdditiveFunction.{0, 0} R₀} {𝓜 : ℤ → Submodule R₀ M} (P : ℚ[X])
    (hP : ∀ᶠ n in Filter.atTop, (ℓ.toFun (𝓜 n) : ℚ) = P.eval (n : ℚ)) :
    hilbertPolynomial ℓ 𝓜 = P := by
  have hex : ∃ Q : ℚ[X], ∀ᶠ n in Filter.atTop, (ℓ.toFun (𝓜 n) : ℚ) = Q.eval (n : ℚ) := ⟨P, hP⟩
  unfold hilbertPolynomial
  rw [dif_pos hex]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hex.choose_spec.and hP)
  refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ => ?_)
  obtain ⟨k, hk⟩ := exists_int_gt b
  have hn := hN (max N k) (le_max_left _ _)
  have hle := hb (show ((max N k : ℤ) : ℚ) ∈ _ from hn.1.symm.trans hn.2)
  have h1 : ((k : ℤ) : ℚ) ≤ ((max N k : ℤ) : ℚ) := by exact_mod_cast le_max_right _ _
  linarith

theorem coeff_mul_mk_one (g : ℤ[X]) {n : ℕ} (hn : g.natDegree < n + 1) :
    PowerSeries.coeff n ((g : PowerSeries ℤ) * PowerSeries.mk 1) = g.eval 1 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    eval_eq_sum_range' hn]
  simp only [Nat.succ_eq_add_one, coeff_coe, PowerSeries.coeff_mk, Pi.one_apply, mul_one, one_pow]

theorem eventually_zero_of_finite {φ : PowerSeries ℤ}
    (h : (HahnSeries.ofPowerSeries ℤ ℤ φ).support.Finite) :
    ∃ N : ℕ, ∀ n ≥ N, PowerSeries.coeff n φ = 0 := by
  obtain ⟨B, hB⟩ := h.bddAbove
  refine ⟨B.toNat + 1, fun n hn => ?_⟩
  by_contra hne
  have hmem : ((n : ℕ) : ℤ) ∈ (HahnSeries.ofPowerSeries ℤ ℤ φ).support := by
    rw [HahnSeries.mem_support, HahnSeries.ofPowerSeries_apply_coeff]; exact hne
  have := hB hmem
  omega

theorem eval_one_eq_zero {g : ℤ[X]} {N : ℕ}
    (h : ∀ n ≥ N, PowerSeries.coeff n ((g : PowerSeries ℤ) * PowerSeries.mk 1) = 0) :
    g.eval 1 = 0 := by
  rw [← coeff_mul_mk_one g (n := N + g.natDegree) (by omega)]; exact h _ (by omega)

theorem one_add_X_mul_evenSeries : (1 + PowerSeries.X) * evenSeries = PowerSeries.mk 1 := by
  ext n
  rcases n with _ | n
  · rw [add_mul, one_mul, map_add, PowerSeries.coeff_zero_X_mul, add_zero, evenSeries,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    simp only [Even.zero, ↓reduceIte, Pi.one_apply]
  · rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, evenSeries, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    by_cases h : Even n <;> simp only [Nat.even_add_one, h, not_true_eq_false, not_false_eq_true,
      ↓reduceIte, zero_add, add_zero, Pi.one_apply]

/-- Non-degeneracy: in `Gr ℚ[X]` for `I = (X)`, the class of `X` in `Gr¹ = (X)/(X²)` is nonzero.
Catalogue: rt-con-associated-graded-module. -/
theorem gradedPiece_X_ne_zero :
    (Submodule.Quotient.mk ⟨X, X_mem_IX⟩ : Ideal.gradedPiece IX ℚ[X] 1) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  change ¬ ((X : ℚ[X]) ∈ IX ^ (1 + 1) • (⊤ : Submodule ℚ[X] ℚ[X]))
  rw [mem_IX_pow, X_pow_dvd_iff]
  intro h
  simpa only [coeff_X_one, one_ne_zero] using h 1 (by norm_num)

/-- Characterisation: `Gr¹ = I/I²`, so the class of `X² ∈ I²` in `Gr¹ ℚ[X]` (`I = (X)`) is zero.
Catalogue: rt-con-associated-graded-module. -/
theorem gradedPiece_X_sq_eq_zero :
    (Submodule.Quotient.mk ⟨X ^ 2, mem_IX_pow.2 ⟨X, by ring⟩⟩ : Ideal.gradedPiece IX ℚ[X] 1) =
      0 := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  change (X ^ 2 : ℚ[X]) ∈ IX ^ (1 + 1) • (⊤ : Submodule ℚ[X] ℚ[X])
  exact mem_IX_pow.2 ⟨1, by ring⟩

/-- Characterisation: the `Gr A`-action is multiplication of representatives and is nonzero:
`σ₁(X) · σ₁(X) = σ₂(X²) ≠ 0` in `Gr² ℚ[X] = (X²)/(X³)`.
Catalogue: rt-con-associated-graded-module. -/
theorem gradedSMul_X_X_ne_zero :
    Ideal.gradedSMul IX ℚ[X] 1 1 (Submodule.Quotient.mk ⟨X, X_mem_IX⟩)
      (Submodule.Quotient.mk ⟨X, X_mem_IX⟩) ≠ 0 := by
  rw [show Ideal.gradedSMul IX ℚ[X] 1 1 (Submodule.Quotient.mk ⟨X, X_mem_IX⟩)
      (Submodule.Quotient.mk ⟨X, X_mem_IX⟩) = Submodule.Quotient.mk
        ⟨(X : ℚ[X]) • (X : ℚ[X]), mem_IX_pow.2 ⟨1, by rw [smul_eq_mul]; ring⟩⟩ from rfl,
    Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  change ¬ ((X : ℚ[X]) • (X : ℚ[X]) ∈ IX ^ (1 + 1 + 1) • (⊤ : Submodule ℚ[X] ℚ[X]))
  rw [mem_IX_pow, X_pow_dvd_iff]
  intro h
  simpa only [smul_eq_mul, ← pow_two, coeff_X_pow, ↓reduceIte, one_ne_zero] using
    h 2 (by norm_num)

/-- Characterisation: `Gr ℚ[X]` (`I = (X)`) is a module over the ring `Gr ℚ[X]`
(`DirectSum.Gmodule.module`), acting by multiplication of representatives: through `DirectSum.of`,
`σ₁(X) · σ₁(X) = σ₂(X²)`.
Catalogue: rt-con-associated-graded-module. -/
theorem gmodule_of_smul_of_X :
    letI := DirectSum.Gmodule.module (Ideal.gradedPiece IX ℚ[X] ·) (Ideal.gradedPiece IX ℚ[X] ·)
    (DirectSum.of (Ideal.gradedPiece IX ℚ[X] ·) 1 (Submodule.Quotient.mk ⟨X, X_mem_IX⟩) •
      DirectSum.of (Ideal.gradedPiece IX ℚ[X] ·) 1 (Submodule.Quotient.mk ⟨X, X_mem_IX⟩) :
        Ideal.AssociatedGradedModule IX ℚ[X]) =
      DirectSum.of (Ideal.gradedPiece IX ℚ[X] ·) 2
        (Submodule.Quotient.mk ⟨X ^ 2, mem_IX_pow.2 ⟨1, by ring⟩⟩) := by
  refine (DirectSum.Gmodule.of_smul_of (Ideal.gradedPiece IX ℚ[X] ·)
    (Ideal.gradedPiece IX ℚ[X] ·) _ _).trans (congrArg (DirectSum.of _ 2) ?_)
  exact congrArg Submodule.Quotient.mk (Subtype.ext (sq (X : ℚ[X])).symm)

/-- Degenerate (field): for `A = M = ℚ`, `m = 0`, `Gr M = Gr⁰ M = ℚ ≠ 0`.
Catalogue: rt-con-associated-graded-module. -/
theorem associatedGradedModule_field_nontrivial :
    Nontrivial (Ideal.AssociatedGradedModule (⊥ : Ideal ℚ) ℚ) := by
  have h1 : (1 : ℚ) ∈ (⊥ : Ideal ℚ) ^ 0 • (⊤ : Submodule ℚ ℚ) := by
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact Submodule.mem_top
  have hne : (Submodule.Quotient.mk ⟨1, h1⟩ : Ideal.gradedPiece (⊥ : Ideal ℚ) ℚ 0) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    change ¬ ((1 : ℚ) ∈ (⊥ : Ideal ℚ) ^ (0 + 1) • (⊤ : Submodule ℚ ℚ))
    rw [zero_add, pow_one, Submodule.bot_smul, Submodule.mem_bot]
    exact one_ne_zero
  exact nontrivial_of_ne (DirectSum.of (fun p => Ideal.gradedPiece (⊥ : Ideal ℚ) ℚ p) 0
    (Submodule.Quotient.mk ⟨1, h1⟩)) 0 ((map_ne_zero_iff _ (DirectSum.of_injective 0)).2 hne)

/-- `1 + v` (`v ∈ V`) is invertible in `A = S(V)_{(V)}` (it does not vanish at `0`).
Catalogue: rt-def-local-ring-augmentation-ideal-s. -/
theorem isUnit_one_add_ι {k V : Type} [Field k] [AddCommGroup V] [Module k V] (v : V) :
    IsUnit (algebraMap (SymmetricAlgebra k V) (SymmetricAlgebra.LocalizationAtAugmentation k V)
      (1 + SymmetricAlgebra.ι k V v)) :=
  IsLocalization.map_units (SymmetricAlgebra.LocalizationAtAugmentation k V)
    (⟨1 + SymmetricAlgebra.ι k V v, by
      rw [Ideal.mem_primeCompl_iff, RingHom.mem_ker, map_add, map_one,
        SymmetricAlgebra.algebraMapInv_ι, add_zero]
      exact one_ne_zero⟩ :
      (RingHom.ker (SymmetricAlgebra.algebraMapInv : SymmetricAlgebra k V →ₐ[k] k)).primeCompl)

/-- Characterisation: the generators `v ∈ V` (the `H_α`) lie in the maximal ideal of `A`: they are
not invertible in `A`. Catalogue: rt-def-local-ring-augmentation-ideal-s. -/
theorem not_isUnit_ι {k V : Type} [Field k] [AddCommGroup V] [Module k V] (v : V) :
    ¬ IsUnit (algebraMap (SymmetricAlgebra k V) (SymmetricAlgebra.LocalizationAtAugmentation k V)
      (SymmetricAlgebra.ι k V v)) := by
  rw [IsLocalization.AtPrime.isUnit_to_map_iff _
    (RingHom.ker (SymmetricAlgebra.algebraMapInv : SymmetricAlgebra k V →ₐ[k] k)),
    Ideal.mem_primeCompl_iff, not_not, RingHom.mem_ker]
  exact SymmetricAlgebra.algebraMapInv_ι v

/-- Characterisation: Mathlib's `vanishingIdeal k {x}`, which `m_x` aliases, is the kernel of
evaluation at `x`. Catalogue: rt-con-localization-ring-prime-ideal. -/
theorem pointIdeal_eq_ker_eval {σ k : Type} [Field k] (x : σ → k) :
    MvPolynomial.pointIdeal x = RingHom.ker (MvPolynomial.eval x) := by
  ext p
  rw [MvPolynomial.pointIdeal, MvPolynomial.mem_vanishingIdeal_singleton_iff, RingHom.mem_ker,
    MvPolynomial.aeval_eq_eval]

/-- Characterisation: `X_i - x_i ∈ m_x` (the coordinate functions centred at `x` vanish at `x`).
Catalogue: rt-con-localization-ring-prime-ideal. -/
theorem X_sub_C_mem_pointIdeal {σ k : Type} [Field k] (x : σ → k) (i : σ) :
    MvPolynomial.X i - MvPolynomial.C (x i) ∈ MvPolynomial.pointIdeal x := by
  rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, MvPolynomial.aeval_eq_eval, map_sub,
    MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self]

/-- `A_x` consists of functions regular at `x`: `X_i - x_i - 1` (nonzero at `x`) is a unit.
Catalogue: rt-con-localization-ring-prime-ideal. -/
theorem isUnit_X_sub_C_add_one {σ k : Type} [Field k] (x : σ → k) (i : σ) :
    IsUnit (algebraMap (MvPolynomial σ k) (MvPolynomial.LocalizationAtPoint x)
      (MvPolynomial.X i - MvPolynomial.C (x i + 1))) :=
  IsLocalization.map_units (MvPolynomial.LocalizationAtPoint x)
    (⟨MvPolynomial.X i - MvPolynomial.C (x i + 1), by
      rw [Ideal.mem_primeCompl_iff, MvPolynomial.mem_vanishingIdeal_singleton_iff,
        MvPolynomial.aeval_eq_eval, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
        sub_add_cancel_left, neg_eq_zero]
      exact one_ne_zero⟩ : (MvPolynomial.pointIdeal x).primeCompl)

/-- Non-instance: `X_i - x_i` vanishes at `x`, so it lies in `n_x` and is not a unit of `A_x` (`A_x`
is not the function field). Catalogue: rt-con-localization-ring-prime-ideal. -/
theorem not_isUnit_X_sub_C {σ k : Type} [Field k] (x : σ → k) (i : σ) :
    ¬ IsUnit (algebraMap (MvPolynomial σ k) (MvPolynomial.LocalizationAtPoint x)
      (MvPolynomial.X i - MvPolynomial.C (x i))) := by
  rw [IsLocalization.AtPrime.isUnit_to_map_iff _ (MvPolynomial.pointIdeal x),
    Ideal.mem_primeCompl_iff, not_not]
  exact X_sub_C_mem_pointIdeal x i

/-- Degenerate: every `ℤ`-valued additive function vanishes on the zero module (additivity on
`0 → 0 → 0 → 0 → 0`). Catalogue: rt-def-additive-function-finitely-generated-a0-modules. -/
theorem intAdditiveFunction_toFun_bot {R₀ M : Type} [Ring R₀] [AddCommGroup M] [Module R₀ M]
    (ℓ : Module.IntAdditiveFunction.{0, 0} R₀) : ℓ.toFun (⊥ : Submodule R₀ M) = 0 := by
  have := ℓ.map_exact (LinearMap.id : (⊥ : Submodule R₀ M) →ₗ[R₀] _)
    (0 : (⊥ : Submodule R₀ M) →ₗ[R₀] (⊥ : Submodule R₀ M)) Function.injective_id
    (fun _ => ⟨0, Subsingleton.elim _ _⟩) (fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩)
  omega

/-- The coercion of `λ = dim_ℚ` gives `dim_ℚ (ℚ Xᵐ) = 1` in `ℤ`.
Catalogue: rt-def-additive-function-finitely-generated-a0-modules. -/
theorem coe_finrankFn_span_X_pow (m : ℕ) :
    (finrankFn : Module.IntAdditiveFunction.{0, 0} ℚ).toFun (ℚ ∙ (X ^ m : ℚ[X])) = 1 := by
  show ((Module.finrank ℚ (ℚ ∙ (X ^ m : ℚ[X])) : ℕ) : ℤ) = 1
  rw [finrank_span_X_pow, Nat.cast_one]

/-- Non-instance: `λ = -dim_ℚ` is a `ℤ`-valued additive function that is not the coercion of any
nonnegative (`ℕ`-valued) one. Catalogue: rt-def-additive-function-finitely-generated-a0-modules. -/
theorem negFinrankFn_ne_coe (ℓ : Module.AdditiveFunction.{0, 0} ℚ) :
    (ℓ : Module.IntAdditiveFunction.{0, 0} ℚ) ≠ negFinrankFn := fun h => by
  have h1 := congrArg (fun μ : Module.IntAdditiveFunction.{0, 0} ℚ => μ.toFun ℚ) h
  change ((ℓ.toFun ℚ : ℕ) : ℤ) = -(Module.finrank ℚ ℚ : ℤ) at h1
  rw [Module.finrank_self, Nat.cast_one] at h1
  omega

/-- `P(ℚ[X], t) = ∑_{n ≥ 0} tⁿ` for `ℚ[X]` graded by degree and `λ = dim_ℚ`.
Catalogue: rt-def-poincar-series. -/
theorem poincareSeries_polyGrading :
    poincareSeries finrankFn polyGrading polyGrading_bot =
      HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.mk 1) := by
  ext n
  rw [PowerSeries.coeff_coe]
  show ((Module.finrank ℚ (polyGrading n) : ℕ) : ℤ) = _
  by_cases h : n < 0
  · rw [polyGrading, if_pos h, if_pos h, finrank_bot, Nat.cast_zero]
  · rw [polyGrading, if_neg h, if_neg h, finrank_span_X_pow, PowerSeries.coeff_mk, Pi.one_apply,
      Nat.cast_one]

/-- `(1 - t) P(ℚ[X], t) = 1`, i.e. `P(ℚ[X], t) = 1 / (1 - t)`.
Catalogue: rt-def-poincar-series. -/
theorem one_sub_mul_poincareSeries_polyGrading :
    (1 - HahnSeries.single (1 : ℤ) (1 : ℤ)) * poincareSeries finrankFn polyGrading polyGrading_bot
      = 1 := by
  rw [poincareSeries_polyGrading, ← PowerSeries.coe_X, ← PowerSeries.coe_one,
    ← PowerSeries.coe_sub, ← PowerSeries.coe_mul, mul_comm, PowerSeries.mk_one_mul_one_sub_eq_one]

/-- Degenerate: the zero module has `P(0, t) = 0` (`λ(0) = 0` by additivity).
Catalogue: rt-def-poincar-series. -/
theorem poincareSeries_bot {R₀ M : Type} [Ring R₀] [AddCommGroup M] [Module R₀ M]
    (ℓ : Module.IntAdditiveFunction.{0, 0} R₀) :
    poincareSeries ℓ (fun _ => (⊥ : Submodule R₀ M)) ⟨0, fun _ _ => rfl⟩ = 0 := by
  ext n
  show ℓ.toFun (⊥ : Submodule R₀ M) = 0
  exact intAdditiveFunction_toFun_bot ℓ

/-- `P(ℚ[X²], t) = ∑_{n ≥ 0} t²ⁿ` (generator of degree `2`).
Catalogue: rt-def-poincar-series. -/
theorem poincareSeries_evenGrading :
    poincareSeries finrankFn evenGrading evenGrading_bot =
      HahnSeries.ofPowerSeries ℤ ℤ evenSeries := by
  ext n
  rw [PowerSeries.coeff_coe]
  show ((Module.finrank ℚ (evenGrading n) : ℕ) : ℤ) = _
  by_cases h : 0 ≤ n ∧ Even n
  · rw [evenGrading, if_pos h, finrank_span_X_pow, if_neg (not_lt.2 h.1), evenSeries,
      PowerSeries.coeff_mk, if_pos (Int.natAbs_even.2 h.2), Nat.cast_one]
  · rw [evenGrading, if_neg h, finrank_bot, Nat.cast_zero]
    split_ifs with h'
    · rfl
    · rw [evenSeries, PowerSeries.coeff_mk, if_neg fun he => h ⟨not_lt.1 h', Int.natAbs_even.1 he⟩]

/-- `d(ℚ[X]) = 1` (the number of variables): `P(ℚ[X], t) = 1/(1 - t)` has a simple pole at
`t = 1`. Catalogue: rt-def-order-pole-poincar-series-1. -/
theorem poincarePoleOrder_polyGrading :
    poincarePoleOrder finrankFn polyGrading polyGrading_bot = 1 := by
  unfold poincarePoleOrder LaurentSeries.poleOrderAtOne
  rw [poincareSeries_polyGrading]
  have h1 : 1 ∈ {d : ℕ | ∃ g : ℤ[X], g.eval 1 ≠ 0 ∧ (HahnSeries.ofPowerSeries ℤ ℤ
      ((g : PowerSeries ℤ) * (1 - PowerSeries.X) ^ d) *
        HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.mk 1)).support.Finite} := by
    refine ⟨1, by simp only [eval_one, ne_eq, one_ne_zero, not_false_eq_true], ?_⟩
    rw [← map_mul, Polynomial.coe_one, one_mul, pow_one, mul_comm,
      PowerSeries.mk_one_mul_one_sub_eq_one, map_one]
    exact (Set.finite_singleton (0 : ℤ)).subset fun n hn => by
      by_contra h0
      exact (HahnSeries.mem_support _ _).1 hn
        (by rw [HahnSeries.coeff_one, if_neg (show n ≠ 0 from h0)])
  refine le_antisymm (Nat.sInf_le h1) (le_csInf ⟨1, h1⟩ fun d ⟨g, hg, hfin⟩ =>
    Nat.one_le_iff_ne_zero.2 fun hd => ?_)
  subst hd
  rw [pow_zero, mul_one, ← map_mul] at hfin
  obtain ⟨N, hN⟩ := eventually_zero_of_finite hfin
  exact hg (eval_one_eq_zero hN)

/-- Test (a generator of degree `2`): `d(ℚ[X²]) = 1`; `P = 1/(1 - t²)` has a simple pole at `1`
although `(1 - t) P` is not a Laurent polynomial.
Catalogue: rt-def-order-pole-poincar-series-1. -/
theorem poincarePoleOrder_evenGrading :
    poincarePoleOrder finrankFn evenGrading evenGrading_bot = 1 := by
  unfold poincarePoleOrder LaurentSeries.poleOrderAtOne
  rw [poincareSeries_evenGrading]
  have h1 : 1 ∈ {d : ℕ | ∃ g : ℤ[X], g.eval 1 ≠ 0 ∧ (HahnSeries.ofPowerSeries ℤ ℤ
      ((g : PowerSeries ℤ) * (1 - PowerSeries.X) ^ d) *
        HahnSeries.ofPowerSeries ℤ ℤ evenSeries).support.Finite} := by
    refine ⟨1 + X, by norm_num, ?_⟩
    rw [← map_mul, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, pow_one,
      mul_comm (1 + PowerSeries.X), mul_assoc, one_add_X_mul_evenSeries, mul_comm,
      PowerSeries.mk_one_mul_one_sub_eq_one, map_one]
    exact (Set.finite_singleton (0 : ℤ)).subset fun n hn => by
      by_contra h0
      exact (HahnSeries.mem_support _ _).1 hn
        (by rw [HahnSeries.coeff_one, if_neg (show n ≠ 0 from h0)])
  refine le_antisymm (Nat.sInf_le h1) (le_csInf ⟨1, h1⟩ fun d ⟨g, hg, hfin⟩ =>
    Nat.one_le_iff_ne_zero.2 fun hd => ?_)
  subst hd
  rw [pow_zero, mul_one, ← map_mul] at hfin
  obtain ⟨N, hN⟩ := eventually_zero_of_finite hfin
  refine hg (eval_one_eq_zero (N := N + 1) fun n hn => ?_)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← one_add_X_mul_evenSeries, mul_left_comm, add_mul, one_mul, map_add,
    PowerSeries.coeff_succ_X_mul, hN _ (by omega), hN _ (by omega), add_zero]

/-- Degenerate: the zero series has no pole at `1`: `poleOrderAtOne 0 = 0`.
Catalogue: rt-def-order-pole-poincar-series-1. -/
theorem poleOrderAtOne_zero : LaurentSeries.poleOrderAtOne 0 = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl ⟨1, by simp only [eval_one, ne_eq, one_ne_zero, not_false_eq_true],
    by simp only [coe_one, pow_zero, mul_one, map_one, mul_zero, HahnSeries.support_zero,
      Set.finite_empty]⟩)

/-- Test (`s = 1`): the Hilbert polynomial of `ℚ[X]` (`λ = dim_ℚ`) is `1`: degree `s - 1 = 0`,
leading coefficient `1/0! = 1`. Catalogue: rt-def-hilbert-polynomial. -/
theorem hilbertPolynomial_polyGrading : hilbertPolynomial finrankFn polyGrading = 1 := by
  refine hilbertPolynomial_eq_of_eventually 1 (Filter.eventually_atTop.2 ⟨0, fun n hn => ?_⟩)
  show (((Module.finrank ℚ (polyGrading n) : ℕ) : ℤ) : ℚ) = _
  rw [polyGrading, if_neg (not_lt.2 hn), finrank_span_X_pow, eval_one, Int.cast_natCast,
    Nat.cast_one]

/-- Test (`s = 2`): pieces of dimension `n + 1` (those of `ℚ[X, Y]`) have Hilbert polynomial
`X + 1`: degree `s - 1 = 1`, leading coefficient `1/1! = 1`.
Catalogue: rt-def-hilbert-polynomial. -/
theorem hilbertPolynomial_degreeGrading : hilbertPolynomial finrankFn degreeGrading = X + 1 := by
  refine hilbertPolynomial_eq_of_eventually (X + 1)
    (Filter.eventually_atTop.2 ⟨0, fun n hn => ?_⟩)
  have hn' : ((n.toNat : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn
  show (((Module.finrank ℚ (degreeGrading n) : ℕ) : ℤ) : ℚ) = _
  rw [degreeGrading, if_neg (not_lt.2 hn), (degreeLTEquiv ℚ _).finrank_eq, Module.finrank_fin_fun,
    eval_add, eval_X, eval_one, Int.cast_natCast, Nat.cast_add, Nat.cast_one, hn']

/-- Test (`ℤ`-valued `λ = -dim_ℚ`): the Hilbert polynomial of `ℚ[X]` is `-1`, with negative
leading coefficient. Catalogue: rt-def-hilbert-polynomial. -/
theorem hilbertPolynomial_negFinrankFn_polyGrading :
    hilbertPolynomial negFinrankFn polyGrading = -1 := by
  refine hilbertPolynomial_eq_of_eventually (-1) (Filter.eventually_atTop.2 ⟨0, fun n hn => ?_⟩)
  show ((-(Module.finrank ℚ (polyGrading n) : ℤ) : ℤ) : ℚ) = _
  rw [polyGrading, if_neg (not_lt.2 hn), finrank_span_X_pow, eval_neg, eval_one, Nat.cast_one,
    Int.cast_neg, Int.cast_one]

/-- Degenerate: the zero module has Hilbert polynomial `0`.
Catalogue: rt-def-hilbert-polynomial. -/
theorem hilbertPolynomial_bot {R₀ M : Type} [Ring R₀] [AddCommGroup M] [Module R₀ M]
    (ℓ : Module.IntAdditiveFunction.{0, 0} R₀) :
    hilbertPolynomial ℓ (fun _ => (⊥ : Submodule R₀ M)) = 0 :=
  hilbertPolynomial_eq_of_eventually 0 (Filter.Eventually.of_forall fun _ => by
    rw [intAdditiveFunction_toFun_bot, eval_zero, Int.cast_zero])

end HilbertSeriesSanity

end
