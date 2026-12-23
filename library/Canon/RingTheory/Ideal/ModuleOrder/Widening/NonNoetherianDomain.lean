import Canon.RingTheory.Ideal.ModuleOrder
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.MvPolynomial
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.IntervalCases


universe u v

noncomputable section

namespace ModuleOrderWidening

open Matrix

theorem fittingIdealOf_le {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (π : (Fin n → R) →ₗ[R] M) (hπ : Function.Surjective π) :
    Module.fittingIdealOf π ≤ Module.fittingIdeal R M :=
  le_iSup_of_le n (le_iSup_of_le π (le_iSup_of_le hπ le_rfl))

theorem det_smul_eq_zero {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (π : (Fin n → R) →ₗ[R] M) (v : Fin n → Fin n → R) (hv : ∀ i, π (v i) = 0)
    (y : Fin n → R) : (Matrix.of v).det • π y = 0 := by
  have hsum : ∀ w : Fin n → R, Matrix.vecMul w (Matrix.of v) = ∑ i, w i • v i := fun w => by
    funext k
    simp only [Matrix.vecMul, dotProduct, of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  have hy : Matrix.vecMul y ((Matrix.of v).adjugate * Matrix.of v) = (Matrix.of v).det • y := by
    rw [Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one]
  rw [← map_smul, ← hy, ← Matrix.vecMul_vecMul, hsum, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hv i, smul_zero]

theorem fittingIdeal_quotient {R : Type u} [CommRing R] (I : Ideal R) :
    Module.fittingIdeal R (R ⧸ I) = I := by
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun π => iSup_le fun hπ => Ideal.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨y, hy⟩ := hπ (Submodule.Quotient.mk 1)
    have h0 := det_smul_eq_zero π v hv y
    rw [hy, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul,
      mul_one] at h0
    exact h0
  · let π : (Fin 1 → R) →ₗ[R] R ⧸ I := I.mkQ ∘ₗ LinearMap.proj 0
    have hπ : Function.Surjective π := fun y => by
      obtain ⟨x, rfl⟩ := I.mkQ_surjective y
      exact ⟨fun _ => x, rfl⟩
    intro f hf
    exact fittingIdealOf_le π hπ (Ideal.subset_span ⟨fun _ _ => f,
      fun _ => (Submodule.Quotient.mk_eq_zero _).2 hf, by rw [det_unique]; rfl⟩)

theorem isOrder_quotient_span_singleton {R : Type u} [CommRing R] [IsDomain R] (f : R) :
    Module.IsOrder R (R ⧸ Ideal.span {f}) f := by
  rw [Module.IsOrder, fittingIdeal_quotient]
  exact ⟨inferInstance, inferInstance, ⟨⟨⟨f, rfl⟩⟩, le_rfl⟩, fun _ hJ => hJ.2⟩

theorem not_isNoetherianRing_mvPolynomial_nat :
    ¬ IsNoetherianRing (MvPolynomial ℕ ℚ) := by
  intro h
  let J : ℕ →o Ideal (MvPolynomial ℕ ℚ) :=
    ⟨fun n => Ideal.span (MvPolynomial.X '' {i | i < n}), fun a b hab =>
      Ideal.span_mono (Set.image_mono fun i (hi : i < a) => lt_of_lt_of_le hi hab)⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 h J
  have hmem : (MvPolynomial.X n : MvPolynomial ℕ ℚ) ∈ J n := by
    rw [hn (n + 1) (Nat.le_succ n)]
    exact Ideal.subset_span ⟨n, Nat.lt_succ_self n, rfl⟩
  let φ : MvPolynomial ℕ ℚ →+* ℚ := MvPolynomial.eval fun i => if i < n then 0 else 1
  have hle : J n ≤ RingHom.ker φ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    change φ (MvPolynomial.X i) = 0
    simp only [φ, MvPolynomial.eval_X]
    exact if_pos hi
  have h0 : φ (MvPolynomial.X n) = 0 := hle hmem
  simp only [φ, MvPolynomial.eval_X, lt_irrefl, if_false] at h0
  exact one_ne_zero h0

theorem isOrder_mvPolynomial_nat_quotient_X_zero :
    Module.IsOrder (MvPolynomial ℕ ℚ)
        (MvPolynomial ℕ ℚ ⧸ Ideal.span {(MvPolynomial.X 0 : MvPolynomial ℕ ℚ)})
        (MvPolynomial.X 0) ∧
      (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) ≠ 0 ∧
      ¬ IsUnit (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) ∧
      UniqueFactorizationMonoid (MvPolynomial ℕ ℚ) ∧
      ¬ (IsNoetherianRing (MvPolynomial ℕ ℚ) ∧
        UniqueFactorizationMonoid (MvPolynomial ℕ ℚ)) :=
  ⟨isOrder_quotient_span_singleton _, MvPolynomial.X_ne_zero 0,
    fun hu => by
      have h0 := hu.map (MvPolynomial.eval fun _ => (0 : ℚ))
      rw [MvPolynomial.eval_X] at h0
      exact not_isUnit_zero h0,
    inferInstance, fun h => not_isNoetherianRing_mvPolynomial_nat h.1⟩

section NonFactorial

theorem isDomain_zsqrtd_neg_three : IsDomain (Zsqrtd (-3)) := by
  have : NoZeroDivisors (Zsqrtd (-3)) := ⟨fun {a b} h => by
    have hn := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero] at hn
    rcases mul_eq_zero.1 hn with h0 | h0
    · exact Or.inl ((Zsqrtd.norm_eq_zero_iff (by norm_num) a).1 h0)
    · exact Or.inr ((Zsqrtd.norm_eq_zero_iff (by norm_num) b).1 h0)⟩
  exact NoZeroDivisors.to_isDomain _

attribute [local instance] isDomain_zsqrtd_neg_three

theorem isNoetherianRing_zsqrtd_neg_three : IsNoetherianRing (Zsqrtd (-3)) := by
  let f : (Fin 2 → ℤ) →+ Zsqrtd (-3) :=
    { toFun := fun x => ⟨x 0, x 1⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f.toIntLinearMap := fun z => ⟨![z.re, z.im], rfl⟩
  have : Module.Finite ℤ (Zsqrtd (-3)) := Module.Finite.of_surjective _ hf
  exact isNoetherian_of_tower ℤ inferInstance

theorem norm_ne_two_zsqrtd_neg_three (z : Zsqrtd (-3)) : z.norm ≠ 2 := by
  obtain ⟨r, i⟩ := z
  intro h
  rw [Zsqrtd.norm_def] at h
  dsimp only at h
  have hi : i * i < 1 := by nlinarith [mul_self_nonneg r]
  have hi0 : i = 0 := mul_self_eq_zero.1 (le_antisymm (by omega) (mul_self_nonneg i))
  subst hi0
  have h1 : r < 2 := by nlinarith
  have h2 : -2 < r := by nlinarith
  interval_cases r <;> omega

theorem irreducible_two_zsqrtd_neg_three : Irreducible (2 : Zsqrtd (-3)) := by
  have h2 : (2 : Zsqrtd (-3)).norm = 4 := by
    rw [Zsqrtd.norm_def, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]
    norm_num
  refine ⟨fun hu => ?_, ?_⟩
  · have h1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) _).2 hu
    rw [h2] at h1
    norm_num at h1
  · intro a b hab
    have hn := congrArg Zsqrtd.norm hab
    rw [Zsqrtd.norm_mul, h2] at hn
    have ha := Zsqrtd.norm_nonneg (by norm_num : (-3 : ℤ) ≤ 0) a
    have hb := Zsqrtd.norm_nonneg (by norm_num : (-3 : ℤ) ≤ 0) b
    have ha2 := norm_ne_two_zsqrtd_neg_three a
    rw [← Zsqrtd.norm_eq_one_iff' (by norm_num), ← Zsqrtd.norm_eq_one_iff' (by norm_num)]
    generalize a.norm = x at *
    generalize b.norm = y at *
    have hy : y ≠ 0 := by
      rintro rfl
      omega
    have hy1 : 1 ≤ y := by omega
    have hx : x ≤ 4 := by nlinarith
    have hx0 : 0 ≤ x := ha
    interval_cases x <;> omega

theorem not_prime_two_zsqrtd_neg_three : ¬ Prime (2 : Zsqrtd (-3)) := by
  intro hp
  have hprod : (⟨1, 1⟩ : Zsqrtd (-3)) * ⟨1, -1⟩ = 2 * 2 := by
    ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat] <;>
      norm_num
  have hdvd : (2 : Zsqrtd (-3)) ∣ ⟨1, 1⟩ * ⟨1, -1⟩ := hprod ▸ dvd_mul_right (2 : Zsqrtd (-3)) 2
  rcases hp.dvd_or_dvd hdvd with ⟨c, hc⟩ | ⟨c, hc⟩
  · have h1 := congrArg Zsqrtd.re hc
    simp only [Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat] at h1
    omega
  · have h1 := congrArg Zsqrtd.re hc
    simp only [Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat] at h1
    omega

theorem isOrder_zsqrtd_neg_three_quotient_two :
    Module.IsOrder (Zsqrtd (-3)) (Zsqrtd (-3) ⧸ Ideal.span {(2 : Zsqrtd (-3))}) 2 ∧
      (2 : Zsqrtd (-3)) ≠ 0 ∧ ¬ IsUnit (2 : Zsqrtd (-3)) ∧
      IsNoetherianRing (Zsqrtd (-3)) ∧
      ¬ (IsNoetherianRing (Zsqrtd (-3)) ∧ UniqueFactorizationMonoid (Zsqrtd (-3))) :=
  ⟨isOrder_quotient_span_singleton 2, irreducible_two_zsqrtd_neg_three.ne_zero,
    irreducible_two_zsqrtd_neg_three.not_isUnit, isNoetherianRing_zsqrtd_neg_three,
    fun h => by
      have := h.2
      exact not_prime_two_zsqrtd_neg_three
        (UniqueFactorizationMonoid.irreducible_iff_prime.1 irreducible_two_zsqrtd_neg_three)⟩

end NonFactorial

theorem isOrder_int_quotient_two :
    (IsNoetherianRing ℤ ∧ UniqueFactorizationMonoid ℤ) ∧
      Module.IsOrder ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) 2 :=
  ⟨⟨inferInstance, inferInstance⟩, isOrder_quotient_span_singleton 2⟩

end ModuleOrderWidening
