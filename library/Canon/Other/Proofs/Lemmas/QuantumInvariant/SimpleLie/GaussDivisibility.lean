import Canon.Other.Proofs.Lemmas.Algebra.QuadraticPochhammer
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistFunctional
import Canon.Other.Proofs.QuantumInvariant.HabiroRing

/-!
# The Gauss functional on root products

A linear functional `e^y ↦ q ^ Q y` on a group ring, with `Q` quadratic along the lines in the
direction `β`, takes multiples of `∏_{j < M} (q ^ j e^β - 1)` to multiples of `(q; q)_⌈M/2⌉`. So
the Gauss functional of a Cartan datum is continuous for the products over the simple roots, in
steps of their `q_i`: the ideal of length `M` goes into the ideal of `(q; q)_⌈M/2⌉`. This is the
special case of the divisibility of Beliakova, Chen and Lê used by Habiro and Lê, in their proof
that the twist forms are integral.

## Main statements

* `Canon.QuadraticPochhammer.qPochhammer_dvd_halfProduct`: `(q; q)_⌈M/2⌉` divides the product.
* `Canon.QuadraticPochhammer.qPochhammer_dvd_of_quadratic_line`: the divisibility on a group ring.
* `Canon.QuadraticPochhammer.qPochhammer_dvd_of_quadratic_line_step`: the same in steps of `q ^ e`.
* `Canon.CartanDatum.qPochhammer_dvd_gaussValue`: for the Gauss functional.
-/

noncomputable section

open Finset AddMonoidAlgebra

namespace Canon.QuadraticPochhammer

variable {R : Type*} [CommRing R]

/-- `(q; q)_⌈M/2⌉` divides the half product of one variable of weight one. -/
theorem qPochhammer_dvd_halfProduct (q : R) (M : ℕ) :
    qPochhammer q ((M + 1) / 2) ∣ halfProduct q (fun _ : Unit ↦ 1) (fun _ ↦ M) := by
  set h := (M + 1) / 2 with hh
  have hfac : ∀ j ∈ Icc 1 h, q ^ j - 1 =
      ∏ k ∈ Icc 1 M, (Polynomial.cyclotomic k R).eval q ^ (if k ∣ j then 1 else 0) := fun j hj ↦ by
    rw [mem_Icc] at hj
    have e := congrArg (Polynomial.eval q) (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hj.1 R)
    rw [Polynomial.eval_prod] at e
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at e
    simp only [pow_ite, pow_one, pow_zero]
    rw [← e, ← prod_filter]
    refine prod_congr (Finset.ext fun k ↦ ?_) fun _ _ ↦ rfl
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    exact ⟨fun hk ↦ ⟨⟨Nat.pos_of_dvd_of_pos hk.1 hj.1,
        (Nat.le_of_dvd hj.1 hk.1).trans (by omega)⟩, hk.1⟩,
      fun hk ↦ ⟨hk.2, by omega⟩⟩
  have heq : qPochhammer q h =
      (-1) ^ h * ∏ k ∈ Icc 1 M, (Polynomial.cyclotomic k R).eval q ^ (h / k) := by
    calc qPochhammer q h = (-1) ^ h * ∏ j ∈ Icc 1 h, (q ^ j - 1) := by
          rw [qPochhammer, show Icc 1 h = Ico (0 + 1) (h + 1) from rfl, ← prod_Ico_add',
            Nat.Ico_zero_eq_range, show (-1 : R) ^ h = ∏ _i ∈ range h, (-1 : R) by simp,
            ← prod_mul_distrib]
          exact prod_congr rfl fun i _ ↦ by ring
      _ = _ := by
          rw [prod_congr rfl hfac, prod_comm]
          refine congrArg _ (prod_congr rfl fun k _ ↦ ?_)
          rw [prod_pow_eq_pow_sum, sum_boole, Nat.cast_id,
            show Icc 1 h = Ioc 0 h from Finset.Icc_add_one_left_eq_Ioc 0 h,
            Nat.Ioc_filter_dvd_card_eq_div]
  rw [heq, (isUnit_one.neg.pow h).mul_left_dvd, halfProduct]
  simp only [sum_const, card_univ, Fintype.card_unit, one_smul, one_mul]
  refine prod_dvd_prod_of_dvd _ _ fun k hk ↦ pow_dvd_pow _ ?_
  simp only [multiplicity, sum_const, card_univ, Fintype.card_unit, one_smul, one_mul]
  rw [show Icc 1 M = Ioc 0 M from Finset.Icc_add_one_left_eq_Ioc 0 M,
    Nat.Ioc_filter_dvd_card_eq_div, Nat.le_div_iff_mul_le two_pos]
  have hk1 : 0 < k := (mem_Icc.1 hk).1
  have h1 : h / k * k ≤ h := Nat.div_mul_le_self h k
  have h2 : M < (M / k + 1) * k := by
    rw [add_one_mul]
    have := Nat.mod_lt M hk1
    have := Nat.div_add_mod M k
    rw [mul_comm] at this
    omega
  by_contra hlt
  have h3 : (M / k + 2) * k ≤ h / k * 2 * k := Nat.mul_le_mul_right k (by omega)
  rw [add_mul] at h3
  rw [add_one_mul] at h2
  have h4 : h / k * 2 * k = 2 * (h / k * k) := by ring
  omega

/-- A linear functional `e^y ↦ q ^ Q y` on a group ring, with `Q` quadratic along the lines in
the direction `β`, takes multiples of `∏_{j < M} (q ^ j e^β - 1)` to multiples of
`(q; q)_⌈M/2⌉`. -/
theorem qPochhammer_dvd_of_quadratic_line {Λ : Type*} [AddCommGroup Λ] (q : Rˣ) (Q : Λ → ℤ)
    (F : AddMonoidAlgebra R Λ →ₗ[R] R)
    (hF : ∀ y c, F (single y c) = c * ((q ^ Q y : Rˣ) : R)) (β : Λ)
    (hQ : ∀ y, ∃ a b : ℤ, ∀ x : ℤ, Q (y + x • β) = Q y + a * x ^ 2 + b * x)
    (M : ℕ) (f : AddMonoidAlgebra R Λ) :
    qPochhammer (q : R) ((M + 1) / 2) ∣
      F (f * ∏ j ∈ range M, (single β ((q : R) ^ j) - 1)) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [add_mul, map_add]; exact dvd_add hf hg
  | single y c =>
    obtain ⟨a, b, hab⟩ := hQ y
    set Q₁ : (Unit → ℤ) → ℤ := fun x ↦ Q y + a * x () ^ 2 + b * x () with hQ₁
    set d : Unit → ℕ := fun _ ↦ 1 with hd
    have hexp : IsExponent d Q₁ := by
      refine ⟨⟨MvPolynomial.C (Q y : ℂ) + MvPolynomial.C (a : ℂ) * MvPolynomial.X () ^ 2 +
        MvPolynomial.C (b : ℂ) * MvPolynomial.X (), ?_, fun x ↦ by simp [hQ₁]⟩, fun x i z ↦ ?_⟩
      · have h1 : (MvPolynomial.C (a : ℂ) * MvPolynomial.X () ^ 2 :
            MvPolynomial Unit ℂ).totalDegree ≤ 2 :=
          (MvPolynomial.totalDegree_mul _ _).trans (by
            rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X_pow])
        have h2 : (MvPolynomial.C (b : ℂ) * MvPolynomial.X () :
            MvPolynomial Unit ℂ).totalDegree ≤ 2 :=
          (MvPolynomial.totalDegree_mul _ _).trans (by
            rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]; omega)
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le
          ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ h1)) h2)
        exact (MvPolynomial.totalDegree_C _).le.trans (Nat.zero_le _)
      · refine ⟨a * (2 * x () + z) + b, ?_⟩
        obtain rfl : i = () := rfl
        simp only [hQ₁, hd, Pi.add_apply, Pi.single_eq_same, Nat.cast_one, one_mul]
        ring
    let ψ : MvPolynomial Unit R →+* AddMonoidAlgebra R Λ :=
      MvPolynomial.eval₂Hom AddMonoidAlgebra.singleZeroRingHom fun _ ↦ single β 1
    have hψ : ∀ p, F (single y c * ψ p) = c * functional q Q₁ p := by
      intro p
      induction p using MvPolynomial.induction_on' with
      | add p r hp hr => rw [map_add, mul_add, map_add, hp, hr, map_add, mul_add]
      | monomial x r =>
        rw [functional_monomial]
        have hx : ψ (MvPolynomial.monomial x r) = single ((x () : ℤ) • β) r := by
          simp [ψ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype, single_pow,
            single_mul_single]
        rw [hx, single_mul_single, hF, hab]
        ring
    have hprod : ψ (∏ i, ∏ j ∈ range M, (1 - MvPolynomial.C
        ((q ^ ((d i : ℤ) * ((0 : ℤ) + (j : ℤ))) : Rˣ) : R) * MvPolynomial.X i)) =
        (-1) ^ M * ∏ j ∈ range M, (single β ((q : R) ^ j) - 1) := by
      rw [Fintype.prod_unique, map_prod,
        show (-1 : AddMonoidAlgebra R Λ) ^ M = ∏ _j ∈ range M, (-1 : AddMonoidAlgebra R Λ) by simp,
        ← prod_mul_distrib]
      refine prod_congr rfl fun j _ ↦ ?_
      simp [ψ, hd, single_mul_single, ← Units.val_pow_eq_pow_val]
    have hdvd := (qPochhammer_dvd_halfProduct (q : R) M).trans
      (halfProduct_dvd_functional q hexp (fun _ ↦ M) (fun _ ↦ 0) 1)
    have h := hψ (∏ i, ∏ j ∈ range M, (1 - MvPolynomial.C
      ((q ^ ((d i : ℤ) * ((0 : ℤ) + (j : ℤ))) : Rˣ) : R) * MvPolynomial.X i))
    rw [hprod, mul_left_comm] at h
    rw [mul_one] at hdvd
    have hfinal := dvd_mul_of_dvd_right hdvd c
    rw [← h] at hfinal
    rcases neg_one_pow_eq_or (AddMonoidAlgebra R Λ) M with e | e
    · rwa [e, one_mul] at hfinal
    · rwa [e, neg_one_mul, map_neg, dvd_neg] at hfinal

/-- The same in steps of `q ^ e`, when the quadratic part along the lines is divisible by `e`. -/
theorem qPochhammer_dvd_of_quadratic_line_step {Λ : Type*} [AddCommGroup Λ] (q : Rˣ) (e : ℕ)
    (Q : Λ → ℤ) (F : AddMonoidAlgebra R Λ →ₗ[R] R)
    (hF : ∀ y c, F (single y c) = c * ((q ^ Q y : Rˣ) : R)) (β : Λ)
    (hQ : ∀ y, ∃ a b : ℤ, ∀ x : ℤ, Q (y + x • β) = Q y + e * (a * x ^ 2 + b * x))
    (M : ℕ) (f : AddMonoidAlgebra R Λ) :
    qPochhammer ((q ^ e : Rˣ) : R) ((M + 1) / 2) ∣
      F (f * ∏ j ∈ range M, (single β (((q ^ e : Rˣ) : R) ^ j) - 1)) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [add_mul, map_add]; exact dvd_add hf hg
  | single y c =>
    obtain ⟨a, b, hab⟩ := hQ y
    let G : AddMonoidAlgebra R ℤ →ₗ[R] R :=
      Finsupp.linearCombination R
          (fun x : ℤ ↦ (((q ^ e) ^ (a * x ^ 2 + b * x) : Rˣ) : R)) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
    have hG : ∀ x r, G (single x r) = r * (((q ^ e) ^ (a * x ^ 2 + b * x) : Rˣ) : R) :=
      fun x r ↦ by
        simp [G, AddMonoidAlgebra.coeffLinearEquiv, -LaurentPolynomial.single_eq_C_mul_T]
    let φ := AddMonoidAlgebra.mapDomainRingHom R (zmultiplesHom Λ β)
    have hφ : ∀ x r, φ (single x r) = single (x • β) r := fun x r ↦ by
      simp [φ, -LaurentPolynomial.single_eq_C_mul_T]
    have hFG : ∀ g, F (single y c * φ g) = c * ((q ^ Q y : Rˣ) : R) * G g := fun g ↦ by
      induction g using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add g g' hg hg' => rw [map_add, mul_add, map_add, hg, hg', map_add, mul_add]
      | single x r =>
        rw [hφ, single_mul_single, hF, hab, hG, zpow_add, zpow_mul, zpow_natCast, Units.val_mul]
        ring
    have h := qPochhammer_dvd_of_quadratic_line (q ^ e) (fun x ↦ a * x ^ 2 + b * x) G hG 1
      (fun x ↦ ⟨a, 2 * a * x + b, fun z ↦ by rw [smul_eq_mul, mul_one]; ring⟩) M 1
    rw [one_mul] at h
    have hprod : φ (∏ j ∈ range M, (single (1 : ℤ) (((q ^ e : Rˣ) : R) ^ j) - 1)) =
        ∏ j ∈ range M, (single β (((q ^ e : Rˣ) : R) ^ j) - 1) := by
      simp [map_prod, hφ, -LaurentPolynomial.single_eq_C_mul_T]
    rw [← hprod, hFG]
    exact h.mul_left _

end Canon.QuadraticPochhammer

namespace Canon.CartanDatum

variable {I : Type*} {D : CartanDatum I} {R : Type*} [CommRing R] (q : Rˣ)

/-- Half the squared length along a line. -/
theorem halfNorm_add_zsmul (y β : I →₀ ℤ) (x : ℤ) :
    D.halfNorm (y + x • β) = D.halfNorm y + D.halfNorm β * x ^ 2 + D.form y β * x := by
  have h := D.two_mul_halfNorm (y + x • β)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    D.form_comm β y] at h
  linarith [D.two_mul_halfNorm y, congrArg (x ^ 2 * ·) (D.two_mul_halfNorm β)]

/-- The Gauss functional takes multiples of `∏_{j < M} (q_i ^ j e^α_i - 1)` to multiples of
`(q; q)_⌈M/2⌉`. -/
theorem qPochhammer_dvd_gaussValue (ε : ℤˣ) (i : I) (M : ℕ)
    (f : AddMonoidAlgebra R (I →₀ ℤ)) :
    qPochhammer (q : R) ((M + 1) / 2) ∣
      D.gaussValue q ε (f * rootPochhammer (q ^ D.d i) (Finsupp.single i 1) M) := by
  refine dvd_trans ?_ (QuadraticPochhammer.qPochhammer_dvd_of_quadratic_line_step q (D.d i)
    (fun y ↦ -(ε : ℤ) * D.halfNorm y)
    (D.gaussValue q ε) (fun y c ↦ gaussValue_single ε y c) (Finsupp.single i 1) (fun y ↦ ?_) M f)
  · rw [Units.val_pow_eq_pow_val]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦ by
      rw [← pow_mul, mul_comm (D.d i), pow_mul]
      exact one_sub_dvd_one_sub_pow _ _
  · refine ⟨-(ε : ℤ), -(ε : ℤ) * D.rootLattice.coroot i y, fun x ↦ ?_⟩
    have h1 : D.form (Finsupp.single i 1) (Finsupp.single i 1) = 2 * (D.d i : ℤ) := by
      rw [D.form_single_one_left, D.rootLattice_coroot_single, D.a_self]
      ring
    have h2 : D.halfNorm (Finsupp.single i 1) = (D.d i : ℤ) := by
      linarith [D.two_mul_halfNorm (Finsupp.single i 1)]
    rw [halfNorm_add_zsmul, h2, D.form_comm, D.form_single_one_left]
    ring

/-- So the ideal of the products of length `M` goes to multiples of `(q; q)_⌈M/2⌉`. -/
theorem qPochhammer_dvd_gaussValue_of_mem (ε : ℤˣ) (M : ℕ) {f : AddMonoidAlgebra R (I →₀ ℤ)}
    (hf : f ∈ D.rootPochhammerIdeal q M) :
    qPochhammer (q : R) ((M + 1) / 2) ∣ D.gaussValue q ε f := by
  rw [rootPochhammerIdeal] at hf
  suffices ∀ g, qPochhammer (q : R) ((M + 1) / 2) ∣ D.gaussValue q ε (g * f) by
    simpa using this 1
  refine Submodule.span_induction ?_ (fun g ↦ by simp) (fun x y _ _ hx hy g ↦ ?_)
    (fun a x _ hx g ↦ ?_) hf
  · rintro _ ⟨i, rfl⟩ g
    exact qPochhammer_dvd_gaussValue q ε i M g
  · rw [mul_add, map_add]
    exact dvd_add (hx g) (hy g)
  · rw [smul_eq_mul, ← mul_assoc]
    exact hx _

end Canon.CartanDatum

end
