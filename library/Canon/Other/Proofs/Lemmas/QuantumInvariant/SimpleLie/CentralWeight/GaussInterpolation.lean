import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.GaussSeries
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistContinuity
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Interpolation of the normalised Gauss functional

Let `θ (F) = G_ε (Δ F) / (|W| δ_ε)` on series in `t` with polynomial coefficients in the
`Y i = t d_i λ_i`. At weights on which no nonzero polynomial of degree at most `G` vanishes there
are coefficients `b` such that `∑ b_λ F (λ)` approximates `t ^ G θ (F)`: with an error divisible
by `t ^ (G + M)` when the coefficients of `F` below `t ^ M` have degree at most `G`.

## Main statements

* `Canon.CartanDatum.IsFiniteType.exists_twistDenominator_eq`: `δ_ε` is `t ^ (2 N₊)` times a unit.
* `Canon.CartanDatum.IsFiniteType.X_pow_dvd_cartanSeries_denominatorSquare`.
* `Canon.CartanDatum.IsFiniteType.exists_gauss_interpolation`: the approximation.
-/

noncomputable section

open PowerSeries

namespace Canon.CartanDatum

open FormalQuantumGroup

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [Field k]
    [CharZero k] [Algebra ℚ k]

omit [Fintype I] [CharZero k] [Algebra ℚ k] in
/-- A functional on series with polynomial coefficients, linear over series of scalars, which is
divisible by `t ^ G` at the monomials and zero at those of degree at most `G`, is divisible by
`t ^ (G + M)` at series whose coefficients below `t ^ M` have degree at most `G`. -/
theorem X_pow_dvd_of_monomials {L : PowerSeries (MvPolynomial I k) → PowerSeries k}
    (hadd : ∀ F F', L (F + F') = L F + L F')
    (hmul : ∀ (c : PowerSeries k) F, L (PowerSeries.map MvPolynomial.C c * F) = c * L F) {G : ℕ}
    (hdvd : ∀ κ, (X : PowerSeries k) ^ G ∣ L (C (MvPolynomial.monomial κ 1)))
    (hlow : ∀ κ : I →₀ ℕ, κ.degree ≤ G → L (C (MvPolynomial.monomial κ 1)) = 0)
    {M : ℕ} {F : PowerSeries (MvPolynomial I k)} (hF : ∀ n < M, (coeff n F).totalDegree ≤ G) :
    (X : PowerSeries k) ^ (G + M) ∣ L F := by
  classical
  have e0 : L 0 = 0 := by simpa using hadd 0 0
  have hC : ∀ P : MvPolynomial I k, (X : PowerSeries k) ^ G ∣ L (C P) ∧
      (P.totalDegree ≤ G → L (C P) = 0) := fun P ↦ by
    have key : ∀ t : Finset (I →₀ ℕ), L (∑ κ ∈ t, C (MvPolynomial.monomial κ (P.coeff κ))) =
        ∑ κ ∈ t, C (P.coeff κ) * L (C (MvPolynomial.monomial κ 1)) := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simpa using e0
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih, ← hmul]
        simp [← map_mul, MvPolynomial.C_mul_monomial]
    have e : L (C P) = ∑ κ ∈ P.support, C (P.coeff κ) * L (C (MvPolynomial.monomial κ 1)) := by
      rw [← key, ← map_sum, ← MvPolynomial.as_sum]
    rw [e]
    exact ⟨Finset.dvd_sum fun κ _ ↦ dvd_mul_of_dvd_right (hdvd κ) _, fun hP ↦
      Finset.sum_eq_zero fun κ hκ ↦ by
        rw [hlow κ ((MvPolynomial.le_totalDegree hκ).trans hP), mul_zero]⟩
  have htrunc : ∀ (N : ℕ) F, ∃ R, L F =
      (∑ n ∈ Finset.range N, X ^ n * L (C (coeff n F))) + X ^ N * L R := by
    intro N
    induction N with
    | zero => exact fun F ↦ ⟨F, by simp⟩
    | succ N ih =>
      intro F
      obtain ⟨R, hR⟩ := ih (PowerSeries.mk fun n ↦ coeff (n + 1) F)
      refine ⟨R, ?_⟩
      have hF : F = PowerSeries.map MvPolynomial.C X * PowerSeries.mk (fun n ↦ coeff (n + 1) F) +
          C (coeff 0 F) := by
        conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const F]
        simp
      conv_lhs => rw [hF, hadd, hmul, hR]
      rw [Finset.sum_range_succ']
      simp only [coeff_mk, pow_succ', mul_add, Finset.mul_sum, pow_zero, one_mul, mul_assoc]
      abel
  obtain ⟨R, hR⟩ := htrunc M F
  obtain ⟨R', hR'⟩ := htrunc G R
  rw [hR, Finset.sum_eq_zero fun n hn ↦ by
    rw [(hC _).2 (hF n (Finset.mem_range.1 hn)), mul_zero], zero_add, add_comm, pow_add, hR']
  exact mul_dvd_mul_left _
    (dvd_add (Finset.dvd_sum fun n _ ↦ dvd_mul_of_dvd_right (hC _).1 _) (dvd_mul_right _ _))

omit [Fintype I] [CharZero k] [Algebra ℚ k] in
/-- Where no nonzero polynomial of degree at most `G` vanishes, the values at the points give back
the coefficients of the polynomials of that degree. -/
theorem exists_evaluation_leftInverse [Finite I] (G : ℕ) {ι : Type*} [Fintype ι] (m : ι → I → k)
    (hsep : ∀ P : MvPolynomial I k, P.totalDegree ≤ G →
      (∀ i, MvPolynomial.eval (m i) P = 0) → P = 0) :
    ∃ A : ι → MvPolynomial I k, (∀ i, (A i).totalDegree ≤ G) ∧
      ∀ P : MvPolynomial I k, P.totalDegree ≤ G → P = ∑ i, MvPolynomial.eval (m i) P • A i := by
  classical
  let V := MvPolynomial.restrictTotalDegree I k G
  let ev : V →ₗ[k] ι → k :=
    LinearMap.pi fun i ↦ (MvPolynomial.aeval (m i)).toLinearMap ∘ₗ V.subtype
  have hker : LinearMap.ker ev = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun P hP ↦ Subtype.ext ?_
    exact hsep P ((MvPolynomial.mem_restrictTotalDegree I G _).1 P.2) fun i ↦ by
      simpa [ev] using congrFun (LinearMap.mem_ker.1 hP) i
  obtain ⟨g, hg⟩ := ev.exists_leftInverse_of_injective hker
  refine ⟨fun i ↦ (g (Pi.single i 1) : MvPolynomial I k),
    fun i ↦ (MvPolynomial.mem_restrictTotalDegree I G _).1 (g (Pi.single i 1)).2, fun P hP ↦ ?_⟩
  have e1 := LinearMap.congr_fun hg ⟨P, (MvPolynomial.mem_restrictTotalDegree I G P).2 hP⟩
  conv_lhs => rw [← Subtype.coe_mk P ((MvPolynomial.mem_restrictTotalDegree I G P).2 hP)]
  rw [← LinearMap.id_apply (R := k) (⟨P, _⟩ : V), ← e1, LinearMap.comp_apply,
    pi_eq_sum_univ' (ev _), map_sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, Submodule.coe_smul]
  rfl

namespace IsFiniteType

variable (h : D.IsFiniteType)
include h

omit [Fintype I] h in
/-- A power of the parameter other than the zeroth, less one, is `t ^ 2` times a unit. -/
theorem exists_rootParameter_zpow_sub_one {n : ℤ} (hn : n ≠ 0) :
    ∃ u : (PowerSeries k)ˣ, ((rootParameter k ^ n : (PowerSeries k)ˣ) : PowerSeries k) - 1 =
      (X : PowerSeries k) ^ 2 * u := by
  obtain ⟨v, hv⟩ : (X : PowerSeries k) ∣
      (QuantumGroup.formalExp (n : k) : PowerSeries k) - 1 := X_dvd_iff.2 (by
    rw [map_sub, ← coeff_zero_eq_constantCoeff_apply]
    simp [QuantumGroup.formalExp, coeff_rescale])
  have hv0 : constantCoeff v = (n : k) := by
    have := congrArg (coeff 1) hv
    rw [coeff_succ_X_mul, map_sub, coeff_one, if_neg one_ne_zero, sub_zero,
      coeff_zero_eq_constantCoeff_apply] at this
    rw [← this]
    simp [QuantumGroup.formalExp, coeff_rescale]
  have hu : IsUnit (HAdic.squareParameter (k := k) v) :=
    (isUnit_iff_constantCoeff.2 (by rw [hv0]; exact (Int.cast_ne_zero.2 hn).isUnit)).map _
  refine ⟨hu.unit, ?_⟩
  rw [rootParameter_zpow, IsUnit.unit_spec, ← map_one (HAdic.squareParameter (k := k) (A := k)),
    ← map_sub, hv, map_mul, ← pow_one (X : PowerSeries k), HAdic.squareParameter_X_pow, ← pow_mul]

omit [Fintype I] in
/-- The denominator is `t ^ (2 N₊)` times a unit. -/
theorem exists_twistDenominator_eq (ε : ℤˣ) :
    ∃ u : (PowerSeries k)ˣ, D.twistDenominator (rootParameter k) ε =
      (X : PowerSeries k) ^ (2 * h.finite_positiveRoots.toFinset.card) * u := by
  have hne : ∀ β ∈ h.finite_positiveRoots.toFinset,
      -(ε : ℤ) * D.weightPairing D.weylVector β ≠ 0 := fun β hβ ↦
    mul_ne_zero (neg_ne_zero.2 (Units.ne_zero ε))
      (weightPairing_weylVector_pos (h.finite_positiveRoots.mem_toFinset.1 hβ)).ne'
  choose! u hu using fun β hβ ↦ exists_rootParameter_zpow_sub_one (k := k) (hne β hβ)
  refine ⟨∏ β ∈ h.finite_positiveRoots.toFinset, u β, ?_⟩
  rw [twistDenominator, finprod_mem_eq_finite_toFinset_prod _ h.finite_positiveRoots,
    Finset.prod_congr rfl hu, Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, Units.coe_prod]

omit [CharZero k] in
/-- The series of the square of the denominator is divisible by `t ^ (2 N₊)`. -/
theorem X_pow_dvd_cartanSeries_denominatorSquare :
    (X : PowerSeries (MvPolynomial I k)) ^ (2 * h.finite_positiveRoots.toFinset.card) ∣
      D.cartanSeries k D.denominatorSquare := by
  rw [denominatorSquare, finprod_mem_eq_finite_toFinset_prod _ h.finite_positiveRoots, map_prod,
    pow_mul, ← Finset.prod_const]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun β _ ↦ ?_
  have e : (AddMonoidAlgebra.single β (1 : PowerSeries k) - 2 +
      AddMonoidAlgebra.single (-β) 1 : AddMonoidAlgebra (PowerSeries k) (I →₀ ℤ)) =
        -((AddMonoidAlgebra.single β 1 - 1) * (AddMonoidAlgebra.single (-β) 1 - 1)) := by
    simp only [sub_mul, mul_sub, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
      one_mul, ← AddMonoidAlgebra.one_def]
    ring
  have hd : ∀ γ : I →₀ ℤ, (X : PowerSeries (MvPolynomial I k)) ∣
      D.cartanSeries k (AddMonoidAlgebra.single γ 1 - 1) := fun γ ↦ by
    rw [X_dvd_iff, map_sub, map_sub, map_one, map_one, cartanSeries_single, map_mul, map_mul,
      ← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      ← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_rootParameter_zpow]
    simp [expSeries]
  rw [e, map_neg, map_mul, pow_two]
  exact (mul_dvd_mul (hd β) (hd _)).neg_right

/-- The Gauss functional after the square of the Weyl denominator is divisible by `|W| δ_ε`. -/
theorem exists_mul_eq_gaussSeries (ε : ℤˣ) (F : PowerSeries (MvPolynomial I k)) :
    ∃ z, (Nat.card D.weightLattice.weylGroup : PowerSeries k) *
        D.twistDenominator (rootParameter k) ε * z =
      D.gaussSeries ε (D.cartanSeries k D.denominatorSquare * F) := by
  have := h.finite_weightLattice_weylGroup
  obtain ⟨u, hu⟩ := h.exists_twistDenominator_eq (k := k) ε
  have hW : IsUnit (Nat.card D.weightLattice.weylGroup : PowerSeries k) :=
    isUnit_iff_constantCoeff.2 (by
      rw [map_natCast]; exact (Nat.cast_ne_zero.2 Nat.card_pos.ne').isUnit)
  obtain ⟨y, hy⟩ := X_pow_dvd_gaussSeries (D := D) ε
    (dvd_mul_of_dvd_left h.X_pow_dvd_cartanSeries_denominatorSquare F)
  refine ⟨↑(hW.unit * u)⁻¹ * y, ?_⟩
  have hun : (Nat.card D.weightLattice.weylGroup : PowerSeries k) * (u : PowerSeries k) *
      (↑(hW.unit * u)⁻¹ : PowerSeries k) = 1 := by
    rw [show (Nat.card D.weightLattice.weylGroup : PowerSeries k) * (u : PowerSeries k) =
      ↑(hW.unit * u) by rw [Units.val_mul, IsUnit.unit_spec], Units.mul_inv]
  rw [hu, hy]
  linear_combination
    (X : PowerSeries k) ^ (2 * h.finite_positiveRoots.toFinset.card) * y * hun

/-- **Interpolation.** Coefficients at weights on which no nonzero polynomial of degree at most
`G` vanishes, approximating `t ^ G` times the normalised Gauss functional. -/
theorem exists_gauss_interpolation (ε : ℤˣ) (G : ℕ) {ι : Type*} [Fintype ι] (m : ι → I → ℤ)
    (hsep : ∀ P : MvPolynomial I k, P.totalDegree ≤ G →
      (∀ i, MvPolynomial.eval (fun j ↦ (m i j : k)) P = 0) → P = 0) :
    ∃ b : ι → PowerSeries k, ∀ (M : ℕ) (F : PowerSeries (MvPolynomial I k)) (z : PowerSeries k),
      (∀ n < M, (coeff n F).totalDegree ≤ G) →
      (Nat.card D.weightLattice.weylGroup : PowerSeries k) *
          D.twistDenominator (rootParameter k) ε * z =
        D.gaussSeries ε (D.cartanSeries k D.denominatorSquare * F) →
      (X : PowerSeries k) ^ (G + M) ∣
        (∑ i, b i * cartanEval (fun j ↦ ((D.d j * m i j : ℤ) : k)) F) - X ^ G * z := by
  classical
  have := h.finite_weightLattice_weylGroup
  obtain ⟨u, hu⟩ := h.exists_twistDenominator_eq (k := k) ε
  have hW : IsUnit (Nat.card D.weightLattice.weylGroup : PowerSeries k) :=
    isUnit_iff_constantCoeff.2 (by
      rw [map_natCast]; exact (Nat.cast_ne_zero.2 Nat.card_pos.ne').isUnit)
  set num : PowerSeries k := (Nat.card D.weightLattice.weylGroup : PowerSeries k) *
    D.twistDenominator (rootParameter k) ε with hnum
  -- the values of the functional
  have hex : ∀ F : PowerSeries (MvPolynomial I k),
      ∃ z, num * z = D.gaussSeries ε (D.cartanSeries k D.denominatorSquare * F) :=
    fun F ↦ h.exists_mul_eq_gaussSeries ε F
  have hnum0 : num ≠ 0 := by
    rw [hnum, hu]
    exact mul_ne_zero hW.ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero) u.ne_zero)
  choose θ hθ using hex
  have θ_add : ∀ F F', θ (F + F') = θ F + θ F' := fun F F' ↦ mul_left_cancel₀ hnum0 (by
    rw [mul_add, hθ, hθ, hθ, mul_add, gaussSeries_add])
  have θ_mul : ∀ (c : PowerSeries k) F, θ (PowerSeries.map MvPolynomial.C c * F) = c * θ F :=
    fun c F ↦ mul_left_cancel₀ hnum0 (by
      rw [hθ, mul_left_comm, gaussSeries_map_C_mul, mul_left_comm, hθ])
  obtain ⟨A, hA, hrep⟩ := exists_evaluation_leftInverse G (fun i j ↦ (m i j : k)) hsep
  set Y : (I →₀ ℕ) → PowerSeries (MvPolynomial I k) :=
    fun κ ↦ C (MvPolynomial.monomial κ 1) with hY
  set s := Finset.univ.biUnion fun i ↦ (A i).support
  have hs : ∀ κ ∈ s, κ.degree ≤ G := fun κ hκ ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hκ
    exact (MvPolynomial.le_totalDegree hi).trans (hA i)
  set dp : (I →₀ ℕ) → k := fun κ ↦ κ.prod fun j p ↦ (D.d j : k) ^ p with hdp
  have hdp0 : ∀ κ, dp κ ≠ 0 := fun κ ↦ Finset.prod_ne_zero_iff.2 fun j _ ↦
    pow_ne_zero _ (Nat.cast_ne_zero.2 (D.d_pos j).ne')
  set b : ι → PowerSeries k := fun i ↦
    ∑ κ ∈ s, C ((A i).coeff κ / dp κ) * X ^ (G - κ.degree) * θ (Y κ) with hb
  set mu : ι → I → k := fun i j ↦ ((D.d j * m i j : ℤ) : k)
  set val : ι → (I →₀ ℕ) → k :=
    fun i κ ↦ MvPolynomial.eval (fun j ↦ (m i j : k)) (MvPolynomial.monomial κ 1) with hval
  have heval : ∀ i κ,
      cartanEval (mu i) (Y κ) = C (dp κ * val i κ) * X ^ κ.degree := fun i κ ↦ by
    rw [hY, cartanEval, HAdic.extend_apply_C, MvPolynomial.aeval_monomial]
    simp only [hval, MvPolynomial.eval_monomial, hdp]
    rw [map_one, one_mul, one_mul, Finsupp.degree_apply]
    simp only [Finsupp.prod, ← Finset.prod_pow_eq_pow_sum, map_mul, map_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [mu, mul_pow]
  have hlow : ∀ κ : I →₀ ℕ, κ.degree ≤ G →
      (∑ i, b i * cartanEval (mu i) (Y κ)) - X ^ G * θ (Y κ) = 0 := fun κ hκ ↦ by
    have hco : ∀ κ', ∑ i, val i κ * (A i).coeff κ' = if κ = κ' then 1 else 0 := fun κ' ↦ by
      have := congrArg (fun P ↦ MvPolynomial.coeff κ' P) (hrep (MvPolynomial.monomial κ 1)
        ((MvPolynomial.totalDegree_monomial_le _ _).trans
          (le_of_eq_of_le (Finsupp.degree_apply κ).symm hκ)))
      simpa [hval, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
        using this.symm
    have hκs : κ ∈ s := by
      by_contra hn
      have := hco κ
      rw [if_pos rfl, Finset.sum_eq_zero fun i _ ↦ ?_] at this
      · exact zero_ne_one this
      · rw [MvPolynomial.notMem_support_iff.1 fun hi ↦
          hn (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hi⟩), mul_zero]
    have hterm : ∀ κ' i, C ((A i).coeff κ' / dp κ') * X ^ (G - κ'.degree) * θ (Y κ') *
        (C (dp κ * val i κ) * X ^ κ.degree) = C (val i κ * (A i).coeff κ') *
          (C (dp κ / dp κ') * (X ^ (G - κ'.degree) * X ^ κ.degree * θ (Y κ'))) := fun κ' i ↦ by
      rw [show (A i).coeff κ' / dp κ' = (A i).coeff κ' * (dp κ')⁻¹ from div_eq_mul_inv _ _,
        show dp κ / dp κ' = dp κ * (dp κ')⁻¹ from div_eq_mul_inv _ _]
      simp only [map_mul (C (R := k))]
      ring
    rw [sub_eq_zero]
    simp only [heval, hb, Finset.sum_mul, hterm]
    rw [Finset.sum_comm, Finset.sum_eq_single κ (fun κ' _ hne ↦ ?_) (fun hn ↦ absurd hκs hn)]
    · rw [← Finset.sum_mul, ← map_sum, hco, if_pos rfl, div_self (hdp0 κ), map_one, one_mul,
        one_mul, ← pow_add, Nat.sub_add_cancel hκ]
    · rw [← Finset.sum_mul, ← map_sum, hco, if_neg (Ne.symm hne), map_zero, zero_mul]
  refine ⟨b, fun M F z hF hz ↦ ?_⟩
  rw [show z = θ F from mul_left_cancel₀ hnum0 (by rw [hθ, ← hz])]
  refine X_pow_dvd_of_monomials (L := fun F ↦ (∑ i, b i * cartanEval (mu i) F) - X ^ G * θ F)
    (fun F F' ↦ ?_) (fun c F ↦ ?_) (fun κ ↦ ?_) (fun κ hκ ↦ hlow κ hκ) hF
  · simp only [map_add, mul_add, θ_add, Finset.sum_add_distrib]
    ring
  · simp only [map_mul, cartanEval_map_C, θ_mul, mul_sub, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
    · ring
  · rcases le_or_gt κ.degree G with hle | hlt
    · exact (hlow κ hle).symm ▸ dvd_zero _
    · refine dvd_sub (Finset.dvd_sum fun i _ ↦ ?_) (dvd_mul_right _ _)
      rw [heval i κ]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow X hlt.le) _) _

end IsFiniteType

end Canon.CartanDatum

end
