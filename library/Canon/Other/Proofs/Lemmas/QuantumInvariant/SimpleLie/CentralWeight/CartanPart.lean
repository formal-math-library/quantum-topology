import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.CartanSeries
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.CoreSubalgebra
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The Cartan part of a family of PBW coefficients

For coefficients tending to zero the terms of index `(0, κ, 0)` form a series in `t = √ℏ` whose
coefficients are polynomials in `Y i = t d_i λ_i`: the Cartan part. Its value at a weight is a
series in `t` whose coefficients are polynomials in the weight, so that it is determined by the
values at the weights with large coordinates.

## Main definitions

* `Canon.FormalQuantumGroup.cartanPart`: the Cartan part of a family of coefficients.
* `Canon.FormalQuantumGroup.dotReflection`: the shifted reflection of the numbers `(λ | α_j)`.

## Main statements

* `Canon.FormalQuantumGroup.hasAdicSum_cartanEval_cartanPart`: the value of the Cartan part.
* `Canon.FormalQuantumGroup.cartanEval_eq_of_forall_le`: values at large weights determine all
  values.
-/

noncomputable section

open PowerSeries

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k]

/-- The monomial `Y ^ κ`. -/
def cartanTerm [Fintype I] (κ : I → ℕ) : MvPolynomial I k :=
  ∏ i, MvPolynomial.X i ^ κ i

/-- The Cartan part of a family of PBW coefficients: `∑ c (0, κ, 0) Y ^ κ`. -/
def cartanPart [Fintype I] {w : List I} (c : PBWIndex w → PowerSeries k) :
    PowerSeries (MvPolynomial I k) :=
  PowerSeries.mk fun p ↦ ∑ᶠ κ : I → ℕ, coeff p (c (0, κ, 0)) • cartanTerm κ

/-- The numbers `(s_i • λ | α_j)` of the shifted reflection, from the numbers `μ j = (λ | α_j)`. -/
def dotReflection (D : CartanDatum I) (i : I) (μ : I → k) : I → k := fun j ↦
  μ j - (μ i + (D.d i : k)) * (D.a i j : k)

/-- The shifted reflection of an integral weight, in those numbers. -/
theorem dotReflection_intCast (D : CartanDatum I) (i : I) (l : I → ℤ) :
    dotReflection D i (fun j ↦ ((D.d j * l j : ℤ) : k)) =
      fun j ↦ ((D.d j * (l j - (l i + 1) * D.weightLattice.root i j) : ℤ) : k) := by
  funext j
  have h : ((D.d i : ℤ) : k) * (D.a i j : k) = ((D.d j : ℤ) : k) * (D.a j i : k) := by
    exact_mod_cast congrArg (Int.cast : ℤ → k) (D.symmetrizable i j)
  simp only [dotReflection, CartanDatum.weightLattice]
  push_cast at h ⊢
  linear_combination -((l i : k) + 1) * h

variable [Fintype I] {w : List I}

/-- The value of a monomial. -/
theorem aeval_cartanTerm {A : Type*} [CommRing A] [Algebra k A] (f : I → A) (κ : I → ℕ) :
    MvPolynomial.aeval f (cartanTerm (k := k) κ) = ∏ i, f i ^ κ i := by
  simp [cartanTerm]

/-- The value of a monomial of the Cartan part. -/
theorem cartanEval_term (μ : I → k) (κ : I → ℕ) :
    cartanEval μ (C (cartanTerm κ)) = C (∏ i, μ i ^ κ i) * PowerSeries.X ^ ∑ i, κ i := by
  rw [cartanEval, HAdic.extend_apply_C, aeval_cartanTerm, map_prod,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_pow, map_pow]

/-- Below a given power of `t` finitely many terms of a family tending to zero contribute. -/
theorem finite_support_coeff_le {ι : Type*} {c : ι → PowerSeries k}
    (hc : IsAdicNull (PowerSeries.X : PowerSeries k) c) (N : ℕ) :
    {J | ∃ p < N, coeff p (c J) ≠ 0}.Finite := by
  refine (hc N).subset ?_
  rintro J ⟨p, hp, hne⟩ ⟨y, hy⟩
  rw [hy, smul_eq_mul, coeff_X_pow_mul', if_neg (by omega)] at hne
  exact hne rfl

/-- An algebra map fixing the scalars and `t` takes the Cartan part of a family tending to zero
to the sum of its terms. -/
theorem hasAdicSum_map_cartanPart {c : PBWIndex w → PowerSeries k}
    (hc : IsAdicNull (PowerSeries.X : PowerSeries k) c)
    (φ : PowerSeries (MvPolynomial I k) →ₐ[k] PowerSeries k)
    (hC : ∀ r, φ (PowerSeries.map MvPolynomial.C r) = r) (hX : φ PowerSeries.X = PowerSeries.X) :
    HasAdicSum (PowerSeries.X : PowerSeries k)
      (fun κ : I → ℕ ↦ φ (C (cartanTerm κ)) * c (0, κ, 0)) (φ (cartanPart c)) := by
  classical
  intro N
  have hfin : {κ : I → ℕ | ∃ p < N, coeff p (c (0, κ, 0)) ≠ 0}.Finite :=
    (finite_support_coeff_le hc N).preimage
      (f := fun κ : I → ℕ ↦ ((0, κ, 0) : PBWIndex w)) fun κ _ κ' _ h ↦ congrArg (·.2.1) h
  refine ⟨hfin.toFinset, fun s hs ↦ ?_⟩
  have hterm : ∀ κ : I → ℕ, φ (C (cartanTerm κ)) * c (0, κ, 0) =
      φ (PowerSeries.map MvPolynomial.C (c (0, κ, 0)) * C (cartanTerm κ)) := fun κ ↦ by
    rw [map_mul, hC, mul_comm]
  simp_rw [hterm, ← map_sum, ← map_sub]
  set u := cartanPart c - ∑ κ ∈ s, PowerSeries.map MvPolynomial.C (c (0, κ, 0)) * C (cartanTerm κ)
    with hu
  have hdvd : (PowerSeries.X : PowerSeries (MvPolynomial I k)) ^ N ∣ u := by
    refine X_pow_dvd_iff.2 fun p hp ↦ ?_
    have hs' : (Function.support fun κ : I → ℕ ↦
        coeff p (c (0, κ, 0)) • (cartanTerm κ : MvPolynomial I k)) ⊆ s := fun κ hκ ↦
      hs (hfin.mem_toFinset.2 ⟨p, hp, fun h ↦ hκ (by simp [h])⟩)
    rw [hu, map_sub, cartanPart, coeff_mk, finsum_eq_sum_of_support_subset _ hs', map_sum,
      sub_eq_zero]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [coeff_mul_C, PowerSeries.coeff_map, MvPolynomial.C_mul']
  obtain ⟨v, hv⟩ := hdvd
  refine ⟨φ v, ?_⟩
  rw [hv, map_mul, map_pow, hX, smul_eq_mul]

/-- The value of the Cartan part of a family tending to zero is the sum of its rescaled terms. -/
theorem hasAdicSum_cartanEval_cartanPart {c : PBWIndex w → PowerSeries k}
    (hc : IsAdicNull (PowerSeries.X : PowerSeries k) c) (μ : I → k) :
    HasAdicSum (PowerSeries.X : PowerSeries k)
      (fun κ : I → ℕ ↦ (C (∏ i, μ i ^ κ i) * PowerSeries.X ^ ∑ i, κ i) * c (0, κ, 0))
      (cartanEval μ (cartanPart c)) := by
  simpa only [cartanEval_term] using hasAdicSum_map_cartanPart hc (cartanEval μ)
      (cartanEval_map_C μ)
    (HAdic.extend_X _)

/-- With the variables read at `t`-independent values, the Cartan part sums the unscaled terms. -/
theorem hasAdicSum_mapAlgHom_cartanPart {c : PBWIndex w → PowerSeries k}
    (hc : IsAdicNull (PowerSeries.X : PowerSeries k) c) (μ : I → k) :
    HasAdicSum (PowerSeries.X : PowerSeries k)
      (fun κ : I → ℕ ↦ C (∏ i, μ i ^ κ i) * c (0, κ, 0))
      (mapAlgHom (MvPolynomial.aeval μ) (cartanPart c)) := by
  have hC : ∀ r, mapAlgHom (MvPolynomial.aeval μ) (PowerSeries.map MvPolynomial.C r) = r :=
    fun r ↦ PowerSeries.ext fun p ↦ by simp [mapAlgHom_apply]
  have h := hasAdicSum_map_cartanPart hc (mapAlgHom (MvPolynomial.aeval μ)) hC
    (by simp [mapAlgHom_apply])
  have e : ∀ κ : I → ℕ, mapAlgHom (MvPolynomial.aeval μ) (C (cartanTerm (k := k) κ)) =
      C (∏ i, μ i ^ κ i) := fun κ ↦ by
    rw [mapAlgHom_apply, PowerSeries.map_C, RingHom.coe_coe, aeval_cartanTerm]
  simpa only [e] using h

omit [Fintype I] in
/-- The coefficients of the values are the values of polynomials. -/
theorem exists_coeff_cartanEval (F : PowerSeries (MvPolynomial I k)) (N : ℕ) :
    ∃ P : MvPolynomial I k, ∀ μ, coeff N (cartanEval μ F) = MvPolynomial.eval μ P := by
  refine ⟨coeff N (HAdic.extend (MvPolynomial.aeval fun i ↦
    C (MvPolynomial.X i : MvPolynomial I k) * PowerSeries.X) F), fun μ ↦ ?_⟩
  rw [cartanEval, HAdic.coeff_extend, HAdic.coeff_extend, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have e : (PowerSeries.mapAlgHom (MvPolynomial.aeval μ)).comp
      (MvPolynomial.aeval fun i ↦ C (MvPolynomial.X i : MvPolynomial I k) * PowerSeries.X) =
      MvPolynomial.aeval fun i ↦ C (μ i) * (PowerSeries.X : PowerSeries k) :=
    MvPolynomial.algHom_ext fun i ↦ by
      simp [mapAlgHom_apply]
  rw [← AlgHom.congr_fun e, AlgHom.comp_apply, mapAlgHom_apply, PowerSeries.coeff_map]
  rfl

omit [Fintype I] in
/-- A polynomial family that vanishes at the weights with large coordinates vanishes. -/
theorem eval_eq_zero_of_forall_le [IsDomain k] [CharZero k] (D : CartanDatum I) (b : I → ℤ)
    {P : MvPolynomial I k}
    (h : ∀ l : I → ℤ, b ≤ l → MvPolynomial.eval (fun i ↦ ((D.d i * l i : ℤ) : k)) P = 0) :
    P = 0 := by
  refine MvPolynomial.funext_set (fun i ↦ (fun x : ℤ ↦ ((D.d i * x : ℤ) : k)) '' Set.Ici (b i))
    (fun i ↦ (Set.Ici_infinite _).image fun x _ y _ e ↦ ?_) fun x hx ↦ ?_
  · exact mul_left_cancel₀ (by exact_mod_cast (D.d_pos i).ne') (Int.cast_injective e)
  · choose l hl hl' using fun i ↦ hx i (Set.mem_univ i)
    rw [map_zero, ← show (fun i ↦ ((D.d i * l i : ℤ) : k)) = x from funext hl']
    exact h l hl

omit [Fintype I] in
/-- Series with the same values at the weights with large coordinates have the same values. -/
theorem cartanEval_eq_of_forall_le [IsDomain k] [CharZero k] (D : CartanDatum I) (b : I → ℤ)
    {F G : PowerSeries (MvPolynomial I k)}
    (h : ∀ l : I → ℤ, b ≤ l → cartanEval (fun i ↦ ((D.d i * l i : ℤ) : k)) F =
      cartanEval (fun i ↦ ((D.d i * l i : ℤ) : k)) G) (μ : I → k) :
    cartanEval μ F = cartanEval μ G := by
  refine PowerSeries.ext fun N ↦ ?_
  obtain ⟨P, hP⟩ := exists_coeff_cartanEval F N
  obtain ⟨Q, hQ⟩ := exists_coeff_cartanEval G N
  rw [hP, hQ, show P = Q from sub_eq_zero.1 (eval_eq_zero_of_forall_le D b fun l hl ↦ by
    rw [map_sub, ← hP, ← hQ, h l hl, sub_self])]

end Canon.FormalQuantumGroup

end
