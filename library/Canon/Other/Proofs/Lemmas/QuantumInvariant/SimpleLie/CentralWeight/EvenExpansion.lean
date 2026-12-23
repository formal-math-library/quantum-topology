import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.EvenMonomials
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.Approximant
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.Scalar

/-!
# Approximants from expansions in the even monomials

The even monomial `F^(m) K_m Q^ev(κ) E^(n)` has diagonal entry at a highest weight vector zero
unless `m` and `n` vanish, and then the product of the binomials at the weight. So an element of
the core subalgebra that is a sum over `k` of combinations of these monomials, with coefficients
at the `(0, κ, 0)` divisible by `(q; q)_k` and by `(q; q)_κ`, has a Cartan part with approximants.

## Main statements

* `Canon.FormalQuantumGroup.LatticeRep.IsHighest.rootEntry_evenMonomial`: the diagonal entries.
* `Canon.FormalQuantumGroup.exists_approximant_cartanPart`: the approximants.
-/

noncomputable section

open PowerSeries
open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}

namespace LatticeRep

variable {c : ℂ} {n : ℕ} (Λ : LatticeRep D c d n)

omit [Fintype I] [DecidableEq I] in
/-- A representation taking values in constants applies coefficientwise to a series. -/
theorem extend_action_mapAlgHom {B : Type*} [Ring B] [Algebra ℂ B] (ρ : B →ₐ[ℂ] Free I ℂ)
    (g : B →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hg : ∀ x, Λ.action (ρ x) = C (g x))
    (u : PowerSeries B) :
    HAdic.extend Λ.toMatrixRep.action (mapAlgHom ρ u) = mapAlgHom g u := by
  refine PowerSeries.ext fun N ↦ ?_
  rw [HAdic.coeff_extend, Finset.sum_eq_single (N, 0)]
  · simp [mapAlgHom_apply, hg]
  · intro p hp hne
    have : p.2 ≠ 0 := fun h ↦
      hne (Prod.ext (by simpa [h] using Finset.HasAntidiagonal.mem_antidiagonal.1 hp) h)
    simp [mapAlgHom_apply, hg, coeff_C, this]
  · simp

/-- An even Cartan monomial acts diagonally, by the binomials at the weights. -/
theorem toHom_evenCartanMonomial (hd : ∀ i, (d i : ℂ) = D.d i) (κ : I → ℕ) :
    Λ.toMatrixRep.toHom (evenCartanMonomial D.a d (Matrix.diagonal fun i ↦ (d i : ℂ)) κ) =
      mapAlgHom (Matrix.diagonalAlgHom ℂ)
        (∏ i, evenCartanSeries (D.d i : ℂ)
          (fun a ↦ (Λ.weight a i : ℂ) * D.d i : Fin n → ℂ) (κ i)) := by
  rw [evenCartanMonomial]
  refine (Finset.map_noncommProd _ _ _ Λ.toMatrixRep.toHom).trans ?_
  refine (Finset.noncommProd_congr rfl (g := fun i ↦ mapAlgHom (Matrix.diagonalAlgHom ℂ)
    (evenCartanSeries (D.d i : ℂ) (fun a ↦ (Λ.weight a i : ℂ) * D.d i : Fin n → ℂ) (κ i)))
    (fun i _ ↦ ?_) _).trans ?_
  · have hρ : cartanRow (Matrix.diagonal fun j ↦ (d j : ℂ)) i =
        (Polynomial.aeval (freeH i) : Polynomial ℂ →ₐ[ℂ] Free I ℂ)
          ((D.d i : ℂ) • Polynomial.X) := by
      simp [cartanRow, Matrix.diagonal_apply, ite_smul, hd]
    rw [MatrixRep.toHom_mk, hρ, ← mapAlgHom_evenCartanSeries, hd,
      extend_action_mapAlgHom Λ _
        ((Matrix.diagonalAlgHom ℂ).comp
          (Polynomial.aeval (fun a ↦ (Λ.weight a i : ℂ) : Fin n → ℂ)))]
    · rw [mapAlgHom_evenCartanSeries, mapAlgHom_evenCartanSeries]
      congr 1
      ext a b
      rcases eq_or_ne a b with rfl | hab <;> simp [*, mul_comm]
    · intro x
      induction x using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq]
      | monomial m r =>
        rw [Polynomial.aeval_monomial, map_mul, map_pow, AlgHom.commutes, Λ.action_H,
          AlgHom.comp_apply, Polynomial.aeval_monomial, map_mul, map_pow, AlgHom.commutes,
          map_mul, map_pow]
        rw [PowerSeries.algebraMap_apply]
        rfl
  · exact (Finset.map_noncommProd _
      (fun i ↦ evenCartanSeries (D.d i : ℂ)
        (fun a ↦ (Λ.weight a i : ℂ) * D.d i : Fin n → ℂ) (κ i))
      (fun _ _ _ _ _ ↦ Commute.all _ _) (mapAlgHom (Matrix.diagonalAlgHom ℂ))).symm.trans
        (by rw [Finset.noncommProd_eq_prod])

/-- The diagonal entry of an even monomial at a highest weight vector. -/
theorem IsHighest.entry_evenMonomial {top : Fin n} {l : I → ℤ} {Λ : LatticeRep D c d n}
    (hΛ : Λ.IsHighest top l) (h : IsStandardData D d w) (J : PBWIndex w) :
    matrixEntry top top (Λ.toMatrixRep.toHom (evenMonomial D d w J)) =
      if J.1 = 0 ∧ J.2.2 = 0 then ∏ i, evenBinomialValue (D.d i) (J.2.1 i) (l i) else 0 := by
  classical
  obtain ⟨m, κ, q⟩ := J
  dsimp only
  have hD := h.isFiniteType
  have hT : ∀ i, ∃ f : FormalQuantumGroup D.a d →ₐ[ℂ] FormalQuantumGroup D.a d, ∀ u,
      f (FormalQuantumGroup.mk D.a d u) =
        FormalQuantumGroup.mk D.a d (HAdic.extend (braidSymmetry D.a d i) u) := fun i ↦ by
    obtain ⟨T, hT⟩ := exists_braidSymmetry_hom_of_scaling hD (one_ne_zero (α := ℂ))
      (fun j ↦ by rw [one_mul]; exact h.coe_scaling j) i
    exact ⟨T.restrictScalars ℂ, hT⟩
  rw [evenMonomial, map_mul, map_mul, toHom_evenCartanMonomial Λ (fun i ↦ h.coe_scaling i)]
  set P := mapAlgHom (Matrix.diagonalAlgHom ℂ : (Fin n → ℂ) →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (∏ i, evenCartanSeries (D.d i : ℂ)
    (fun a ↦ (Λ.weight a i : ℂ) * D.d i : Fin n → ℂ) (κ i)) with hP
  have hoff : ∀ a b, a ≠ b → matrixEntry a b P = 0 := fun a b hab ↦ by
    refine PowerSeries.ext fun p ↦ ?_
    simp [hP, coeff_matrixEntry, mapAlgHom_apply, Matrix.diagonal_apply_ne _ hab]
  by_cases hq : q = 0
  · subst hq
    rw [pbwMonomial_zero, map_one, mul_one, matrixEntry_mul, Finset.sum_eq_single top
      (fun a _ ha ↦ by rw [hoff a top ha, mul_zero]) (by simp)]
    by_cases hm : m = 0
    · subst hm
      rw [if_pos ⟨rfl, rfl⟩, pbwMonomial_zero, map_one]
      have hdiag : ∀ u : PowerSeries (Fin n → ℂ),
          matrixEntry top top (mapAlgHom (Matrix.diagonalAlgHom ℂ) u) =
            mapAlgHom (Pi.evalAlgHom ℂ (fun _ : Fin n ↦ ℂ) top) u := fun u ↦
        PowerSeries.ext fun p ↦ by simp [coeff_matrixEntry, mapAlgHom_apply]
      rw [show matrixEntry top top (1 : PowerSeries (Matrix (Fin n) (Fin n) ℂ)) = 1 by
          ext (_ | p) <;> simp [coeff_matrixEntry],
        one_mul, hP, hdiag, map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [mapAlgHom_evenCartanSeries, Pi.evalAlgHom_apply, hΛ.weight_top]
    · rw [if_neg fun e ↦ hm e.1]
      suffices matrixEntry top top (Λ.toMatrixRep.toHom (pbwMonomial D d w m 0 0)) = 0 by
        rw [this, zero_mul]
      by_contra hne
      have e := Λ.weight_eq_add_of_entry_ne_zero
        (H_mul_pbwMonomial_of_descent hT w m 0 0) hne
      rw [left_eq_add] at e
      refine hm ((sum_wordRoot_nonneg h.isLongestWord.1 hD m).2 ?_)
      simpa using hD.eq_zero_of_rootHom_eq_zero e
  · rw [if_neg fun e ↦ hq e.2, matrixEntry_mul, Finset.sum_eq_zero fun a _ ↦ ?_]
    obtain ⟨h0, h1⟩ := sum_wordRoot_nonneg h.isLongestWord.1 hD q
    rw [hΛ.entry_eq_zero_of_pos hD h0 (fun e ↦ hq (h1 e))
      (fun j ↦ by simpa using H_mul_pbwMonomial_of_descent hT w 0 q 0 j), mul_zero]

/-- The diagonal entry of an even monomial in `U_√ℏ` at a highest weight vector. -/
theorem IsHighest.rootEntry_evenMonomial {top : Fin n} {l : I → ℤ} {Λ : LatticeRep D c d n}
    (hΛ : Λ.IsHighest top l) (h : IsStandardData D d w) (J : PBWIndex w) :
    Λ.toMatrixRep.rootEntry top top (rootLeg D.a d 0 (evenMonomial D d w J)) =
      if J.1 = 0 ∧ J.2.2 = 0 then
        ∏ i, HAdic.squareParameter (k := ℂ) (evenBinomialValue (D.d i) (J.2.1 i) (l i))
      else 0 := by
  rw [MatrixRep.rootEntry_rootLeg, hΛ.entry_evenMonomial h J]
  split_ifs <;> simp [map_prod]

end LatticeRep

omit [DecidableEq I] in
/-- The scaling factor of the binomials is that of the monomial of index `(0, κ, 0)`. -/
theorem pbwScale_cartan (κ : I → ℕ) : pbwScale D ((0, κ, 0) : PBWIndex w) = D.binomialScale κ := by
  simp [pbwScale, CartanDatum.binomialScale, qPochhammer]

open HabiroRing in
/-- **Approximants of the Cartan part**: `y` is the sum over `k` of the combinations `a k` of the
even monomials. -/
theorem exists_approximant_cartanPart (h : IsStandardData D d w) {v : (HabiroRing ℤ)ˣ}
    (hv : (v : HabiroRing ℤ) = HabiroRing.q ℤ) {e : (Fin 1 → PBWIndex w) → PowerSeries ℂ}
    (he : IsAdicNull (X : PowerSeries ℂ) e) {y : RootPower D.a d 1}
    (hy : HasAdicSum (X : PowerSeries ℂ) (fun J ↦ e J • coreTensorBasis D d w h J) y)
    {a : ℕ → PBWIndex w →₀ ℤ[T;T⁻¹]}
    (ha : HasAdicSum (X : PowerSeries ℂ) (fun k ↦ (a k).sum fun J r ↦
      parameterHom r • rootLeg D.a d (0 : Fin 1) (evenMonomial D d w J)) y)
    (h1 : ∀ k κ, qPochhammer (T 2) k ∣ a k (0, κ, 0))
    (h2 : ∀ k κ, D.binomialScale κ ∣ a k (0, κ, 0)) :
    ∃ g : ℕ → AddMonoidAlgebra (HabiroRing ℤ) (I →₀ ℤ),
      (∀ M, ∀ᶠ n in Filter.atTop, g (n + 1) - g n ∈ D.rootPochhammerIdeal (v ^ 2) M) ∧
      (∀ M, ∀ᶠ n in Filter.atTop, (X : PowerSeries (MvPolynomial I ℂ)) ^ M ∣
        cartanPart (fun J ↦ e fun _ ↦ J) - D.cartanSeries ℂ
          (AddMonoidAlgebra.mapRingHom (I →₀ ℤ)
            (seriesValue (constantCoeff_parameterHom_T 1)) (g n))) ∧
      ∀ x M, ∀ᶠ n in Filter.atTop, (X : PowerSeries ℂ) ^ M ∣
        cartanEval (fun i ↦ ((D.d i * (x - D.weylVector) i : ℤ) : ℂ))
            (cartanPart fun J ↦ e fun _ ↦ J) -
          D.weightValue (rootParameter ℂ) x
            (AddMonoidAlgebra.mapRingHom (I →₀ ℤ)
              (seriesValue (constantCoeff_parameterHom_T 1)) (g n)) := by
  classical
  have hinj : Function.Injective fun κ : I → ℕ ↦ ((0, κ, 0) : PBWIndex w) :=
    fun κ κ' e ↦ congrArg (·.2.1) e
  refine CartanDatum.exists_approximant hv
    (a := fun k ↦ (a k).comapDomain _ hinj.injOn) (fun k κ ↦ h1 k κ) (fun k κ ↦ h2 k κ)
    fun l hl ↦ ?_
  obtain ⟨n, Λ, top, hΛ⟩ := exists_isHighest (D := D) (d := d) (c := (1 : ℂ)) h.isFiniteType
    one_ne_zero (fun i ↦ by rw [one_mul]; exact h.coe_scaling i) (l := l) hl
  have hF := rootEntry_eq_cartanEval_cartanPart hΛ h he hy
  rw [show (fun j ↦ (d j : ℂ) * (l j : ℂ)) = fun i ↦ ((D.d i * l i : ℤ) : ℂ) from
    funext fun i ↦ by rw [h.coe_scaling]; push_cast; rfl] at hF
  rw [← hF]
  refine (iff_of_eq (congrArg (fun f ↦ HasAdicSum (X : PowerSeries ℂ) f _) (funext fun k ↦ ?_))).1
    (ha.map (Λ.toMatrixRep.rootEntry top top))
  simp only [Finsupp.sum, map_sum, map_smul, hΛ.rootEntry_evenMonomial h, smul_eq_mul,
    Finsupp.comapDomain_support, Finsupp.comapDomain_apply]
  rw [← Finset.sum_preimage (fun κ : I → ℕ ↦ ((0, κ, 0) : PBWIndex w)) (a k).support hinj.injOn _
    fun J _ hJ ↦ ?_]
  · exact Finset.sum_congr rfl fun κ _ ↦ by rw [if_pos ⟨rfl, rfl⟩]
  · rw [if_neg, mul_zero]
    exact fun e ↦ hJ ⟨J.2.1, Prod.ext e.1.symm (Prod.ext rfl e.2.symm)⟩

end Canon.FormalQuantumGroup

end
