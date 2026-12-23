/-
The R-matrix and the ribbon element of the small quantum group of sl₂.
-/
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.RibbonMap
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Bridge
import Canon.QuantumGroup.SmallSlTwo.Witnesses.RMatrixInverse
import Canon.Models.QuantumSl2.SmallGroupLike

/-!
# The R-matrix `Θ D` and the ribbon element `K⁻¹ u` of `u_ζ(sl₂)`

The R-matrix `SmallSlTwo.rMatrix` is the flip of the inverse of the R-matrix of the small
quotient of `U_q(sl₂)`; it is therefore a universal R-matrix.  The square of the antipode is the
conjugation by `K`, a central group-like element is `1`, and so `K⁻¹ u` is the ribbon element.

## Main results

* `QuantumGroup.SmallSlTwo.isUniversalRMatrix`: the universality.
* `QuantumGroup.SmallSlTwo.isRibbonElement`, `ribbonElement_unique`: the ribbon element and its
  uniqueness.
* `QuantumGroup.SmallSlTwo.balancingElement_eq`: the associated group-like element is `K`.
-/

noncomputable section

open TensorProduct

universe u

namespace QuantumGroup

namespace SmallSlTwo

attribute [local instance] isSmallRoot

variable {k : Type u} [Field k] (ζ : kˣ) (ℓ : ℕ)
  [hodd : Fact (Odd ℓ)] [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

/-- `[n] = ζ^(n-1) (1 + ζ⁻² + ⋯ + ζ^(-2(n-1)))`. -/
theorem balancedInt_eq_pow_mul_qInt (n : ℕ) :
    balancedInt ζ ((n + 1 : ℕ) : ℤ) =
      (ζ : k) ^ n * UqSl2.Gaussian.qInt (UqSl2.qm ζ) (n + 1) := by
  have hsign : ((n + 1 : ℕ) : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by omega)
  rw [balancedInt, UqSl2.Gaussian.qInt, hsign, Int.cast_one, one_mul, Int.natAbs_natCast,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [UqSl2.qm, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
    ← zpow_natCast ζ n, ← zpow_natCast (ζ ^ (-2 : ℤ)) i, ← zpow_mul, ← zpow_add]
  congr 2
  push_cast
  ring

/-- `[n]! = ζ^(n choose 2) (n)!_{ζ⁻²}`. -/
theorem balancedFactorial_eq_pow_mul_qFact (n : ℕ) :
    balancedFactorial ζ n =
      (ζ : k) ^ n.choose 2 * UqSl2.Gaussian.qFact (UqSl2.qm ζ) n := by
  induction n with
  | zero => simp [balancedFactorial, UqSl2.Gaussian.qFact]
  | succ n ih =>
    rw [balancedFactorial, Finset.prod_range_succ, ← balancedFactorial, ih,
      UqSl2.Gaussian.qFact_succ, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl,
      balancedInt_eq_pow_mul_qInt, Nat.choose_succ_succ', Nat.choose_one_right, pow_add]
    ring

/-- The coefficient of `Θ_ζ` is `(-1)^m ζ^(-m(m-1))` times that of the R-matrix of the quotient
of `U_q(sl₂)`. -/
theorem thetaCoeff_eq (m : ℕ) :
    ((ζ : k)⁻¹ - ζ) ^ m / ((ζ : k) ^ (m * (m - 1) / 2) * QuantumGroup.qFactorial ζ m) =
      (-1) ^ m * UqSl2.qm ζ ^ m.choose 2 * UqSl2.rCoeff ζ m := by
  rw [← Nat.choose_two_right, show QuantumGroup.qFactorial ζ m = balancedFactorial ζ m from rfl,
    balancedFactorial_eq_pow_mul_qFact, UqSl2.rCoeff, UqSl2.qm,
    ← neg_sub (ζ : k), neg_pow]
  rw [zpow_neg, Units.val_inv_eq_inv_val, zpow_ofNat, Units.val_pow_eq_pow_val, inv_pow,
    ← pow_mul, ← mul_assoc, ← pow_add, two_mul]
  field_simp

/-- `R_ζ` is the flip of the inverse R-matrix of the quotient of `U_q(sl₂)`, in the present
generators. -/
theorem rMatrix_eq_comm :
    rMatrix ζ ℓ = TensorProduct.comm k _ _
      (Algebra.TensorProduct.map (ofQuotient ζ ℓ) (ofQuotient ζ ℓ)
        ((∑ n ∈ Finset.range ℓ, ((-1) ^ n * UqSl2.qm ζ ^ n.choose 2 * UqSl2.rCoeff ζ n) •
            ((UqSl2.toSmall ζ ℓ (UqSl2.gen .E) ^ n) ⊗ₜ[k]
              (UqSl2.toSmall ζ ℓ (UqSl2.gen .F) ^ n))) * UqSl2.cartanRInv ζ ℓ)) := by
  rw [UqSl2.cartanInv_eq_sum, map_mul, Hopf.comm_mul, rMatrix]
  simp only [map_sum, map_smul, Algebra.TensorProduct.map_tmul, TensorProduct.comm_tmul, map_pow,
    ofQuotient_gen, quotientGen, thetaCoeff_eq]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [UqSl2.qp, Units.val_pow_eq_pow_val, ← pow_mul, mul_assoc, mul_comm j i, mul_comm i]

/-- `ofQuotient` commutes with the coproducts. -/
theorem comul_ofQuotient (a : UqSl2.SmallU ζ ℓ) :
    Coalgebra.comul (R := k) (ofQuotient ζ ℓ a) =
      Algebra.TensorProduct.map (ofQuotient ζ ℓ) (ofQuotient ζ ℓ)
        (Coalgebra.comul (R := k) a) :=
  (CoalgHomClass.map_comp_comul_apply (equivQuotient ζ ℓ).symm a).symm

/-- `ofQuotient` is surjective. -/
theorem ofQuotient_surjective : Function.Surjective (ofQuotient ζ ℓ) :=
  (algEquivQuotient ζ ℓ).symm.surjective

/-- **`R_ζ = Θ D` is a universal R-matrix** of `u_ζ(sl₂)`. -/
theorem isUniversalRMatrix : Hopf.IsUniversalRMatrix k (rMatrix ζ ℓ) := by
  have h0 := UqSl2.isUniversalRMatrix_rMatrix ζ ℓ
  have hR := Hopf.IsUniversalRMatrix.map (A := UqSl2.SmallU ζ ℓ) (B := SmallSlTwo ζ ℓ)
    (R := UqSl2.rMatrix ζ ℓ) (ofQuotient ζ ℓ) h0 (comul_ofQuotient ζ ℓ) fun x => by
      obtain ⟨a, rfl⟩ := ofQuotient_surjective ζ ℓ x
      rw [comul_ofQuotient, Hopf.comm_map (A := UqSl2.SmallU ζ ℓ) (ofQuotient ζ ℓ)
        (Coalgebra.comul (R := k) a), ← map_mul, ← map_mul]
      exact congrArg _ (h0.mul_comul a)
  rw [rMatrix_eq_comm]
  have h2 := congrArg (Algebra.TensorProduct.map (ofQuotient ζ ℓ) (ofQuotient ζ ℓ))
    (UqSl2.thetaInv_mul_cartanInv_mul_rMatrix (q := ζ) (ℓ := ℓ))
  rw [map_mul, map_one] at h2
  refine hR.comm_inv (hR.isUnit.mul_right_cancel ?_) h2
  rw [mul_assoc, h2]
  exact (mul_one _).trans (one_mul _).symm

/-- The square of the antipode is the conjugation by `K`. -/
theorem antipode_antipode_eq (x : SmallSlTwo ζ ℓ) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k x) = K ζ ℓ * x * K ζ ℓ ^ (ℓ - 1) := by
  obtain ⟨y, rfl⟩ : ∃ y, mk ζ ℓ y = x := RingQuot.mkAlgHom_surjective k (rel ζ ℓ) x
  have hSK : HopfAlgebra.antipode k (K ζ ℓ ^ (ℓ - 1)) = K ζ ℓ := by
    have hg : IsGroupLikeElem k (K ζ ℓ) := ⟨counit_K ζ ℓ, comul_K ζ ℓ⟩
    exact left_inv_eq_right_inv (hg.pow (n := ℓ - 1)).antipode_mul_cancel (K_pow_mul_K ζ ℓ)
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      HopfAlgebra.antipode_one, HopfAlgebra.antipode_one, mul_smul_comm, mul_one, smul_mul_assoc,
      K_mul_K_pow]
  | grade1 i =>
    rw [show mk ζ ℓ (FreeAlgebra.ι k i) = ![E ζ ℓ, F ζ ℓ, K ζ ℓ] i by fin_cases i <;> rfl]
    fin_cases i
    · simp [antipode_E, HopfAlgebra.antipode_mul_antidistrib, hSK, mul_assoc]
    · simp [antipode_F, HopfAlgebra.antipode_mul_antidistrib, antipode_K, mul_assoc]
    · simp [antipode_K, hSK, mul_assoc, K_mul_K_pow]
  | mul a b ha hb =>
    rw [map_mul, HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_mul_antidistrib,
      ha, hb]
    simp only [mul_assoc]
    rw [← mul_assoc (K ζ ℓ ^ (ℓ - 1)) (K ζ ℓ), K_pow_mul_K, one_mul]
  | add a b ha hb => simp only [map_add, ha, hb, mul_add, add_mul]

/-- The Drinfeld element conjugates like `K`. -/
theorem drinfeldElement_mul (x : SmallSlTwo ζ ℓ) :
    Hopf.drinfeldElement k (rMatrix ζ ℓ) * x =
      K ζ ℓ * x * K ζ ℓ ^ (ℓ - 1) * Hopf.drinfeldElement k (rMatrix ζ ℓ) := by
  rw [← (isUniversalRMatrix ζ ℓ).antipode_antipode_mul_drinfeldElement, antipode_antipode_eq]

/-- The ribbon element is central. -/
theorem ribbonElement_central (x : SmallSlTwo ζ ℓ) :
    ribbonElement ζ ℓ * x = x * ribbonElement ζ ℓ := by
  rw [ribbonElement, mul_assoc, drinfeldElement_mul]
  simp only [← mul_assoc]
  rw [K_pow_mul_K, one_mul]

/-- The ribbon element is invertible. -/
theorem isUnit_ribbonElement : IsUnit (ribbonElement ζ ℓ) :=
  IsUnit.mul ⟨⟨_, K ζ ℓ, K_pow_mul_K ζ ℓ, K_mul_K_pow ζ ℓ⟩, rfl⟩
    (isUniversalRMatrix ζ ℓ).isUnit_drinfeldElement

/-- `Δ(r) R₂₁ R = r ⊗ r`. -/
theorem comul_ribbonElement_mul :
    Coalgebra.comul (R := k) (ribbonElement ζ ℓ) *
        (TensorProduct.comm k _ _ (rMatrix ζ ℓ) * rMatrix ζ ℓ) =
      ribbonElement ζ ℓ ⊗ₜ[k] ribbonElement ζ ℓ := by
  rw [ribbonElement, Bialgebra.comul_mul, mul_assoc,
    (isUniversalRMatrix ζ ℓ).comul_drinfeldElement_mul, Bialgebra.comul_pow, comul_K,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul]

/-- `ε(r) = 1`. -/
theorem counit_ribbonElement : Coalgebra.counit (R := k) (ribbonElement ζ ℓ) = 1 :=
  (isUniversalRMatrix ζ ℓ).counit_eq_one_of_comul_mul (isUnit_ribbonElement ζ ℓ)
    (comul_ribbonElement_mul ζ ℓ)

/-- For `ℓ = 1` every element is a scalar. -/
theorem eq_algebraMap_of_order_one (h1 : ℓ = 1) (x : SmallSlTwo ζ ℓ) :
    x = algebraMap k _ (Coalgebra.counit (R := k) x) := by
  have hp : ∀ y : SmallSlTwo ζ ℓ, y ^ ℓ = y := fun y =>
    (congrArg (y ^ ·) h1).trans (pow_one y)
  have h : AlgHom.id k (SmallSlTwo ζ ℓ) =
      (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k _) :=
    algHom_ext ζ ℓ (by simpa [counit_E, hp] using E_pow ζ ℓ)
      (by simpa [counit_F, hp] using F_pow ζ ℓ) (by simpa [counit_K, hp] using K_pow ζ ℓ)
  exact DFunLike.congr_fun h x

/-- A central element `c` with `Δ c = c ⊗ c` and `ε c = 1` is `1`. -/
theorem eq_one_of_central_of_isGroupLike {c : SmallSlTwo ζ ℓ}
    (hc : ∀ x, c * x = x * c) (hg : IsGroupLikeElem k c) : c = 1 := by
  by_cases h1 : ℓ = 1
  · rw [eq_algebraMap_of_order_one ζ ℓ h1 c, hg.counit_eq_one, map_one]
  · have h2 : 2 ≤ ℓ := by have := order_pos ℓ; omega
    have := UqSl2.SmallGroupLike.eq_one_of_commute_of_comul (q := ζ) hodd.out h2
      (equivQuotient ζ ℓ c)
      (fun y => by
        obtain ⟨a, rfl⟩ := (equivQuotient ζ ℓ).surjective y
        show equivQuotient ζ ℓ c * equivQuotient ζ ℓ a = equivQuotient ζ ℓ a * equivQuotient ζ ℓ c
        rw [← map_mul, hc, map_mul])
      (by rw [← CoalgHomClass.map_comp_comul_apply, hg.comul_eq_tmul_self, TensorProduct.map_tmul]
          rfl)
      (by rw [CoalgHomClass.counit_comp_apply, hg.counit_eq_one])
    exact (algEquivQuotient ζ ℓ).injective (by simpa using this)

/-- For `a`, `b` central with `Δ a (R₂₁ R) = a ⊗ a` and `(R₂₁ R) Δ b = b ⊗ b`, `ε` both `1`, `a`
invertible, one has `a = b`. -/
theorem eq_of_twisted {a b : SmallSlTwo ζ ℓ} (ha : IsUnit a) (hac : ∀ x, a * x = x * a)
    (hbc : ∀ x, b * x = x * b)
    (haε : Coalgebra.counit (R := k) a = 1) (hbε : Coalgebra.counit (R := k) b = 1)
    (haΔ : Coalgebra.comul (R := k) a * (TensorProduct.comm k _ _ (rMatrix ζ ℓ) * rMatrix ζ ℓ) =
      a ⊗ₜ[k] a)
    (hbΔ : TensorProduct.comm k _ _ (rMatrix ζ ℓ) * rMatrix ζ ℓ * Coalgebra.comul (R := k) b =
      b ⊗ₜ[k] b) : a = b := by
  obtain ⟨w, rfl⟩ := ha
  set c : SmallSlTwo ζ ℓ := ↑w⁻¹ * b with hcdef
  have hwc : ∀ x : SmallSlTwo ζ ℓ, (↑w⁻¹ : SmallSlTwo ζ ℓ) * x = x * ↑w⁻¹ := fun x => by
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, hac, mul_assoc, Units.mul_inv, mul_one]
  have hmul : (w : SmallSlTwo ζ ℓ) * c = b := by rw [hcdef, Units.mul_inv_cancel_left]
  have hΔ : Coalgebra.comul (R := k) c = c ⊗ₜ[k] c := by
    have hu : IsUnit ((w : SmallSlTwo ζ ℓ) ⊗ₜ[k] (w : SmallSlTwo ζ ℓ)) :=
      Units.isUnit ⟨(w : SmallSlTwo ζ ℓ) ⊗ₜ[k] (w : SmallSlTwo ζ ℓ),
        (↑w⁻¹ : SmallSlTwo ζ ℓ) ⊗ₜ[k] (↑w⁻¹ : SmallSlTwo ζ ℓ),
        by rw [Algebra.TensorProduct.tmul_mul_tmul, Units.mul_inv, Algebra.TensorProduct.one_def],
        by rw [Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul, Algebra.TensorProduct.one_def]⟩
    refine hu.mul_left_cancel ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, hmul, ← hbΔ, ← haΔ,
      ← (isUniversalRMatrix ζ ℓ).comm_mul_mul_comul, mul_assoc, ← Bialgebra.comul_mul, hmul]
  have hε : Coalgebra.counit (R := k) c = 1 := by
    have h := congrArg (Coalgebra.counit (R := k)) hmul
    rwa [Bialgebra.counit_mul, haε, hbε, one_mul] at h
  have hcc : ∀ x, c * x = x * c := fun x => by
    rw [hcdef, mul_assoc, hbc, ← mul_assoc, hwc, mul_assoc]
  rw [← hmul, eq_one_of_central_of_isGroupLike ζ ℓ hcc ⟨hε, hΔ⟩, mul_one]

/-- `S(r) = r`. -/
theorem antipode_ribbonElement :
    HopfAlgebra.antipode k (ribbonElement ζ ℓ) = ribbonElement ζ ℓ := by
  have hR := isUniversalRMatrix ζ ℓ
  have hg : IsGroupLikeElem k (K ζ ℓ) := ⟨counit_K ζ ℓ, comul_K ζ ℓ⟩
  have hS : HopfAlgebra.antipode k (ribbonElement ζ ℓ) =
      HopfAlgebra.antipode k (Hopf.drinfeldElement k (rMatrix ζ ℓ)) * K ζ ℓ := by
    rw [ribbonElement, HopfAlgebra.antipode_mul_antidistrib,
      left_inv_eq_right_inv (hg.pow (n := ℓ - 1)).antipode_mul_cancel (K_pow_mul_K ζ ℓ)]
  refine (eq_of_twisted ζ ℓ (isUnit_ribbonElement ζ ℓ) (ribbonElement_central ζ ℓ)
    (Hopf.antipode_central hR.antipode_bijective.2 (ribbonElement_central ζ ℓ))
    (counit_ribbonElement ζ ℓ) (by rw [HopfAlgebra.counit_antipode, counit_ribbonElement])
    (comul_ribbonElement_mul ζ ℓ) ?_).symm
  rw [hS, Bialgebra.comul_mul, ← mul_assoc,
    hR.comm_mul_mul_comul_antipode_drinfeldElement, comul_K, Algebra.TensorProduct.tmul_mul_tmul]

/-- **`r = K⁻¹ u` is a ribbon element** of `u_ζ(sl₂)` with `R_ζ`. -/
theorem isRibbonElement : Hopf.IsRibbonElement k (rMatrix ζ ℓ) (ribbonElement ζ ℓ) :=
  (isUniversalRMatrix ζ ℓ).isRibbonElement_of_antipode_eq (isUnit_ribbonElement ζ ℓ)
    (ribbonElement_central ζ ℓ) (comul_ribbonElement_mul ζ ℓ) (antipode_ribbonElement ζ ℓ)

/-- The ribbon element of `R_ζ` is unique. -/
theorem ribbonElement_unique {v : SmallSlTwo ζ ℓ}
    (hv : Hopf.IsRibbonElement k (rMatrix ζ ℓ) v) : v = ribbonElement ζ ℓ :=
  eq_of_twisted ζ ℓ hv.isUnit_ribbon hv.central (ribbonElement_central ζ ℓ) hv.counit_eq
    (counit_ribbonElement ζ ℓ) hv.comul_mul
    (by rw [(isUniversalRMatrix ζ ℓ).comm_mul_mul_comul, comul_ribbonElement_mul])

/-- The group-like element `u r⁻¹` associated with the ribbon element is `K`. -/
theorem balancingElement_eq :
    Hopf.balancingElement k (rMatrix ζ ℓ) (ribbonElement ζ ℓ) = K ζ ℓ := by
  refine (isUnit_ribbonElement ζ ℓ).mul_right_cancel ?_
  rw [Hopf.balancingElement_mul (isUnit_ribbonElement ζ ℓ), ribbonElement, ← mul_assoc,
    K_mul_K_pow, one_mul]

end SmallSlTwo

end QuantumGroup

end
