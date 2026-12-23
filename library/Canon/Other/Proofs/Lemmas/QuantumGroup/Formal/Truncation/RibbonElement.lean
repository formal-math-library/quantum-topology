import Canon.Other.Proofs.HopfAlgebra.Ribbon
import Canon.Other.Proofs.Lemmas.HopfAlgebra.Monodromy
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.Classical
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.Ribbon

/-!
# The ribbon element of the truncated quantum group

The quotient of the two central elements `g⁻¹ u` and `S u g` of `U_ℏ / ℏ ^ N` is group-like with
constant term one, so it is one, and `g⁻¹ u` is a ribbon element whose balanced element is `g`.

## Main definitions

* `Canon.FormalQuantumGroup.truncRibbon`: the element `g⁻¹ u`.

## Main statements

* `Canon.FormalQuantumGroup.antipode_truncRibbon`: `S u g = g⁻¹ u`.
* `Canon.FormalQuantumGroup.isRibbonElement_truncRibbon`,
  `Canon.FormalQuantumGroup.balancedElement_truncRibbon`.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} [IsSymmetrisedCartan D.a d] (N : ℕ)
  (h : IsStandardData D d w)

/-- The element `g⁻¹ u` of the truncation. -/
def truncRibbon : Truncation D.a d N := truncBalanced D d w N (-1) * truncDrinfeld N h

variable {N}

omit [DecidableEq I] [CharZero k] [IsSymmetrisedCartan D.a d] in
/-- The powers of the balanced element have constant term one. -/
theorem truncClassical_truncBalanced (e : ℤ) :
    truncClassical D.a d N (truncBalanced D d w (N + 1) e) = 1 := by
  rw [truncBalanced, truncClassical_truncMk, balancedSeries, expSeries,
    ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
  simp

omit [CharZero k] in
/-- The Drinfeld element and its antipode have constant term one. -/
theorem truncClassical_truncDrinfeld :
    truncClassical D.a d N (truncDrinfeld (N + 1) h) = 1 ∧
      truncClassical D.a d N
        (HopfAlgebra.antipode (TruncScalar k (N + 1)) (truncDrinfeld (N + 1) h)) = 1 := by
  have hc : constantCoeff (rMatrixSeries D d w h) = 1 := by
    simp [rMatrixSeries, cartanFactor, expSeries]
  obtain ⟨r, hr⟩ : ∃ r, rMatrixSeries D d w h = X * r + 1 :=
    ⟨_, (eq_X_mul_shift_add_const _).trans (by rw [hc, map_one])⟩
  set p := truncParam k (N + 1)
  have hR : truncR (N + 1) h =
      algebraMap (TruncScalar k (N + 1)) _ p * truncSquare D.a d (N + 1) r + 1 := by
    rw [truncR, hr, map_add, map_mul, map_one, truncSquare, truncEval_X]
  obtain ⟨y, hy⟩ : ∃ y, truncDrinfeld (N + 1) h = p • y + 1 := by
    refine ⟨drinfeldElement (truncSquare D.a d (N + 1) r), ?_⟩
    rw [truncDrinfeld, hR, ← Algebra.smul_def]
    simp [drinfeldElement, Algebra.TensorProduct.one_def, HopfAlgebra.antipode_one]
  have hp : ∀ z : Truncation D.a d (N + 1), truncClassical D.a d N (p • z) = 0 := fun z ↦ by
    rw [Algebra.smul_def]
    simpa using truncClassical_param_pow_mul one_ne_zero z
  refine ⟨?_, ?_⟩
  · rw [hy, map_add, hp, map_one, zero_add]
  · rw [hy, map_add, map_smul, HopfAlgebra.antipode_one, map_add, hp, map_one, zero_add]

omit [CharZero k] in
/-- The ribbon element is central. -/
theorem commute_truncRibbon (x : Truncation D.a d N) : Commute (truncRibbon N h) x :=
  commute_balanced_mul_drinfeld h x

omit [CharZero k] in
theorem counit_truncRibbon :
    Coalgebra.counit (R := TruncScalar k N) (truncRibbon N h) = 1 := by
  rw [truncRibbon, Bialgebra.counit_mul, counit_truncBalanced, truncDrinfeld,
    (isUniversalRMatrix_truncR N h).counit_drinfeldElement, one_mul]

omit [CharZero k] in
theorem monodromy_mul_comul_truncRibbon :
    monodromy (truncR N h) * Coalgebra.comul (truncRibbon N h) =
      truncRibbon N h ⊗ₜ[TruncScalar k N] truncRibbon N h := by
  have hR := isUniversalRMatrix_truncR N h
  rw [hR.monodromy_mul_comul_comm, truncRibbon, Bialgebra.comul_mul, comul_truncBalanced,
    mul_assoc, truncDrinfeld, hR.comul_drinfeldElement_mul, Algebra.TensorProduct.tmul_mul_tmul]

omit [CharZero k] in
theorem comul_antipode_truncRibbon_mul :
    Coalgebra.comul (HopfAlgebra.antipode (TruncScalar k N) (truncRibbon N h)) *
        monodromy (truncR N h) =
      HopfAlgebra.antipode (TruncScalar k N) (truncRibbon N h) ⊗ₜ[TruncScalar k N]
        HopfAlgebra.antipode (TruncScalar k N) (truncRibbon N h) := by
  have hR := isUniversalRMatrix_truncR N h
  have e := congrArg (fun z ↦ tensorFlip (TruncScalar k N)
    (TensorProduct.map (HopfAlgebra.antipode (TruncScalar k N))
      (HopfAlgebra.antipode (TruncScalar k N)) z))
    (monodromy_mul_comul_truncRibbon h)
  simp only [map_antipode_mul, hR.map_antipode_monodromy, map_mul,
    TensorProduct.map_tmul,
    show ∀ z, tensorFlip (TruncScalar k N) (tensorFlip (TruncScalar k N) z) =
      (z : Truncation D.a d N ⊗[TruncScalar k N] Truncation D.a d N)
        from fun z ↦ TensorProduct.comm_comm _ _ _ z] at e
  simpa [comul_antipode, tensorFlip] using e

/-- `S u g = g⁻¹ u`. -/
theorem antipode_truncRibbon :
    HopfAlgebra.antipode (TruncScalar k N) (truncRibbon N h) = truncRibbon N h := by
  cases N with
  | zero =>
    have h0 := congrArg (algebraMap (TruncScalar k 0) (Truncation D.a d 0))
      (show (1 : TruncScalar k 0) = 0 by simpa using truncParam_pow (k := k) (N := 0))
    rw [map_one, map_zero] at h0
    exact eq_of_zero_eq_one h0.symm _ _
  | succ N =>
    set v := truncRibbon (N + 1) h with hv
    have hR := isUniversalRMatrix_truncR (N + 1) h
    obtain ⟨u, hu⟩ := hR.isUnit_drinfeldElement
    have hSv : IsUnit (HopfAlgebra.antipode (TruncScalar k (N + 1)) v) := by
      rw [hv, truncRibbon, HopfAlgebra.antipode_mul_antidistrib, antipode_truncBalanced, neg_neg]
      refine IsUnit.mul ?_ ⟨⟨_, _, truncBalanced_mul_neg (N + 1) 1,
        truncBalanced_neg_mul (N + 1) 1⟩, rfl⟩
      rw [truncDrinfeld, ← hu]
      exact ⟨⟨_, HopfAlgebra.antipode _ (↑u⁻¹ : Truncation D.a d (N + 1)),
        by rw [← HopfAlgebra.antipode_mul_antidistrib, Units.inv_mul, HopfAlgebra.antipode_one],
        by rw [← HopfAlgebra.antipode_mul_antidistrib, Units.mul_inv,
          HopfAlgebra.antipode_one]⟩, rfl⟩
    obtain ⟨s, hs⟩ := hSv
    set c := v * ↑s⁻¹ with hc
    have hSc : ∀ x, Commute (HopfAlgebra.antipode (TruncScalar k (N + 1)) v) x := fun x ↦ by
      rw [hv, truncRibbon, HopfAlgebra.antipode_mul_antidistrib, antipode_truncBalanced, neg_neg]
      exact commute_antipode_drinfeld_mul_balanced h x
    have hcs : c * s = v := Units.inv_mul_cancel_right v s
    have hcen : ∀ x, Commute c x := fun x ↦
      (commute_truncRibbon h x).mul_left ((hs.symm ▸ hSc x).units_inv_left)
    have hcl : truncClassical D.a d N c = 1 := by
      have e₁ : truncClassical D.a d N v = 1 := by
        rw [hv, truncRibbon, map_mul, truncClassical_truncBalanced,
          (truncClassical_truncDrinfeld h).1, one_mul]
      have e₂ : truncClassical D.a d N (s : Truncation D.a d (N + 1)) = 1 := by
        rw [hs, hv, truncRibbon, HopfAlgebra.antipode_mul_antidistrib, antipode_truncBalanced,
          map_mul,
          truncClassical_truncBalanced, (truncClassical_truncDrinfeld h).2, one_mul]
      have e := congrArg (truncClassical D.a d N) hcs
      rwa [map_mul, e₁, e₂, mul_one] at e
    have hg : IsGroupLikeElem (TruncScalar k (N + 1)) c := by
      refine ⟨?_, ?_⟩
      · have e := congrArg (Coalgebra.counit (R := TruncScalar k (N + 1))) hcs
        rwa [Bialgebra.counit_mul, hs, HopfAlgebra.counit_antipode, counit_truncRibbon,
          mul_one] at e
      · refine ((Units.map (Algebra.TensorProduct.includeLeft (R := TruncScalar k (N + 1))
          (S := TruncScalar k (N + 1)) (B := Truncation D.a d (N + 1))).toMonoidHom s *
          Units.map (Algebra.TensorProduct.includeRight (R := TruncScalar k (N + 1))
          (A := Truncation D.a d (N + 1))).toMonoidHom s).mul_left_inj).1 ?_
        simp only [Units.val_mul, Units.coe_map, AlgHom.toRingHom_eq_coe]
        change _ * (((s : Truncation D.a d (N + 1)) ⊗ₜ 1) * (1 ⊗ₜ (s : Truncation D.a d (N + 1)))) =
          c ⊗ₜ c * (((s : Truncation D.a d (N + 1)) ⊗ₜ 1) * (1 ⊗ₜ (s : Truncation D.a d (N + 1))))
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hcs]
        rw [hs, ← comul_antipode_truncRibbon_mul, ← mul_assoc, ← hs, ← Bialgebra.comul_mul, hcs,
          ← hR.monodromy_mul_comul_comm, monodromy_mul_comul_truncRibbon]
    rw [← hs, ← one_mul (s : Truncation D.a d (N + 1)),
      ← eq_one_of_isGroupLikeElem_of_central h hg hcen hcl]
    exact hcs

/-- `g⁻¹ u` is a ribbon element. -/
theorem isRibbonElement_truncRibbon : IsRibbonElement (truncR N h) (truncRibbon N h) where
  isUniversalRMatrix := isUniversalRMatrix_truncR N h
  mem_center x := (commute_truncRibbon h x).eq
  mul_self := by
    have hS : HopfAlgebra.antipode (TruncScalar k N) (truncDrinfeld N h) =
        truncRibbon N h * truncBalanced D d w N (-1) := by
      conv_rhs => rw [← antipode_truncRibbon h, truncRibbon, HopfAlgebra.antipode_mul_antidistrib,
        antipode_truncBalanced, neg_neg, mul_assoc, truncBalanced_mul_neg, mul_one]
    have hu : truncDrinfeld N h = truncBalanced D d w N 1 * truncRibbon N h := by
      rw [truncRibbon, ← mul_assoc, truncBalanced_mul_neg, one_mul]
    have hvg := (commute_truncRibbon h (truncBalanced D d w N 1)).eq
    rw [← truncDrinfeld, hS, hu]
    rw [← hvg, mul_assoc, ← mul_assoc (truncBalanced D d w N 1), ← hvg, mul_assoc,
      truncBalanced_mul_neg, mul_one]
  antipode_eq := antipode_truncRibbon h
  counit_eq := counit_truncRibbon h
  monodromy_mul_comul := monodromy_mul_comul_truncRibbon h

/-- The balanced element of the ribbon element is `g`. -/
theorem balancedElement_truncRibbon :
    balancedElement (isRibbonElement_truncRibbon (N := N) h) = truncBalanced D d w N 1 := by
  rw [balancedElement, Units.mul_inv_eq_iff_eq_mul, IsUnit.unit_spec, truncRibbon, ← mul_assoc,
    truncBalanced_mul_neg, one_mul, truncDrinfeld]

end Canon.FormalQuantumGroup

end
