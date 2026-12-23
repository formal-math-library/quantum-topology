/-
Tests for the string decompositions as isomorphisms.
-/
import Canon.Published3.CrystalBase.StringEquiv
import Canon.Published3.CrystalBase.StringDecomposition.Sanity

/-!
# Tests for `Published3.CrystalBase.negStringEquiv` and `Published3.CrystalBase.stringEquiv`

* The terms of the direct sum go to `θ_i^(n) u` and to `F_i^(n) u`.
* Values: the divided powers of `θ_i`, among them `θ_i² / (q_i + q_i⁻¹)`; the terms of `θ_j θ_i`;
  the string of the highest weight vector of `V(λ)`.
* The images of the terms give direct sum decompositions into subspaces.
-/

namespace Published3.CrystalBase.StringEquivSanity

open QuantumGroup StandardForms.CanonicalBasis

section Negative

variable {I : Type*} (C : CartanDatum I) (i : I)

/-- The element `u` of `Ker e'_i` in the degree `n` goes to `θ_i^(n) u`. -/
theorem negStringEquiv_lof (n : ℕ) (u : LinearMap.ker (LusztigAlgebraB.der C i)) :
    negStringEquiv C i (DirectSum.lof (RatFunc ℚ) ℕ
      (fun _ => LinearMap.ker (LusztigAlgebraB.der C i)) n u) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) n * u :=
  negStringMap_lof C i n u

/-- The element `1` in the degree `2` goes to `θ_i² / (q_i + q_i⁻¹)`. -/
theorem negStringEquiv_one :
    negStringEquiv C i (DirectSum.lof (RatFunc ℚ) ℕ
      (fun _ => LinearMap.ker (LusztigAlgebraB.der C i)) 2 ⟨1, LusztigAlgebraB.der_one C i⟩) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i + ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
        LusztigAlgebraB.theta C i ^ 2 :=
  (StringDecompositionSanity.negStringMap_one C i 2).2

/-- For `j ≠ i` the inverse isomorphism takes `θ_j θ_i` to the family with the two terms
`θ_j θ_i - q ^ (-i·j) θ_i θ_j`, in the degree `0`, and `q ^ (-i·j) θ_j`, in the degree `1`. -/
theorem negStringEquiv_symm_theta_mul_theta {j : I} (h : j ≠ i) :
    (negStringEquiv C i).symm (LusztigAlgebraB.theta C j * LusztigAlgebraB.theta C i) =
      DirectSum.lof (RatFunc ℚ) ℕ (fun _ => LinearMap.ker (LusztigAlgebraB.der C i)) 0
          ⟨_, LusztigAlgebraB.der_theta_mul_theta_sub C h⟩ +
        (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j) •
          DirectSum.lof (RatFunc ℚ) ℕ (fun _ => LinearMap.ker (LusztigAlgebraB.der C i)) 1
            ⟨_, LusztigAlgebraB.der_theta_of_ne C h⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  exact (StringDecompositionSanity.negStringMap_theta_mul_theta C i h).symm

/-- The operator `f̃_i` moves every term one step down its string. -/
theorem negStringEquiv_symm_kashiwaraF (x : LusztigAlgebraB C) (n : ℕ) :
    (negStringEquiv C i).symm (LusztigAlgebraB.kashiwaraF C i x) (n + 1) =
      (negStringEquiv C i).symm x n := by
  obtain ⟨u, rfl⟩ := (negStringEquiv C i).surjective x
  rw [LinearEquiv.symm_apply_apply]
  induction u using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]; rfl
  | of m u =>
    have h := StringDecompositionSanity.kashiwaraF_negStringMap C i m u
    have h1 : LusztigAlgebraB.kashiwaraF C i (negStringEquiv C i
        (DirectSum.of (fun _ => LinearMap.ker (LusztigAlgebraB.der C i)) m u)) =
        negStringEquiv C i (DirectSum.of
          (fun _ => LinearMap.ker (LusztigAlgebraB.der C i)) (m + 1) u) := h
    rw [h1, LinearEquiv.symm_apply_apply]
    rcases eq_or_ne n m with rfl | hn
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hn, DirectSum.of_eq_of_ne _ _ _ (by simpa using hn)]
  | add u w hu hw =>
    have h : (negStringEquiv C i).symm
        (LusztigAlgebraB.kashiwaraF C i (negStringEquiv C i (u + w))) =
        (negStringEquiv C i).symm (LusztigAlgebraB.kashiwaraF C i (negStringEquiv C i u)) +
          (negStringEquiv C i).symm (LusztigAlgebraB.kashiwaraF C i (negStringEquiv C i w)) := by
      simp only [map_add]
    rw [h, DirectSum.add_apply, DirectSum.add_apply, hu, hw]

end Negative

section Module

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ}
variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V] [Module (RationalQuantumGroup R) V]
  [IsScalarTower (RatFunc ℚ) (RationalQuantumGroup R) V]

open scoped Classical in
/-- The vector `u` of the pair `(n, ν)` goes to `F_i^(n) u`. -/
theorem stringEquiv_lof (hV : IsIntegrable R V) (i : I) (p : ℕ × (Λ →+ ℤ))
    (u : stringTerm (genericParameter ℚ) R V i p) :
    stringEquiv hV i (DirectSum.lof (RatFunc ℚ) (ℕ × (Λ →+ ℤ))
      (fun p => stringTerm (genericParameter ℚ) R V i p) p u) =
      dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) p.1 •
        (u : V) :=
  stringMap_lof i p u

end Module

section HighestWeight

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
variable (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

open scoped Classical in
/-- For `n ≤ ⟨h_i, λ⟩` the vector `F_i^(n) u_λ` of `V(λ)` has one term, the highest weight vector
`u_λ` in the pair `(n, λ)`. -/
theorem stringEquiv_symm_vector (i : I) (n : ℕ) (hn : (n : ℤ) ≤ W.coroot i lam) :
    (stringEquiv (Sanity.isIntegrable_integrableModule W lam hlam) i).symm
        (dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i) n •
            IntegrableModule.vector W lam hlam) =
      DirectSum.lof (RatFunc ℚ) (ℕ × ((P →+ ℤ) →+ ℤ))
        (fun p => stringTerm (genericParameter ℚ) W.torusDatum (IntegrableModule W lam hlam) i p)
        (n, AddMonoidHom.eval lam)
        ⟨_, (StringDecompositionSanity.vector_mem_stringTerm_iff W lam hlam i n).mpr hn⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  exact (StringDecompositionSanity.stringMap_vector W lam hlam i n hn).1.symm

end HighestWeight

end Published3.CrystalBase.StringEquivSanity
