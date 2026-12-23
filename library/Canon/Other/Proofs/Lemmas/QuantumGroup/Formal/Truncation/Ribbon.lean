import Canon.Other.Proofs.Lemmas.HopfAlgebra.Quasitriangular
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.AntipodeSquare
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.RMatrix

/-!
# The ribbon candidates of the truncated quantum group

With the Drinfeld element `u` of `R = D Θ⁻¹` and the balanced element `g = K_{-2ρ}`, whose
conjugation is `S²`, the elements `g⁻¹ u` and `S u g` of `U_ℏ / ℏ ^ N` are central.

## Main definitions

* `Canon.FormalQuantumGroup.truncDrinfeld`, `truncBalanced`: the elements `u` and `g ^ e`.

## Main statements

* `Canon.FormalQuantumGroup.antipode_antipode_truncation`: `S² = Ad g`.
* `Canon.FormalQuantumGroup.commute_balanced_mul_drinfeld`,
  `commute_antipode_drinfeld_mul_balanced`: the two central elements.
-/

open scoped TensorProduct
open PowerSeries MulOpposite

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k]

section Primitive

variable {a : I → I → ℤ} {d : I → kˣ} {N : ℕ} [Fintype I] (c : I → k)

/-- The class of a combination of the `H i`. -/
def truncCartan (a : I → I → ℤ) (d : I → kˣ) (N : ℕ) (c : I → k) : Truncation a d N :=
  truncSym a d N (∑ i, c i • freeH i)

theorem truncCartan_eq_sum :
    truncCartan a d N c = ∑ i, c i • truncSym a d N (freeH i) := by
  simp [truncCartan]

variable [IsSymmetrisedCartan a d]

theorem truncComul_cartan :
    truncComul a d N (truncCartan a d N c) =
      truncCartan a d N c ⊗ₜ 1 + 1 ⊗ₜ truncCartan a d N c := by
  simp only [truncCartan_eq_sum, map_sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← algebraMap_smul (TruncScalar k N) (c i), map_smul, truncComul_H, smul_add,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul]

end Primitive

variable [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → kˣ} {w : List I} (N : ℕ)

variable (D d w) in
/-- The power `g ^ e` of the balanced element `g = K_{-2ρ}` in the truncation. -/
def truncBalanced (e : ℤ) : Truncation D.a d N := truncMk D.a d N (balancedSeries D d w e)

variable (D d w) in
/-- The exponent of `g = K_{-2ρ}` in the truncation. -/
def truncRhoExponent : Truncation D.a d N :=
  truncCartan D.a d N fun i ↦ ((-∑ r : Fin w.length, D.wordRoot w r i : ℤ) : k) * half d i

omit [DecidableEq I] in
theorem truncBalanced_eq_truncExp (e : ℤ) :
    truncBalanced D d w N e = truncExp (k := k) N ((e : k) • truncRhoExponent D d w N) := by
  rw [truncBalanced, truncMk_eq_truncEval, balancedSeries, truncEval_expSeries, truncRhoExponent,
    truncCartan, ← map_smul, Finset.smul_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul]
  congr 1
  push_cast
  ring

omit [DecidableEq I] in
theorem truncBalanced_add (e e' : ℤ) :
    truncBalanced D d w N (e + e') = truncBalanced D d w N e * truncBalanced D d w N e' := by
  simp only [truncBalanced_eq_truncExp, Int.cast_add, add_smul]
  exact truncExp_add (((Commute.refl _).smul_left _).smul_right _)

omit [DecidableEq I] in
@[simp]
theorem truncBalanced_zero : truncBalanced D d w N 0 = 1 := by
  simp [truncBalanced_eq_truncExp]

omit [DecidableEq I] in
theorem truncBalanced_neg_mul (e : ℤ) :
    truncBalanced D d w N (-e) * truncBalanced D d w N e = 1 := by
  rw [← truncBalanced_add, neg_add_cancel, truncBalanced_zero]

omit [DecidableEq I] in
theorem truncBalanced_mul_neg (e : ℤ) :
    truncBalanced D d w N e * truncBalanced D d w N (-e) = 1 := by
  rw [← truncBalanced_add, add_neg_cancel, truncBalanced_zero]

variable [IsSymmetrisedCartan D.a d]

omit [DecidableEq I] in
theorem comul_truncBalanced (e : ℤ) :
    Coalgebra.comul (R := TruncScalar k N) (truncBalanced D d w N e) =
      truncBalanced D d w N e ⊗ₜ truncBalanced D d w N e := by
  change truncComul D.a d N (truncBalanced D d w N e) = _
  rw [truncBalanced_eq_truncExp]
  refine truncComul_truncExp _ _ _ ?_
  rw [truncRhoExponent, ← algebraMap_smul (TruncScalar k N) (e : k), map_smul, truncComul_cartan,
    smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]

omit [DecidableEq I] in
theorem counit_truncBalanced (e : ℤ) :
    Coalgebra.counit (R := TruncScalar k N) (truncBalanced D d w N e) = 1 := by
  change truncCounit D.a d N (truncBalanced D d w N e) = _
  rw [truncBalanced_eq_truncExp, map_truncExp, truncRhoExponent,
    ← algebraMap_smul (TruncScalar k N) (e : k), map_smul, truncCartan, truncCounit_truncSym]
  simp [counit, freeH]

omit [DecidableEq I] in
theorem antipode_truncBalanced (e : ℤ) :
    HopfAlgebra.antipode (TruncScalar k N) (truncBalanced D d w N e) =
      truncBalanced D d w N (-e) := by
  have h := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := TruncScalar k N)
    (a := truncBalanced D d w N e)
  rw [comul_truncBalanced, counit_truncBalanced, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
    map_one] at h
  exact left_inv_eq_right_inv h (truncBalanced_mul_neg N e)

variable {N} (h : IsStandardData D d w)
include h

/-- The square of the antipode is conjugation by the balanced element. -/
theorem antipode_antipode_truncation (x : Truncation D.a d N) :
    HopfAlgebra.antipode (TruncScalar k N) (HopfAlgebra.antipode (TruncScalar k N) x) =
      truncBalanced D d w N 1 * x * truncBalanced D d w N (-1) := by
  have hx : x ∈ Algebra.adjoin (TruncScalar k N)
      (Set.range fun z ↦ truncSym D.a d N (FreeAlgebra.ι k z)) :=
    adjoin_truncSym D.a d N ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨z, rfl⟩ := hy
    change HopfAlgebra.antipode _ (HopfAlgebra.antipode _ (truncMk D.a d N (PowerSeries.C _))) = _
    rw [antipode_truncMk, antipode_truncMk, truncBalanced, truncBalanced]
    refine (truncMk_eq_of_mk_eq (mk_antipode_antipode d D h.isFiniteType h.isLongestWord
      (symmetrizes_scaling h) (FreeAlgebra.ι k z))).trans ?_
    rw [map_mul, map_mul]
    rfl
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, HopfAlgebra.antipode_one,
      HopfAlgebra.antipode_one, mul_smul_comm, mul_one, smul_mul_assoc, truncBalanced_mul_neg]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, mul_add, add_mul]
  | mul y z _ _ hy hz =>
    rw [HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_mul_antidistrib, hy, hz]
    calc _ = truncBalanced D d w N 1 * y * (truncBalanced D d w N (-1) *
          truncBalanced D d w N 1) * z * truncBalanced D d w N (-1) := by simp only [mul_assoc]
      _ = _ := by rw [truncBalanced_neg_mul, mul_one, mul_assoc _ y z]

variable (N) in
/-- The Drinfeld element `u` of the R-matrix. -/
def truncDrinfeld : Truncation D.a d N := drinfeldElement (truncR N h)

/-- The element `g⁻¹ u` is central. -/
theorem commute_balanced_mul_drinfeld (x : Truncation D.a d N) :
    Commute (truncBalanced D d w N (-1) * truncDrinfeld N h) x := by
  rw [Commute, SemiconjBy, mul_assoc, truncDrinfeld,
    (isUniversalRMatrix_truncR N h).drinfeldElement_mul, antipode_antipode_truncation h,
    ← mul_assoc, ← mul_assoc, ← mul_assoc, truncBalanced_neg_mul, one_mul]
  simp only [mul_assoc]

/-- The element `S u g` is central. -/
theorem commute_antipode_drinfeld_mul_balanced (x : Truncation D.a d N) :
    Commute (HopfAlgebra.antipode (TruncScalar k N) (truncDrinfeld N h) *
      truncBalanced D d w N 1) x := by
  obtain ⟨y, rfl⟩ := (isUniversalRMatrix_truncR N h).antipode_bijective.2 x
  have e := congrArg (HopfAlgebra.antipode (TruncScalar k N))
    (commute_balanced_mul_drinfeld h y).eq
  rw [HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_mul_antidistrib (y : _),
    HopfAlgebra.antipode_mul_antidistrib, antipode_truncBalanced, neg_neg] at e
  exact e.symm

end Canon.FormalQuantumGroup

end
