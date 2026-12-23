/-
Tests for the dual Weyl vector.
-/
import Canon.LinearAlgebra.RootSystem.WeylVector.Sanity
import Canon.Published2.RootSystem.DualWeylVector
import Canon.RepresentationTheory.Categorification.TwoKacMoody.RootDatum

/-!
# Tests for the dual Weyl vector

The values for `A₁`, `A₂` and `B₂`; the dual Weyl vector is the Weyl vector of the dual root
system; it pairs to one with the simple roots, and with each root to the height of the root. So it
gives a dual Weyl vector of every root datum whose simple roots are those of the root system.
-/

namespace Published2.RootSystem.DualWeylVectorSanity

open RootPairing RationalRootPairing

/-- Value. For `A₁`, with the positive coroot `1`, the dual Weyl vector is `1 / 2`. -/
theorem dualWeylVector_a1 : dualWeylVector a1 a1Base = ![1 / 2] := by
  rw [dualWeylVector, sum_filter_isPos_a1]
  ext k
  fin_cases k
  simp [a1]

/-- Value. For `A₂`, where the coordinates of a coweight are its pairings with the two simple
roots, the dual Weyl vector is `(1, 1)`. -/
theorem dualWeylVector_a2 : dualWeylVector a2 a2Base = ![1, 1] := by
  rw [dualWeylVector, sum_filter_isPos_a2]
  ext k
  fin_cases k <;> simp [a2]

/-- Value. For `B₂`, in the same coordinates, the dual Weyl vector is `(1, 1)`, while the Weyl
vector is `(3 α₁ + 4 α₂) / 2`. -/
theorem dualWeylVector_b2 : dualWeylVector b2 b2Base = ![1, 1] := by
  rw [dualWeylVector, sum_filter_isPos_b2]
  ext k
  fin_cases k <;> simp [b2]

section Properties

variable {ι R M N : Type*} [Fintype ι] [Field R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- Property. Twice the dual Weyl vector is the sum of the positive coroots. -/
theorem two_smul_dualWeylVector [DecidablePred b.IsPos] :
    (2 : R) • dualWeylVector P b = ∑ i with b.IsPos i, P.coroot i := by
  rw [dualWeylVector, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  congr

variable [P.IsCrystallographic] [P.IsReduced]

/-- A simple reflection keeps the sign of each root but those of the simple root and of its
negative. -/
theorem isPos_reflectionPerm_iff {i j : ι} (hj : j ∈ b.support) (h1 : i ≠ j)
    (h2 : i ≠ P.reflectionPerm j j) : b.IsPos (P.reflectionPerm j i) ↔ b.IsPos i := by
  refine ⟨fun h => ?_, fun h => h.reflectionPerm hj h1⟩
  have h3 := h.reflectionPerm hj fun h4 => h2 (by rw [← P.reflectionPerm_self j i, h4])
  rwa [reflectionPerm_self] at h3

/-- A root is positive exactly when its coroot is positive in the dual root system. -/
theorem isPos_flip_iff (i : ι) : b.flip.IsPos i ↔ b.IsPos i := by
  have hneg : ∀ i, (b.flip.IsPos i ↔ b.IsPos i) →
      (b.flip.IsPos (P.reflectionPerm i i) ↔ b.IsPos (P.reflectionPerm i i)) := fun i hi =>
    (Base.IsPos.neg_iff_not b.flip i).trans
      ((not_congr hi).trans (Base.IsPos.neg_iff_not b i).symm)
  have hsupp : ∀ i ∈ b.support, (b.flip.IsPos i ↔ b.IsPos i) := fun i hi =>
    iff_of_true (Base.isPos_of_mem_support (b := b.flip) hi) (Base.isPos_of_mem_support hi)
  refine b.induction_reflect i (p := fun i => b.flip.IsPos i ↔ b.IsPos i) hneg hsupp
    fun i j hi hj => ?_
  by_cases h1 : i = j
  · rw [h1]
    exact hneg j (hsupp j hj)
  · by_cases h2 : i = P.reflectionPerm j j
    · rw [h2, reflectionPerm_self]
      exact hsupp j hj
    · exact (isPos_reflectionPerm_iff b.flip hj h1 h2).trans
        (hi.trans (isPos_reflectionPerm_iff b hj h1 h2).symm)

/-- Property. The dual Weyl vector is the Weyl vector of the dual root system. -/
theorem dualWeylVector_eq_weylVector_flip : dualWeylVector P b = P.flip.weylVector b.flip := by
  classical
  rw [dualWeylVector, weylVector]
  congr 1
  exact Finset.sum_congr (Finset.filter_congr fun i _ => (isPos_flip_iff b i).symm) fun _ _ => rfl

/-- Property. The dual Weyl vector pairs to one with every simple root. -/
theorem root_dualWeylVector {j : ι} (hj : j ∈ b.support) :
    P.toLinearMap (P.root j) (dualWeylVector P b) = 1 := by
  rw [dualWeylVector_eq_weylVector_flip]
  exact WeylVectorSanity.weylVector_coroot b.flip hj

/-- Property. The pairing of a root with the dual Weyl vector is the height of the root. -/
theorem root_dualWeylVector_eq_height (i : ι) :
    P.toLinearMap (P.root i) (dualWeylVector P b) = b.height i := by
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int i
  rw [b.height_eq_sum hf, hf, map_sum, LinearMap.sum_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_zsmul, LinearMap.smul_apply, root_dualWeylVector b hj, zsmul_one]

end Properties

/-- Property. Let the weights of a root datum `D` map to the space of a rational root system, so
that the simple roots of `D` go to simple roots. Then the pairing with the dual Weyl vector of the
root system is a dual Weyl vector of `D`. -/
theorem isDualWeylVector_comp {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] {P : RootPairing ι ℚ M N} (b : P.Base) [P.IsCrystallographic]
    [P.IsReduced] {I X Y : Type*} {C : Matrix I I ℤ} [AddCommGroup X] [AddCommGroup Y]
    (D : C.RootDatum X Y) (f : X →ₗ[ℤ] M) (hf : ∀ i, ∃ j ∈ b.support, f (D.simpleRoot i) = P.root j) :
    D.IsDualWeylVector
      ((P.toLinearMap.flip (dualWeylVector P b)).restrictScalars ℤ ∘ₗ f) := by
  intro i
  obtain ⟨j, hj, h⟩ := hf i
  change P.toLinearMap (f (D.simpleRoot i)) (dualWeylVector P b) = 1
  rw [h, root_dualWeylVector b hj]

end Published2.RootSystem.DualWeylVectorSanity
