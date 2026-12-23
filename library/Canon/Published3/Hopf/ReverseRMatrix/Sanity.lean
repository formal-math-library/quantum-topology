/-
Tests of the reverse of a universal R-matrix.
-/
import Canon.Published3.Hopf.ReverseRMatrix
import Canon.Hopf.FDRep.Braided
import Canon.Lemmas.Hopf.Bicharacter
import Canon.Lemmas.Hopf.CyclicThree
import Canon.Lemmas.Hopf.KleinFour
import Canon.RingTheory.HopfAlgebra.Quasitriangular.Reverse

/-!
# The reverse R-matrix, tested

The reverse of a universal R-matrix is a universal R-matrix, given by the antipode; it gives the
inverse braiding on representations; reversing twice gives back the R-matrix; the R-matrix is its
own reverse exactly for a triangular structure.  Computed values: for the group algebra of `ℤ/3`
the reverse replaces the cube root of unity by its square, and for the group algebra of
`ℤ/2 × ℤ/2` it exchanges the two generators.
-/

namespace Published3

namespace ReverseRMatrixSanity

open TensorProduct Hopf

section General

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- The reverse is a two-sided inverse of the flip of an invertible two-tensor. -/
theorem mul_flip (hR : IsUnit R) :
    reverseRMatrix k R * TensorProduct.comm k A A R = 1 ∧
      TensorProduct.comm k A A R * reverseRMatrix k R = 1 :=
  have h : IsUnit (TensorProduct.comm k A A R) := hR.map (Algebra.TensorProduct.comm k A A)
  ⟨Ring.inverse_mul_cancel _ h, Ring.mul_inverse_cancel _ h⟩

/-- The reverse agrees with `HopfAlgebra.reverseRMatrix`. -/
theorem eq_hopfAlgebra_reverseRMatrix (R : A ⊗[k] A) :
    reverseRMatrix k R = HopfAlgebra.reverseRMatrix R :=
  rfl

/-- An element that multiplies the flip of `R` to `1` is the reverse of `R`. -/
theorem eq_of_mul_flip (hR : IsUnit R) {X : A ⊗[k] A}
    (h : X * TensorProduct.comm k A A R = 1) : reverseRMatrix k R = X := by
  calc reverseRMatrix k R = X * TensorProduct.comm k A A R * reverseRMatrix k R := by
        rw [h, one_mul]
    _ = X := by rw [mul_assoc, (mul_flip hR).2, mul_one]

/-- The reverse of a universal R-matrix `∑ α ⊗ β` is `∑ β ⊗ S(α)`. -/
theorem eq_antipode (hR : IsUniversalRMatrix k R) :
    reverseRMatrix k R = TensorProduct.comm k A A ((HopfAlgebra.antipode k).rTensor A R) :=
  eq_of_mul_flip hR.isUnit (by rw [← comm_mul, hR.antipode_rTensor_mul, comm_one])

/-- The reverse of a universal R-matrix is a universal R-matrix. -/
theorem isUniversalRMatrix (hR : IsUniversalRMatrix k R) :
    IsUniversalRMatrix k (reverseRMatrix k R) :=
  eq_antipode hR ▸ hR.comm_antipode_rTensor

/-- Reversing twice gives back an invertible two-tensor. -/
theorem reverse_reverse (hR : IsUnit R) : reverseRMatrix k (reverseRMatrix k R) = R := by
  have h : IsUnit (reverseRMatrix k R) :=
    ⟨⟨_, _, (mul_flip hR).1, (mul_flip hR).2⟩, rfl⟩
  refine eq_of_mul_flip h ?_
  have h1 := congrArg (TensorProduct.comm k A A) (mul_flip hR).2
  rwa [comm_mul, comm_one, TensorProduct.comm_comm] at h1

/-- A universal R-matrix is its own reverse exactly when it is a triangular structure. -/
theorem isTriangular_iff :
    IsTriangular k R ↔ IsUniversalRMatrix k R ∧ reverseRMatrix k R = R := by
  refine ⟨fun h => ⟨h.toIsUniversalRMatrix, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
  · refine eq_of_mul_flip h.isUnit ?_
    have h1 := congrArg (TensorProduct.comm k A A) h.flip_mul
    rwa [comm_mul, comm_one, TensorProduct.comm_comm] at h1
  · have h1 := (mul_flip h.1.isUnit).2
    rwa [h.2] at h1

end General

section Representations

open CategoryTheory

universe u v

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- The reverse R-matrix gives the inverse braiding: its braiding of the representations `M` and `N`
is the inverse of the braiding of `N` and `M` that belongs to `R`. -/
theorem braiding_eq_inv (hR : IsUniversalRMatrix k R) (M N : FDRep k A) :
    (FDRep.braidedCategory (isUniversalRMatrix hR)).braiding M N =
      ((FDRep.braidedCategory hR).braiding N M).symm := by
  refine Iso.ext (FDRep.hom_ext ?_)
  have h : braidMap (reverseRMatrix k R) M.ρ N.ρ ∘ₗ braidMap R N.ρ M.ρ = LinearMap.id := by
    rw [braidMap_comp_braidMap]
    have h1 := congrArg (TensorProduct.comm k A A) (mul_flip hR.isUnit).1
    rw [comm_mul, comm_one, TensorProduct.comm_comm] at h1
    rw [h1, map_one]
    rfl
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (FDRep.braidingEquiv hR N M).surjective x
  exact (LinearMap.congr_fun h y).trans ((FDRep.braidingEquiv hR N M).symm_apply_apply y).symm

end Representations

/-! ### Computed values -/

/-- For a group-like element `g` of order three the reverse of the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b`
is the same tensor for the cube root of unity `ζ²`. -/
theorem reverse_cyclicThree {k A : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A]
    [Invertible (3 : k)] {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) {g : A} (hg : g ^ 3 = 1) :
    reverseRMatrix k (CyclicThree.rMatrix k ζ g) = CyclicThree.rMatrix k (ζ ^ 2) g := by
  have h := CyclicThree.rMatrix_mul_rMatrix_sq (k := k) hζ hg
  exact eq_of_mul_flip (IsUnit.of_mul_eq_one _ h)
    (by rw [CyclicThree.comm_rMatrix, mul_comm, h])

/-- For the R-matrix `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` of the group algebra of `ℤ/2 × ℤ/2` the
reverse exchanges the generators `a` and `b`. -/
theorem reverse_kleinFour {k : Type*} [CommRing k] [Invertible (2 : k)] :
    reverseRMatrix k (Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k)) =
      Bicharacter.rMatrix k (KleinFour.genB k) (KleinFour.genA k) := by
  have h := Bicharacter.rMatrix_mul_self (k := k) _ _ (KleinFour.genA_mul_self k)
    (KleinFour.genB_mul_self k)
  exact eq_of_mul_flip (IsUnit.of_mul_eq_one _ h) (by
    rw [Bicharacter.comm_rMatrix, Bicharacter.rMatrix_mul_self _ _ (KleinFour.genB_mul_self k)
      (KleinFour.genA_mul_self k)])

end ReverseRMatrixSanity

end Published3
