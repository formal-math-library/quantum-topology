/-
Tests of the multiplication map of the triangular decomposition.
-/
import Canon.Published3.QuantumGroup.TriangularMultiplication
import Canon.Lemmas.QuantumGroup.TriangularDecomposition
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.QuantumGroup.RootLattice

/-!
# The multiplication map `U⁻ ⊗ U⁰ ⊗ U⁺ → U`, tested

The map is bijective; the elements of the tensor product that it sends to `E_i F_i`, `K_μ F_i` and
`E_i K_μ` are the ones that the relations of the quantum group give; and it does not respect
products.
-/

namespace Published3

namespace TriangularMultiplicationSanity

open QuantumGroup TensorProduct

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The value at `x ⊗ y ⊗ z` is the product `x y z`. -/
theorem apply_tmul (x : Uq.negPart k q R) (y : Uq.cartanPart k q R) (z : Uq.posPart k q R) :
    triangularMultiplication k q R (x ⊗ₜ[k] y ⊗ₜ[k] z) = (x : Uq k q R) * y * z :=
  rfl

/-- The triangular decomposition: the map is bijective, for every lattice datum and every `q`. -/
theorem bijective : Function.Bijective (triangularMultiplication k q R) := by
  obtain ⟨φ, hφ⟩ := Uq.exists_triangular_equiv k q R
  have h : triangularMultiplication k q R = φ.toLinearMap :=
    TensorProduct.ext_threefold fun x y z => (hφ x y z).symm
  rw [h]
  exact φ.bijective

/-- The element `F_i ⊗ 1 ⊗ E_i + 1 ⊗ (K_i - K_i⁻¹) / (q_i - q_i⁻¹) ⊗ 1` is sent to `E_i F_i`. -/
theorem apply_eq_E_mul_F (i : I) :
    triangularMultiplication k q R
        ((⟨Uq.F k q R i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Uq.negPart k q R) ⊗ₜ[k]
            (1 : Uq.cartanPart k q R) ⊗ₜ[k]
            (⟨Uq.E k q R i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Uq.posPart k q R) +
          (1 : Uq.negPart k q R) ⊗ₜ[k]
            ((((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ •
              (⟨Uq.K k q R (R.root i) - Uq.K k q R (-R.root i),
                sub_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩)⟩ :
                Uq.cartanPart k q R)) ⊗ₜ[k] (1 : Uq.posPart k q R)) =
      Uq.E k q R i * Uq.F k q R i := by
  rw [map_add, apply_tmul, apply_tmul]
  have h := Uq.E_mul_F_sub (k := k) (q := q) (R := R) i
  simp only [OneMemClass.coe_one, mul_one, one_mul, SetLike.val_smul]
  rw [← h, add_sub_cancel]

/-- The element `q^(-(α_i, μ)) F_i ⊗ K_μ ⊗ 1` is sent to `K_μ F_i`. -/
theorem apply_eq_K_mul_F (i : I) (μ : Λ) :
    triangularMultiplication k q R
        (((q ^ (-R.pairing i μ) : kˣ) : k) •
          ((⟨Uq.F k q R i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Uq.negPart k q R) ⊗ₜ[k]
            (⟨Uq.K k q R μ, Algebra.subset_adjoin ⟨μ, rfl⟩⟩ : Uq.cartanPart k q R) ⊗ₜ[k]
            (1 : Uq.posPart k q R))) =
      Uq.K k q R μ * Uq.F k q R i := by
  rw [map_smul, apply_tmul, Uq.K_mul_F]
  simp

/-- The element `q^(-(α_i, μ)) 1 ⊗ K_μ ⊗ E_i` is sent to `E_i K_μ`. -/
theorem apply_eq_E_mul_K (i : I) (μ : Λ) :
    triangularMultiplication k q R
        (((q ^ (-R.pairing i μ) : kˣ) : k) •
          ((1 : Uq.negPart k q R) ⊗ₜ[k]
            (⟨Uq.K k q R μ, Algebra.subset_adjoin ⟨μ, rfl⟩⟩ : Uq.cartanPart k q R) ⊗ₜ[k]
            (⟨Uq.E k q R i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Uq.posPart k q R))) =
      Uq.E k q R i * Uq.K k q R μ := by
  rw [map_smul, apply_tmul]
  simp only [OneMemClass.coe_one, one_mul]
  rw [Uq.K_mul_E, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
    one_smul]

/-- The map does not respect products: for the quantum group of `sl₂` over `ℚ` at `q = 2` the
product of `1 ⊗ 1 ⊗ E` and `F ⊗ 1 ⊗ 1` in the tensor product of the three algebras is sent to
`F E`, which is not the product `E F` of their images. -/
theorem exists_apply_mul_ne :
    ∃ s t : Uq.negPart ℚ (Units.mk0 2 two_ne_zero) (RootDatum.rootLattice (CartanDatum.typeA 1)) ⊗[ℚ]
        Uq.cartanPart ℚ (Units.mk0 2 two_ne_zero) (RootDatum.rootLattice (CartanDatum.typeA 1)) ⊗[ℚ]
        Uq.posPart ℚ (Units.mk0 2 two_ne_zero) (RootDatum.rootLattice (CartanDatum.typeA 1)),
      triangularMultiplication ℚ _ _ (s * t) ≠
        triangularMultiplication ℚ _ _ s * triangularMultiplication ℚ _ _ t := by
  refine ⟨1 ⊗ₜ[ℚ] 1 ⊗ₜ[ℚ] ⟨Uq.E ℚ _ _ 0, Algebra.subset_adjoin ⟨0, rfl⟩⟩,
    ⟨Uq.F ℚ _ _ 0, Algebra.subset_adjoin ⟨0, rfl⟩⟩ ⊗ₜ[ℚ] 1 ⊗ₜ[ℚ] 1, fun h => ?_⟩
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, apply_tmul,
    apply_tmul, apply_tmul] at h
  simp only [one_mul, mul_one, OneMemClass.coe_one] at h
  have h1 := Uq.E_mul_F_sub (k := ℚ) (q := Units.mk0 2 two_ne_zero)
    (R := RootDatum.rootLattice (CartanDatum.typeA 1)) 0
  rw [← h, sub_self, eq_comm, smul_eq_zero, sub_eq_zero] at h1
  rcases h1 with h1 | h1
  · have hd : (CartanDatum.typeA 1).d 0 = 1 := by decide
    rw [hd, pow_one, inv_eq_zero, Units.val_inv_eq_inv_val, Units.val_mk0] at h1
    norm_num at h1
  · have h2 := DFunLike.congr_fun (Uq.K_injective ℚ _ _ h1) 0
    simp [RootDatum.rootLattice] at h2

end TriangularMultiplicationSanity

end Published3
