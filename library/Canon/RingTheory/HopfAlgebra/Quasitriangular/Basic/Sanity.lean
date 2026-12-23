import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic
import Canon.Hopf.Quasitriangular.Sanity
import Canon.Hopf.Ribbon
import Canon.Lemmas.Hopf.RMatrixExamples
import Canon.Lemmas.Hopf.BicharacterRMatrix
import Canon.Lemmas.Hopf.CochainForm
import Canon.Lemmas.Hopf.SweedlerForm
import Canon.Lemmas.Comodule.BicharacterForm
import Canon.Lemmas.ComplementaryLemmas.QuantumSymmetricAlgebra
import Canon.Models.RibbonTargets
import Canon.RingTheory.Bialgebra.Coquasitriangular.Sanity
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# Tests for quasitriangular Hopf algebras

The tests of `HopfAlgebra.IsQuasitriangular`, the property of an element `R` of `H ⊗ H` that
makes the pair `(H, R)` a quasitriangular Hopf algebra.

* The definition in the words of its source: `R` is invertible, `(Δ ⊗ id)(R) = R₁₃ R₂₃`,
  `(id ⊗ Δ)(R) = R₁₃ R₁₂` and `Δᵒᵖ(h) = R Δ(h) R⁻¹`; the two identities in coordinates; agreement
  with `Hopf.IsUniversalRMatrix`.
* Examples: `1 ⊗ 1` exactly for cocommutative Hopf algebras; the second R-matrix of the group
  algebra of the group of order two; the family `R_α` of Sweedler's four-dimensional Hopf
  algebra, which is neither commutative nor cocommutative; an R-matrix with `R₂₁ R ≠ 1`; the
  Drinfeld double of every finite-dimensional Hopf algebra.
* Non-examples: zero; `1 ⊗ 1` on Sweedler's algebra; `g ⊗ 1` and `1 ⊗ g`, each of which fails
  one of the two identities for the coproduct of `R` only; the order of the factors in both
  identities; the algebra of functions on the symmetric group on three letters, which has no
  R-matrix.
* Ribbon elements and the Drinfeld element: values on pure tensors, the functions on the group of
  order three with a bicharacter, and elements that are not ribbon.
* Consequences: the counit identities, the inverse `(S ⊗ id)(R)`, `(S ⊗ S)(R) = R`, the quantum
  Yang–Baxter equation, the R-matrix `(R₂₁)⁻¹`, cocommutativity in the commutative case, and the
  braiding of representations.
* Quantum symmetric algebras: the quotient of the tensor algebra, uniqueness, commutativity, a line
  in a category with a braiding that is not symmetric, and algebras that are not quantum symmetric.
-/

namespace QuasitriangularSanity

open TensorProduct HopfAlgebra

/-! ### The definition -/

section Definition

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- Agreement with `Hopf.IsUniversalRMatrix`: the two notions of a universal R-matrix of the
library are the same. -/
theorem isQuasitriangular_iff_isUniversalRMatrix {R : H ⊗[k] H} :
    IsQuasitriangular R ↔ Hopf.IsUniversalRMatrix k R := by
  constructor
  · intro hR
    refine ⟨hR.isUnit, fun x => (hR.comul_op x).symm, ?_, ?_⟩
    · rw [← Hopf.comulFst_apply]
      exact hR.comul_left
    · rw [← Hopf.comulSnd_apply]
      exact hR.comul_right
  · intro hR
    refine ⟨hR.isUnit, fun x => (hR.mul_comul x).symm, hR.map_comulAlgHom_id, ?_⟩
    have h := hR.comul_snd
    rw [← Hopf.comulSnd_apply] at h
    exact h

/-- The definition in the words of its source. An element `R` of `H ⊗ H` makes `(H, R)` a
quasitriangular Hopf algebra exactly when it is invertible, `(Δ ⊗ id)(R) = R₁₃ R₂₃`,
`(id ⊗ Δ)(R) = R₁₃ R₁₂` and `Δᵒᵖ(h) = R Δ(h) R⁻¹` for every `h`. Here `R₁₂ = R ⊗ 1`, and `R₁₃`,
`R₂₃` are the images of `R` under `a ⊗ b ↦ a ⊗ 1 ⊗ b` and `a ⊗ b ↦ 1 ⊗ a ⊗ b`. -/
theorem isQuasitriangular_iff {R : H ⊗[k] H} :
    IsQuasitriangular R ↔ IsUnit R ∧
      (Coalgebra.comul (R := k) (A := H)).rTensor H R = Hopf.leg13 k R * Hopf.leg23 k R ∧
      (TensorProduct.assoc k H H H).symm ((Coalgebra.comul (R := k) (A := H)).lTensor H R) =
        Hopf.leg13 k R * Hopf.leg12 k R ∧
      ∀ h : H, TensorProduct.comm k H H (Coalgebra.comul (R := k) h) =
        R * Coalgebra.comul (R := k) h * Ring.inverse R := by
  rw [isQuasitriangular_iff_isUniversalRMatrix]
  constructor
  · intro hR
    refine ⟨hR.isUnit, hR.comul_fst, hR.comul_snd, fun h => ?_⟩
    rw [hR.mul_comul, mul_assoc, Ring.mul_inverse_cancel _ hR.isUnit, mul_one]
  · rintro ⟨hu, h1, h2, h3⟩
    refine ⟨hu, fun x => ?_, h1, h2⟩
    rw [h3, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]

/-- The leg `R₁₃` of a pure tensor `a ⊗ b` is `a ⊗ 1 ⊗ b`, the leg `R₂₃` is `1 ⊗ a ⊗ b` and the
leg `R₁₂` is `a ⊗ b ⊗ 1`. -/
theorem legs_tmul (a b : H) :
    Hopf.leg13 k (a ⊗ₜ[k] b) = (a ⊗ₜ[k] (1 : H)) ⊗ₜ[k] b ∧
      Hopf.leg23 k (a ⊗ₜ[k] b) = ((1 : H) ⊗ₜ[k] a) ⊗ₜ[k] b ∧
      Hopf.leg12 k (a ⊗ₜ[k] b) = (a ⊗ₜ[k] b) ⊗ₜ[k] (1 : H) :=
  ⟨rfl, rfl, rfl⟩

/-- The identity `(Δ ⊗ id)(R) = R₁₃ R₂₃` in coordinates: for `R = ∑ αᵢ ⊗ βᵢ` it reads
`(Δ ⊗ id)(R) = ∑ᵢⱼ αᵢ ⊗ αⱼ ⊗ βᵢ βⱼ`. -/
theorem rTensor_comul_eq_sum {ι : Type*} (s : Finset ι) (α β : ι → H)
    (hR : IsQuasitriangular (∑ i ∈ s, α i ⊗ₜ[k] β i)) :
    (Coalgebra.comul (R := k) (A := H)).rTensor H (∑ i ∈ s, α i ⊗ₜ[k] β i) =
      ∑ i ∈ s, ∑ j ∈ s, (α i ⊗ₜ[k] α j) ⊗ₜ[k] (β i * β j) :=
  Hopf.rTensor_comul_eq_sum s α β (isQuasitriangular_iff_isUniversalRMatrix.1 hR)

/-- The identity `(id ⊗ Δ)(R) = R₁₃ R₁₂` in coordinates: for `R = ∑ αᵢ ⊗ βᵢ` it reads
`(id ⊗ Δ)(R) = ∑ᵢⱼ αᵢ αⱼ ⊗ βⱼ ⊗ βᵢ`. -/
theorem lTensor_comul_eq_sum {ι : Type*} (s : Finset ι) (α β : ι → H)
    (hR : IsQuasitriangular (∑ i ∈ s, α i ⊗ₜ[k] β i)) :
    (Coalgebra.comul (R := k) (A := H)).lTensor H (∑ i ∈ s, α i ⊗ₜ[k] β i) =
      ∑ i ∈ s, ∑ j ∈ s, (α i * α j) ⊗ₜ[k] (β j ⊗ₜ[k] β i) :=
  Hopf.lTensor_comul_eq_sum s α β (isQuasitriangular_iff_isUniversalRMatrix.1 hR)

end Definition

/-! ### Examples -/

section Examples

/-- `1 ⊗ 1` makes a Hopf algebra quasitriangular exactly when the Hopf algebra is
cocommutative. -/
theorem isQuasitriangular_one_iff {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] :
    IsQuasitriangular (1 : H ⊗[k] H) ↔
      ∀ x : H, TensorProduct.comm k H H (Coalgebra.comul (R := k) x) =
        Coalgebra.comul (R := k) x :=
  isQuasitriangular_iff_isUniversalRMatrix.trans Hopf.isUniversalRMatrix_one_iff

/-- The group algebra of a group with `R = 1 ⊗ 1` is quasitriangular. -/
theorem isQuasitriangular_one_monoidAlgebra (k G : Type*) [CommRing k] [Group G] :
    IsQuasitriangular (1 : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G) :=
  isQuasitriangular_one_iff.2 fun x => Coalgebra.comm_comul k x

/-- The group algebra of the group of order two over the rationals has a second R-matrix,
`½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)`, where `g` is the generator. -/
theorem isQuasitriangular_cyclicTwo :
    IsQuasitriangular ((2⁻¹ : ℚ) • ((1 : MonoidAlgebra ℚ ℤˣ) ⊗ₜ[ℚ] (1 : MonoidAlgebra ℚ ℤˣ)
        + (1 : MonoidAlgebra ℚ ℤˣ) ⊗ₜ[ℚ] MonoidAlgebra.of ℚ ℤˣ (-1)
        + MonoidAlgebra.of ℚ ℤˣ (-1) ⊗ₜ[ℚ] (1 : MonoidAlgebra ℚ ℤˣ)
        - MonoidAlgebra.of ℚ ℤˣ (-1) ⊗ₜ[ℚ] MonoidAlgebra.of ℚ ℤˣ (-1))) ∧
      (2⁻¹ : ℚ) • ((1 : MonoidAlgebra ℚ ℤˣ) ⊗ₜ[ℚ] (1 : MonoidAlgebra ℚ ℤˣ)
        + (1 : MonoidAlgebra ℚ ℤˣ) ⊗ₜ[ℚ] MonoidAlgebra.of ℚ ℤˣ (-1)
        + MonoidAlgebra.of ℚ ℤˣ (-1) ⊗ₜ[ℚ] (1 : MonoidAlgebra ℚ ℤˣ)
        - MonoidAlgebra.of ℚ ℤˣ (-1) ⊗ₜ[ℚ] MonoidAlgebra.of ℚ ℤˣ (-1)) ≠ 1 :=
  ⟨isQuasitriangular_iff_isUniversalRMatrix.2 Hopf.isUniversalRMatrix_cyclicTwoRMatrix,
    Hopf.cyclicTwoRMatrix_ne_one⟩

/-- Sweedler's four-dimensional Hopf algebra over the rationals is quasitriangular with each of
the R-matrices
`R_α = ½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g) + (α/2) (x ⊗ x + x ⊗ gx - gx ⊗ x + gx ⊗ gx)`. -/
theorem isQuasitriangular_sweedler (α : ℚ) :
    IsQuasitriangular (Hopf.Sweedler.rMatrix (2⁻¹ : ℚ) α) :=
  isQuasitriangular_iff_isUniversalRMatrix.2
    (Hopf.Sweedler.isTriangular_rMatrix (by norm_num) α).toIsUniversalRMatrix

/-- Sweedler's Hopf algebra is neither commutative nor cocommutative, and its R-matrices `R_α`
are different for different `α`. -/
theorem sweedler_not_comm_not_cocomm :
    (Hopf.Sweedler.x : Hopf.Sweedler ℚ) * Hopf.Sweedler.g ≠ Hopf.Sweedler.g * Hopf.Sweedler.x ∧
      TensorProduct.comm ℚ (Hopf.Sweedler ℚ) (Hopf.Sweedler ℚ)
          (Coalgebra.comul (R := ℚ) (Hopf.Sweedler.x : Hopf.Sweedler ℚ)) ≠
        Coalgebra.comul (R := ℚ) (Hopf.Sweedler.x : Hopf.Sweedler ℚ) ∧
      Function.Injective fun α : ℚ => Hopf.Sweedler.rMatrix (2⁻¹ : ℚ) α := by
  refine ⟨Hopf.Sweedler.x_mul_g_ne (by norm_num), Hopf.Sweedler.comm_comul_x_ne one_ne_zero,
    fun α β h => ?_⟩
  have h' := congrArg (Hopf.Sweedler.tensorCoeff Hopf.Sweedler.coeffXLin Hopf.Sweedler.coeffXLin)
    h
  simp [Hopf.Sweedler.rMatrix, Hopf.Sweedler.rTensor, Hopf.Sweedler.tensorCoeff] at h'
  exact h'

/-- An R-matrix need not be triangular: the group algebra of `ℤ/2 × ℤ/2` over the rationals is
quasitriangular with an R-matrix `R` for which `R₂₁ R ≠ 1`. -/
theorem isQuasitriangular_toric :
    IsQuasitriangular Hopf.toricRMatrix ∧
      TensorProduct.comm ℚ _ _ Hopf.toricRMatrix * Hopf.toricRMatrix ≠ 1 :=
  ⟨isQuasitriangular_iff_isUniversalRMatrix.2 Hopf.isUniversalRMatrix_toricRMatrix,
    fun h => Hopf.not_isTriangular_toricRMatrix.2 ⟨Hopf.isUniversalRMatrix_toricRMatrix, h⟩⟩

/-- The Drinfeld double of a finite-dimensional Hopf algebra over a field is quasitriangular
with its canonical R-matrix. -/
theorem isQuasitriangular_drinfeldDouble (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] : IsQuasitriangular (Hopf.DrinfeldDouble.rMatrix k H) :=
  isQuasitriangular_iff_isUniversalRMatrix.2 (Hopf.isUniversalRMatrix_drinfeldDouble k H)

end Examples

/-! ### Elements that are not R-matrices -/

section NonExamples

/-- Zero is not an R-matrix of Sweedler's Hopf algebra. -/
theorem not_isQuasitriangular_zero :
    ¬ IsQuasitriangular (0 : Hopf.Sweedler ℚ ⊗[ℚ] Hopf.Sweedler ℚ) := fun h =>
  Hopf.not_isUniversalRMatrix_zero (isQuasitriangular_iff_isUniversalRMatrix.1 h)

/-- Sweedler's Hopf algebra is not cocommutative, so `1 ⊗ 1` is not an R-matrix of it. -/
theorem not_isQuasitriangular_one_sweedler :
    ¬ IsQuasitriangular (1 : Hopf.Sweedler ℚ ⊗[ℚ] Hopf.Sweedler ℚ) := fun h =>
  Hopf.not_isUniversalRMatrix_one_sweedler (isQuasitriangular_iff_isUniversalRMatrix.1 h)

/-- In the group algebra of the group of order two, `g ⊗ 1` is invertible, satisfies
`Δᵒᵖ(h) = R Δ(h) R⁻¹` and `(Δ ⊗ id)(R) = R₁₃ R₂₃`, but it is not an R-matrix. -/
theorem not_isQuasitriangular_gen_tmul_one :
    ¬ IsQuasitriangular (MonoidAlgebra.of ℚ ℤˣ (-1) ⊗ₜ[ℚ] (1 : MonoidAlgebra ℚ ℤˣ)) := fun h =>
  Hopf.not_isUniversalRMatrix_gen_tmul_one (isQuasitriangular_iff_isUniversalRMatrix.1 h)

/-- Likewise `1 ⊗ g` satisfies `(id ⊗ Δ)(R) = R₁₃ R₁₂`, but it is not an R-matrix. -/
theorem not_isQuasitriangular_one_tmul_gen :
    ¬ IsQuasitriangular ((1 : MonoidAlgebra ℚ ℤˣ) ⊗ₜ[ℚ] MonoidAlgebra.of ℚ ℤˣ (-1)) := fun h =>
  Hopf.not_isUniversalRMatrix_one_tmul_gen (isQuasitriangular_iff_isUniversalRMatrix.1 h)

/-- The order of the factors matters: for Sweedler's `R₁`, the element `(Δ ⊗ id)(R₁)` is not
`(R₁)₂₃ (R₁)₁₃`, and `(id ⊗ Δ)(R₁)` is not `(R₁)₁₂ (R₁)₁₃`. -/
theorem hexagon_order_sweedler :
    (Coalgebra.comul (R := ℚ) (A := Hopf.Sweedler ℚ)).rTensor (Hopf.Sweedler ℚ)
          (Hopf.Sweedler.rMatrix (2⁻¹ : ℚ) 1) ≠
        Hopf.leg23 ℚ (Hopf.Sweedler.rMatrix (2⁻¹ : ℚ) 1) *
          Hopf.leg13 ℚ (Hopf.Sweedler.rMatrix (2⁻¹ : ℚ) 1) ∧
      (TensorProduct.assoc ℚ (Hopf.Sweedler ℚ) (Hopf.Sweedler ℚ) (Hopf.Sweedler ℚ)).symm
          ((Coalgebra.comul (R := ℚ) (A := Hopf.Sweedler ℚ)).lTensor (Hopf.Sweedler ℚ)
            (Hopf.Sweedler.rMatrix (2⁻¹ : ℚ) 1)) ≠
        Hopf.leg12 ℚ (Hopf.Sweedler.rMatrix (2⁻¹ : ℚ) 1) *
          Hopf.leg13 ℚ (Hopf.Sweedler.rMatrix (2⁻¹ : ℚ) 1) :=
  ⟨fun h => one_ne_zero
      (Hopf.Sweedler.eq_zero_of_rTensor_comul_rMatrix (h := 2⁻¹) (by norm_num) h),
    fun h => one_ne_zero
      (Hopf.Sweedler.eq_zero_of_lTensor_comul_rMatrix (h := 2⁻¹) (by norm_num) h)⟩

/-- The Hopf algebra of functions on the symmetric group on three letters, which is commutative
and not cocommutative, is not quasitriangular for any `R`. -/
theorem not_isQuasitriangular_dual_perm
    (R : Hopf.Dual ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) ⊗[ℚ]
      Hopf.Dual ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) : ¬ IsQuasitriangular R := fun h =>
  Hopf.not_isUniversalRMatrix_dual_perm R (isQuasitriangular_iff_isUniversalRMatrix.1 h)

end NonExamples

/-! ### Consequences of the axioms -/

section Consequences

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H}

/-- `(ε ⊗ id)(R) = 1` and `(id ⊗ ε)(R) = 1` for an R-matrix. -/
theorem counit_eq_one (hR : IsQuasitriangular R) :
    TensorProduct.lid k H ((Coalgebra.counit (R := k) (A := H)).rTensor H R) = 1 ∧
      TensorProduct.rid k H ((Coalgebra.counit (R := k) (A := H)).lTensor H R) = 1 :=
  ⟨Hopf.lid_counit_rTensor_eq_one (isQuasitriangular_iff_isUniversalRMatrix.1 hR),
    Hopf.rid_counit_lTensor_eq_one (isQuasitriangular_iff_isUniversalRMatrix.1 hR)⟩

/-- The inverse of an R-matrix is `(S ⊗ id)(R)`, where `S` is the antipode. -/
theorem antipode_rTensor_mul_eq_one (hR : IsQuasitriangular R) :
    (antipode k).rTensor H R * R = 1 ∧ R * (antipode k).rTensor H R = 1 :=
  Hopf.antipode_rTensor_mul_eq_one (isQuasitriangular_iff_isUniversalRMatrix.1 hR)

/-- `(S ⊗ S)(R) = R` for an R-matrix. -/
theorem map_antipode_antipode_eq (hR : IsQuasitriangular R) :
    TensorProduct.map (antipode k) (antipode k) R = R :=
  Hopf.map_antipode_antipode_eq (isQuasitriangular_iff_isUniversalRMatrix.1 hR)

/-- An R-matrix satisfies the quantum Yang–Baxter equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂`. -/
theorem yangBaxter (hR : IsQuasitriangular R) :
    Hopf.leg12 k R * Hopf.leg13 k R * Hopf.leg23 k R =
      Hopf.leg23 k R * Hopf.leg13 k R * Hopf.leg12 k R :=
  Hopf.yangBaxter_of_isUniversalRMatrix (isQuasitriangular_iff_isUniversalRMatrix.1 hR)

/-- If `R` is an R-matrix then so is `(R₂₁)⁻¹`, the flip of `(S ⊗ id)(R)`. -/
theorem isQuasitriangular_flip_inv (hR : IsQuasitriangular R) :
    IsQuasitriangular (TensorProduct.comm k H H ((antipode k).rTensor H R)) ∧
      TensorProduct.comm k H H ((antipode k).rTensor H R) * TensorProduct.comm k H H R = 1 ∧
      TensorProduct.comm k H H R * TensorProduct.comm k H H ((antipode k).rTensor H R) = 1 :=
  ⟨isQuasitriangular_iff_isUniversalRMatrix.2
      (Hopf.isUniversalRMatrix_flip_inv (isQuasitriangular_iff_isUniversalRMatrix.1 hR)).1,
    (Hopf.isUniversalRMatrix_flip_inv (isQuasitriangular_iff_isUniversalRMatrix.1 hR)).2⟩

/-- The element `R₂₁ R` commutes with the coproduct of every element. -/
theorem flip_mul_mul_comul_comm (hR : IsQuasitriangular R) (x : H) :
    TensorProduct.comm k H H R * R * Coalgebra.comul (R := k) x =
      Coalgebra.comul (R := k) x * (TensorProduct.comm k H H R * R) :=
  Hopf.flip_mul_mul_comul_comm (isQuasitriangular_iff_isUniversalRMatrix.1 hR) x

/-- A commutative quasitriangular Hopf algebra is cocommutative. -/
theorem comm_comul_of_commutative {k B : Type*} [CommRing k] [CommRing B] [HopfAlgebra k B]
    {R : B ⊗[k] B} (hR : IsQuasitriangular R) (x : B) :
    TensorProduct.comm k B B (Coalgebra.comul (R := k) x) = Coalgebra.comul (R := k) x :=
  (isQuasitriangular_iff_isUniversalRMatrix.1 hR).comm_comul_of_commutative x

/-- The representations of a quasitriangular Hopf algebra are braided: for representations on
`V` and on `W`, the map `v ⊗ w ↦ flip (R (v ⊗ w))` from `V ⊗ W` to `W ⊗ V` is a bijective
homomorphism of representations. -/
theorem isRepHom_repBraiding {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (hR : IsQuasitriangular R) (ρ : H →ₐ[k] Module.End k V)
    (σ : H →ₐ[k] Module.End k W) :
    Hopf.IsRepHom (Hopf.tensorRep ρ σ) (Hopf.tensorRep σ ρ) (Hopf.repBraiding R ρ σ) ∧
      Function.Bijective (Hopf.repBraiding R ρ σ) :=
  ⟨Hopf.isRepHom_repBraiding (isQuasitriangular_iff_isUniversalRMatrix.1 hR) ρ σ,
    Hopf.repBraiding_bijective (isQuasitriangular_iff_isUniversalRMatrix.1 hR) ρ σ⟩

end Consequences

end QuasitriangularSanity

/-!
# Tests for cotriangular forms

The tests of `HopfAlgebra.IsCotriangular`, the coquasitriangular forms `r` whose inverse for the
convolution product is the form with the arguments exchanged.

* Examples: `ε ⊗ ε` exactly on the commutative Hopf algebras; the form of a bicharacter `χ` of a
  commutative group exactly if `χ(a, b) χ(b, a) = 1`, so in particular that of `χ(a, b) / χ(b, a)`;
  forms on Sweedler's algebra, which is neither commutative nor cocommutative.
* Non-example: the bicharacter `2 ^ (a b)` of the integers gives a coquasitriangular form that is
  not cotriangular.
-/

namespace CotriangularSanity

open TensorProduct HopfAlgebra Coalgebra CoquasitriangularSanity

section General

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The condition in coordinates: `∑ r(h₁, g₁) r(g₂, h₂) = ε(h) ε(g)`, for any ways to write the
two coproducts as sums of pure tensors. -/
theorem sum_eq_counit_mul_counit {r : H →ₗ[k] H →ₗ[k] k} (hr : IsCotriangular r) {h g : H}
    {ι κ : Type*} (s : Finset ι) (t : Finset κ) (h₁ h₂ : ι → H) (g₁ g₂ : κ → H)
    (hs : comul (R := k) h = ∑ i ∈ s, h₁ i ⊗ₜ h₂ i)
    (ht : comul (R := k) g = ∑ j ∈ t, g₁ j ⊗ₜ g₂ j) :
    ∑ i ∈ s, ∑ j ∈ t, r (h₁ i) (g₁ j) * r (g₂ j) (h₂ i) = counit (R := k) h * counit g := by
  rw [← hr.cotriangular h g, hs, ht, Finset.sum_comm]
  simp [sum_tmul, tmul_sum]

/-- A coquasitriangular form `r` is cotriangular exactly when the form with the arguments exchanged
is its inverse for the convolution product. -/
theorem isCotriangular_iff_convMul_flip {r : H →ₗ[k] H →ₗ[k] k} :
    IsCotriangular r ↔ IsCoquasitriangular r ∧
      WithConv.toConv (lift r) * WithConv.toConv (lift r.flip) = 1 := by
  have e : lift r ∘ₗ (TensorProduct.comm k H H).toLinearMap = lift r.flip := by
    ext a b
    simp
  constructor
  · intro h
    refine ⟨h.toIsCoquasitriangular, ?_⟩
    have h1 := h.cotriangular
    rw [e] at h1
    ext a b
    simpa [LinearMap.convMul_def, mul_comm, AlgebraTensorModule.tensorTensorTensorComm_eq]
      using h1 a b
  · intro h
    refine ⟨h.1, fun a b => ?_⟩
    have h1 := congrArg (fun f : WithConv (H ⊗[k] H →ₗ[k] k) => f.ofConv (a ⊗ₜ b)) h.2
    rw [e]
    simpa [LinearMap.convMul_def, mul_comm, AlgebraTensorModule.tensorTensorTensorComm_eq]
      using h1

/-- The form `ε ⊗ ε` is cotriangular exactly on the commutative Hopf algebras. -/
theorem isCotriangular_trivialForm_iff :
    IsCotriangular (trivialForm (k := k) (H := H)) ↔ ∀ a b : H, a * b = b * a := by
  rw [isCotriangular_iff_convMul_flip, isCoquasitriangular_trivialForm_iff, and_iff_left_iff_imp]
  intro _
  have e : WithConv.toConv (lift (trivialForm (k := k) (H := H))) = 1 := by
    ext a b
    simp [trivialForm_apply, mul_comm]
  have e' : (trivialForm (k := k) (H := H)).flip = trivialForm := by
    ext a b
    simp [trivialForm_apply, mul_comm]
  rw [e', e, mul_one]

end General

section Bicharacter

variable {k G : Type*} [CommRing k] [CommGroup G]

/-- The form of a bicharacter `χ` of a commutative group is cotriangular exactly when
`χ(a, b) χ(b, a) = 1` for all `a` and `b`. -/
theorem isCotriangular_bicharacterForm_iff (χ : G →* G →* kˣ) :
    IsCotriangular (bicharacterForm χ) ↔ ∀ a b, χ a b * χ b a = 1 := by
  constructor
  · intro h a b
    have h1 := h.cotriangular (.single a 1) (.single b 1)
    refine Units.ext ?_
    simpa [bicharacterForm_single] using h1
  · intro h
    refine isCotriangular_iff_convMul_flip.2 ⟨isCoquasitriangular_bicharacterForm χ, ?_⟩
    ext a b
    have h1 := congrArg Units.val (h a b)
    simpa [LinearMap.convMul_def, bicharacterForm_single] using h1

/-- For every bicharacter `χ` of a commutative group, the bicharacter `χ(a, b) / χ(b, a)` gives a
cotriangular form. -/
theorem isCotriangular_div_flip (χ : G →* G →* kˣ) :
    IsCotriangular (bicharacterForm (χ / χ.flip)) :=
  (isCotriangular_bicharacterForm_iff _).2 fun a b => by simp

/-- The coquasitriangular form with the values `2 ^ (a b)` on the group algebra of the integers is
not cotriangular. -/
theorem not_isCotriangular_two_zpow :
    ¬ IsCotriangular (bicharacterForm (zpowersHom (Multiplicative ℤ →* ℚˣ)
      (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)))) := by
  intro h
  have h1 := congrArg Units.val ((isCotriangular_bicharacterForm_iff _).1 h
    (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1))
  norm_num [zpowersHom_apply] at h1

end Bicharacter

section Sweedler

open Hopf

variable {R : Type*} [CommRing R]

/-- On Sweedler's algebra every form `sweedlerForm α` is cotriangular. Its value at `(x, x)` is
`α`. -/
theorem isCotriangular_sweedlerForm (α : R) :
    IsCotriangular (sweedlerForm α) ∧ sweedlerForm α Sweedler.x Sweedler.x = α := by
  refine ⟨isCotriangular_iff_convMul_flip.2 ⟨isCoquasitriangular_sweedlerForm α, ?_⟩,
    by simp [sweedlerForm_apply]⟩
  ext <;> simp [LinearMap.convMul_apply, sweedlerForm_apply, Algebra.TensorProduct.one_def,
    add_tmul, tmul_add] <;> ring

end Sweedler

end CotriangularSanity

/-!
# Tests for Hopf 2-cocycles

The tests of `HopfAlgebra.IsDualTwist`, the property of a linear form `σ` on `H ⊗ H` that makes
it a Hopf 2-cocycle of the Hopf algebra `H`.

* Group algebras: a form on `k[G] ⊗ k[G]` is a Hopf 2-cocycle exactly when its values on pairs
  of group elements are invertible and form a normalized 2-cocycle of `G`; equivalently, when it
  is invertible for convolution and the product `x ⋆ y = σ(x₁ ⊗ y₁) x₂ y₂` is associative with
  unit `1`.
* Examples: `ε ⊗ ε` on every Hopf algebra; every bicharacter of a group; the sign bicharacter
  of the group of order two; a bicharacter of the four-group that is not symmetric.
* Non-examples: zero; the constant `2`, which fails the normalization only; a normalized
  cocycle with a value `0`, which fails the invertibility only; a normalized function on the
  cyclic group of order three with invertible values that fails the cocycle identity only.
* A Hopf algebra that is not cocommutative: on Sweedler's four-dimensional Hopf algebra the
  form `σ(a ⊗ b) = f(a₁ b₁) f⁻¹(a₂) f⁻¹(b₂)` of an invertible linear form `f` is a Hopf
  2-cocycle, and its convolution inverse is not. Group algebras do not see which tensor legs
  enter which factor of the cocycle identity; these two tests do.
-/

namespace DualTwistSanity

open TensorProduct HopfAlgebra MonoidAlgebra

/-! ### Every Hopf algebra -/

section General

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The form `ε ⊗ ε` is the unit of the convolution algebra of forms on `H ⊗ H`. -/
theorem toConv_counit_tmul_counit :
    WithConv.toConv (LinearMap.mul' k k ∘ₗ TensorProduct.map (Coalgebra.counit (R := k) (A := H))
      (Coalgebra.counit (R := k) (A := H))) = 1 := by
  ext x y
  simp [mul_comm]

/-- Example. On every Hopf algebra the form `ε ⊗ ε`, `x ⊗ y ↦ ε(x) ε(y)`, is a Hopf
2-cocycle. -/
theorem isDualTwist_counit_tmul_counit :
    IsDualTwist (LinearMap.mul' k k ∘ₗ TensorProduct.map (Coalgebra.counit (R := k) (A := H))
      (Coalgebra.counit (R := k) (A := H))) := by
  set σ₀ : H ⊗[k] H →ₗ[k] k := LinearMap.mul' k k ∘ₗ
    TensorProduct.map (Coalgebra.counit (R := k) (A := H)) (Coalgebra.counit (R := k) (A := H))
    with hσ
  have h1 : WithConv.toConv σ₀ = 1 := toConv_counit_tmul_counit
  have hconv : ∀ x y : H, LinearMap.mul' k k (TensorProduct.map σ₀ σ₀
      (tensorTensorTensorComm k H H H H
        (Coalgebra.comul (R := k) x ⊗ₜ[k] Coalgebra.comul (R := k) y))) =
        Coalgebra.counit (R := k) x * Coalgebra.counit (R := k) y := by
    intro x y
    have h2 := congrArg (fun f : WithConv (H ⊗[k] H →ₗ[k] k) => f.ofConv (x ⊗ₜ[k] y))
      (show WithConv.toConv σ₀ * WithConv.toConv σ₀ = WithConv.toConv σ₀ by rw [h1, mul_one])
    simp only [LinearMap.convMul_apply] at h2
    rw [show tensorTensorTensorComm k H H H H (Coalgebra.comul (R := k) x ⊗ₜ[k]
      Coalgebra.comul (R := k) y) = Coalgebra.comul (R := k) (x ⊗ₜ[k] y) from rfl, h2]
    simp [hσ]
  have hl : ∀ z : H, σ₀ ∘ₗ (TensorProduct.mk k H H).flip z ∘ₗ LinearMap.mul' k H =
      Coalgebra.counit (R := k) z • σ₀ := by
    intro z
    ext a b
    simp [hσ]
    ring
  have hr : ∀ x : H, σ₀ ∘ₗ TensorProduct.mk k H H x ∘ₗ LinearMap.mul' k H =
      Coalgebra.counit (R := k) x • σ₀ := by
    intro x
    ext a b
    simp [hσ]
  refine ⟨h1 ▸ isUnit_one, fun x y z => ?_, fun x => by simp [hσ], fun x => by simp [hσ]⟩
  rw [hl, hr, TensorProduct.map_smul_left, TensorProduct.map_smul_left, LinearMap.smul_apply,
    LinearMap.smul_apply, map_smul, map_smul, hconv, hconv, smul_eq_mul, smul_eq_mul]
  ring

/-- Non-example. Over a non-zero ring the zero form is not a Hopf 2-cocycle: it is not
normalized. -/
theorem not_isDualTwist_zero [Nontrivial k] : ¬ IsDualTwist (0 : H ⊗[k] H →ₗ[k] k) := by
  intro h
  have h1 := h.apply_one_tmul (1 : H)
  rw [LinearMap.zero_apply, Bialgebra.counit_one] at h1
  exact zero_ne_one h1

/-- Value. A Hopf 2-cocycle takes the value `1` on `1 ⊗ 1`. -/
theorem apply_one_tmul_one {σ : H ⊗[k] H →ₗ[k] k} (h : IsDualTwist σ) :
    σ ((1 : H) ⊗ₜ[k] (1 : H)) = 1 := by
  rw [h.apply_one_tmul, Bialgebra.counit_one]

end General

/-! ### Group algebras -/

section GroupAlgebra

variable {k : Type*} {G : Type*} [CommRing k] [Group G]

/-- The notion on group algebras. The form with the values `ω (g, h)` is a Hopf 2-cocycle of
the group algebra `k[G]` exactly when all values are invertible, `ω` satisfies the 2-cocycle
identity `ω (a b, c) ω (a, b) = ω (a, b c) ω (b, c)` and `ω (1, a) = 1 = ω (a, 1)`: the Hopf
2-cocycles of `k[G]` are the normalized 2-cocycles of `G` with values in the units of `k`. -/
theorem isDualTwist_cochainForm_iff (ω : G → G → k) :
    IsDualTwist (cochainForm k ω) ↔
      (∀ a b, IsUnit (ω a b)) ∧ (∀ a b c, ω (a * b) c * ω a b = ω a (b * c) * ω b c) ∧
        (∀ a, ω 1 a = 1) ∧ ∀ a, ω a 1 = 1 := by
  constructor
  · intro h
    refine ⟨fun a b => ?_, fun a b c => ?_, fun a => ?_, fun a => ?_⟩
    · obtain ⟨u, hu⟩ := h.isUnit
      exact isUnit_of_cochainForm_convMul_eq_one ω (↑u⁻¹) (by rw [← hu]; exact u.mul_inv) a b
    · have h1 := h.cocycle (single a 1) (single b 1) (single c 1)
      rw [(cochainForm_cocycle_single ω a b c 1 1 1).1,
        (cochainForm_cocycle_single ω a b c 1 1 1).2] at h1
      simpa using h1
    · simpa [one_def] using h.apply_one_tmul (single a 1)
    · simpa [one_def] using h.apply_tmul_one (single a 1)
  · rintro ⟨hu, hc, h1, h2⟩
    exact ⟨isUnit_cochainForm ω hu, cochainForm_cocycle ω hc, cochainForm_one_tmul ω h1,
      cochainForm_tmul_one ω h2⟩

/-- Every form on `k[G] ⊗ k[G]` is covered: a linear form `σ` is a Hopf 2-cocycle of `k[G]`
exactly when its values `σ(g ⊗ h)` on group elements are invertible, satisfy
`σ(a b ⊗ c) σ(a ⊗ b) = σ(a ⊗ b c) σ(b ⊗ c)` and `σ(1 ⊗ a) = 1 = σ(a ⊗ 1)`. -/
theorem isDualTwist_monoidAlgebra_iff (σ : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G →ₗ[k] k) :
    IsDualTwist σ ↔
      (∀ a b : G, IsUnit (σ (single a 1 ⊗ₜ[k] single b 1))) ∧
      (∀ a b c : G, σ (single (a * b) 1 ⊗ₜ[k] single c 1) * σ (single a 1 ⊗ₜ[k] single b 1) =
        σ (single a 1 ⊗ₜ[k] single (b * c) 1) * σ (single b 1 ⊗ₜ[k] single c 1)) ∧
      (∀ a : G, σ (single 1 1 ⊗ₜ[k] single a 1) = 1) ∧
        ∀ a : G, σ (single a 1 ⊗ₜ[k] single 1 1) = 1 := by
  obtain ⟨ω, rfl⟩ : ∃ ω : G → G → k, σ = cochainForm k ω := ⟨_, eq_cochainForm σ⟩
  simpa using isDualTwist_cochainForm_iff ω

/-- Property. A form `σ` on `k[G] ⊗ k[G]` is a Hopf 2-cocycle exactly when it is invertible for
the convolution product and the product `x ⋆ y = σ(x₁ ⊗ y₁) x₂ y₂` on `k[G]` is associative with
unit `1`: the cocycle identity is what makes the twisted product associative. -/
theorem isDualTwist_monoidAlgebra_iff_formMul
    (σ : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G →ₗ[k] k) :
    IsDualTwist σ ↔ IsUnit (WithConv.toConv σ) ∧
      (∀ x y z : MonoidAlgebra k G, Bialgebra.formMul σ (Bialgebra.formMul σ x y) z =
        Bialgebra.formMul σ x (Bialgebra.formMul σ y z)) ∧
      ∀ x : MonoidAlgebra k G, Bialgebra.formMul σ 1 x = x ∧ Bialgebra.formMul σ x 1 = x := by
  obtain ⟨ω, rfl⟩ : ∃ ω : G → G → k, σ = cochainForm k ω := ⟨_, eq_cochainForm σ⟩
  rw [isDualTwist_cochainForm_iff, formMul_cochainForm_assoc_iff, formMul_cochainForm_one_iff]
  refine and_congr_left fun _ => ⟨isUnit_cochainForm _, fun h a b => ?_⟩
  obtain ⟨u, hu⟩ := h
  exact isUnit_of_cochainForm_convMul_eq_one _ (↑u⁻¹) (by rw [← hu]; exact u.mul_inv) a b

/-- Value. The twisted product of two group elements is `g ⋆ h = σ(g ⊗ h) g h`. -/
theorem formMul_single_single (σ : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G →ₗ[k] k) (a b : G) :
    Bialgebra.formMul σ (single a 1) (single b 1) =
      single (a * b) (σ (single a 1 ⊗ₜ[k] single b 1)) := by
  obtain ⟨ω, rfl⟩ : ∃ ω : G → G → k, σ = cochainForm k ω := ⟨_, eq_cochainForm σ⟩
  simp

/-- Example. Every bicharacter of a group, a function `χ : G × G → kˣ` that is multiplicative
in each argument, is a Hopf 2-cocycle of the group algebra. -/
theorem isDualTwist_of_bicharacter (χ : G → G → kˣ)
    (hl : ∀ a b c, χ (a * b) c = χ a c * χ b c) (hr : ∀ a b c, χ a (b * c) = χ a b * χ a c) :
    IsDualTwist (cochainForm k fun a b => (χ a b : k)) := by
  have h1 : ∀ a, χ 1 a = 1 := fun a => by
    have h := hl 1 1 a
    rw [mul_one] at h
    exact (mul_eq_left.1 h.symm)
  have h2 : ∀ a, χ a 1 = 1 := fun a => by
    have h := hr a 1 1
    rw [mul_one] at h
    exact (mul_eq_left.1 h.symm)
  refine (isDualTwist_cochainForm_iff _).2 ⟨fun a b => (χ a b).isUnit, fun a b c => ?_,
    fun a => by rw [h1]; rfl, fun a => by rw [h2]; rfl⟩
  rw [hl, hr]
  push_cast
  ring

end GroupAlgebra

/-! ### Examples and non-examples on small groups -/

section Concrete

/-- Example. The sign bicharacter of the group of order two is a Hopf 2-cocycle of its group
algebra over the rationals. -/
theorem isDualTwist_signCochain : IsDualTwist (cochainForm ℚ signCochain) := by
  refine (isDualTwist_cochainForm_iff _).2 ⟨fun a b => ?_, signCochain_cocycle, fun a => ?_,
    fun a => ?_⟩
  · rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      simp [signCochain]
  · simp [signCochain]
  · simp [signCochain]

/-- Value. The sign cocycle takes the value `-1` on `g ⊗ g`, `g` the generator, where `ε ⊗ ε`
takes the value `1`: it is a second Hopf 2-cocycle of this group algebra. -/
theorem cochainForm_signCochain_apply :
    cochainForm ℚ signCochain (single (-1) 1 ⊗ₜ[ℚ] single (-1) 1) = -1 := by
  simp [signCochain]

/-- Example. A bicharacter of the four-group that is not symmetric is a Hopf 2-cocycle: the
cocycle identity does not ask for `σ(x ⊗ y) = σ(y ⊗ x)`. -/
theorem isDualTwist_skewCochain : IsDualTwist (cochainForm ℚ skewCochain) := by
  refine (isDualTwist_cochainForm_iff _).2 ⟨fun a b => ?_, skewCochain_cocycle, fun a => ?_,
    fun a => ?_⟩
  · obtain ⟨a₁, a₂⟩ := a
    obtain ⟨b₁, b₂⟩ := b
    rcases Int.units_eq_one_or a₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or b₂ with rfl | rfl <;> simp [skewCochain]
  · simp [skewCochain]
  · simp [skewCochain]

/-- Value. The cocycle of `isDualTwist_skewCochain` is not symmetric: it is `-1` on `a ⊗ b` and
`1` on `b ⊗ a` for the two generators `a = (-1, 1)` and `b = (1, -1)`. -/
theorem cochainForm_skewCochain_apply :
    cochainForm ℚ skewCochain (single (-1, 1) 1 ⊗ₜ[ℚ] single (1, -1) 1) = -1 ∧
      cochainForm ℚ skewCochain (single (1, -1) 1 ⊗ₜ[ℚ] single (-1, 1) 1) = 1 := by
  constructor <;> simp [skewCochain]

/-- Non-example. The constant form with all values `2` on the group of order two is
invertible for convolution and satisfies the cocycle identity, but it is not normalized: it is
not a Hopf 2-cocycle. -/
theorem not_isDualTwist_const_two : ¬ IsDualTwist (cochainForm ℚ fun _ _ : ℤˣ => (2 : ℚ)) := by
  intro h
  have h1 := ((isDualTwist_cochainForm_iff _).1 h).2.2.1 1
  norm_num at h1

/-- Non-example. The form on the group of order two with the value `0` on `g ⊗ g` and `1` on
the other pairs is normalized and satisfies the cocycle identity, but it has no inverse for
convolution: it is not a Hopf 2-cocycle. -/
theorem not_isDualTwist_degenerateCochain : ¬ IsDualTwist (cochainForm ℚ degenerateCochain) := by
  intro h
  have h1 := ((isDualTwist_cochainForm_iff _).1 h).1 (-1) (-1)
  simp [degenerateCochain] at h1

/-- Non-example. On the cyclic group of order three the normalized function with the value `2`
on `g ⊗ g` and `1` elsewhere has invertible values, but it fails the cocycle identity at
`(g, g, g²)`: it is not a Hopf 2-cocycle. -/
theorem not_isDualTwist_cubicCochain : ¬ IsDualTwist (cochainForm ℚ cubicCochain) := by
  intro h
  have h1 := ((isDualTwist_cochainForm_iff _).1 h).2.1 (Multiplicative.ofAdd 1)
    (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 2)
  have e1 : (Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd 2 := by decide
  have e2 : (Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd 2) =
      Multiplicative.ofAdd 0 := by decide
  have e3 : Multiplicative.ofAdd (2 : ZMod 3) ≠ Multiplicative.ofAdd 1 := by decide
  have e4 : (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd 1 := by decide
  rw [e1, e2] at h1
  simp [cubicCochain, e3] at h1
  exact e4 h1

end Concrete

/-! ### A Hopf algebra that is not cocommutative -/

section Sweedler

open Hopf

/-- Example. On Sweedler's four-dimensional Hopf algebra over the rationals, which is not
cocommutative, the form `σ(a ⊗ b) = f(a₁ b₁) f⁻¹(a₂) f⁻¹(b₂)` of the linear form `f` with the
values `1`, `1`, `1`, `0` on the basis `1`, `g`, `x`, `g x` is a Hopf 2-cocycle. -/
theorem isDualTwist_coboundaryForm : IsDualTwist (Sweedler.coboundaryForm ℚ) where
  isUnit :=
    ⟨⟨_, _, Sweedler.coboundaryForm_convMul_inv, Sweedler.coboundaryFormInv_convMul⟩, rfl⟩
  cocycle := Sweedler.coboundaryForm_cocycle
  apply_one_tmul := Sweedler.coboundaryForm_one_tmul
  apply_tmul_one := Sweedler.coboundaryForm_tmul_one

/-- Value. The cocycle of `isDualTwist_coboundaryForm` is not `ε ⊗ ε`, and it is not
symmetric: it is `-1` on `x ⊗ x` and on `g x ⊗ g`, and `1` on `g ⊗ g x`. -/
theorem coboundaryForm_apply :
    Sweedler.coboundaryForm ℚ (Sweedler.x ⊗ₜ[ℚ] Sweedler.x) = -1 ∧
      Sweedler.coboundaryForm ℚ (Sweedler.gx ⊗ₜ[ℚ] Sweedler.g) = -1 ∧
      Sweedler.coboundaryForm ℚ (Sweedler.g ⊗ₜ[ℚ] Sweedler.gx) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Sweedler.coboundaryForm_tmul]

/-- The cocycle of `isDualTwist_coboundaryForm` is `a ⊗ b ↦ f(a₁ b₁) f⁻¹(a₂) f⁻¹(b₂)`, where
`f` and `f⁻¹` are inverse to each other for the convolution product of linear forms. -/
theorem coboundaryForm_eq_coboundary :
    Sweedler.coboundaryForm ℚ = LinearMap.mul' ℚ ℚ ∘ₗ
        TensorProduct.map (Sweedler.gaugeForm ℚ ∘ₗ LinearMap.mul' ℚ (Sweedler ℚ))
          (Sweedler.tensorCoeff (Sweedler.gaugeFormInv ℚ) (Sweedler.gaugeFormInv ℚ)) ∘ₗ
        (tensorTensorTensorComm ℚ (Sweedler ℚ) (Sweedler ℚ) (Sweedler ℚ)
          (Sweedler ℚ)).toLinearMap ∘ₗ
        TensorProduct.map Coalgebra.comul Coalgebra.comul ∧
      WithConv.toConv (Sweedler.gaugeForm ℚ) * WithConv.toConv (Sweedler.gaugeFormInv ℚ) = 1 ∧
      WithConv.toConv (Sweedler.gaugeFormInv ℚ) * WithConv.toConv (Sweedler.gaugeForm ℚ) = 1 :=
  ⟨Sweedler.coboundaryForm_eq, Sweedler.gaugeForm_convMul_inv, Sweedler.gaugeFormInv_convMul⟩

/-- Non-example. The convolution inverse of the cocycle of `isDualTwist_coboundaryForm` is
invertible for convolution and normalized, but it fails the cocycle identity at `(g, x, x)`,
where the two sides are `2` and `3`: the inverse of a Hopf 2-cocycle need not be one. -/
theorem not_isDualTwist_coboundaryFormInv :
    ¬ IsDualTwist (Sweedler.coboundaryFormInv ℚ) ∧
      IsUnit (WithConv.toConv (Sweedler.coboundaryFormInv ℚ)) ∧
      (∀ a, Sweedler.coboundaryFormInv ℚ (1 ⊗ₜ[ℚ] a) = Coalgebra.counit (R := ℚ) a) ∧
      ∀ a, Sweedler.coboundaryFormInv ℚ (a ⊗ₜ[ℚ] 1) = Coalgebra.counit (R := ℚ) a := by
  refine ⟨fun h => ?_,
    ⟨⟨_, _, Sweedler.coboundaryFormInv_convMul, Sweedler.coboundaryForm_convMul_inv⟩, rfl⟩,
    Sweedler.coboundaryFormInv_one_tmul, Sweedler.coboundaryFormInv_tmul_one⟩
  have h1 := h.cocycle Sweedler.g Sweedler.x Sweedler.x
  rw [Sweedler.coboundaryFormInv_cocycle_g_x_x.1, Sweedler.coboundaryFormInv_cocycle_g_x_x.2]
    at h1
  norm_num at h1

end Sweedler

end DualTwistSanity

namespace RibbonElementSanity

open TensorProduct HopfAlgebra Hadic.FunctionMonoid

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

/-- The Drinfeld element of `a ⊗ b` is `S(b) a`, in this order. -/
theorem drinfeldElement_tmul {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] (a b : H) :
    drinfeldElement (a ⊗ₜ[k] b) = antipode k b * a := by
  simp [drinfeldElement]

/-- The Drinfeld element is linear in the tensor and is `1` at `1 ⊗ 1`. -/
theorem drinfeldElement_one_add {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    (T : H ⊗[k] H) :
    drinfeldElement (1 + T) = 1 + drinfeldElement T := by
  simp [drinfeldElement, Algebra.TensorProduct.one_def]

/-- For the bicharacter `ω^{xy}` of the group of order three the Drinfeld element `a ↦ χ(a, a⁻¹)`
is a ribbon element, with value `ω²` at the generator. -/
theorem isRibbon_cyclicThree :
    IsRibbon (ofFun₂ cyclicThreeChar) (drinfeldElement (ofFun₂ cyclicThreeChar)) ∧
      drinfeldElement (ofFun₂ cyclicThreeChar) (Multiplicative.ofAdd 1) = cubeRoot ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [drinfeldElement_ofFun₂]
    exact isRibbon_ofFun₂ (χ' := fun x y => star (cyclicThreeChar x y))
      (fun x y => (mul_comm _ _).trans (star_cyclicThreeChar_mul x y)) cyclicThreeChar_mul_left
      cyclicThreeChar_mul_right
  · rw [drinfeldElement_ofFun₂]
    exact cyclicThreeChar_ofAdd_one_inv

/-- For the same R-matrix `1` is not a ribbon element: `u S(u)` is not `1`. -/
theorem not_isRibbon_one_cyclicThree : ¬ IsRibbon (ofFun₂ cyclicThreeChar) 1 := by
  intro h
  have h1 := congrFun h.mul_self (Multiplicative.ofAdd 1)
  rw [drinfeldElement_ofFun₂, one_mul, Pi.mul_apply] at h1
  change (1 : ℂ) = cyclicThreeChar _ _ * cyclicThreeChar _ _ at h1
  rw [inv_inv, cyclicThreeChar_ofAdd_one_inv, cyclicThreeChar_comm,
    cyclicThreeChar_ofAdd_one_inv] at h1
  have h3 : cubeRoot ^ 3 * cubeRoot = 1 := by linear_combination -h1
  rw [cubeRoot_pow_three, one_mul] at h3
  exact star_cubeRoot_ne (by rw [h3, star_one])

/-- Over the ground ring, `R = -1` and `v = 1` satisfy all the equations on `v`, but `-1` is not
an R-matrix, so `1` is not a ribbon element for it. -/
theorem not_isRibbon_neg_one : ¬ IsRibbon (-1 : ℚ ⊗[ℚ] ℚ) 1 := by
  intro h
  have h1 := (QuasitriangularSanity.counit_eq_one h.isQuasitriangular).1
  simp [Algebra.TensorProduct.one_def] at h1
  norm_num at h1

/-- A ribbon element squares to `u S(u)` and has counit `1`. -/
theorem isRibbon_values {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H}
    {v : H} (h : IsRibbon R v) :
    v * v = drinfeldElement R * antipode k (drinfeldElement R) ∧
      Coalgebra.counit (R := k) v = 1 ∧ antipode k v = v :=
  ⟨h.mul_self, h.counit_eq_one, h.antipode_eq⟩

/-- Agreement with `Hopf.IsRibbonElement`: the two notions of a ribbon element of the library are
the same. -/
theorem isRibbon_iff_isRibbonElement {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    {R : H ⊗[k] H} {v : H} : IsRibbon R v ↔ Hopf.IsRibbonElement k R v := by
  have hu : drinfeldElement R = Hopf.drinfeldElement k R := by
    induction R using TensorProduct.induction_on with
    | zero => simp [drinfeldElement, Hopf.drinfeldElement]
    | tmul e f => simp [drinfeldElement, Hopf.drinfeldElement]
    | add x y hx hy =>
      simp only [drinfeldElement, Hopf.drinfeldElement, map_add] at hx hy ⊢
      rw [hx, hy]
  constructor
  · intro h
    exact { QuasitriangularSanity.isQuasitriangular_iff_isUniversalRMatrix.1 h.isQuasitriangular
      with
      isUnit_ribbon := h.isUnit
      central := fun x => (h.commute x).eq
      sq := by rw [← hu]; exact h.mul_self
      antipode_eq := h.antipode_eq
      counit_eq := h.counit_eq_one
      comul_mul := h.comul_mul }
  · intro h
    exact
      { isQuasitriangular :=
          QuasitriangularSanity.isQuasitriangular_iff_isUniversalRMatrix.2 h.toIsUniversalRMatrix
        isUnit := h.isUnit_ribbon
        commute := h.central
        comul_mul := h.comul_mul
        antipode_eq := h.antipode_eq
        mul_self := by rw [hu]; exact h.sq
        counit_eq_one := h.counit_eq }

end RibbonElementSanity

/-! ### Quantum symmetric algebras -/

namespace QuantumSymmetricSanity

open CategoryTheory MonoidalCategory Limits MonObj ComplementaryLemmas.QuantumSymmetric RibbonTargets

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The definition in the words of its source: the tensor algebra `T` of `X`, divided by the
two-sided ideal of the relations `c = id`, is the quantum symmetric algebra. -/
theorem isQuantumSymmetricAlgebra_of_tensorAlgebra [Preadditive C] [MonoidalPreadditive C]
    {X T A : C} [MonObj T] [MonObj A] (ι : X ⟶ T)
    (hT : ∀ (B : C) [MonObj B] (j : X ⟶ B), ∃! f : T ⟶ B, IsMonHom f ∧ ι ≫ f = j)
    (π : T ⟶ A) [IsMonHom π] [Epi (π ⊗ₘ π)] (w : idealMap ι ≫ π = 0)
    (hπ : IsColimit (CokernelCofork.ofπ π w)) : IsQuantumSymmetricAlgebra (ι ≫ π) :=
  of_tensorAlgebra ι hT π w hπ

/-- Two quantum symmetric algebras of the same object are isomorphic as algebras, by an isomorphism
that fixes the generators. -/
theorem exists_iso_of_isQuantumSymmetricAlgebra {X A A' : C} [MonObj A] [MonObj A'] {ι : X ⟶ A}
    {ι' : X ⟶ A'} (h : IsQuantumSymmetricAlgebra ι) (h' : IsQuantumSymmetricAlgebra ι') :
    ∃ e : A ≅ A', IsMonHom e.hom ∧ ι ≫ e.hom = ι' :=
  exists_iso h h'

/-- The algebra is commutative, in a closed category with equalizers. -/
theorem isCommMonObj_of_isQuantumSymmetricAlgebra [MonoidalClosed C] [HasEqualizers C] {X A : C}
    [MonObj A] {ι : X ⟶ A} (h : IsQuantumSymmetricAlgebra ι) : IsCommMonObj A :=
  isCommMonObj h

/-- The universal property in the words of the source: a commutative algebra which is a quotient of
the tensor algebra is a quotient of the quantum symmetric algebra. -/
theorem exists_epi_of_isCommMonObj {X T A B : C} [MonObj T] [MonObj A] [MonObj B] [IsCommMonObj B]
    {t : X ⟶ T} (hT : ∀ (D : C) [MonObj D] (j : X ⟶ D), ∃! f : T ⟶ D, IsMonHom f ∧ t ≫ f = j)
    {ι : X ⟶ A} (h : IsQuantumSymmetricAlgebra ι) (p : T ⟶ B) [IsMonHom p] [Epi p] :
    ∃ f : A ⟶ B, IsMonHom f ∧ Epi f ∧ ι ≫ f = t ≫ p :=
  exists_epi hT h p

end General

/-- On the line of degree `1` in the vector spaces graded by `ℤ/3`, whose braiding with itself is a
primitive cube root of unity, `c - id` is invertible. -/
theorem epi_braiding_sub_id : Epi ((β_ line1 line1).hom - 𝟙 (line1 ⊗ line1)) := by
  have h : ((ω ^ 2 - 1)⁻¹ • ((β_ line1 line1).hom + 𝟙 (line1 ⊗ line1))) ≫
      ((β_ line1 line1).hom - 𝟙 (line1 ⊗ line1)) = 𝟙 _ := by
    rw [Linear.smul_comp, Preadditive.add_comp, Preadditive.comp_sub, Preadditive.comp_sub,
      doubleBraiding_line1, Category.comp_id, Category.id_comp, Category.comp_id,
      sub_add_sub_cancel, ← one_smul ℂ (𝟙 (line1 ⊗ line1)), smul_smul, _root_.mul_one, ← sub_smul,
      smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 ω_sq_ne_one)]
  exact (SplitEpi.mk _ h).epi

attribute [local instance] squareZero in
/-- Example. The line of degree `1` in the vector spaces graded by `ℤ/3`, a fusion category whose
braiding is not symmetric: the braiding of the line with itself is a primitive cube root of unity,
and its quantum symmetric algebra is `1 ⊕ X`, where the product of two elements of `X` is zero. -/
theorem isQuantumSymmetricAlgebra_line :
    IsQuantumSymmetricAlgebra (biprod.inr : line1 ⟶ 𝟙_ GrVec3 ⊞ line1) :=
  have := epi_braiding_sub_id
  isQuantumSymmetricAlgebra_inr line1

/-- For the same line an algebra with a non-zero product of two generators is not the quantum
symmetric algebra. So the Nichols algebra of this line, the polynomials modulo `x³`, is another
algebra. -/
theorem not_isQuantumSymmetricAlgebra_of_mul_ne_zero {A : GrVec3} [MonObj A] {ι : line1 ⟶ A}
    (h : (ι ⊗ₘ ι) ≫ μ ≠ 0) : ¬ IsQuantumSymmetricAlgebra ι := fun h' =>
  have := epi_braiding_sub_id
  h (mul_eq_zero h'.comm)

/-- Non-example. In the category of sets the free monoid on two letters, the tensor algebra, is not
the quantum symmetric algebra of the set of letters: the letters do not commute. -/
theorem not_isQuantumSymmetricAlgebra_freeMonoid :
    ¬ IsQuantumSymmetricAlgebra (A := (MonTypeEquivalenceMon.inverse.obj
      (MonCat.of (FreeMonoid Bool))).X) (TypeCat.ofHom FreeMonoid.of) := by
  intro h
  have h1 : FreeMonoid.of false * FreeMonoid.of true = FreeMonoid.of true * FreeMonoid.of false :=
    types_congr_hom h.comm (true, false)
  exact absurd (congrArg FreeMonoid.toList h1) (by decide)

end QuantumSymmetricSanity
