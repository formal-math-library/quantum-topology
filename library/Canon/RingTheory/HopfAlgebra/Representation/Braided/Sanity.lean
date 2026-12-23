import Canon.Lemmas.Hopf.IsRibbonOfAntipode
import Canon.RingTheory.HopfAlgebra.Representation.Braided
import Mathlib.Data.Int.Order.Units
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Canon.Models.DrinfeldDouble.RMatrix

open CategoryTheory MonoidalCategory HopfAlgebra
open scoped TensorProduct

namespace HopfAlgebra.BraidedFDRep

/-- Every cocommutative Hopf algebra is quasitriangular with `R = 1 ⊗ 1`. -/
theorem isQuasitriangular_one_of_isCocomm {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    [Coalgebra.IsCocomm k H] : IsQuasitriangular (1 : H ⊗[k] H) where
  isUnit := isUnit_one
  comul_op h := by rw [Coalgebra.comm_comul, mul_one, one_mul]
  comul_left := by simp only [map_one, mul_one]
  comul_right := by simp only [map_one, mul_one]

variable {k : Type*} {U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {R : U ⊗[k] U}

/-- The braiding is `σ ∘ ρ_{X⊗Y}(R)` (the pin: `R` acts first, then the flip).
Catalogue: qt-con-braided-category-of-finite-dimensional-modules-from-an-r-matrix. -/
theorem braiding_hom_toLinearMap (hR : IsQuasitriangular R) (X Y : FDRep k U) :
    FDRep.Hom.toLinearMap (BraidedCategory.braiding (C := BraidedFDRep hR) X Y).hom =
      (TensorProduct.comm k X Y).toLinearMap ∘ₗ FDRep.act X Y R :=
  rfl

/-- The double braiding `c_{Y,X} ∘ c_{X,Y}` acts by `R₂₁ R` (EGNO §8.3, (8.32) for the twist).
Catalogue: qt-con-braided-category-of-finite-dimensional-modules-from-an-r-matrix. -/
theorem braiding_comp_braiding (hR : IsQuasitriangular R) (X Y : FDRep k U) :
    FDRep.Hom.toLinearMap ((BraidedCategory.braiding (C := BraidedFDRep hR) X Y).hom ≫
      (BraidedCategory.braiding (C := BraidedFDRep hR) Y X).hom) =
        FDRep.act X Y (TensorProduct.comm k U U R * R) := by
  have H (s t : U ⊗[k] U) : ((TensorProduct.comm k Y X).toLinearMap ∘ₗ FDRep.act Y X s) ∘ₗ
      (TensorProduct.comm k X Y).toLinearMap ∘ₗ FDRep.act X Y t =
        FDRep.act X Y (TensorProduct.comm k U U s * t) := by
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_mul, LinearMap.comp_zero, LinearMap.zero_comp]
    | add s s' hs hs' => simp only [map_add, add_mul, LinearMap.comp_add, LinearMap.add_comp, hs,
        hs']
    | tmul a b =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, mul_zero, LinearMap.comp_zero]
      | add t t' ht ht' => simp only [map_add, mul_add, LinearMap.comp_add, ht, ht']
      | tmul c d =>
        refine TensorProduct.ext' fun x y => ?_
        simp [FDRep.act, Module.endTensorEndAlgHom_apply,
          TensorProduct.AlgebraTensorModule.map_tmul]
  exact H R R

/-- For a cocommutative `H` with `R = 1 ⊗ 1` the braiding is the flip `σ`.
Catalogue: qt-con-braided-category-of-finite-dimensional-modules-from-an-r-matrix. -/
theorem braiding_of_isCocomm [Coalgebra.IsCocomm k U] (X Y : FDRep k U) :
    FDRep.Hom.toLinearMap (BraidedCategory.braiding
      (C := BraidedFDRep (isQuasitriangular_one_of_isCocomm (k := k) (H := U))) X Y).hom =
        (TensorProduct.comm k X Y).toLinearMap := by
  change (TensorProduct.comm k X Y).toLinearMap ∘ₗ FDRep.act X Y 1 = _
  rw [map_one, Module.End.one_eq_id, LinearMap.comp_id]

/-- The trivial representation of `ℚ` (a Hopf algebra over itself) on `ℚ²`. -/
noncomputable abbrev plane : FDRep ℚ ℚ := FDRep.trivial (Fin 2 → ℚ)

/-- On `k²` with `H = k`, `R = 1`: `c(e₀ ⊗ e₁) = e₁ ⊗ e₀`, not `e₀ ⊗ e₁`.
Catalogue: qt-con-braided-category-of-finite-dimensional-modules-from-an-r-matrix. -/
theorem braiding_rat_single :
    @id ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ)) (FDRep.Hom.toLinearMap
      (BraidedCategory.braiding
        (C := BraidedFDRep (isQuasitriangular_one_of_isCocomm (k := ℚ) (H := ℚ)))
          plane plane).hom) ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)) =
          (Pi.single 1 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ) :=
  (DFunLike.congr_fun (braiding_of_isCocomm (k := ℚ) (U := ℚ) plane plane) _).trans rfl

end HopfAlgebra.BraidedFDRep

namespace HopfAlgebra.BalancedFDRep

/-- A cocommutative Hopf algebra is ribbon with `R = 1 ⊗ 1`, `v = 1`. -/
theorem isRibbon_one_one {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    [Coalgebra.IsCocomm k H] : IsRibbon (1 : H ⊗[k] H) 1 := by
  refine .of_antipode_eq ?_ ?_ ?_ ?_ ?_
  · exact BraidedFDRep.isQuasitriangular_one_of_isCocomm
  · exact isUnit_one
  · exact fun x => Commute.one_left x
  · exact by simp [Algebra.TensorProduct.one_def]
  · exact HopfAlgebra.antipode_one

/-- In `ℚ[ℤˣ]`, `[-1] * [-1] = 1`. -/
theorem single_neg_one_mul_self :
    MonoidAlgebra.single (-1 : ℤˣ) (1 : ℚ) * MonoidAlgebra.single (-1) 1 = 1 := by
  rw [MonoidAlgebra.single_mul_single, Int.units_mul_self, mul_one, MonoidAlgebra.one_def]

/-- `(ℚ[ℤˣ], 1 ⊗ 1, [-1])` is ribbon: `[-1]` is central, grouplike and fixed by `S`. -/
theorem isRibbon_single_neg_one :
    IsRibbon (1 : MonoidAlgebra ℚ ℤˣ ⊗[ℚ] MonoidAlgebra ℚ ℤˣ) (MonoidAlgebra.single (-1) 1) := by
  refine .of_antipode_eq ?_ ?_ ?_ ?_ ?_
  · exact BraidedFDRep.isQuasitriangular_one_of_isCocomm
  · exact ⟨⟨_, _, single_neg_one_mul_self, single_neg_one_mul_self⟩, rfl⟩
  · exact fun x => Commute.all _ x
  · exact by simp [Algebra.TensorProduct.one_def]
  · exact by simp [MonoidAlgebra.antipode_single]

/-- The sign representation of `ℚ[ℤˣ]` on `ℚ`: `u` acts by the scalar `u`. -/
noncomputable def signRep : FDRep ℚ (MonoidAlgebra ℚ ℤˣ) where
  carrier := ℚ
  ρ := MonoidAlgebra.lift ℚ (Module.End ℚ ℚ) ℤˣ ((algebraMap ℚ (Module.End ℚ ℚ)).toMonoidHom.comp
    ((Int.castRingHom ℚ).toMonoidHom.comp (Units.coeHom ℤ)))

variable {k : Type*} {U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {R : U ⊗[k] U} {v : U}

/-- The twist is `θ_X = ρ_X(v⁻¹)` (the pin).
Catalogue: qt-con-twist-of-finite-dimensional-modules-from-a-ribbon-element. -/
theorem twist_hom_toLinearMap (h : IsRibbon R v) (X : FDRep k U) :
    FDRep.Hom.toLinearMap (BalancedCategory.twist (C := BalancedFDRep h) X).hom =
      X.ρ ↑h.isUnit.unit⁻¹ :=
  rfl

/-- `θ_X ∘ ρ_X(v) = id`: the twist is the action of `v⁻¹`, not of `v` (EGNO Proposition 8.11.2's
wording) — forced by (8.32) and `Δ(v) R₂₁ R = v ⊗ v`.
Catalogue: qt-con-twist-of-finite-dimensional-modules-from-a-ribbon-element. -/
theorem twist_hom_comp_ρ (h : IsRibbon R v) (X : FDRep k U) :
    FDRep.Hom.toLinearMap (BalancedCategory.twist (C := BalancedFDRep h) X).hom ∘ₗ X.ρ v =
      LinearMap.id := by
  change X.ρ ↑h.isUnit.unit⁻¹ ∘ₗ X.ρ v = LinearMap.id
  rw [← Module.End.mul_eq_comp, ← map_mul, h.isUnit.val_inv_mul, map_one, Module.End.one_eq_id]

/-- For `R = 1 ⊗ 1`, `v = 1` on a cocommutative `H` the twist is the identity.
Catalogue: qt-con-twist-of-finite-dimensional-modules-from-a-ribbon-element. -/
theorem twist_one_one [Coalgebra.IsCocomm k U] (X : FDRep k U) :
    FDRep.Hom.toLinearMap
      (BalancedCategory.twist (C := BalancedFDRep (isRibbon_one_one (k := k) (H := U))) X).hom =
        LinearMap.id := by
  have e : (↑(isRibbon_one_one (k := k) (H := U)).isUnit.unit⁻¹ : U) = 1 :=
    (mul_one _).symm.trans (isRibbon_one_one (k := k) (H := U)).isUnit.val_inv_mul
  change X.ρ ↑(isRibbon_one_one (k := k) (H := U)).isUnit.unit⁻¹ = LinearMap.id
  rw [e, map_one, Module.End.one_eq_id]

/-- On the sign representation of `(ℚ[ℤˣ], 1 ⊗ 1, [-1])` the twist is `-1`, not `1`.
Catalogue: qt-con-twist-of-finite-dimensional-modules-from-a-ribbon-element. -/
theorem twist_signRep :
    FDRep.Hom.toLinearMap
      (BalancedCategory.twist (C := BalancedFDRep isRibbon_single_neg_one) signRep).hom (1 : ℚ) =
        (-1 : ℚ) := by
  have e : (↑isRibbon_single_neg_one.isUnit.unit⁻¹ : MonoidAlgebra ℚ ℤˣ) =
      MonoidAlgebra.single (-1) 1 := Units.inv_eq_of_mul_eq_one_left single_neg_one_mul_self
  change signRep.ρ ↑isRibbon_single_neg_one.isUnit.unit⁻¹ (1 : ℚ) = (-1 : ℚ)
  rw [e]
  show MonoidAlgebra.lift ℚ (Module.End ℚ ℚ) ℤˣ ((algebraMap ℚ (Module.End ℚ ℚ)).toMonoidHom.comp
    ((Int.castRingHom ℚ).toMonoidHom.comp (Units.coeHom ℤ))) (MonoidAlgebra.single (-1) 1) (1 : ℚ) =
      (-1 : ℚ)
  rw [MonoidAlgebra.lift_single]
  simp

end HopfAlgebra.BalancedFDRep

namespace HopfAlgebra.BraidedFDRep

open Algebra.TensorProduct (includeLeft includeRight)

/-- EGNO Example 8.3.6's R-matrix on `ℚ[ℤ/2] = ℚ[ℤˣ]`, `g = [-1]`:
`R = ½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 − g ⊗ g)`. -/
noncomputable def rEGNO : MonoidAlgebra ℚ ℤˣ ⊗[ℚ] MonoidAlgebra ℚ ℤˣ :=
  (1 / 2 : ℚ) • (1 ⊗ₜ 1 + 1 ⊗ₜ MonoidAlgebra.single (-1) 1 + MonoidAlgebra.single (-1) 1 ⊗ₜ 1 -
    MonoidAlgebra.single (-1) 1 ⊗ₜ MonoidAlgebra.single (-1) 1)

/-- In `ℚ[ℤˣ]`, `Δ[-1] = [-1] ⊗ [-1]`. -/
theorem comul_single_neg_one :
    Bialgebra.comulAlgHom ℚ (MonoidAlgebra ℚ ℤˣ) (MonoidAlgebra.single (-1) 1) =
      MonoidAlgebra.single (-1) 1 ⊗ₜ MonoidAlgebra.single (-1) 1 := by
  rw [Bialgebra.comulAlgHom_apply, MonoidAlgebra.comul_single]
  simp

/-- `a ⊗ b = (a ⊗ 1) (1 ⊗ b)`. -/
theorem tmul_eq_includeLeft_mul_includeRight {A B : Type*} [Ring A] [Ring B] [Algebra ℚ A]
    [Algebra ℚ B] (a : A) (b : B) : a ⊗ₜ[ℚ] b = includeLeft (S := ℚ) a * includeRight b := by
  simp only [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- EGNO Example 8.3.6: `(ℚ[ℤˣ], rEGNO)` is quasitriangular. With `x, y, z` the copies of
`g = [-1]` in the three factors of `(H ⊗ H) ⊗ H` (so `x² = y² = z² = 1`) and `p = (1 + z) / 2`,
`q = (1 - z) / 2`: `R₁₃ R₂₃ = (p + x q) (p + y q) = p + x y q = (Δ ⊗ id) R`; symmetrically
`R₁₃ R₁₂ = (id ⊗ Δ) R`, and `R² = 1`. -/
theorem isQuasitriangular_rEGNO : IsQuasitriangular rEGNO := by
  have hc2 (A : Type) [Semiring A] [Algebra ℚ A] : 2 * algebraMap ℚ A (1 / 2) = 1 := by
    rw [two_mul, ← map_add, add_halves, map_one]
  have inv {B : Type} [Semiring B] [Algebra ℚ B] (f : MonoidAlgebra ℚ ℤˣ →ₐ[ℚ] B) :
      f (MonoidAlgebra.single (-1) 1) * f (MonoidAlgebra.single (-1) 1) = 1 := by
    rw [← map_mul, BalancedFDRep.single_neg_one_mul_self, map_one]
  have sm2 (t : MonoidAlgebra ℚ ℤˣ ⊗[ℚ] MonoidAlgebra ℚ ℤˣ) :
      (1 / 2 : ℚ) • t = algebraMap ℚ _ (1 / 2) * t := Algebra.smul_def (1 / 2 : ℚ) t
  have sm3 (t : MonoidAlgebra ℚ ℤˣ ⊗[ℚ] MonoidAlgebra ℚ ℤˣ ⊗[ℚ] MonoidAlgebra ℚ ℤˣ) :
      (1 / 2 : ℚ) • t = algebraMap ℚ _ (1 / 2) * t := Algebra.smul_def (1 / 2 : ℚ) t
  let iL : MonoidAlgebra ℚ ℤˣ →ₐ[ℚ] MonoidAlgebra ℚ ℤˣ ⊗[ℚ] MonoidAlgebra ℚ ℤˣ := includeLeft
  let iR : MonoidAlgebra ℚ ℤˣ →ₐ[ℚ] MonoidAlgebra ℚ ℤˣ ⊗[ℚ] MonoidAlgebra ℚ ℤˣ := includeRight
  let iL' : MonoidAlgebra ℚ ℤˣ ⊗[ℚ] MonoidAlgebra ℚ ℤˣ →ₐ[ℚ]
    MonoidAlgebra ℚ ℤˣ ⊗[ℚ] MonoidAlgebra ℚ ℤˣ ⊗[ℚ] MonoidAlgebra ℚ ℤˣ := includeLeft
  let iR' : MonoidAlgebra ℚ ℤˣ →ₐ[ℚ]
    MonoidAlgebra ℚ ℤˣ ⊗[ℚ] MonoidAlgebra ℚ ℤˣ ⊗[ℚ] MonoidAlgebra ℚ ℤˣ := includeRight
  have sq : rEGNO * rEGNO = 1 := by
    simp only [rEGNO, tmul_eq_includeLeft_mul_includeRight, map_one, mul_one, one_mul, sm2]
    linear_combination (algebraMap ℚ _ (1 / 2) ^ 2 * (2 - 2 * iR (.single (-1) 1))) * inv iL +
      (algebraMap ℚ _ (1 / 2) ^ 2 * (1 - iL (.single (-1) 1)) ^ 2) * inv iR +
      (2 * algebraMap ℚ _ (1 / 2) + 1) * hc2 (MonoidAlgebra ℚ ℤˣ ⊗[ℚ] MonoidAlgebra ℚ ℤˣ)
  refine ⟨⟨⟨rEGNO, rEGNO, sq, sq⟩, rfl⟩, fun h => ?_, ?_, ?_⟩
  · rw [Coalgebra.comm_comul, mul_comm]
  · simp only [rEGNO, map_smul, map_add, map_sub, Algebra.TensorProduct.map_tmul, map_one,
      comul_single_neg_one, AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply]
    simp only [tmul_eq_includeLeft_mul_includeRight, map_one, map_mul, mul_one, one_mul, sm3]
    linear_combination (-(algebraMap ℚ _ (1 / 2) ^ 2 * (1 - iL' (iL (.single (-1) 1)) -
      iL' (iR (.single (-1) 1)) + iL' (iL (.single (-1) 1)) * iL' (iR (.single (-1) 1))))) *
        inv iR' - (algebraMap ℚ _ (1 / 2) * (1 + iR' (.single (-1) 1) +
      iL' (iL (.single (-1) 1)) * iL' (iR (.single (-1) 1)) -
        iL' (iL (.single (-1) 1)) * iL' (iR (.single (-1) 1)) * iR' (.single (-1) 1))) *
        hc2 (MonoidAlgebra ℚ ℤˣ ⊗[ℚ] MonoidAlgebra ℚ ℤˣ ⊗[ℚ] MonoidAlgebra ℚ ℤˣ)
  · have hA (a : MonoidAlgebra ℚ ℤˣ) : (Algebra.TensorProduct.assoc (R := ℚ) (S := ℚ) (T := ℚ)
        (A := MonoidAlgebra ℚ ℤˣ) (C := MonoidAlgebra ℚ ℤˣ) (D := MonoidAlgebra ℚ ℤˣ)).symm
          (a ⊗ₜ 1) = (a ⊗ₜ 1) ⊗ₜ 1 := by
      rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_symm_tmul]
    simp only [rEGNO, map_smul, map_add, map_sub, Algebra.TensorProduct.map_tmul, map_one,
      comul_single_neg_one, AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.assoc_symm_tmul, hA]
    simp only [tmul_eq_includeLeft_mul_includeRight, map_one, map_mul, mul_one, one_mul, sm3]
    have xx : iL' (iL (.single (-1) 1)) * iL' (iL (.single (-1) 1)) = 1 := inv (iL'.comp iL)
    linear_combination (-(algebraMap ℚ _ (1 / 2) ^ 2 * (1 - iL' (iR (.single (-1) 1)) -
      iR' (.single (-1) 1) + iL' (iR (.single (-1) 1)) * iR' (.single (-1) 1)))) *
        xx - (algebraMap ℚ _ (1 / 2) * (1 + iL' (iL (.single (-1) 1)) +
      iL' (iR (.single (-1) 1)) * iR' (.single (-1) 1) -
        iL' (iL (.single (-1) 1)) * iL' (iR (.single (-1) 1)) * iR' (.single (-1) 1))) *
        hc2 (MonoidAlgebra ℚ ℤˣ ⊗[ℚ] MonoidAlgebra ℚ ℤˣ ⊗[ℚ] MonoidAlgebra ℚ ℤˣ)

/-- `g = [-1]` acts on the sign representation by `-1`. -/
theorem signRep_ρ_single_neg_one :
    BalancedFDRep.signRep.ρ (MonoidAlgebra.single (-1) 1) = -1 := by
  refine LinearMap.ext fun q => ?_
  change MonoidAlgebra.lift ℚ (Module.End ℚ ℚ) ℤˣ ((algebraMap ℚ (Module.End ℚ ℚ)).toMonoidHom.comp
    ((Int.castRingHom ℚ).toMonoidHom.comp (Units.coeHom ℤ))) (MonoidAlgebra.single (-1) 1) q = -q
  rw [MonoidAlgebra.lift_single]
  simp only [MonoidHom.coe_comp, RingHom.toMonoidHom_eq_coe, Function.comp_apply,
    Units.coeHom_apply, Units.val_neg, Units.val_one, MonoidHom.coe_coe, map_neg, map_one,
    one_smul]
  rfl

/-- EGNO Example 8.3.6: for `R = ½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 − g ⊗ g)` on `ℚ[ℤ/2]` the braiding of
sign ⊗ sign sends `1 ⊗ 1` to `−(1 ⊗ 1)`: `R` acts by `−1` there, so `c = −σ`, not the flip `σ`.
See more: egno-tensor-categories, Example 8.3.6.
Catalogue: qt-con-braided-category-of-finite-dimensional-modules-from-an-r-matrix. -/
theorem braiding_signRep_rEGNO :
    @id ((ℚ ⊗[ℚ] ℚ) →ₗ[ℚ] ℚ ⊗[ℚ] ℚ) (FDRep.Hom.toLinearMap (BraidedCategory.braiding
      (C := BraidedFDRep isQuasitriangular_rEGNO) BalancedFDRep.signRep BalancedFDRep.signRep).hom)
        ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = -((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := by
  have hact : FDRep.act BalancedFDRep.signRep BalancedFDRep.signRep rEGNO = -1 := by
    simp only [rEGNO, map_smul, map_sub, map_add, FDRep.act, AlgHom.comp_apply,
      Algebra.TensorProduct.map_tmul, map_one, signRep_ρ_single_neg_one, TensorProduct.tmul_neg,
      TensorProduct.neg_tmul, neg_neg, map_neg, ← Algebra.TensorProduct.one_def]
    have hE (E : Module.End ℚ (BalancedFDRep.signRep.carrier ⊗[ℚ] BalancedFDRep.signRep.carrier))
        (h : E = 1) : (1 / 2 : ℚ) • (1 + -E + -E - E) = -1 := by
      rw [h]
      module
    exact hE _ Module.endTensorEndAlgHom.map_one'
  change TensorProduct.comm ℚ ℚ ℚ (FDRep.act BalancedFDRep.signRep BalancedFDRep.signRep rEGNO
    ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) = _
  rw [hact]
  change TensorProduct.comm ℚ ℚ ℚ (-((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) = -((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
  rw [map_neg, TensorProduct.comm_tmul]

end HopfAlgebra.BraidedFDRep

namespace HopfAlgebra.BalancedFDRep

/-- The double `D(ℤ/3)` with `R = ∑_g δ_g ⊗ g` and `v = ∑_g δ_g g⁻¹` is ribbon (EGNO
Example 8.11.3(ii)); its `R` is not triangular. This `R = ∑_g δ_g ⊗ g` is the flip of
Example 8.3.9's printed `∑_g g ⊗ δ_g`, harmless here because `D(ℤ/3)` is commutative. -/
theorem isRibbon_double :
    IsRibbon (GroupDouble.rMatrix ℚ (Multiplicative (ZMod 3)))
      (GroupDouble.ribbonElement ℚ (Multiplicative (ZMod 3))) := by
  refine .of_antipode_eq ?_ ?_ ?_ ?_ ?_
  · exact 
        { isUnit := GroupDouble.isUnit_rMatrix
          comul_op := GroupDouble.comul_op_rMatrix
          comul_left := GroupDouble.comul_left_rMatrix
          comul_right := GroupDouble.comul_right_rMatrix }
  · exact GroupDouble.isUnit_ribbonElement
  · exact GroupDouble.commute_ribbonElement
  · exact GroupDouble.comul_ribbonElement_mul
  · exact GroupDouble.antipode_ribbonElement

/-- The regular representation of `D(ℤ/3)`: the algebra acting on itself by left multiplication. -/
noncomputable abbrev regDouble : FDRep ℚ (GroupDouble ℚ (Multiplicative (ZMod 3))) where
  carrier := GroupDouble ℚ (Multiplicative (ZMod 3))
  instFinite := inferInstanceAs
    (Module.Finite ℚ (Multiplicative (ZMod 3) × Multiplicative (ZMod 3) → ℚ))
  ρ := Algebra.lmul ℚ _

/-- In `D(ℤ/3)` the ribbon element is not its own inverse: `v · δ_a 1 = δ_a a⁻¹` while
`v⁻¹ · δ_a 1 = δ_a a`, and `a⁻¹ ≠ a` for the generator `a`. -/
theorem ribbonElement_ne_ribbonElementInv :
    GroupDouble.ribbonElement ℚ (Multiplicative (ZMod 3)) ≠
      GroupDouble.ribbonElementInv ℚ (Multiplicative (ZMod 3)) := by
  intro h
  have e : GroupDouble.ribbonElement ℚ (Multiplicative (ZMod 3)) *
      GroupDouble.single ℚ (Multiplicative.ofAdd (1 : ZMod 3)) 1 =
        GroupDouble.ribbonElementInv ℚ (Multiplicative (ZMod 3)) *
          GroupDouble.single ℚ (Multiplicative.ofAdd (1 : ZMod 3)) 1 := by
    rw [h]
  rw [GroupDouble.ribbonElement_mul_single, GroupDouble.ribbonElementInv_mul_single, mul_one,
    mul_one] at e
  have e2 := Prod.ext_iff.mp ((GroupDouble.basis ℚ (Multiplicative (ZMod 3))).injective e)
  exact absurd e2.2 (by decide)

/-- For a ribbon `(U, R, v)`, `Δ(v) = (v ⊗ v) R₂₁ R` (what a twist `ρ(v)` would need in the balance
equation with `c = σ ∘ R`) holds on `X ⊗ Y` exactly when `(R₂₁ R)²` acts there as `1`.
Catalogue: qt-con-twist-of-finite-dimensional-modules-from-a-ribbon-element. -/
theorem act_comul_ribbon_iff {k : Type*} {U : Type*} [Field k] [Ring U] [HopfAlgebra k U]
    {R : U ⊗[k] U} {v : U} (h : IsRibbon R v) (X Y : FDRep k U) :
    FDRep.act X Y (Coalgebra.comul v) =
        FDRep.act X Y (v ⊗ₜ v) * FDRep.act X Y (TensorProduct.comm k U U R * R) ↔
      FDRep.act X Y ((TensorProduct.comm k U U R * R) ^ 2) = 1 := by
  have hAC : FDRep.act X Y (Coalgebra.comul v) *
      FDRep.act X Y (TensorProduct.comm k U U R * R) = FDRep.act X Y (v ⊗ₜ v) := by
    rw [← map_mul, h.comul_mul]
  have hB : IsUnit (FDRep.act X Y (v ⊗ₜ[k] v)) := by
    have e : v ⊗ₜ[k] v = Algebra.TensorProduct.includeLeft (S := k) (B := U) v *
        Algebra.TensorProduct.includeRight v := by
      simp only [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [e]
    exact ((h.isUnit.map _).mul (h.isUnit.map _)).map _
  rw [map_pow, pow_two]
  constructor
  · intro hA
    rw [hA, mul_assoc] at hAC
    exact hB.mul_left_cancel (hAC.trans (mul_one _).symm)
  · intro hC
    rw [← hAC, mul_assoc, hC, mul_one]

/-- On the regular representation of `D(ℤ/3)` the twist sends `1` to `v⁻¹`, not to `v`: the twist
is the action of `v⁻¹` on a ribbon algebra with `v² ≠ 1`.
Catalogue: qt-con-twist-of-finite-dimensional-modules-from-a-ribbon-element. -/
theorem twist_regDouble_one :
    FDRep.Hom.toLinearMap (BalancedCategory.twist (C := BalancedFDRep isRibbon_double) regDouble).hom
        (1 : GroupDouble ℚ (Multiplicative (ZMod 3))) =
      GroupDouble.ribbonElementInv ℚ (Multiplicative (ZMod 3)) := by
  have e : (↑isRibbon_double.isUnit.unit⁻¹ : GroupDouble ℚ (Multiplicative (ZMod 3))) =
      GroupDouble.ribbonElementInv ℚ (Multiplicative (ZMod 3)) :=
    Units.inv_eq_of_mul_eq_one_left GroupDouble.ribbonElementInv_mul_ribbonElement
  change regDouble.ρ ↑isRibbon_double.isUnit.unit⁻¹ (1 : GroupDouble ℚ (Multiplicative (ZMod 3))) =
    _
  rw [e]
  exact mul_one _

/-- On the regular representation of `D(ℤ/3)` the twist differs from its inverse: `ρ(v⁻¹) ≠ ρ(v)`,
so the twist of `v` and that of `v⁻¹` are told apart.
Catalogue: qt-con-twist-of-finite-dimensional-modules-from-a-ribbon-element. -/
theorem balancedTwist_regDouble_hom_ne_inv :
    (BalancedCategory.twist (C := BalancedFDRep isRibbon_double) regDouble).hom ≠
      (BalancedCategory.twist (C := BalancedFDRep isRibbon_double) regDouble).inv := by
  intro hne
  have h1 := congrArg
    (fun f => FDRep.Hom.toLinearMap f (1 : GroupDouble ℚ (Multiplicative (ZMod 3)))) hne
  have e : (↑isRibbon_double.isUnit.unit⁻¹ : GroupDouble ℚ (Multiplicative (ZMod 3))) =
      GroupDouble.ribbonElementInv ℚ (Multiplicative (ZMod 3)) :=
    Units.inv_eq_of_mul_eq_one_left GroupDouble.ribbonElementInv_mul_ribbonElement
  change regDouble.ρ ↑isRibbon_double.isUnit.unit⁻¹ 1 =
    regDouble.ρ ↑isRibbon_double.isUnit.unit 1 at h1
  rw [e, IsUnit.unit_spec] at h1
  change GroupDouble.ribbonElementInv ℚ (Multiplicative (ZMod 3)) * 1 =
    GroupDouble.ribbonElement ℚ (Multiplicative (ZMod 3)) * 1 at h1
  rw [mul_one, mul_one] at h1
  exact ribbonElement_ne_ribbonElementInv h1.symm

end HopfAlgebra.BalancedFDRep

namespace HopfAlgebra.BalancedFDRep

/-! ### The twist itself -/

section Twist

variable {k : Type*} {U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {R : U ⊗[k] U} {v : U}

/-- The twist of `X` is the action of the inverse of the ribbon element: `θ_X = ρ_X(v⁻¹)`. -/
theorem balancedTwist_hom_toLinearMap (h : IsRibbon R v) (X : FDRep k U) :
    FDRep.Hom.toLinearMap (BalancedCategory.twist (C := BalancedFDRep h) X).hom = X.ρ ↑h.isUnit.unit⁻¹ :=
  rfl

/-- The twist undoes the action of the ribbon element, `θ_X ∘ ρ_X(v) = id` and
`ρ_X(v) ∘ θ_X = id`: it is the action of `v⁻¹`, not that of `v`. -/
theorem balancedTwist_hom_comp_ρ (h : IsRibbon R v) (X : FDRep k U) :
    FDRep.Hom.toLinearMap (BalancedCategory.twist (C := BalancedFDRep h) X).hom ∘ₗ X.ρ v = LinearMap.id ∧
      X.ρ v ∘ₗ FDRep.Hom.toLinearMap (BalancedCategory.twist (C := BalancedFDRep h) X).hom = LinearMap.id := by
  constructor
  · change X.ρ ↑h.isUnit.unit⁻¹ ∘ₗ X.ρ v = LinearMap.id
    rw [← Module.End.mul_eq_comp, ← map_mul, h.isUnit.val_inv_mul, map_one, Module.End.one_eq_id]
  · change X.ρ v ∘ₗ X.ρ ↑h.isUnit.unit⁻¹ = LinearMap.id
    rw [← Module.End.mul_eq_comp, ← map_mul, h.isUnit.mul_val_inv, map_one, Module.End.one_eq_id]

/-- The twist is natural: `f ∘ θ_X = θ_Y ∘ f` for every morphism `f : X ⟶ Y` of modules. -/
theorem balancedTwist_naturality (h : IsRibbon R v) {X Y : FDRep k U} (f : X ⟶ Y) :
    (BalancedCategory.twist (C := BalancedFDRep h) X).hom ≫ f = f ≫ (BalancedCategory.twist (C := BalancedFDRep h) Y).hom :=
  (BalancedCategory.twist_naturality (C := BalancedFDRep h) f).symm

/-- The balancing identity `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`, with the braiding
`c = σ ∘ R` of the universal `R`-matrix. -/
theorem balancedTwist_tensor (h : IsRibbon R v) (X Y : FDRep k U) :
    (BalancedCategory.twist (C := BalancedFDRep h) (X ⊗ Y)).hom =
      (FDRep.rMatrixSwapIso h.isQuasitriangular X Y).hom ≫
        (FDRep.rMatrixSwapIso h.isQuasitriangular Y X).hom ≫
          ((BalancedCategory.twist (C := BalancedFDRep h) X).hom ⊗ₘ (BalancedCategory.twist (C := BalancedFDRep h) Y).hom) :=
  BalancedCategory.twist_tensor (C := BalancedFDRep h) X Y

end Twist

/-- On the regular representation of `D(ℤ/3)` the twist is not the action of the ribbon
element: it sends `1` to `v⁻¹`, and `v⁻¹ ≠ v`. -/
theorem balancedTwist_regDouble_one_ne :
    FDRep.Hom.toLinearMap (BalancedCategory.twist (C := BalancedFDRep isRibbon_double) regDouble).hom
        (1 : GroupDouble ℚ (Multiplicative (ZMod 3))) ≠
      GroupDouble.ribbonElement ℚ (Multiplicative (ZMod 3)) := by
  rw [twist_regDouble_one]
  exact fun e => ribbonElement_ne_ribbonElementInv e.symm

end HopfAlgebra.BalancedFDRep
