import Canon.AlgebraicGeometry.DModule.DAlgebra
import Mathlib.Algebra.Polynomial.Derivation

noncomputable section

open Polynomial

namespace RT.Witnesses.AlgebraicGeometry.DModule.DAlgebra

section General

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Apply a map coefficientwise to a polynomial. -/
def coeffwiseFun (f : A →ₗ[k] A) (p : A[X]) : A[X] :=
  ∑ n ∈ p.support, monomial n (f (p.coeff n))

theorem coeff_coeffwiseFun (f : A →ₗ[k] A) (p : A[X]) (m : ℕ) :
    (coeffwiseFun f p).coeff m = f (p.coeff m) := by
  rw [coeffwiseFun, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

/-- The coefficientwise extension of a `k`-linear map of `A` to `A[Y]`. -/
def coeffwise (f : A →ₗ[k] A) : Module.End k A[X] where
  toFun := coeffwiseFun f
  map_add' p q := by ext m; simp [coeff_coeffwiseFun]
  map_smul' c p := by
    ext m
    simp only [coeff_coeffwiseFun, coeff_smul, RingHom.id_apply, LinearMap.map_smul_of_tower]

@[simp]
theorem coeff_coeffwise (f : A →ₗ[k] A) (p : A[X]) (m : ℕ) :
    (coeffwise f p).coeff m = f (p.coeff m) :=
  coeff_coeffwiseFun f p m

/-- The product connection on `A[Y]`: `∇_ξ` acts on coefficients. -/
def productConn : Derivation k A A →ₗ[A] Module.End k A[X] where
  toFun ξ := coeffwise (ξ : A →ₗ[k] A)
  map_add' ξ η := by
    refine LinearMap.ext fun p => Polynomial.ext fun m => ?_
    simp
  map_smul' a ξ := by
    refine LinearMap.ext fun p => Polynomial.ext fun m => ?_
    simp [coeff_smul]

@[simp]
theorem coeff_productConn (ξ : Derivation k A A) (p : A[X]) (m : ℕ) :
    (productConn ξ p).coeff m = ξ (p.coeff m) :=
  coeff_coeffwise _ p m

/-- `∇_ξ` commutes with `∂_Y`. -/
theorem derivative_productConn (ξ : Derivation k A A) (p : A[X]) :
    derivative (productConn ξ p) = productConn ξ (derivative p) := by
  ext m
  simp only [coeff_derivative, coeff_productConn, Derivation.leibniz, smul_eq_mul, map_add,
    Derivation.map_natCast, Derivation.map_one_eq_zero, add_zero, mul_zero, zero_add]
  ring

/-- The constant `D_X`-scheme `X × 𝔸¹`: `B = A[Y]` with the product connection. -/
def constantDAlgebra : Algebra.DAlgebra k A A[X] where
  conn := productConn
  conn_algebraMap ξ a := by
    ext m
    simp only [coeff_productConn, Polynomial.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, coeff_C]
    split_ifs <;> simp
  conn_mul ξ p q := by
    ext m
    simp only [coeff_productConn, coeff_mul, coeff_add, map_sum, Derivation.leibniz,
      smul_eq_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    all_goals exact Finset.sum_congr rfl fun x _ => by ring
  conn_lie ξ η := by
    refine LinearMap.ext fun p => Polynomial.ext fun m => ?_
    simp [Ring.lie_def, Derivation.commutator_apply]

@[simp]
theorem constantDAlgebra_conn (ξ : Derivation k A A) (p : A[X]) :
    (constantDAlgebra (k := k)).conn ξ p = productConn ξ p :=
  rfl

/-- `⟨∂_Y, ·⟩ : Ω_{Y/X} → O_Y`, which identifies `Ω_{Y/X} = B dY` with `B`. -/
def contractY : Ω[A[X]⁄A] →ₗ[A[X]] A[X] :=
  (derivative' (R := A)).liftKaehlerDifferential

@[simp]
theorem contractY_D (c : A[X]) : contractY (KaehlerDifferential.D A A[X] c) = derivative c :=
  Derivation.liftKaehlerDifferential_comp_D _ c

/-- The degree-one action `ω · (f, g) = (0, ⟨∂_Y, ω⟩ f)`. -/
def omegaAct : Ω[A[X]⁄A] →ₗ[A[X]] A[X] × A[X] →ₗ[A[X]] A[X] × A[X] :=
  LinearMap.mk₂ A[X] (fun ω p => (0, contractY ω * p.1))
    (fun ω₁ ω₂ p => by simp [add_mul])
    (fun c ω p => by simp [mul_assoc])
    (fun ω p q => by simp [mul_add])
    (fun c ω p => by simp [mul_left_comm])

@[simp]
theorem omegaAct_apply (ω : Ω[A[X]⁄A]) (p : A[X] × A[X]) :
    omegaAct ω p = (0, contractY ω * p.1) :=
  rfl

/-- The de Rham differential `d(f, g) = (0, ∂_Y f)`. -/
def omegaD : A[X] × A[X] →+ A[X] × A[X] :=
  AddMonoidHom.mk' (fun p => (0, derivative p.1)) fun p q => by simp

@[simp]
theorem omegaD_apply (p : A[X] × A[X]) : omegaD p = (0, derivative p.1) :=
  rfl

/-- The componentwise connection on `Ω^0 ⊕ Ω^1`. -/
def omegaConn (ξ : Derivation k A A) : A[X] × A[X] →+ A[X] × A[X] :=
  (productConn ξ).toAddMonoidHom.prodMap (productConn ξ).toAddMonoidHom

@[simp]
theorem omegaConn_apply (ξ : Derivation k A A) (p : A[X] × A[X]) :
    omegaConn ξ p = (productConn ξ p.1, productConn ξ p.2) :=
  rfl

/-- The `D_XΩ/X`-complex `⊕_j Ω_{Y/X}[j]` on the constant `D_X`-scheme `Y = X × 𝔸¹`. -/
def shiftedDeRham : (constantDAlgebra (k := k) (A := A)).OmegaComplex where
  obj _ := ModuleCat.of A[X] (A[X] × A[X])
  d _ := omegaD
  d_d _ m := by simp
  act _ := omegaAct
  act_act _ ω m := by simp
  d_smul _ b m := by
    change omegaD (b • (m : A[X] × A[X])) = omegaAct _ m + b • omegaD (m : A[X] × A[X])
    simp [derivative_mul]
  d_act _ c m := by simp
  conn _ ξ := omegaConn ξ
  conn_add _ ξ η m := by simp
  conn_smul _ a ξ m := by
    change (productConn (a • ξ) m.1, productConn (a • ξ) m.2) =
      (C a * productConn ξ m.1, C a * productConn ξ m.2)
    rw [map_smul]
    ext <;> simp [coeff_smul, coeff_C_mul]
  conn_leibniz _ ξ b m := by
    change (productConn ξ (b * m.1), productConn ξ (b * m.2)) =
      (productConn ξ b * m.1 + b * productConn ξ m.1, productConn ξ b * m.2 + b * productConn ξ m.2)
    have h := (constantDAlgebra (k := k) (A := A)).conn_mul ξ
    simp only [constantDAlgebra_conn] at h
    rw [h, h]
  conn_d _ ξ m := by simp [derivative_productConn]
  conn_act _ ξ c m := by
    have h := (constantDAlgebra (k := k) (A := A)).conn_mul ξ
    simp only [constantDAlgebra_conn] at h
    change omegaConn ξ (omegaAct _ (m : A[X] × A[X])) =
      omegaAct _ (m : A[X] × A[X]) + omegaAct _ (omegaConn ξ (m : A[X] × A[X]))
    simp [h, derivative_productConn]
  conn_lie _ ξ η m := by
    have h := (constantDAlgebra (k := k) (A := A)).conn_lie ξ η
    simp only [constantDAlgebra] at h
    simp [h, Ring.lie_def]

end General

/-- The `D_X`-algebra `O_{X × 𝔸¹} = ℚ[X][Y]` on the affine line `X = 𝔸¹_ℚ`: the constant
`D_X`-scheme `X × 𝔸¹` (Beilinson–Drinfeld §2.6.1), `∇_ξ` acting on the coefficients in `ℚ[X]`. -/
def affineLineConstant : Algebra.DAlgebra ℚ ℚ[X] ℚ[X][X] :=
  constantDAlgebra

/-- The `D_XΩ/X`-complex `⊕_j Ω_{Y/X}[j]` (the relative de Rham complex of `Y = X × 𝔸¹` over
`X = 𝔸¹_ℚ` and its shifts) on the constant `D_X`-scheme `affineLineConstant`
(Beilinson–Drinfeld §7.9.3). -/
def affineLineDeRham : affineLineConstant.OmegaComplex :=
  shiftedDeRham

end RT.Witnesses.AlgebraicGeometry.DModule.DAlgebra
