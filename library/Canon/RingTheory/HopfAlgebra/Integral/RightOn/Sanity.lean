import Canon.Hopf.Integral
import Canon.RingTheory.HopfAlgebra.Integral.RightOn
import Canon.RingTheory.HopfAlgebra.Pairing
import Canon.RingTheory.HopfAlgebra.Integral.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

open TensorProduct

noncomputable section

namespace RightIntegralsOnSanity

/-- The underlying space of Sweedler's four-dimensional Hopf algebra over `ℚ`: coordinates in the
basis `1, g, x, gx`. -/
def H4 : Type := Fin 4 → ℚ

instance : AddCommGroup H4 := inferInstanceAs (AddCommGroup (Fin 4 → ℚ))

instance : Module ℚ H4 := inferInstanceAs (Module ℚ (Fin 4 → ℚ))

/-- The product of `H4` in coordinates (`g² = 1`, `x² = 0`, `xg = -gx`). -/
def H4.mul (p q : Fin 4 → ℚ) : Fin 4 → ℚ :=
  ![p 0 * q 0 + p 1 * q 1, p 0 * q 1 + p 1 * q 0,
    p 0 * q 2 + p 2 * q 0 + p 1 * q 3 - p 3 * q 1,
    p 0 * q 3 + p 3 * q 0 + p 1 * q 2 - p 2 * q 1]

/-- The unit of `H4` in coordinates. -/
def H4.one : Fin 4 → ℚ := ![1, 0, 0, 0]

theorem H4.mul_assoc' (p q r : Fin 4 → ℚ) :
    H4.mul (H4.mul p q) r = H4.mul p (H4.mul q r) := by
  funext i; fin_cases i <;> simp [H4.mul] <;> ring

theorem H4.one_mul' (p : Fin 4 → ℚ) : H4.mul H4.one p = p := by
  funext i; fin_cases i <;> simp [H4.mul, H4.one]

theorem H4.mul_one' (p : Fin 4 → ℚ) : H4.mul p H4.one = p := by
  funext i; fin_cases i <;> simp [H4.mul, H4.one]

theorem H4.left_distrib' (p q r : Fin 4 → ℚ) :
    H4.mul p (q + r) = H4.mul p q + H4.mul p r := by
  funext i; fin_cases i <;> simp [H4.mul] <;> ring

theorem H4.right_distrib' (p q r : Fin 4 → ℚ) :
    H4.mul (p + q) r = H4.mul p r + H4.mul q r := by
  funext i; fin_cases i <;> simp [H4.mul] <;> ring

theorem H4.zero_mul' (p : Fin 4 → ℚ) : H4.mul 0 p = 0 := by
  funext i; fin_cases i <;> simp [H4.mul]

theorem H4.mul_zero' (p : Fin 4 → ℚ) : H4.mul p 0 = 0 := by
  funext i; fin_cases i <;> simp [H4.mul]

theorem H4.smul_mul' (r : ℚ) (p q : Fin 4 → ℚ) : H4.mul (r • p) q = r • H4.mul p q := by
  funext i; fin_cases i <;> simp [H4.mul] <;> ring

theorem H4.mul_smul' (r : ℚ) (p q : Fin 4 → ℚ) : H4.mul p (r • q) = r • H4.mul p q := by
  funext i; fin_cases i <;> simp [H4.mul] <;> ring

instance : Ring H4 where
  __ := (inferInstance : AddCommGroup H4)
  mul := H4.mul
  one := H4.one
  mul_assoc := H4.mul_assoc'
  one_mul := H4.one_mul'
  mul_one := H4.mul_one'
  left_distrib := H4.left_distrib'
  right_distrib := H4.right_distrib'
  zero_mul := H4.zero_mul'
  mul_zero := H4.mul_zero'

instance : Algebra ℚ H4 := Algebra.ofModule H4.smul_mul' H4.mul_smul'

/-- The basis `1, g, x, gx` of `H4`. -/
def H4.basis : Module.Basis (Fin 4) ℚ H4 := Pi.basisFun ℚ (Fin 4)

/-- The grouplike generator `g`. -/
def H4.g : H4 := H4.basis 1

/-- The skew-primitive generator `x`. -/
def H4.x : H4 := H4.basis 2

/-- The product `g x`. -/
def H4.gx : H4 := H4.basis 3

theorem H4.one_vec : ((1 : H4) : Fin 4 → ℚ) = ![1, 0, 0, 0] := rfl

theorem H4.basis_vec (i : Fin 4) : (H4.basis i : Fin 4 → ℚ) = Pi.single i 1 :=
  Pi.basisFun_apply ..

theorem H4.g_vec : (H4.g : Fin 4 → ℚ) = ![0, 1, 0, 0] := by
  rw [H4.g, H4.basis_vec]; funext i; fin_cases i <;> simp

theorem H4.x_vec : (H4.x : Fin 4 → ℚ) = ![0, 0, 1, 0] := by
  rw [H4.x, H4.basis_vec]; funext i; fin_cases i <;> simp

theorem H4.gx_vec : (H4.gx : Fin 4 → ℚ) = ![0, 0, 0, 1] := by
  rw [H4.gx, H4.basis_vec]; funext i; fin_cases i <;> simp

theorem H4.one_eq : (1 : H4) = H4.basis 0 := by
  show ((1 : H4) : Fin 4 → ℚ) = (H4.basis 0 : Fin 4 → ℚ)
  rw [H4.one_vec, H4.basis_vec]; funext i; fin_cases i <;> simp

theorem H4.g_ne_one : H4.g ≠ 1 := by
  intro h
  have h0 := congrFun (show (H4.g : Fin 4 → ℚ) = ((1 : H4) : Fin 4 → ℚ) from h) 0
  rw [H4.g_vec, H4.one_vec] at h0
  simp at h0

theorem H4.g_mul_g : H4.g * H4.g = 1 := by
  show H4.mul H4.g H4.g = ((1 : H4) : Fin 4 → ℚ)
  rw [H4.g_vec, H4.one_vec]; funext i; fin_cases i <;> simp [H4.mul]

theorem H4.g_mul_x : H4.g * H4.x = H4.gx := by
  show H4.mul H4.g H4.x = (H4.gx : Fin 4 → ℚ)
  rw [H4.g_vec, H4.x_vec, H4.gx_vec]; funext i; fin_cases i <;> simp [H4.mul]

theorem H4.g_mul_gx : H4.g * H4.gx = H4.x := by
  show H4.mul H4.g H4.gx = (H4.x : Fin 4 → ℚ)
  rw [H4.g_vec, H4.x_vec, H4.gx_vec]; funext i; fin_cases i <;> simp [H4.mul]

theorem H4.x_mul_g : H4.x * H4.g = -H4.gx := by
  show H4.mul H4.x H4.g = (Neg.neg : (Fin 4 → ℚ) → Fin 4 → ℚ) H4.gx
  rw [H4.g_vec, H4.x_vec, H4.gx_vec]; funext i; fin_cases i <;> simp [H4.mul, Pi.neg_apply]

theorem H4.x_mul_x : H4.x * H4.x = 0 := by
  show H4.mul H4.x H4.x = (0 : Fin 4 → ℚ)
  rw [H4.x_vec]; funext i; fin_cases i <;> simp [H4.mul]

theorem H4.x_mul_gx : H4.x * H4.gx = 0 := by
  show H4.mul H4.x H4.gx = (0 : Fin 4 → ℚ)
  rw [H4.x_vec, H4.gx_vec]; funext i; fin_cases i <;> simp [H4.mul]

theorem H4.gx_mul_g : H4.gx * H4.g = -H4.x := by
  show H4.mul H4.gx H4.g = (Neg.neg : (Fin 4 → ℚ) → Fin 4 → ℚ) H4.x
  rw [H4.g_vec, H4.x_vec, H4.gx_vec]; funext i; fin_cases i <;> simp [H4.mul, Pi.neg_apply]

theorem H4.gx_mul_x : H4.gx * H4.x = 0 := by
  show H4.mul H4.gx H4.x = (0 : Fin 4 → ℚ)
  rw [H4.x_vec, H4.gx_vec]; funext i; fin_cases i <;> simp [H4.mul]

theorem H4.gx_mul_gx : H4.gx * H4.gx = 0 := by
  show H4.mul H4.gx H4.gx = (0 : Fin 4 → ℚ)
  rw [H4.gx_vec]; funext i; fin_cases i <;> simp [H4.mul]

/-- Two linear maps out of `H4` agree once they agree on `1, g, x, gx`. -/
theorem H4.hom_ext {M : Type*} [AddCommMonoid M] [Module ℚ M] {f f' : H4 →ₗ[ℚ] M}
    (h1 : f 1 = f' 1) (hg : f H4.g = f' H4.g) (hx : f H4.x = f' H4.x)
    (hgx : f H4.gx = f' H4.gx) : f = f' := by
  refine H4.basis.ext fun i => ?_
  rw [H4.one_eq] at h1
  fin_cases i
  exacts [h1, hg, hx, hgx]

/-- The coproduct of `H4`: `Δ1 = 1 ⊗ 1`, `Δg = g ⊗ g`, `Δx = x ⊗ 1 + g ⊗ x`,
`Δ(gx) = gx ⊗ g + 1 ⊗ gx`. -/
def H4.comul : H4 →ₗ[ℚ] H4 ⊗[ℚ] H4 :=
  H4.basis.constr ℚ ![(1 : H4) ⊗ₜ[ℚ] (1 : H4), H4.g ⊗ₜ[ℚ] H4.g,
    H4.x ⊗ₜ[ℚ] (1 : H4) + H4.g ⊗ₜ[ℚ] H4.x, H4.gx ⊗ₜ[ℚ] H4.g + (1 : H4) ⊗ₜ[ℚ] H4.gx]

/-- The counit of `H4`: `ε(1) = ε(g) = 1`, `ε(x) = ε(gx) = 0`. -/
def H4.counit : H4 →ₗ[ℚ] ℚ := H4.basis.constr ℚ ![1, 1, 0, 0]

/-- The antipode of `H4`: `S(1) = 1`, `S(g) = g`, `S(x) = -gx`, `S(gx) = x`. -/
def H4.antipode : H4 →ₗ[ℚ] H4 := H4.basis.constr ℚ ![1, H4.g, -H4.gx, H4.x]

theorem H4.comul_one : H4.comul 1 = (1 : H4) ⊗ₜ[ℚ] (1 : H4) := by
  conv_lhs => rw [H4.one_eq]
  exact H4.basis.constr_basis ℚ _ 0

theorem H4.comul_g : H4.comul H4.g = H4.g ⊗ₜ[ℚ] H4.g := H4.basis.constr_basis ℚ _ 1

theorem H4.comul_x : H4.comul H4.x = H4.x ⊗ₜ[ℚ] (1 : H4) + H4.g ⊗ₜ[ℚ] H4.x :=
  H4.basis.constr_basis ℚ _ 2

theorem H4.comul_gx : H4.comul H4.gx = H4.gx ⊗ₜ[ℚ] H4.g + (1 : H4) ⊗ₜ[ℚ] H4.gx :=
  H4.basis.constr_basis ℚ _ 3

theorem H4.counit_one : H4.counit 1 = 1 := by
  conv_lhs => rw [H4.one_eq]
  exact H4.basis.constr_basis ℚ _ 0

theorem H4.counit_g : H4.counit H4.g = 1 := H4.basis.constr_basis ℚ _ 1

theorem H4.counit_x : H4.counit H4.x = 0 := H4.basis.constr_basis ℚ _ 2

theorem H4.counit_gx : H4.counit H4.gx = 0 := H4.basis.constr_basis ℚ _ 3

theorem H4.antipode_one : H4.antipode 1 = 1 := by
  conv_lhs => rw [H4.one_eq]
  exact H4.basis.constr_basis ℚ _ 0

theorem H4.antipode_g : H4.antipode H4.g = H4.g := H4.basis.constr_basis ℚ _ 1

theorem H4.antipode_x : H4.antipode H4.x = -H4.gx := H4.basis.constr_basis ℚ _ 2

theorem H4.antipode_gx : H4.antipode H4.gx = H4.x := H4.basis.constr_basis ℚ _ 3

theorem H4.coassoc :
    TensorProduct.assoc ℚ H4 H4 H4 ∘ₗ H4.comul.rTensor H4 ∘ₗ H4.comul =
      H4.comul.lTensor H4 ∘ₗ H4.comul := by
  apply H4.hom_ext <;>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, H4.comul_one, H4.comul_g, H4.comul_x,
      H4.comul_gx, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.assoc_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add] <;> abel

theorem H4.rTensor_counit_comp_comul :
    H4.counit.rTensor H4 ∘ₗ H4.comul = TensorProduct.mk ℚ ℚ H4 1 := by
  apply H4.hom_ext <;>
    simp [H4.comul_one, H4.comul_g, H4.comul_x, H4.comul_gx, H4.counit_one, H4.counit_g,
      H4.counit_x, H4.counit_gx]

theorem H4.lTensor_counit_comp_comul :
    H4.counit.lTensor H4 ∘ₗ H4.comul = (TensorProduct.mk ℚ H4 ℚ).flip 1 := by
  apply H4.hom_ext <;>
    simp [H4.comul_one, H4.comul_g, H4.comul_x, H4.comul_gx, H4.counit_one, H4.counit_g,
      H4.counit_x, H4.counit_gx]

instance : Coalgebra ℚ H4 where
  comul := H4.comul
  counit := H4.counit
  coassoc := H4.coassoc
  rTensor_counit_comp_comul := H4.rTensor_counit_comp_comul
  lTensor_counit_comp_comul := H4.lTensor_counit_comp_comul

theorem H4.mul_compr₂_counit :
    (LinearMap.mul ℚ H4).compr₂ H4.counit =
      (LinearMap.mul ℚ ℚ).compl₁₂ H4.counit H4.counit := by
  refine H4.hom_ext ?_ ?_ ?_ ?_ <;> refine H4.hom_ext ?_ ?_ ?_ ?_ <;>
    simp [H4.counit_one, H4.counit_g, H4.counit_x, H4.counit_gx, H4.g_mul_g, H4.g_mul_x,
      H4.g_mul_gx, H4.x_mul_g, H4.x_mul_x, H4.x_mul_gx, H4.gx_mul_g, H4.gx_mul_x, H4.gx_mul_gx]

theorem H4.mul_compr₂_comul :
    (LinearMap.mul ℚ H4).compr₂ H4.comul =
      (LinearMap.mul ℚ (H4 ⊗[ℚ] H4)).compl₁₂ H4.comul H4.comul := by
  refine H4.hom_ext ?_ ?_ ?_ ?_ <;> refine H4.hom_ext ?_ ?_ ?_ ?_ <;>
    simp [H4.comul_one, H4.comul_g, H4.comul_x, H4.comul_gx, H4.g_mul_g, H4.g_mul_x,
      H4.g_mul_gx, H4.x_mul_g, H4.x_mul_x, H4.x_mul_gx, H4.gx_mul_g, H4.gx_mul_x, H4.gx_mul_gx,
      Algebra.TensorProduct.tmul_mul_tmul, mul_add, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg] <;> abel

instance : Bialgebra ℚ H4 where
  counit_one := H4.counit_one
  mul_compr₂_counit := H4.mul_compr₂_counit
  comul_one := H4.comul_one
  mul_compr₂_comul := H4.mul_compr₂_comul

theorem H4.mul_antipode_rTensor_comul :
    LinearMap.mul' ℚ H4 ∘ₗ H4.antipode.rTensor H4 ∘ₗ H4.comul =
      Algebra.linearMap ℚ H4 ∘ₗ H4.counit := by
  apply H4.hom_ext <;>
    simp [H4.comul_one, H4.comul_g, H4.comul_x, H4.comul_gx, H4.counit_one, H4.counit_g,
      H4.counit_x, H4.counit_gx, H4.antipode_one, H4.antipode_g, H4.antipode_x, H4.antipode_gx,
      H4.g_mul_g, H4.g_mul_x, H4.x_mul_g]

theorem H4.mul_antipode_lTensor_comul :
    LinearMap.mul' ℚ H4 ∘ₗ H4.antipode.lTensor H4 ∘ₗ H4.comul =
      Algebra.linearMap ℚ H4 ∘ₗ H4.counit := by
  apply H4.hom_ext <;>
    simp [H4.comul_one, H4.comul_g, H4.comul_x, H4.comul_gx, H4.counit_one, H4.counit_g,
      H4.counit_x, H4.counit_gx, H4.antipode_one, H4.antipode_g, H4.antipode_x, H4.antipode_gx,
      H4.g_mul_g, H4.g_mul_gx, H4.gx_mul_g]

instance : HopfAlgebra ℚ H4 where
  antipode := H4.antipode
  mul_antipode_rTensor_comul := H4.mul_antipode_rTensor_comul
  mul_antipode_lTensor_comul := H4.mul_antipode_lTensor_comul

/-- The dual basis vector `x*` of `H4`. -/
def H4.xDual : Module.Dual ℚ H4 := H4.basis.coord 2

/-- The dual basis vector `(gx)*` of `H4`. -/
def H4.gxDual : Module.Dual ℚ H4 := H4.basis.coord 3

theorem H4.xDual_one : H4.xDual 1 = 0 := by
  rw [H4.one_eq]; simp [H4.xDual]

theorem H4.xDual_g : H4.xDual H4.g = 0 := by simp [H4.xDual, H4.g]

theorem H4.xDual_x : H4.xDual H4.x = 1 := by simp [H4.xDual, H4.x]

theorem H4.xDual_gx : H4.xDual H4.gx = 0 := by simp [H4.xDual, H4.gx]

theorem H4.gxDual_one : H4.gxDual 1 = 0 := by
  rw [H4.one_eq]; simp [H4.gxDual]

theorem H4.gxDual_gx : H4.gxDual H4.gx = 1 := by simp [H4.gxDual, H4.gx]

/-- Membership in `rightIntegralsOn ℚ H4` as an equation of linear maps, to be tested on the
basis. -/
theorem H4.mem_iff (μ : Module.Dual ℚ H4) :
    μ ∈ HopfAlgebra.rightIntegralsOn ℚ H4 ↔
      (TensorProduct.lid ℚ H4).toLinearMap ∘ₗ μ.rTensor H4 ∘ₗ H4.comul =
        μ.smulRight (1 : H4) :=
  ⟨fun h => LinearMap.ext h, fun h y => LinearMap.congr_fun h y⟩

/-- R1. On Sweedler's algebra, the dual basis vector `x*` is a right integral:
`x*(y₍₁₎) y₍₂₎ = x*(y) 1` for every `y`.
Catalogue: qt-def-kuperberg-right-integral. -/
theorem H4.xDual_mem_rightIntegralsOn : H4.xDual ∈ HopfAlgebra.rightIntegralsOn ℚ H4 := by
  rw [H4.mem_iff]
  apply H4.hom_ext <;>
    simp [H4.comul_one, H4.comul_g, H4.comul_x, H4.comul_gx, H4.xDual_one, H4.xDual_g,
      H4.xDual_x, H4.xDual_gx]

/-- On Sweedler's algebra, `x*` is not a left integral: at `x`, `x x*(1) + g x*(x) = g ≠ 1`.
Catalogue: qt-def-kuperberg-right-integral. -/
theorem H4.xDual_not_mem_leftIntegrals : H4.xDual ∉ HopfAlgebra.leftIntegrals ℚ H4 := by
  intro h
  have hx : HopfAlgebra.firstLegs (H4.comul H4.x) H4.xDual = H4.xDual H4.x • (1 : H4) := h H4.x
  rw [H4.comul_x] at hx
  simp [HopfAlgebra.firstLegs, H4.xDual_one, H4.xDual_x] at hx
  exact H4.g_ne_one hx

/-- R2. The test that tells the legs apart: on Sweedler's algebra, `x*` is a right integral and
not a left integral, so the right integrals (functional on the first leg) and the left integrals
(functional on the second leg) are different subspaces of `H4*`.
Catalogue: qt-def-kuperberg-right-integral. -/
theorem H4.rightIntegralsOn_ne_leftIntegrals :
    H4.xDual ∈ HopfAlgebra.rightIntegralsOn ℚ H4 ∧
      H4.xDual ∉ HopfAlgebra.leftIntegrals ℚ H4 ∧
      HopfAlgebra.rightIntegralsOn ℚ H4 ≠ HopfAlgebra.leftIntegrals ℚ H4 :=
  ⟨H4.xDual_mem_rightIntegralsOn, H4.xDual_not_mem_leftIntegrals,
    fun h => H4.xDual_not_mem_leftIntegrals (h ▸ H4.xDual_mem_rightIntegralsOn)⟩

/-- R3. On Sweedler's algebra, the dual basis vector `(gx)*` is not a right integral: at `gx`,
`(gx)*(gx) g + (gx)*(1) gx = g`, while `(gx)*(gx) 1 = 1`.
Catalogue: qt-def-kuperberg-right-integral. -/
theorem H4.gxDual_not_mem_rightIntegralsOn : H4.gxDual ∉ HopfAlgebra.rightIntegralsOn ℚ H4 := by
  intro h
  have h' := LinearMap.congr_fun ((H4.mem_iff _).1 h) H4.gx
  simp [H4.comul_gx, H4.gxDual_one, H4.gxDual_gx] at h'
  exact H4.g_ne_one h'

/-- R4. On Sweedler's algebra there are a right integral `µ` and a right co-integral `e`
(`e y = ε(y) e`) with `µ(e) = 1`: `µ = x*`, `e = x - gx`.
Catalogue: qt-def-kuperberg-right-integral. -/
theorem H4.exists_rightIntegral_rightCointegral :
    ∃ μ ∈ HopfAlgebra.rightIntegralsOn ℚ H4,
      ∃ e ∈ AlgHom.rightIntegrals (Bialgebra.counitAlgHom ℚ H4), μ e = 1 := by
  refine ⟨H4.xDual, H4.xDual_mem_rightIntegralsOn, H4.x - H4.gx, ?_, ?_⟩
  · have key : LinearMap.mulLeft ℚ (H4.x - H4.gx) = H4.counit.smulRight (H4.x - H4.gx) := by
      apply H4.hom_ext <;>
        simp [H4.counit_one, H4.counit_g, H4.counit_x, H4.counit_gx, sub_mul, H4.x_mul_g,
          H4.x_mul_x, H4.x_mul_gx, H4.gx_mul_g, H4.gx_mul_x, H4.gx_mul_gx, neg_add_eq_sub]
    rw [AlgHom.mem_rightIntegrals]
    intro y
    exact LinearMap.congr_fun key y
  · simp [H4.xDual_x, H4.xDual_gx]

/-- R5. The defining equation, at any bialgebra over any field: `µ` is a right integral iff
`µ(x₍₁₎) x₍₂₎ = µ(x) 1` for every `x`.
Catalogue: qt-def-kuperberg-right-integral. -/
theorem mem_rightIntegralsOn_iff {k : Type*} [Field k] {H : Type*} [Ring H] [Bialgebra k H]
    (μ : Module.Dual k H) :
    μ ∈ HopfAlgebra.rightIntegralsOn k H ↔
      ∀ x : H, TensorProduct.lid k H (LinearMap.rTensor H μ (Coalgebra.comul x)) =
        μ x • (1 : H) :=
  Iff.rfl

/-- The right integrals on a bialgebra are the linear forms that satisfy
`Hopf.IsRightIntegralOn`. -/
theorem mem_rightIntegralsOn_iff_isRightIntegralOn {k : Type*} [Field k] {H : Type*} [Ring H]
    [Bialgebra k H] (μ : Module.Dual k H) :
    μ ∈ HopfAlgebra.rightIntegralsOn k H ↔ Hopf.IsRightIntegralOn k μ :=
  Iff.rfl

/-- The left integrals on a bialgebra are the linear forms that satisfy `Hopf.IsLeftIntegralOn`. -/
theorem mem_leftIntegrals_iff_isLeftIntegralOn {k : Type*} [Field k] {H : Type*} [Ring H]
    [Bialgebra k H] (μ : Module.Dual k H) :
    μ ∈ HopfAlgebra.leftIntegrals k H ↔ Hopf.IsLeftIntegralOn k μ := by
  have h (t : H ⊗[k] H) :
      HopfAlgebra.firstLegs t μ = TensorProduct.rid k H (LinearMap.lTensor H μ t) := by
    induction t with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | tmul a b => rfl
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  exact forall_congr' fun x => by rw [h]

/-- R6. The zero functional is a right integral, at any bialgebra over any field.
Catalogue: qt-def-kuperberg-right-integral. -/
theorem zero_mem_rightIntegralsOn {k : Type*} [Field k] {H : Type*} [Ring H] [Bialgebra k H] :
    (0 : Module.Dual k H) ∈ HopfAlgebra.rightIntegralsOn k H :=
  Submodule.zero_mem _

/-- The group algebra `ℚ[C₂]`, with its Hopf structure from Mathlib. -/
abbrev QG : Type := MonoidAlgebra ℚ (Multiplicative (ZMod 2))

/-- The coefficient at the identity of `ℚ[C₂]`. -/
def coeffOne : Module.Dual ℚ QG :=
  Finsupp.lapply 1 ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

theorem coeffOne_single (a : Multiplicative (ZMod 2)) (c : ℚ) :
    coeffOne (MonoidAlgebra.single a c) = if a = 1 then c else 0 := by
  simp [coeffOne, Finsupp.single_apply]

/-- R7. On `ℚ[C₂]`, the coefficient at the identity is a nonzero right integral.
Catalogue: qt-def-kuperberg-right-integral. -/
theorem coeffOne_mem_rightIntegralsOn :
    coeffOne ∈ HopfAlgebra.rightIntegralsOn ℚ QG ∧ coeffOne ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · have key : (TensorProduct.lid ℚ QG).toLinearMap ∘ₗ coeffOne.rTensor QG ∘ₗ
        (Coalgebra.comul : QG →ₗ[ℚ] QG ⊗[ℚ] QG) = coeffOne.smulRight (1 : QG) := by
      refine MonoidAlgebra.lhom_ext' fun a => LinearMap.ext_ring ?_
      by_cases ha : a = 1
      · subst ha
        simp [coeffOne_single, MonoidAlgebra.one_def]
      · simp [coeffOne_single, ha]
    exact fun y => LinearMap.congr_fun key y
  · have h1 := LinearMap.congr_fun h (MonoidAlgebra.single 1 1)
    simp [coeffOne_single] at h1

/-- R8. On `ℚ[C₂]`, the counit is not a right integral: at the generator `g`,
`ε(g) g = g`, while `ε(g) 1 = 1`.
Catalogue: qt-def-kuperberg-right-integral. -/
theorem counit_not_mem_rightIntegralsOn :
    (Coalgebra.counit : QG →ₗ[ℚ] ℚ) ∉ HopfAlgebra.rightIntegralsOn ℚ QG := by
  intro h
  have h' := h (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1)
  simp at h'
  rw [MonoidAlgebra.one_def, MonoidAlgebra.single_left_inj one_ne_zero] at h'
  exact absurd h' (by decide)

end RightIntegralsOnSanity

end
