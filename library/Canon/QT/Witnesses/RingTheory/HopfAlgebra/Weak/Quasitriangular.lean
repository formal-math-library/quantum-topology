import Canon.RingTheory.HopfAlgebra.Weak.Quasitriangular
import Canon.RingTheory.HopfAlgebra.Weak.Quasitriangular.Sanity
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.Tactic.LinearCombination

noncomputable section

open scoped TensorProduct
open Coalgebra _root_.HopfAlgebra

namespace QT.Witnesses.RingTheory.HopfAlgebra.Weak.Quasitriangular

/-- `ℤ/2`, multiplicatively. -/
abbrev G := Multiplicative (ZMod 2)

/-- The carrier `ℚ[ℤ/2]`. -/
abbrev H := MonoidAlgebra ℚ G

/-- `ℚ[ℤ/2]` as a weak Hopf algebra, through its (Mathlib) Hopf algebra structure. -/
instance instWeak : WeakHopfAlgebra ℚ H := WeakHopfAlgebra.QuasitriangularSanity.ofHopf

/-- The generator `g` of `ℤ/2`, a group-like element of `H`. -/
def gen : H := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1

/-- The scalar `1/2 ∈ H`. -/
def half : H := algebraMap ℚ H (1 / 2)

/-- The idempotent `e = (1 - g)/2` of the sign character. -/
def e : H := half * (1 - gen)

theorem ofAdd_mul_self : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by
  decide

theorem ofAdd_inv : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd 1 := by decide

theorem ofAdd_ne_one : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide

theorem gen_mul_gen : gen * gen = 1 := by
  show MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ) *
    MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 = MonoidAlgebra.single 1 1
  rw [MonoidAlgebra.single_mul_single, ofAdd_mul_self, mul_one]

theorem gen_ne_one : gen ≠ 1 := fun h => by
  have h' : MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ) =
      MonoidAlgebra.single 1 1 := h
  exact ofAdd_ne_one (MonoidAlgebra.single_left_injective one_ne_zero h')

theorem half_add_half : half + half = 1 := by
  rw [half, ← map_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num, map_one]

theorem e_mul_e : e * e = e := by
  rw [e]; linear_combination (half * half) * gen_mul_gen + (half * (1 - gen)) * half_add_half

theorem two_e : e + e = 1 - gen := by
  rw [e]; linear_combination (1 - gen) * half_add_half

theorem comul_gen : comul (R := ℚ) gen = gen ⊗ₜ gen :=
  (MonoidAlgebra.isGroupLikeElem_single_one (R := ℚ) (A := ℚ) (G := G)
    (Multiplicative.ofAdd 1)).comul_eq_tmul_self

theorem antipode_gen : antipode ℚ gen = gen := by
  rw [gen, MonoidAlgebra.antipode_single, ofAdd_inv, antipode_one]

theorem antipode_half : antipode ℚ half = half := by
  rw [half, Algebra.algebraMap_eq_smul_one, map_smul, antipode_one]

theorem antipode_e : antipode ℚ e = e := by
  rw [e, antipode_mul_distrib, antipode_half, map_sub, antipode_one, antipode_gen]

/-- The weak antipode of `instWeak` is Mathlib's. -/
theorem weak_antipode_eq (x : H) : WeakHopfAlgebra.antipode ℚ x = antipode ℚ x := rfl

/-- `x ↦ x ⊗ 1`. -/
def κ₁ : H →ₐ[ℚ] H ⊗[ℚ] H := Algebra.TensorProduct.includeLeft
/-- `x ↦ 1 ⊗ x`. -/
def κ₂ : H →ₐ[ℚ] H ⊗[ℚ] H := Algebra.TensorProduct.includeRight

theorem κ₁_apply (x : H) : κ₁ x = x ⊗ₜ 1 := rfl
theorem κ₂_apply (x : H) : κ₂ x = 1 ⊗ₜ x := rfl

theorem tmul_eq₂ (x y : H) : x ⊗ₜ[ℚ] y = κ₁ x * κ₂ y := by
  simp only [κ₁_apply, κ₂_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem comulAlgHom_gen : Bialgebra.comulAlgHom ℚ H gen = gen ⊗ₜ gen := comul_gen

/-- `Δ(e) = e ⊗ 1 + 1 ⊗ e - 2 e ⊗ e` (`Δ(p₁) = p₀ ⊗ p₁ + p₁ ⊗ p₀`). -/
theorem comulAlgHom_e :
    Bialgebra.comulAlgHom ℚ H e = e ⊗ₜ 1 + 1 ⊗ₜ e - (e ⊗ₜ e + e ⊗ₜ e) := by
  have hC : algebraMap ℚ (H ⊗[ℚ] H) (1 / 2) + algebraMap ℚ (H ⊗[ℚ] H) (1 / 2) = 1 := by
    rw [← map_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num, map_one]
  simp only [e, half, map_mul, map_sub, map_one, AlgHom.commutes, comulAlgHom_gen, tmul_eq₂]
  linear_combination
    (algebraMap ℚ (H ⊗[ℚ] H) (1 / 2) * (1 - κ₁ gen - κ₂ gen + κ₁ gen * κ₂ gen)) * hC

theorem comul_e : comul (R := ℚ) e = e ⊗ₜ 1 + 1 ⊗ₜ e - (e ⊗ₜ e + e ⊗ₜ e) := comulAlgHom_e

theorem one_tmul_one' : (1 : H) ⊗ₜ[ℚ] (1 : H) = 1 := rfl

theorem one_tmul_one : (1 : H) ⊗ₜ[ℚ] (1 : H ⊗[ℚ] H) = 1 := rfl

theorem comm_comul_one : TensorProduct.comm ℚ H H (comul (R := ℚ) (1 : H)) = 1 := by
  rw [Bialgebra.comul_one, ← one_tmul_one', TensorProduct.comm_tmul]

theorem lTensor_comul_one : (comul (R := ℚ) (A := H)).lTensor H (1 : H ⊗[ℚ] H) = 1 := by
  rw [← one_tmul_one', LinearMap.lTensor_tmul, Bialgebra.comul_one, one_tmul_one]

theorem mk_lTensor_one : (TensorProduct.mk ℚ H H 1).lTensor H (1 : H ⊗[ℚ] H) = 1 := by
  rw [← one_tmul_one', LinearMap.lTensor_tmul, TensorProduct.mk_apply, one_tmul_one', one_tmul_one]

theorem assoc_one_tmul_one :
    TensorProduct.assoc ℚ H H H ((1 : H ⊗[ℚ] H) ⊗ₜ[ℚ] (1 : H)) = 1 := by
  rw [← one_tmul_one', TensorProduct.assoc_tmul, one_tmul_one', one_tmul_one]

theorem assoc_rTensor_comul_one :
    TensorProduct.assoc ℚ H H H ((comul (R := ℚ) (A := H)).rTensor H (1 : H ⊗[ℚ] H)) = 1 := by
  rw [← one_tmul_one', LinearMap.rTensor_tmul, Bialgebra.comul_one, assoc_one_tmul_one]

/-- `R = Σ_{a,b} (-1)^{ab} p_a ⊗ p_b = 1 ⊗ 1 - 2 e ⊗ e = ½(1⊗1 + 1⊗g + g⊗1 - g⊗g)`. -/
def Rm : H ⊗[ℚ] H := 1 - (e ⊗ₜ[ℚ] e + e ⊗ₜ[ℚ] e)

theorem tmul_e_mul_tmul_e : (e ⊗ₜ[ℚ] e) * (e ⊗ₜ[ℚ] e) = e ⊗ₜ[ℚ] e := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, e_mul_e]

/-- `R² = 1`, so `R₂₁ R = 1`: the braiding is symmetric. -/
theorem Rm_mul_Rm : Rm * Rm = 1 := by
  rw [Rm]; linear_combination 4 * tmul_e_mul_tmul_e

theorem commAlg_Rm : Algebra.TensorProduct.comm ℚ H H Rm = Rm := by
  simp only [Rm, map_sub, map_add, map_one, Algebra.TensorProduct.comm_tmul]

/-- `R₂₁ = R`. -/
theorem comm_Rm : TensorProduct.comm ℚ H H Rm = Rm := commAlg_Rm

/-- `m(R) = 1 - 2e = g`. -/
theorem mul'_Rm : LinearMap.mul' ℚ H Rm = gen := by
  rw [Rm, ← one_tmul_one']
  simp only [map_sub, map_add, LinearMap.mul'_apply, mul_one, e_mul_e]
  linear_combination -two_e

/-- Non-triviality: `R ≠ 1 ⊗ 1`. -/
theorem Rm_ne_one : Rm ≠ 1 := fun h => gen_ne_one (by
  rw [← mul'_Rm, h, ← one_tmul_one', LinearMap.mul'_apply, mul_one])

/-- `R ≠ Δ(1)`: not the symmetric `R`-matrix `Δ(1)` of a (weak) Hopf algebra. -/
theorem Rm_ne_comul_one : Rm ≠ comul (R := ℚ) (1 : H) := fun h =>
  Rm_ne_one (h.trans Bialgebra.comul_one)

theorem comm_comul_one_mul_Rm : TensorProduct.comm ℚ H H (comul (R := ℚ) (1 : H)) * Rm = Rm := by
  rw [comm_comul_one, one_mul]

theorem Rm_mul_comul_one : Rm * comul (R := ℚ) (1 : H) = Rm := by
  rw [Bialgebra.comul_one, mul_one]

theorem comul_one_mul_Rm : comul (R := ℚ) (1 : H) * Rm = Rm := by
  rw [Bialgebra.comul_one, one_mul]

theorem Rm_mul_comm_comul_one : Rm * TensorProduct.comm ℚ H H (comul (R := ℚ) (1 : H)) = Rm := by
  rw [comm_comul_one, mul_one]

theorem Rm_mul_Rm_eq_comm_comul_one :
    Rm * Rm = TensorProduct.comm ℚ H H (comul (R := ℚ) (1 : H)) := by
  rw [comm_comul_one, Rm_mul_Rm]

theorem Rm_mul_Rm_eq_comul_one : Rm * Rm = comul (R := ℚ) (1 : H) := by
  rw [Bialgebra.comul_one, Rm_mul_Rm]

/-- `Δᵒᵖ(h) R = R Δ(h)`: `ℚ[ℤ/2]` is cocommutative and `H ⊗ H` is commutative. -/
theorem comm_comul_mul_Rm (h : H) :
    TensorProduct.comm ℚ H H (comul (R := ℚ) h) * Rm = Rm * comul h := by
  rw [Coalgebra.comm_comul ℚ h, mul_comm]

/-- `(id ⊗ Δ)R = R₁₃ R₁₂`. -/
theorem lTensor_comul_Rm : (comul (R := ℚ) (A := H)).lTensor H Rm =
    (TensorProduct.mk ℚ H H 1).lTensor H Rm * TensorProduct.assoc ℚ H H H (Rm ⊗ₜ[ℚ] (1 : H)) := by
  have hXY : (e ⊗ₜ[ℚ] ((1 : H) ⊗ₜ[ℚ] e)) * (e ⊗ₜ[ℚ] (e ⊗ₜ[ℚ] (1 : H))) =
      e ⊗ₜ[ℚ] (e ⊗ₜ[ℚ] e) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, e_mul_e]
  simp only [Rm, map_sub, map_add, lTensor_comul_one, mk_lTensor_one, LinearMap.lTensor_tmul,
    comul_e, TensorProduct.mk_apply, TensorProduct.sub_tmul, TensorProduct.add_tmul,
    assoc_one_tmul_one, TensorProduct.assoc_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sub]
  linear_combination (-4) * hXY

/-- `(Δ ⊗ id)R = R₁₃ R₂₃`. -/
theorem rTensor_comul_Rm :
    TensorProduct.assoc ℚ H H H ((comul (R := ℚ) (A := H)).rTensor H Rm) =
      (TensorProduct.mk ℚ H H 1).lTensor H Rm * ((1 : H) ⊗ₜ[ℚ] Rm) := by
  have hXW : (e ⊗ₜ[ℚ] ((1 : H) ⊗ₜ[ℚ] e)) * ((1 : H) ⊗ₜ[ℚ] (e ⊗ₜ[ℚ] e)) =
      e ⊗ₜ[ℚ] (e ⊗ₜ[ℚ] e) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, e_mul_e]
  simp only [Rm, map_sub, map_add, assoc_rTensor_comul_one, mk_lTensor_one,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, comul_e, TensorProduct.mk_apply,
    TensorProduct.sub_tmul, TensorProduct.add_tmul, TensorProduct.assoc_tmul,
    TensorProduct.tmul_add, TensorProduct.tmul_sub, one_tmul_one]
  linear_combination (-4) * hXW

/-- Radford's quasitriangular structure on the group algebra `ℚ[ℤ/2]` (viewed as a weak Hopf
algebra): `R = R̄ = 1 ⊗ 1 - 2 e ⊗ e = ½(1⊗1 + 1⊗g + g⊗1 - g⊗g)`, the `R`-matrix of the
bicharacter `(a, b) ↦ (-1)^{ab}`. Genuinely non-trivial: `R ≠ 1 ⊗ 1 = Δ(1)` (`rRad_r_ne_one`),
Drinfeld element `u = g ≠ 1` (`drinfeldElement_rRad`), `Rep` = super vector spaces. ENO §5.11
(pdf p. 22) gives no example; this is the smallest genuine instance. -/
def rRad : WeakHopfAlgebra.RMatrix ℚ H where
  r := Rm
  rBar := Rm
  comm_comul_one_mul := comm_comul_one_mul_Rm
  mul_comul_one := Rm_mul_comul_one
  comul_one_mul_rBar := comul_one_mul_Rm
  rBar_mul_comm_comul_one := Rm_mul_comm_comul_one
  mul_rBar := Rm_mul_Rm_eq_comm_comul_one
  rBar_mul := Rm_mul_Rm_eq_comul_one
  comm_comul_mul := comm_comul_mul_Rm
  lTensor_comul := lTensor_comul_Rm
  rTensor_comul := rTensor_comul_Rm

theorem rRad_r : rRad.r = Rm := rfl

/-- `R ≠ 1 ⊗ 1`. -/
theorem rRad_r_ne_one : rRad.r ≠ 1 := Rm_ne_one

/-- `R ≠ Δ(1)`. -/
theorem rRad_r_ne_comul_one : rRad.r ≠ comul (R := ℚ) (1 : H) := Rm_ne_comul_one

/-- The Drinfeld element `u = S(R⁽²⁾) R⁽¹⁾ = ½(1 + g + g - g²) = g`. -/
theorem drinfeldElement_rRad : rRad.drinfeldElement = gen := by
  rw [WeakHopfAlgebra.RMatrix.drinfeldElement, rRad_r, comm_Rm, Rm, ← one_tmul_one']
  simp only [map_sub, map_add, TensorProduct.map_tmul, weak_antipode_eq, antipode_one, antipode_e,
    LinearMap.id_apply, LinearMap.mul'_apply, mul_one, e_mul_e]
  linear_combination -two_e

/-- `u = g ≠ 1` (ENO §5.11: `u` is invertible, here `u² = 1`). -/
theorem drinfeldElement_rRad_ne_one : rRad.drinfeldElement ≠ 1 := by
  rw [drinfeldElement_rRad]; exact gen_ne_one

/-- `ν = g` is a ribbon element of `(ℚ[ℤ/2], R)`: a central unit with `S(g) = g` and
`Δ(g) = g ⊗ g = R₂₁ R (g ⊗ g)` since `R₂₁ R = R² = 1` (the fermionic twist). -/
theorem isRibbonElement_gen : rRad.IsRibbonElement gen :=
  ⟨⟨⟨gen, gen, gen_mul_gen, gen_mul_gen⟩, rfl⟩,
    Subalgebra.mem_center_iff.2 fun b => mul_comm b gen,
    by rw [weak_antipode_eq, antipode_gen],
    by rw [rRad_r, comm_Rm, Rm_mul_Rm, one_mul, comul_gen]⟩

end QT.Witnesses.RingTheory.HopfAlgebra.Weak.Quasitriangular
