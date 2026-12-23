import Canon.RingTheory.HopfAlgebra.QuasiHopf
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.Convolution

noncomputable section

open scoped TensorProduct
open Algebra.TensorProduct (map)

namespace QT.Witnesses.RingTheory.HopfAlgebra.QuasiHopf

/-- The group `ℤ/2`, multiplicatively. -/
abbrev C₂ := Multiplicative (ZMod 2)

/-- The group algebra `ℚ[C₂]`. -/
abbrev HC := MonoidAlgebra ℚ C₂

/-- The generator of `C₂`. -/
def g : C₂ := Multiplicative.ofAdd 1

theorem g_mul_g : g * g = 1 := rfl

/-- The idempotent `e = (1 - g)/2`. -/
def e : HC := algebraMap ℚ HC (1 / 2) * (1 - MonoidAlgebra.of ℚ C₂ g)

theorem two_mul_half : (2 : HC) * algebraMap ℚ HC (1 / 2) = 1 := by
  rw [← map_ofNat (algebraMap ℚ HC) 2, ← map_mul, show (2 : ℚ) * (1 / 2) = 1 by norm_num, map_one]

theorem of_g_mul_of_g : MonoidAlgebra.of ℚ C₂ g * MonoidAlgebra.of ℚ C₂ g = 1 := by
  rw [← map_mul, g_mul_g, map_one]

theorem of_g_eq : MonoidAlgebra.of ℚ C₂ g = 1 - 2 * e := by
  unfold e
  linear_combination (1 - MonoidAlgebra.of ℚ C₂ g) * two_mul_half

theorem e_mul_e : e * e = e := by
  unfold e
  linear_combination (algebraMap ℚ HC (1 / 2)) ^ 2 * of_g_mul_of_g +
    algebraMap ℚ HC (1 / 2) * (1 - MonoidAlgebra.of ℚ C₂ g) * two_mul_half

theorem counit_e : Bialgebra.counitAlgHom ℚ HC e = 0 := by
  simp [e, MonoidAlgebra.of_apply, MonoidAlgebra.counit_single]

theorem counit_e' : Coalgebra.counit (R := ℚ) e = 0 := by simpa using counit_e

theorem comul_of_g : Bialgebra.comulAlgHom ℚ HC (MonoidAlgebra.of ℚ C₂ g) =
    MonoidAlgebra.of ℚ C₂ g ⊗ₜ[ℚ] MonoidAlgebra.of ℚ C₂ g := by
  simp [MonoidAlgebra.of_apply]

theorem comul_e : Bialgebra.comulAlgHom ℚ HC e = (1 - e) ⊗ₜ[ℚ] e + e ⊗ₜ[ℚ] (1 - e) := by
  have key : ∀ a b : HC, a ⊗ₜ[ℚ] b =
      Algebra.TensorProduct.includeLeft (S := ℚ) a * Algebra.TensorProduct.includeRight b := by
    intro a b
    rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hc : (2 : HC ⊗[ℚ] HC) * algebraMap ℚ (HC ⊗[ℚ] HC) (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℚ (HC ⊗[ℚ] HC)) 2, ← map_mul,
      show (2 : ℚ) * (1 / 2) = 1 by norm_num, map_one]
  unfold e
  simp only [map_mul, map_sub, map_one, AlgHom.commutes, comul_of_g]
  simp only [key, map_mul, map_sub, map_one, AlgHom.commutes]
  linear_combination algebraMap ℚ (HC ⊗[ℚ] HC) (1 / 2) *
    (1 - Algebra.TensorProduct.includeLeft (S := ℚ) (MonoidAlgebra.of ℚ C₂ g)) *
    (1 - Algebra.TensorProduct.includeRight (A := HC) (MonoidAlgebra.of ℚ C₂ g)) * hc

theorem antipode_e : HopfAlgebra.antipode ℚ e = e := by
  have hg : g⁻¹ = g := rfl
  rw [e, ← Algebra.smul_def, map_smul, map_sub, HopfAlgebra.antipode_one, MonoidAlgebra.of_apply,
    MonoidAlgebra.antipode_single, hg, HopfAlgebra.antipode_one]

/-- `P = e ⊗ e ⊗ e ∈ ℚ[C₂]^{⊗3}`, an idempotent. -/
def P : HC ⊗[ℚ] (HC ⊗[ℚ] HC) := e ⊗ₜ[ℚ] (e ⊗ₜ[ℚ] e)

theorem P_mul_P : P * P = P := by
  simp only [P, Algebra.TensorProduct.tmul_mul_tmul, e_mul_e]

/-- The associator `Φ = 1 - 2 P = Σ ω(a, b, c) δ_a ⊗ δ_b ⊗ δ_c`, `ω(a, b, c) = (-1)^{abc}`; it is
its own inverse. -/
def assocOmega : (HC ⊗[ℚ] (HC ⊗[ℚ] HC))ˣ :=
  ⟨1 - (P + P), 1 - (P + P), by linear_combination 4 * P_mul_P,
    by linear_combination 4 * P_mul_P⟩

/-- MODEL: `ℚ[C₂]` with its group-algebra `Δ`, `ε` and the cocycle associator `Φ = 1 - 2 e⊗e⊗e`
of `ω(a, b, c) = (-1)^{abc}` (the quasi-Hopf algebra of `Vec_{C₂}^ω`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 5.12.5, p. 111, and the
twisted function algebra `k^G_ω` of §5.13. -/
def quasiBialgebraOmega : QuasiBialgebraStruct ℚ HC :=
  ⟨Bialgebra.comulAlgHom ℚ HC, Bialgebra.counitAlgHom ℚ HC, assocOmega⟩

section Legs

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- First leg of `A^{⊗4}`. -/
def L1 (a : A) : A ⊗[ℚ] (A ⊗[ℚ] (A ⊗[ℚ] A)) := a ⊗ₜ[ℚ] (1 : A ⊗[ℚ] (A ⊗[ℚ] A))
/-- Second leg of `A^{⊗4}`. -/
def L2 (a : A) : A ⊗[ℚ] (A ⊗[ℚ] (A ⊗[ℚ] A)) := (1 : A) ⊗ₜ[ℚ] (a ⊗ₜ[ℚ] (1 : A ⊗[ℚ] A))
/-- Third leg of `A^{⊗4}`. -/
def L3 (a : A) : A ⊗[ℚ] (A ⊗[ℚ] (A ⊗[ℚ] A)) :=
  (1 : A) ⊗ₜ[ℚ] ((1 : A) ⊗ₜ[ℚ] (a ⊗ₜ[ℚ] (1 : A)))
/-- Fourth leg of `A^{⊗4}`. -/
def L4 (a : A) : A ⊗[ℚ] (A ⊗[ℚ] (A ⊗[ℚ] A)) :=
  (1 : A) ⊗ₜ[ℚ] ((1 : A) ⊗ₜ[ℚ] ((1 : A) ⊗ₜ[ℚ] a))

theorem tmul4 (a b c d : A) :
    a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] d)) = L1 a * L2 b * L3 c * L4 d := by
  simp only [L1, L2, L3, L4, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

theorem L1_one : L1 (1 : A) = 1 := by simp only [L1, Algebra.TensorProduct.one_def]
theorem L2_one : L2 (1 : A) = 1 := by simp only [L2, Algebra.TensorProduct.one_def]
theorem L3_one : L3 (1 : A) = 1 := by simp only [L3, Algebra.TensorProduct.one_def]
theorem L4_one : L4 (1 : A) = 1 := by simp only [L4, Algebra.TensorProduct.one_def]

theorem L1_idem {a : A} (h : a * a = a) : L1 a * L1 a = L1 a := by
  simp only [L1, Algebra.TensorProduct.tmul_mul_tmul, h, one_mul]
theorem L2_idem {a : A} (h : a * a = a) : L2 a * L2 a = L2 a := by
  simp only [L2, Algebra.TensorProduct.tmul_mul_tmul, h, one_mul]
theorem L3_idem {a : A} (h : a * a = a) : L3 a * L3 a = L3 a := by
  simp only [L3, Algebra.TensorProduct.tmul_mul_tmul, h, one_mul]

end Legs

/-- The 3-cocycle identity of `ω`, written for commuting idempotents `E₁, …, E₄`. -/
theorem pentagon_ring {R : Type*} [CommRing R] (E1 E2 E3 E4 : R) (h1 : E1 * E1 = E1)
    (h2 : E2 * E2 = E2) (h3 : E3 * E3 = E3) :
    (1 - 2 * (E1 * E2 * (1 - E3) * E4 + E1 * E2 * E3 * (1 - E4))) *
      (1 - 2 * ((1 - E1) * E2 * E3 * E4 + E1 * (1 - E2) * E3 * E4)) =
    (1 - 2 * (E2 * E3 * E4)) * (1 - 2 * (E1 * ((1 - E2) * E3 + E2 * (1 - E3)) * E4)) *
      (1 - 2 * (E1 * E2 * E3)) := by
  linear_combination (4*E2*E3*E4^2 - 8*E2*E3^2*E4^2 - 4*E2^2*E3*E4 - 8*E2^2*E3*E4^2 +
    16*E2^2*E3^2*E4^2 + 8*E2^2*E3^3*E4^2 + 8*E2^3*E3^2*E4^2 - 16*E2^3*E3^3*E4^2) * h1 +
    (-4*E1*E3*E4 - 8*E1*E3*E4^2 + 24*E1*E3^2*E4^2 - 8*E1*E3^3*E4^2 + 8*E1*E2*E3^2*E4^2 -
    16*E1*E2*E3^3*E4^2) * h2 + (4*E1*E2*E4^2 - 8*E1*E2*E3*E4^2) * h3

/-- MODEL: `ℚ[C₂]` with `Φ = 1 - 2 e⊗e⊗e` satisfies the quasi-bialgebra laws. -/
theorem isQuasiBialgebra_omega : quasiBialgebraOmega.IsQuasiBialgebra where
  comul_comul h := by
    dsimp only [quasiBialgebraOmega]
    rw [mul_comm assocOmega.val, mul_assoc, Units.mul_inv, mul_one]
    exact (Coalgebra.coassoc_apply (R := ℚ) h).symm
  pentagon := by
    dsimp only [quasiBialgebraOmega, assocOmega]
    simp only [P, map_sub, map_add, map_one, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      comul_e, Algebra.TensorProduct.assoc_tmul, AlgEquiv.coe_toAlgHom,
      TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_sub,
      TensorProduct.sub_tmul, Algebra.TensorProduct.one_def]
    simp only [tmul4, L1_one, L2_one, L3_one, L4_one]
    linear_combination pentagon_ring (L1 e) (L2 e) (L3 e) (L4 e) (L1_idem e_mul_e)
      (L2_idem e_mul_e) (L3_idem e_mul_e)
  counit_left h := by
    dsimp only [quasiBialgebraOmega]
    exact (congrArg (TensorProduct.lid ℚ HC) (Coalgebra.rTensor_counit_comul (R := ℚ) h)).trans
      (by simp)
  counit_right h := by
    dsimp only [quasiBialgebraOmega]
    exact (congrArg (TensorProduct.rid ℚ HC) (Coalgebra.lTensor_counit_comul (R := ℚ) h)).trans
      (by simp)
  assoc_counit := by
    dsimp only [quasiBialgebraOmega, assocOmega]
    simp [P, counit_e']

/-- MODEL: `(S, α, β) = (S, 1, g)` is an antipode of `ℚ[C₂]` with `Φ = 1 - 2 e⊗e⊗e` (for
`k^G_ω`: `α = 1`, `β = Σ ω(a, a⁻¹, a) δ_a`, here `δ_1 - δ_g = g`). -/
theorem isAntipode_omega : quasiBialgebraOmega.IsAntipode (HopfAlgebra.antipodeAlgHomOp ℚ HC) 1
    (MonoidAlgebra.of ℚ C₂ g) := by
  have hS : (MulOpposite.opLinearEquiv ℚ).symm.toLinearMap ∘ₗ
      (HopfAlgebra.antipodeAlgHomOp ℚ HC).toLinearMap = HopfAlgebra.antipode ℚ := by
    ext x; simp
  refine ⟨fun a => ?_, fun a => ?_, ?_, ?_⟩
  · dsimp only [quasiBialgebraOmega]
    rw [QuasiBialgebraStruct.antipodeLeftMap, hS, LinearMap.mulRight_one, LinearMap.id_comp]
    exact (HopfAlgebra.mul_antipode_rTensor_comul_apply (R := ℚ) a).trans
      (Algebra.algebraMap_eq_smul_one _)
  · dsimp only [quasiBialgebraOmega]
    have hR : QuasiBialgebraStruct.antipodeRightMap (HopfAlgebra.antipodeAlgHomOp ℚ HC)
        (MonoidAlgebra.of ℚ C₂ g) = LinearMap.mulRight ℚ (MonoidAlgebra.of ℚ C₂ g) ∘ₗ
          LinearMap.mul' ℚ HC ∘ₗ LinearMap.lTensor HC (HopfAlgebra.antipode ℚ) := by
      refine TensorProduct.ext' fun x y => ?_
      simp [QuasiBialgebraStruct.antipodeRightMap, mul_right_comm]
    rw [hR, LinearMap.comp_apply, LinearMap.comp_apply, Bialgebra.comulAlgHom_apply,
      HopfAlgebra.mul_antipode_lTensor_comul_apply, LinearMap.mulRight_apply,
      ← Algebra.smul_def]
    rfl
  · dsimp only [quasiBialgebraOmega, assocOmega]
    simp [P, Algebra.TensorProduct.one_def, QuasiBialgebraStruct.antipodeLeftMap, antipode_e]
    rw [show MonoidAlgebra.single g (1 : ℚ) = MonoidAlgebra.of ℚ C₂ g from rfl, of_g_eq]
    linear_combination (4 * e ^ 2 + 2 * e + 2) * e_mul_e
  · dsimp only [quasiBialgebraOmega, assocOmega]
    simp [P, Algebra.TensorProduct.one_def, QuasiBialgebraStruct.antipodeRightMap, antipode_e]
    rw [show MonoidAlgebra.single g (1 : ℚ) = MonoidAlgebra.of ℚ C₂ g from rfl, of_g_eq]
    linear_combination (4 * e ^ 2 + 2 * e + 2) * e_mul_e

/-- The group `ℤ`, multiplicatively. -/
abbrev Zm := Multiplicative ℤ

/-- Reduction mod 2, `ℤ → ℤ/2`, multiplicatively. -/
def reduce : Zm →* C₂ := AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))

/-- Example: reduction mod 2 `ℚ[ℤ] → ℚ[C₂]` is a homomorphism of quasi-bialgebras (`Φ = 1` on both
sides, the bialgebras as quasi-bialgebras). -/
def homReduce : (Bialgebra.toQuasiBialgebraStruct ℚ (MonoidAlgebra ℚ Zm)).Hom
    (Bialgebra.toQuasiBialgebraStruct ℚ HC) where
  toAlgHom := (MonoidAlgebra.mapDomainBialgHom ℚ reduce : MonoidAlgebra ℚ Zm →ₐ[ℚ] HC)
  map_comul x := by
    have h : (Bialgebra.comulAlgHom ℚ HC).comp
        (MonoidAlgebra.mapDomainBialgHom ℚ reduce : MonoidAlgebra ℚ Zm →ₐ[ℚ] HC) =
        (map (MonoidAlgebra.mapDomainBialgHom ℚ reduce : MonoidAlgebra ℚ Zm →ₐ[ℚ] HC)
          (MonoidAlgebra.mapDomainBialgHom ℚ reduce : MonoidAlgebra ℚ Zm →ₐ[ℚ] HC)).comp
          (Bialgebra.comulAlgHom ℚ (MonoidAlgebra ℚ Zm)) :=
      MonoidAlgebra.algHom_ext (fun m => by simp) (Subsingleton.elim _ _)
    exact AlgHom.congr_fun h x
  map_counit x := by
    have h : (Bialgebra.counitAlgHom ℚ HC).comp
        (MonoidAlgebra.mapDomainBialgHom ℚ reduce : MonoidAlgebra ℚ Zm →ₐ[ℚ] HC) =
        Bialgebra.counitAlgHom ℚ (MonoidAlgebra ℚ Zm) :=
      MonoidAlgebra.algHom_ext (fun m => by simp) (Subsingleton.elim _ _)
    exact AlgHom.congr_fun h x
  map_assoc := by simp [Bialgebra.toQuasiBialgebraStruct]

end QT.Witnesses.RingTheory.HopfAlgebra.QuasiHopf

