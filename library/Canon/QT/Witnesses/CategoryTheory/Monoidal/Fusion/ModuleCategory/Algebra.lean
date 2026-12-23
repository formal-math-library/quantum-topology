import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Algebra.Group.TypeTags.Finite

open TensorProduct

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra

section ModuleAlgebra

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- The group `A ≃ₐ[R] A` acting on `A` as `R`-linear endomorphisms. -/
def autToEnd : (A ≃ₐ[R] A) →* Module.End R A where
  toFun σ := σ.toAlgHom.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The group algebra `R[Aut_R(A)]` acting on `A` by automorphisms is an
`R[Aut_R(A)]`-module algebra (an algebra in `Rep(Aut_R(A))`). -/
noncomputable def autModuleAlgebra :
    Bialgebra.ModuleAlgebra R (MonoidAlgebra R (A ≃ₐ[R] A)) A where
  act := MonoidAlgebra.lift R (Module.End R A) (A ≃ₐ[R] A) (autToEnd R A)
  act_mul h a b := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, LinearMap.add_apply, hf, hg, map_add, TensorProduct.add_tmul, map_add,
        map_add, map_add]
    | single σ r =>
      simp [MonoidAlgebra.lift_single, _root_.TensorProduct.tensorTensorTensorComm_tmul, autToEnd]
  act_one h := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg, map_add, add_smul]
    | single σ r => simp [MonoidAlgebra.lift_single, autToEnd]

/-- The Galois group `Gal(ℂ/ℝ) = {id, conj}` acting on `ℂ` by automorphisms: `ℂ` is a module
algebra over the group bialgebra `ℝ[Gal(ℂ/ℝ)]`, an algebra in `Rep(Gal(ℂ/ℝ))`
(EGNO, Example 7.8.3(6)). -/
noncomputable def galoisModuleAlgebra :
    Bialgebra.ModuleAlgebra ℝ (MonoidAlgebra ℝ (ℂ ≃ₐ[ℝ] ℂ)) ℂ :=
  autModuleAlgebra ℝ ℂ

/-- The action is not trivial: complex conjugation moves `i`. -/
theorem galoisModuleAlgebra_conj_I :
    galoisModuleAlgebra.act (MonoidAlgebra.single Complex.conjAe 1) Complex.I = -Complex.I := by
  simp [galoisModuleAlgebra, autModuleAlgebra, MonoidAlgebra.lift_single, autToEnd]

end ModuleAlgebra

section ComoduleAlgebra

/-- The group bialgebra `ℚ[ℤ/2]` coacting on itself by its comultiplication `Δ`, the regular
`ℚ[ℤ/2]`-comodule algebra (EGNO, Example 7.8.3(5)). -/
noncomputable def regularComoduleAlgebra :
    Bialgebra.ComoduleAlgebra ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))
      (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) where
  coact := Bialgebra.comulAlgHom ℚ _
  coassoc := by simp only [Bialgebra.toLinearMap_comulAlgHom]; exact Coalgebra.coassoc
  counit_coact := by
    simp only [Bialgebra.toLinearMap_comulAlgHom]
    rw [Coalgebra.rTensor_counit_comp_comul]
    ext x; simp

/-- The coaction is not trivial: `ρ(δ_g) = δ_g ⊗ δ_g`. -/
theorem regularComoduleAlgebra_coact_single (g : Multiplicative (ZMod 2)) :
    regularComoduleAlgebra.coact (MonoidAlgebra.single g 1) =
      MonoidAlgebra.single g 1 ⊗ₜ MonoidAlgebra.single g 1 := by
  simp [regularComoduleAlgebra]

end ComoduleAlgebra

section TwistedGroupAlgebra

/-- The Klein four-group `ℤ/2 × ℤ/2`, written multiplicatively. -/
abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

/-- The bicharacter `ψ(a, b) = (-1)^{a₁ b₂}` on `ℤ/2 × ℤ/2`, with values in `ℤˣ`. -/
def kleinSign (a b : Klein) : ℤˣ :=
  if (Multiplicative.toAdd a).1 * (Multiplicative.toAdd b).2 = 1 then -1 else 1

/-- `kleinSign` is a 2-cocycle. -/
theorem kleinSign_cocycle (a b c : Klein) :
    kleinSign a b * kleinSign (a * b) c = kleinSign b c * kleinSign a (b * c) := by
  revert a b c; decide

/-- The twisted group algebra `ℚ[ℤ/2 × ℤ/2]_ψ` in `Vec_G^ω` for `G = ℤ/2 × ℤ/2`, `ω = 1`,
`H = G` and `ψ(a, b) = (-1)^{a₁ b₂}`: generators `x, y` with `x² = y² = 1`, `xy = -yx`, the
matrix algebra `M₂(ℚ)` (EGNO, Example 7.8.3(4); Example 7.4.9). -/
def kleinTwistedGroupAlgebra :
    TwistedGroupAlgebraObject ℚ (1 : Klein × Klein × Klein → ℚˣ) where
  H := ⊤
  ψ p := Units.map (Int.castRingHom ℚ).toMonoidHom (kleinSign p.1 p.2)
  mul_assoc' a b c := by
    simp only [Pi.one_apply, one_mul, ← map_mul, Subgroup.coe_mul]
    rw [kleinSign_cocycle]

/-- The algebra is not commutative: `ψ(x, y) = -ψ(y, x)`, so `δ_x δ_y = -δ_y δ_x` for
`x = (1, 0)`, `y = (0, 1)`. -/
theorem kleinTwistedGroupAlgebra_anticommute :
    kleinTwistedGroupAlgebra.ψ (⟨Multiplicative.ofAdd (1, 0), trivial⟩,
      ⟨Multiplicative.ofAdd (0, 1), trivial⟩) =
    -kleinTwistedGroupAlgebra.ψ (⟨Multiplicative.ofAdd (0, 1), trivial⟩,
      ⟨Multiplicative.ofAdd (1, 0), trivial⟩) := by
  ext; simp [kleinTwistedGroupAlgebra, kleinSign]

end TwistedGroupAlgebra

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra
