import Canon.ReshetikhinTuraev.StateSpace.Statements
import Canon.Lemmas.TensorCat.VerlindeGenus

/-!
# The dimensions of the state spaces of the Reshetikhin–Turaev theory: proof

The state space of genus `g` is the space of morphisms from the unit object to the `g`-th power
of `H = ⨁ V ⊗ V*`. In a semisimple category the multiplicities of the simple objects in a
tensor product are computed in the fusion ring, so the dimension is the coefficient of the unit
class in the `g`-th power of the class of `H`. The rows of the S-matrix, divided by the
dimensions, are characters of the fusion ring, and the S-matrix is invertible; evaluating the
characters on the powers of the class of `H` gives the formula.
-/

universe w v u

namespace ReshetikhinTuraev

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Module

/-- The Verlinde formula for the dimension of the state space of genus `g` of a modular
category over an algebraically closed field.

Route: Bartlett passes from (5.28) to (5.34), the decomposition of the tensor powers of `H` into
simple objects by the fusion rules, and then uses the Verlinde formula (5.20) repeatedly. The step
(5.34) is `CategoryTheory.Semisimple.finrank_hom_handle_eq_handleClass` (the multiplicities of
`H`) with `CategoryTheory.Semisimple.finrank_hom_pow_eq_classPowLeft` (the multiplicities of its
powers), which rest on the morphism formula `TensorCat.finrank_hom_eq_sum_simpleClass` and on
`CategoryTheory.Semisimple.finrank_hom_tensor_eq_sum`. The Verlinde formula enters in the form
from which Bartlett derives it, (5.17)–(5.19): the rows of the S-matrix are characters of the
fusion rules, which is `TensorCat.sMatrix_mul_sMatrix` (formula (8.49) of Etingof, Gelaki,
Nikshych and Ostrik), and its repeated use is `ModularData.classPowLeft_handleClass_apply_one`;
the two are put together in `CategoryTheory.Semisimple.natCast_finrank_unit_hom_pow_left` and, on
the classes of simple objects of a modular category, in
`TensorCat.IsModular.natCast_finrank_unit_hom_tensorPow`. Departures: the closed formula (5.20)
for the fusion coefficients is not used; instead the characters are evaluated on the powers of the
class of `H` (`ModularData.charEval_handleClass`) and the coefficient of the unit class is
recovered from the invertibility of the S-matrix
(`ModularData.natCast_apply_one_of_charEval_of_sq`), which also gives `D ≠ 0`; no assumption is
made on the characteristic. The facts on the unit and dual classes are
`TensorCat.SimpleClass.fusionCoeff_dual_unit`, `TensorCat.SimpleClass.fusionCoeff_dual_frobenius`,
`TensorCat.SimpleClass.dual_involutive`, `TensorCat.sMatrix_symm`, `TensorCat.sMatrix_unit_right`,
`TensorCat.IsRibbon.sMatrix_dual_dual`, `TensorCat.IsRibbon.ribbonScalarDim_dual_out` and
`TensorCat.ribbonScalarDim_unit_out`, and the dimensions are not zero by
`TensorCat.ribbonScalarDim_ne_zero`. -/
theorem natCast_finrank_stateSpace_proved {k : Type w} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] [HasFiniteBiproducts C] [IsFusion k C] [Fintype (SimpleClass C)]
    (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsModular k θ) (D : k) (hD : D ^ 2 = premodularDim k θ) (g : ℕ) :
    (∀ a : SimpleClass C, ribbonScalarDim k θ a.out ≠ 0) ∧
      (∀ a : SimpleClass C,
        (D⁻¹ • sMatrix k θ) (SimpleClass.unit k C) a = ribbonScalarDim k θ a.out / D) ∧
      Module.Finite k (stateSpace k C g) ∧
      (Module.finrank k (stateSpace k C g) : k) =
        ∑ a : SimpleClass C, (D / ribbonScalarDim k θ a.out) ^ (2 * (g : ℤ) - 2) ∧
      (Module.finrank k (stateSpace k C g) : k) =
        ∑ a : SimpleClass C,
        ((D⁻¹ • sMatrix k θ) (SimpleClass.unit k C) a) ^ (2 - 2 * (g : ℤ)) := by
  have hmain : (Module.finrank k (stateSpace k C g) : k) =
      ∑ a : SimpleClass C, (D / ribbonScalarDim k θ a.out) ^ (2 * (g : ℤ) - 2) :=
    hθ.natCast_finrank_unit_hom_tensorPow k hD g
  have hunit : ∀ a : SimpleClass C,
      (D⁻¹ • sMatrix k θ) (SimpleClass.unit k C) a = ribbonScalarDim k θ a.out / D := fun a => by
    rw [Matrix.smul_apply, smul_eq_mul, sMatrix_unit_left, div_eq_inv_mul]
  refine ⟨fun a => ribbonScalarDim_ne_zero k θ a.out, hunit,
    IsLocallyFinite.finite_hom (k := k) _ _, hmain, ?_⟩
  rw [hmain]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hunit]
  exact ModularData.div_zpow_eq_div_zpow
    (d := fun a : SimpleClass C => ribbonScalarDim k θ a.out) D a g

end ReshetikhinTuraev
