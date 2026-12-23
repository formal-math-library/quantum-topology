/-
Weight modules of the unrolled quantum group of `sl(2)` at a root of unity, and their tensor
category.
-/
import Canon.QuantumGroup.Unrolled
import Canon.Hopf.FDRep
import Canon.CGP.Scalars
import Canon.Lemmas.QuantumGroup.UnrolledClosure
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Weight modules of `U_q^H sl(2)` at `q = exp (π i / r)`

Fix a natural number `r` and let `q = exp (π i / r)`, with `q ^ x = exp (π i x / r)` for complex
`x` (`CGP.qPow`). A finite-dimensional module `V` over the unrolled quantum group `U_q^H sl(2)`
over `ℂ` is a *weight module* when `H` acts diagonalisably and `K` acts as `q ^ H`, that is, as
`q ^ μ` on the `μ`-eigenspace of `H`. The modules of this file are the weight modules on which
moreover `E ^ r` and `F ^ r` act as zero; they are the finite-dimensional weight modules over
the quotient of `U_q^H sl(2)` by `E ^ r = F ^ r = 0`.

Modules are taken in the form of `Hopf.FDRep`: a finite-dimensional vector space `V` with a
homomorphism of algebras `ρ` into its endomorphisms. The trivial module, the tensor product of
two weight modules (the algebra acts through the coproduct) and the dual of a weight module
(through the antipode) are weight modules, so the weight modules form a tensor category.

## Main definitions

* `QuantumGroup.UnrolledSl2.isWeightModule r`: the property of being such a weight module, for
  finite-dimensional representations of `UnrolledSl2 ℂ (rootQ r)`.
* `QuantumGroup.UnrolledSl2.WeightModuleB r`: the tensor category of these weight modules, the
  full subcategory of all finite-dimensional representations; it is preadditive, `ℂ`-linear
  and, for `r ≠ 0`, monoidal.
* `QuantumGroup.UnrolledSl2.WeightModuleB.hasDegree r g`: the weight modules all of whose weights
  lie in the class `g` of `ℂ / 2ℤ`.

## Main statements

* `QuantumGroup.UnrolledSl2.isWeightModule_trivial`, `isWeightModule_tensor`,
  `isWeightModule_dual`: closure under the unit, tensor products and duals.
-/

open CategoryTheory

namespace QuantumGroup

namespace UnrolledSl2

/-- The finite-dimensional weight modules of the unrolled quantum group `U_q^H sl(2)` at
`q = exp (π i / r)` on which `E ^ r` and `F ^ r` vanish, as a property of finite-dimensional
representations `M = (V, ρ)` of the algebra `UnrolledSl2 ℂ (rootQ r)`:

* `V` is the sum of the eigenspaces of `H` (the weight spaces; eigenspaces for different
  eigenvalues being independent, the sum is direct);
* `K` acts as `q ^ H`: on a vector of weight `μ` it acts as the scalar `q ^ μ = exp (π i μ / r)`;
* `E ^ r` and `F ^ r` act as zero.

These are the finite-dimensional weight modules over the quotient of `U_q^H sl(2)` by the
relations `E ^ r = F ^ r = 0`. For `r = 0` the last condition makes the space zero.

See more: costantino-geer-patureau-surgery-non-semisimple p.38
See more: bcgp-non-semisimple-tqft p.6
Convention: the sources' algebra is the quotient of `UnrolledSl2` by `E ^ r = F ^ r = 0`, whose modules are those on which `E ^ r` and `F ^ r` act as zero. Outside the sources' range `r ≥ 2`: for `r = 0` only the zero module is left; for `r = 1`, `q = -1`, `E F = F E` in the algebra, and `E`, `F` act by zero. -/
def isWeightModule (r : ℕ) : ObjectProperty (Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r))) := fun M =>
  (⨆ μ : ℂ, Module.End.eigenspace (M.ρ H) μ = ⊤) ∧
    (∀ (μ : ℂ) (v : M.V), M.ρ H v = μ • v → M.ρ K v = CGP.qPow r μ • v) ∧
    M.ρ E ^ r = 0 ∧ M.ρ F ^ r = 0

section Closure

open Hopf

variable {r : ℕ}

/-- The trivial module is a weight module, for `r ≠ 0`. -/
theorem isWeightModule_trivial (r : ℕ) [NeZero r] :
    isWeightModule r (Hopf.FDRep.trivial ℂ (UnrolledSl2 ℂ (rootQ r))) :=
  ⟨iSup_eigenspace_trivialRep, trivialRep_K_apply,
    by rw [trivialRep_E, zero_pow (NeZero.ne r)], by rw [trivialRep_F, zero_pow (NeZero.ne r)]⟩

/-- The tensor product of two weight modules is a weight module. -/
theorem isWeightModule_tensor {M N : Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r))}
    (hM : isWeightModule r M) (hN : isWeightModule r N) :
    isWeightModule r (Hopf.FDRep.tensor M N) := by
  obtain ⟨ι, _, b, wt, hb, hbK⟩ := exists_weightBasis M.ρ hM.1 hM.2.1
  obtain ⟨κ, _, c, wt', hc, hcK⟩ := exists_weightBasis N.ρ hN.1 hN.2.1
  exact ⟨iSup_eigenspace_tensorRep M.ρ N.ρ b c wt wt' hb hc,
    tensorRep_K_apply M.ρ N.ρ b c wt wt' hb hc hbK hcK,
    tensorRep_E_pow M.ρ N.ρ hM.2.2.1 hN.2.2.1, tensorRep_F_pow M.ρ N.ρ hM.2.2.2 hN.2.2.2⟩

/-- The dual of a weight module is a weight module. -/
theorem isWeightModule_dual {M : Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r))}
    (hM : isWeightModule r M) : isWeightModule r (Hopf.FDRep.dual M) := by
  classical
  obtain ⟨ι, _, b, wt, hb, hbK⟩ := exists_weightBasis M.ρ hM.1 hM.2.1
  exact ⟨Module.End.iSup_eigenspace_eq_top_of_basis _ b.dualBasis (fun i => -wt i)
      (dualRep_H_dualBasis M.ρ b wt hb),
    Module.End.apply_eq_smul_of_basis _ _ b.dualBasis (fun i => -wt i) (CGP.qPow r)
      (dualRep_H_dualBasis M.ρ b wt hb) (dualRep_K_dualBasis M.ρ b wt hbK),
    dualRep_E_pow M.ρ hM.2.2.1, dualRep_F_pow M.ρ hM.2.2.2⟩

end Closure

/-- The weight modules contain the unit object of the category of all finite-dimensional
representations, the trivial module, when `r ≠ 0`, and the tensor product of any two of them. -/
instance isWeightModule_isMonoidal (r : ℕ) [NeZero r] : (isWeightModule r).IsMonoidal where
  prop_unit := isWeightModule_trivial r
  prop_tensor _ _ h₁ h₂ := isWeightModule_tensor h₁ h₂

noncomputable section

variable (r : ℕ)

/-- The structures of the tensor category of weight modules: the full subcategory of
`Hopf.FDRep` on the objects with `isWeightModule r`, its category structure, the sums and the
scalar multiples of its morphisms and, for `r ≠ 0`, its tensor structure, with the tensor product,
the unit object and the structure isomorphisms of `Hopf.FDRep`. -/
@[reducible] def WeightModuleB.bundle :
    (C : Type 1) × (_ : Category.{0} C) × (_ : Preadditive C) × (_ : Linear ℂ C) ×
      (NeZero r → MonoidalCategory C) :=
  ⟨(isWeightModule r).FullSubcategory, ObjectProperty.FullSubcategory.category _,
    Preadditive.fullSubcategory _, Linear.fullSubcategory _,
    fun _ => ObjectProperty.fullMonoidalSubcategory (isWeightModule r)⟩

set_option backward.inferInstanceAs.wrap false in
/-- The tensor category of finite-dimensional weight modules of the unrolled quantum group at
`q = exp (π i / r)` on which `E ^ r` and `F ^ r` vanish: the full subcategory of the category
`Hopf.FDRep` of finite-dimensional representations on the objects with `isWeightModule r`, with
the structures that it inherits from `Hopf.FDRep`. An object `X` carries the representation
`X.obj`; a morphism is a linear map commuting with the action of every element of the algebra;
morphisms are added and multiplied by complex numbers as linear maps. For `r ≠ 0` the tensor
product `X ⊗ Y` is the tensor product of the vector spaces, on which the algebra acts through
the coproduct, the unit object is `ℂ`, on which it acts through the counit, and the associator
and the unitors are those of vector spaces.

See more: costantino-geer-patureau-surgery-non-semisimple p.38
See more: bcgp-non-semisimple-tqft p.6
Convention: morphisms, their sums and scalar multiples, tensor products and the unit are those of `Hopf.FDRep` on the full subcategory. Outside the sources' range `r ≥ 2`: for `r = 0` the only object is the zero module, with no tensor structure; for `r = 1`, `q = -1` and `E`, `F` act by zero on every object. -/
@[reducible] def WeightModuleB : Type 1 :=
  (WeightModuleB.bundle r).1
deriving Preadditive, Linear ℂ, ∀ [NeZero r], MonoidalCategory _

end

/-- The weight modules that are homogeneous of degree `g`, a class of `ℂ / 2ℤ`: every weight
(every eigenvalue of `H`) lies in the class `g`. The zero module has every degree.

See more: bcgp-non-semisimple-tqft p.6 -/
def WeightModuleB.hasDegree (r : ℕ) (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ObjectProperty (WeightModuleB r) := fun X =>
  ∀ μ : ℂ, Module.End.HasEigenvalue (X.obj.ρ H) μ → (QuotientAddGroup.mk μ : ℂ ⧸ _) = g

/-- The conditions defining weight modules, spelled out. -/
theorem isWeightModule_iff {r : ℕ} (M : Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r))) :
    isWeightModule r M ↔
      (⨆ μ : ℂ, Module.End.eigenspace (M.ρ H) μ = ⊤) ∧
        (∀ (μ : ℂ) (v : M.V), M.ρ H v = μ • v → M.ρ K v = CGP.qPow r μ • v) ∧
        M.ρ E ^ r = 0 ∧ M.ρ F ^ r = 0 :=
  Iff.rfl

namespace WeightModuleB

variable {r : ℕ} (X : WeightModuleB r)

/-- A weight module is the sum of its weight spaces. -/
theorem iSup_eigenspace : ⨆ μ : ℂ, Module.End.eigenspace (X.obj.ρ H) μ = ⊤ :=
  X.property.1

/-- On a vector of weight `μ` the generator `K` acts as `q ^ μ`. -/
theorem K_apply {μ : ℂ} {v : X.obj.V} (h : X.obj.ρ H v = μ • v) :
    X.obj.ρ K v = CGP.qPow r μ • v :=
  X.property.2.1 μ v h

/-- On a vector of weight `μ` the generator `K⁻¹` acts as `q ^ (-μ)`. -/
theorem Kinv_apply {μ : ℂ} {v : X.obj.V} (h : X.obj.ρ H v = μ • v) :
    X.obj.ρ Kinv v = CGP.qPow r (-μ) • v := by
  have h1 : X.obj.ρ Kinv (X.obj.ρ K v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, Kinv_mul_K, map_one, Module.End.one_apply]
  rw [X.K_apply h, map_smul] at h1
  calc X.obj.ρ Kinv v = CGP.qPow r (-μ) • (CGP.qPow r μ • X.obj.ρ Kinv v) := by
        rw [smul_smul, CGP.qPow_neg_mul_qPow, one_smul]
    _ = CGP.qPow r (-μ) • v := by rw [h1]

/-- `E ^ r` acts as zero on a weight module. -/
theorem E_pow : X.obj.ρ E ^ r = 0 :=
  X.property.2.2.1

/-- `F ^ r` acts as zero on a weight module. -/
theorem F_pow : X.obj.ρ F ^ r = 0 :=
  X.property.2.2.2

end WeightModuleB

end UnrolledSl2

end QuantumGroup
