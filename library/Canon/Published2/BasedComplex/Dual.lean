import Canon.Algebra.Homology.BasedChainComplex
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.LinearAlgebra.StdBasis

/-!
# The dual of a based chain complex

Let `R` be a ring with an involution, for instance the group ring of a group with `g ↦ g⁻¹`.  The
linear maps from a right module `M` to `R` form a left module, and through the involution a right
module again.  In this way the dual of a complex of right modules is a complex of right modules.

## Main definitions

* `Published2.BasedComplex.dualComplex m C`: the dual of a complex, in the degrees `m - j`.
* `Published2.BasedComplex.dual m C`: the dual of a based complex, with the dual bases.
-/

universe u

open CategoryTheory MulOpposite

namespace Published2.BasedComplex

variable {R : Type u} [Ring R] [StarRing R]

/-- The dual of a complex `C` of right modules over a ring with involution.  Its term of degree `j`
is the right module of the linear maps `φ : C_{m-j} → R`, with `(φ r) x = star r * φ x`, and its
differential sends `φ` to `φ ∘ ∂`. -/
noncomputable def dualComplex (m : ℤ) (C : ChainComplex (ModuleCat.{u} Rᵐᵒᵖ) ℤ) :
    ChainComplex (ModuleCat.{u} Rᵐᵒᵖ) ℤ where
  X j := (ModuleCat.restrictScalars (starRingEquiv (R := R)).symm.toRingHom).obj
    (ModuleCat.of R (C.X (m - j) →ₗ[Rᵐᵒᵖ] R))
  d i j := (ModuleCat.restrictScalars (starRingEquiv (R := R)).symm.toRingHom).map <|
    ModuleCat.ofHom
      { toFun := fun φ => φ.comp (C.d (m - j) (m - i)).hom
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  shape i j h := ModuleCat.hom_ext <| LinearMap.ext fun (φ : C.X (m - i) →ₗ[Rᵐᵒᵖ] R) =>
    LinearMap.ext fun x => by
      change φ ((C.d (m - j) (m - i)).hom x) = 0
      rw [C.shape _ _ fun h' => h (by simp only [ComplexShape.down_Rel] at h' ⊢; omega)]
      exact map_zero φ
  d_comp_d' i j k _ _ := ModuleCat.hom_ext <| LinearMap.ext fun (φ : C.X (m - i) →ₗ[Rᵐᵒᵖ] R) =>
    LinearMap.ext fun x => by
      change φ ((C.d (m - j) (m - i)).hom ((C.d (m - k) (m - j)).hom x)) = 0
      rw [← ModuleCat.comp_apply, C.d_comp_d]
      exact map_zero φ

/-- **The dual of a based chain complex** `C` over a ring with involution, placed in the
complementary degrees: its term of degree `j` consists of the linear maps `C_{m-j} → R`, its
differential is the transpose of that of `C`, and its bases are the dual bases.  So the matrices of
its differentials are the conjugate transposes of those of `C`.

See more: fnop-foundations-four-manifolds p.121
Convention: all modules are right modules, also those of the dual, where the scalars act through the involution; no signs are inserted. -/
noncomputable def dual (m : ℤ) (C : BasedChainComplex R) : BasedChainComplex R where
  complex := dualComplex m C.complex
  rank j := C.rank (m - j)
  finite_support := C.finite_support.preimage sub_right_injective.injOn
  basis j := Module.Basis.ofEquivFun
    { toFun := fun (φ : C.complex.X (m - j) →ₗ[Rᵐᵒᵖ] R) i => op (star (φ (C.basis (m - j) i)))
      map_add' := fun _ _ => funext fun _ => congrArg op (star_add _ _)
      map_smul' := fun r (φ : C.complex.X (m - j) →ₗ[Rᵐᵒᵖ] R) => funext fun i => congrArg op <| by
        change star (star (unop r) * φ _) = star (φ _) * unop r
        rw [star_mul, star_star]
      invFun := fun a => (C.basis (m - j)).constr ℕ fun i => star (unop (a i))
      left_inv := fun φ => (C.basis (m - j)).ext fun i => by simp
      right_inv := fun a => funext fun i => by simp }

end Published2.BasedComplex
