/-
The inner product on the bimodule of an amplified endomorphism.
-/
import Canon.Published2.Sector.Bimodule
import Canon.Subfactor.InnerProductBimodule
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The inner product on the bimodule of an amplified endomorphism

Let `A` be a complex algebra with an involution, and `ρ` an amplified endomorphism of `A` with
`ρ(a⋆) = ρ(a)⋆`. The bimodule of `ρ` consists of columns over `A`, and the standard inner product of
columns has values in `A`. With it the bimodule is a Hilbert bimodule.

## Main definition

* `Published2.AmplifiedEnd.innerProduct`: the inner product on the bimodule of `ρ`.
-/

open Matrix TensorProduct MulOpposite

universe u

namespace Published2.AmplifiedEnd

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]

private theorem isBimodPairing (ρ : AmplifiedEnd ℂ A) (hρ : ∀ a, ρ (star a) = (ρ a)ᴴ) :
    Subfactor.IsBimodPairing (ModuleCat.of (A ⊗[ℂ] Aᵐᵒᵖ) ρ.columns)
      fun x y => star x.1 ⬝ᵥ y.1 := by
  refine ⟨fun x y z => dotProduct_add _ _ _, fun (x y : ρ.columns) a => ?_,
    fun (x y : ρ.columns) => ?_, fun a (x y : ρ.columns) => ?_,
    ρ.index, inferInstance, ρ.oneColumn, fun (x : ρ.columns) => ?_⟩
  · show star x.1 ⬝ᵥ ((1 : A) ⊗ₜ[ℂ] op a • y : ρ.columns).1 = star x.1 ⬝ᵥ y.1 * a
    rw [coe_smul_columns, mulVec_smul, y.2]
    exact dotProduct_smul (op a) (star x.1) y.1
  · exact (star_dotProduct _ _).symm
  · show star (a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ) • x : ρ.columns).1 ⬝ᵥ y.1 =
      star x.1 ⬝ᵥ (star a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ) • y : ρ.columns).1
    rw [coe_smul_columns, coe_smul_columns, one_smul, one_smul, star_mulVec, ← hρ,
      dotProduct_mulVec]
  · refine (Finset.sum_congr rfl fun j _ => ?_).trans (ρ.sum_oneColumn x)
    exact congrArg (fun c : A => ((1 : A) ⊗ₜ[ℂ] op c) • ρ.oneColumn j)
      (ρ.star_oneColumn_dotProduct (by rw [← hρ, star_one]) x j)

/-- The **inner product on the bimodule of an amplified endomorphism** `ρ` with `ρ(a⋆) = ρ(a)⋆`:
the inner product of the columns `x` and `y` is `∑ xⱼ⋆ yⱼ`, an element of `A`.

See more: standard textbooks -/
def innerProduct (ρ : AmplifiedEnd ℂ A) (hρ : ∀ a, ρ (star a) = (ρ a)ᴴ) :
    Subfactor.BimodPairing ρ.bimodule.toModuleCat :=
  ⟨fun x y : ρ.columns => star x.1 ⬝ᵥ y.1, isBimodPairing ρ hρ⟩

end Published2.AmplifiedEnd
