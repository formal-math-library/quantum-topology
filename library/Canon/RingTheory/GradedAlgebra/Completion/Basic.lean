import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Pi

/-!
# Graded completion

Let `𝒜 : ℕ → Submodule R A` be a family of submodules of an `R`-module `A`, thought of as the
homogeneous parts of a graded module `⨁ n, 𝒜 n`. Its graded completion is the direct product
`∏ n, 𝒜 n`: an element is a family `(a n)` with `a n ∈ 𝒜 n`, a formal sum with one homogeneous
term in each degree, of which infinitely many may be nonzero.

## Main definitions

* `GradedAlgebra.Completion 𝒜`: the graded completion, with its module structure.
* `GradedAlgebra.Completion.proj n`: the component of degree `n`, a linear map to `A`.

The product of the completion of a graded algebra is in
`Canon.RingTheory.GradedAlgebra.Completion`.
-/

namespace GradedAlgebra

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- The graded completion `Â = ∏_{n ≥ 0} A_n` of a graded module with homogeneous parts
`𝒜 n ⊆ A`: the families `(a n)` with `a n ∈ 𝒜 n` for every `n : ℕ`, with no condition on how
many of the `a n` vanish. It is a module under the operations in each degree, and it is not
given a grading.

Convention: the type of the elements of the direct product; its vector space structure, addition and scalar multiplication degree by degree, is given by the instances declared on this name right after it, as is usual in Lean, where a vector space is a type together with instances.

See more: cdm-vassiliev-book p.478
See more: cdm-vassiliev-book p.230
See more: cdm-vassiliev-book p.484 -/
def Completion (𝒜 : ℕ → Submodule R A) : Type _ := (n : ℕ) → 𝒜 n

namespace Completion

variable {𝒜 : ℕ → Submodule R A}

instance instAddCommMonoid : AddCommMonoid (Completion 𝒜) :=
  inferInstanceAs (AddCommMonoid ((n : ℕ) → _))

instance instModule : Module R (Completion 𝒜) :=
  inferInstanceAs (Module R ((n : ℕ) → _))

instance instAddCommGroup {R' A' : Type*} [CommRing R'] [AddCommGroup A'] [Module R' A']
    {𝒜' : ℕ → Submodule R' A'} : AddCommGroup (Completion 𝒜') :=
  inferInstanceAs (AddCommGroup ((n : ℕ) → _))

@[simp] theorem add_apply (a b : Completion 𝒜) (n : ℕ) : (a + b) n = a n + b n := rfl

@[simp] theorem smul_apply (r : R) (a : Completion 𝒜) (n : ℕ) : (r • a) n = r • a n := rfl

/-- The component of degree `n` of an element of the graded completion, as an element of `A`:
a linear map. -/
def proj (n : ℕ) : Completion 𝒜 →ₗ[R] A where
  toFun a := (a n : A)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem proj_apply (n : ℕ) (a : Completion 𝒜) : proj n a = (a n : A) := rfl

end Completion

end GradedAlgebra
