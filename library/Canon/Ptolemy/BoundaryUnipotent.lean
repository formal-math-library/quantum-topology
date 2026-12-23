/-
Representations that are unipotent on a subspace.
-/
import Canon.FundamentalGroup.Peripheral
import Canon.Skein.Teichmuller.FockGoncharov.TotalPositivity
import Mathlib.Analysis.Complex.Basic

/-!
# Boundary-unipotent representations

A representation of a fundamental group in `SL(n, ℂ)` is unipotent on a subspace `A` if it maps
the subgroup of every path component of `A` into a conjugate of the group `N` of upper
unitriangular matrices. For a manifold with boundary and `A` its boundary these are the
boundary-unipotent representations.

## Main definitions

* `Ptolemy.unipotentSubgroup n`: the group `N`.
* `FundamentalGroup.IsUnipotentOn A ρ`: `ρ` maps the subgroups of `A` into conjugates of `N`.
-/

noncomputable section

open Matrix

namespace Ptolemy

/-- The group `N` of upper triangular matrices with `1`s on the diagonal in `SL(n, ℂ)`.

See more: gtz-complex-volume-sl p.12 -/
def unipotentSubgroup (n : ℕ) : Subgroup (SpecialLinearGroup (Fin n) ℂ) :=
  SpecialLinearGroup.unitriangularSubgroup (id : Fin n → Fin n) Function.injective_id

end Ptolemy

namespace FundamentalGroup

/-- The representation `ρ` of `π₁(X, x)` in `SL(n, ℂ)` is unipotent on the subset `A`: for every
point `a` of `A` and every path from `a` to `x`, it maps the image of `π₁(A, a)` in `π₁(X, x)`
into a conjugate `P N P⁻¹` of the group `N` of upper unitriangular matrices. With `A` the
boundary of a manifold this says that `ρ` is boundary-unipotent.

See more: gtz-complex-volume-sl p.17 ; gtz-complex-volume-sl p.4
Convention: each peripheral subgroup maps into, rather than onto, a conjugate of `N`, as on p.4; the definition is given for any subset of any space, where points of `A` not joined to `x` impose no condition. -/
def IsUnipotentOn {X : Type*} [TopologicalSpace X] (A : Set X) {x : X} {n : ℕ}
    (ρ : FundamentalGroup X x →* SpecialLinearGroup (Fin n) ℂ) : Prop :=
  ∀ (a : A) (γ : Path (a : X) x), ∃ P : SpecialLinearGroup (Fin n) ℂ,
    ∀ z ∈ peripheralSubgroupB A a γ, P⁻¹ * ρ z * P ∈ Ptolemy.unipotentSubgroup n

end FundamentalGroup

end
