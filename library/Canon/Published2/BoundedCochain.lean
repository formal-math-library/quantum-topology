/-
Bounded singular cochains of a pair of spaces.
-/
import Canon.AlgebraicTopology.RelativeCohomology
import Mathlib.Data.Real.Basic

/-!
# Bounded cochains

The singular cochains with real values that take only a bounded set of values form a subcomplex of
the singular cochains, whose cohomology is the bounded cohomology of the space.  They are dual to
the singular chains with the `ℓ¹`-norm, and so they detect the simplicial volume.

## Main definition

* `Published2.BoundedCochain.cochains X S n`: the bounded `n`-cochains of the pair `(X, S)`.
-/

namespace Published2.BoundedCochain

open AlgebraicTopology

/-- The **bounded cochains** of the pair `(X, S)`: the singular `n`-cochains `φ` of `X` with real
values that vanish on every singular simplex lying in `S` and for which the numbers `|φ σ|`, for all
singular `n`-simplices `σ` of `X`, have a common bound.

See more: standard notion (M. Gromov, Volume and bounded cohomology; R. Frigerio, Bounded Cohomology of Discrete Groups, Chapter 5)
Convention: the bounded cochains of the space `X` itself are those for the empty subset `S`. -/
def cochains (X : Type*) [TopologicalSpace X] (S : Set X) (n : ℕ) :
    Submodule ℝ (singularCochain X ℝ n) where
  carrier := {φ | φ ∈ relativeCochains ℝ X ℝ S n ∧ ∃ c, ∀ σ, |φ σ| ≤ c}
  zero_mem' := ⟨zero_mem _, 0, fun _ => abs_zero.le⟩
  add_mem' := fun ⟨hφ, a, ha⟩ ⟨hψ, b, hb⟩ => ⟨add_mem hφ hψ, a + b, fun σ =>
    (abs_add_le _ _).trans (add_le_add (ha σ) (hb σ))⟩
  smul_mem' := fun r _ ⟨hφ, a, ha⟩ => ⟨Submodule.smul_mem _ r hφ, |r| * a, fun σ =>
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (ha σ) (abs_nonneg r))⟩

end Published2.BoundedCochain
