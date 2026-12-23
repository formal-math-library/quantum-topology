import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Perm.Sign

/-!
# Alternation of cochains

A real cochain of degree `k` of a set, or a homogeneous one of a discrete group, is a function of
`k + 1` variables. It is alternating when every permutation of the variables multiplies its values
by the sign of the permutation. The alternation operator projects all cochains onto the alternating
ones.

## Main definitions

* `Published2.Alternation.alternation`: the alternation operator.
-/

namespace Published2.Alternation

variable {X V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}

/-- The **alternation operator** on the functions of `k + 1` variables in a set `X` with values in a
real vector space `V`: it sends `f` to the function whose value at `(x 0, …, x k)` is the mean, over
all permutations `σ` of the indices, of `sign σ • f (x (σ 0), …, x (σ k))`.

See more: standard textbooks -/
noncomputable def alternation : ((Fin (k + 1) → X) → V) →ₗ[ℝ] (Fin (k + 1) → X) → V where
  toFun f x := ((k + 1).factorial : ℝ)⁻¹ •
    ∑ σ : Equiv.Perm (Fin (k + 1)), Equiv.Perm.sign σ • f (x ∘ σ)
  map_add' f g := by
    ext x
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext x
    simp only [Pi.smul_apply, RingHom.id_apply, smul_comm _ c, ← Finset.smul_sum]

end Published2.Alternation
