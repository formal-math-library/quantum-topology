import Canon.Topology.Algebra.HuberRing
import Mathlib.Algebra.Order.Archimedean.Real.Basic

universe u

namespace Subring

variable {A : Type u} [CommRing A]

/-- The norm on a (complete Tate) ring `A` attached to a subring `A₀` (a ring of definition)
and a unit `g` (a topologically nilpotent unit lying in `A₀`):
`tateNorm A₀ g a = inf {2ⁿ | n ∈ ℤ, gⁿ a ∈ A₀}`, the infimum taken in `ℝ` (so the value is `0`
when no `n` qualifies, which cannot happen when `A₀` is open and `g` topologically nilpotent).
Under the source's hypotheses `tateNorm A₀ g g = 1/2`, `tateNorm A₀ g g⁻¹ = 2`, it is a norm
making `A` a Banach ring, and its closed unit ball is `A₀`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §2.2, unnumbered (remark
following Proposition 2.2.6).
Catalogue: nt-con-norm-on-a-complete-tate-ring. -/
noncomputable def tateNorm (A₀ : Subring A) (g : Aˣ) (a : A) : ℝ :=
  sInf ((fun n : ℤ => (2 : ℝ) ^ n) '' {n : ℤ | ((g ^ n : Aˣ) : A) * a ∈ A₀})

end Subring
