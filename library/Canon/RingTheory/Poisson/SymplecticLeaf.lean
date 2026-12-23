/-
Symplectic leaves of the points of an affine Poisson variety.
-/
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Logic.Relation

/-!
# Symplectic leaves of an affine complex Poisson variety

The complex points of a Poisson algebra `(A, {·, ·})` over `ℂ` are its characters `χ : A →ₐ[ℂ] ℂ`.
An element `h` moves them along its Hamiltonian flow, `d/ds (γ s g) = γ s {h, g}` for all `g`, and
the symplectic leaf of a point consists of what finitely many such flows reach from it.

## Main definition

* `PoissonAlgebra.symplecticLeaf P χ`: the symplectic leaf through the point `χ`.
-/

noncomputable section

open Set

namespace PoissonAlgebra

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The **symplectic leaf** through a complex point `χ` of the Poisson algebra `P`.  For `A`
finitely generated, cut the variety into strata, each the smooth locus of what those before it
leave: the leaf of `χ` consists of the points joined to `χ` in its stratum by finitely many
Hamiltonian flows of regular functions on the stratum
(`PoissonAlgebra.mem_symplecticLeaf_iff_joined_in_stratum`).

By definition it consists of the points joined to `χ` by finitely many pieces of Hamiltonian flows
on the whole variety, a piece being a path `γ` of points on the interval between `0` and a real `t`
with `d/ds (γ s g) = γ s {h, g}` for every `g`, for one element `h` of `A`.

See more: standard textbooks
Convention: flows of functions on the whole variety in real time, which with complex multiples of `h` covers complex times; they preserve the source's strata of repeated singular loci, on whose smooth parts they have all Hamiltonian directions, so no stratification is recorded; any commutative `ℂ`-algebra. -/
def symplecticLeaf (P : PoissonAlgebra ℂ A) (χ : A →ₐ[ℂ] ℂ) : Set (A →ₐ[ℂ] ℂ) :=
  {χ' | Relation.EqvGen (fun x y : A →ₐ[ℂ] ℂ => ∃ (h : A) (γ : ℝ → A →ₐ[ℂ] ℂ) (t : ℝ),
    γ 0 = x ∧ γ t = y ∧ ∀ g : A, ∀ s ∈ uIcc 0 t,
      HasDerivWithinAt (fun r => γ r g) (γ s (P.bracket h g)) (uIcc 0 t) s) χ χ'}

end PoissonAlgebra

end
