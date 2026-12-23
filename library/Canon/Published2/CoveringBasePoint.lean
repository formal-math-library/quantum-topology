/-
The cellular chain complex of the maximal abelian covering and the change of the base point.
-/
import Canon.AlgebraicTopology.CellularBasis
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Change of the base point in the chain complex of the maximal abelian covering

The group of covering transformations of the maximal abelian covering `E` of a connected CW complex
`X` is the abelianised fundamental group.  As an abstract group it needs no base point, but the
description of its elements by loops does: a base point `x` identifies it with the abelianisation
of `π₁(X, x)`, and the cellular chain complex of `E` becomes a complex of modules over the group
ring of that abelianisation.  A path from `x` to another point `y` gives the same complex over the
group ring of the abelianisation of `π₁(X, y)`.

## Main definitions

* `Published2.CoveringBasePoint.chainComplex hp γ`: the cellular chain complex of `E`, moved from
  the base point `x` to the base point `y` along the path `γ`.
* `Published2.CoveringBasePoint.basis f hp o γ n`: its basis of lifted cells.
-/

open CategoryTheory Topology Topology.CWComplex

universe u

namespace Published2.CoveringBasePoint

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] {p : E → X} {x y : X}
  [MulAction (Abelianization (FundamentalGroup X x)) E]

/-- The **change of the base point** in the cellular chain complex of a covering `p : E → X` whose
group of covering transformations is the abelianisation of `π₁(X, x)`, as for the maximal abelian
covering.  The complex `C_*(E)` is one of modules over the group ring of this abelianisation.  For a
path `γ` from `x` to `y` the result is the same complex of abelian groups, over the group ring of
the abelianisation of `π₁(X, y)`: the class of a loop `L` at `y` acts as the class of the loop at
`x` that follows `γ`, then `L`, then `γ` backwards.

See more: turaev-surgery-formula-torsions-sw p.15
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.116.
See more: Nicolaescu, Notes on the Reidemeister Torsion, §2.1; Löh, Group Cohomology & Bounded
Cohomology
Convention: the covering is any one with this group; its transformations form an abelian group, so left and right modules agree. -/
noncomputable def chainComplex
    (hp : IsQuotientCoveringMap p (Abelianization (FundamentalGroup X x))) (γ : Path x y) :
    ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X y)))) ℕ :=
  ((ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom ℤ
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).abelianizationCongr.symm.toMonoidHom)
      ).mapHomologicalComplex _).obj (coveringCellularChainComplex hp)

/-- The **cellular basis at the new base point**.  Choose a cell of the covering space above every
cell of `X` (the fundamental family `f`) and an orientation of it (the sign `o n i`).  The chosen
cells form a basis of the cellular chains over the group ring at `x`; the same chains, in the same
order, form a basis over the group ring at `y`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.113.
See more: Nicolaescu, Notes on the Reidemeister Torsion; Mnev, Lecture notes on torsions,
arXiv:1406.3705; Seong, A Torres formula for twisted Reidemeister torsion, arXiv:2412.00080
See more: turaev-surgery-formula-torsions-sw p.15
Convention: the sign `1` is the orientation of the characteristic map, `-1` the opposite one. -/
noncomputable def basis (f : FundamentalFamily p)
    (hp : IsQuotientCoveringMap p (Abelianization (FundamentalGroup X x)))
    (o : ∀ n, cell (Set.univ : Set X) n → ℤˣ) (γ : Path x y) (n : ℕ) :
    Module.Basis (cell (Set.univ : Set X) n)
      (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X y))) ((chainComplex hp γ).X n) :=
  letI : Module (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X y)))
    ((coveringCellularChainComplex hp).X n) := ((chainComplex hp γ).X n).isModule
  (f.cellularBasis hp o n).mapCoeffs (MonoidAlgebra.mapDomainRingEquiv ℤ
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).abelianizationCongr) fun c v =>
      congrArg (fun r : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) => r • v)
        ((MonoidAlgebra.mapDomainRingEquiv ℤ _).symm_apply_apply c)

end Published2.CoveringBasePoint
