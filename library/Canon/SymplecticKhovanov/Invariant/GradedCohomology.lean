/-
The symplectic Khovanov cohomology of a braid over a ring, as a graded module.
-/
import Canon.SymplecticKhovanov.Invariant
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Symplectic Khovanov cohomology as a graded module

Over a ring the rigid strips between the two Lagrangian submanifolds count with signs, which a
coherent system of orientations gives.  Both submanifolds are products of two-spheres, so there are
such systems, and any two differ by signs of the generators and give isomorphic groups.

## Main definitions

* `SymplecticKhovanov.InvariantData.IsCohomologyOver D R V`: the graded module `V` is the
  cohomology over `R`.
-/

open HeegaardFloer (CoherentOrientation)

namespace SymplecticKhovanov

/-- The graded module `V` is the *symplectic Khovanov cohomology* of the braid over the ring `R`:
for some coherent system of orientations, `V k` is isomorphic to the cohomology of the Floer cochain
complex `C` in degree `k + n + w`, for every `k`, where `n` is the number of strands and `w` the
exponent sum.  Every coherent system of orientations decides this, so that of the spin structures
does: `Supplements.isCohomologyOver_iff`.  The generators of degree `i` span the complex in degree
`i`, and its differential counts rigid strips with their signs.

See more: abouzaid-smith-khovanov-homology-floer p.3 ; seidel-smith-link-invariant-symplectic p.4
Convention: a relation up to isomorphism, for given data; it asks for one coherent system of orientations, any one, where the source takes that of the spin structures; that all systems and all data give isomorphic modules is a theorem and not used. -/
def InvariantData.IsCohomologyOver {n : ℕ} {β : Braid.BraidGroup n} (D : InvariantData n β)
    (R : Type) [CommRing R] (V : ℤ → ModuleCat.{0} R) : Prop :=
  ∃ (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet)
    (C : CochainComplex (ModuleCat.{0} R) ℤ)
    (e : ∀ i, C.X i ≃ₗ[R] Finsupp.supported R R {x | D.floer.HasDegree x i}),
    (∀ i c, (e (i + 1) (C.d i (i + 1) c) : D.floer.Generator →₀ R) =
      D.floer.differentialOver R o (e i c)) ∧
    ∀ k, Nonempty (C.homology (floerDegree β k) ≅ V k)

end SymplecticKhovanov
