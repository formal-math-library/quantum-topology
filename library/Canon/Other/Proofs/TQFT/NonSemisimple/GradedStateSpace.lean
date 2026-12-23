import Canon.Other.Proofs.TQFT.NonSemisimple.GradingSphere
import Canon.Other.Proofs.TQFT.NonSemisimple.StateSpace
import Mathlib.Algebra.DirectSum.Module

/-!
# The graded state spaces

The graded state space of a decorated surface collects the state spaces of its unions with the
grading spheres; a cobordism acts on each part through its union with a cylinder of the sphere.
The multidegree refines the degree: its entries, one for each component, add up to the degree.

## Main definitions

* `Canon.gradedStateSpace P S`: the space `⊕ m, V(S ⊔ Ŝ₋ₘ)`.
* `Canon.IsGradedStateSpaceMap P M F`: `F` is the map of graded spaces induced by `M`.
* `Canon.gradedMultidegreePart P S k`: the part of multidegree `k`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {r : ℕ} [r.AtLeastTwo] (P : StatePairing r)

/-- The graded space of `S`: its part of degree `m` is the state space of the disjoint union of
`S` and the sphere of degree `-m`.

-/
abbrev gradedStateSpace (S : DecoratedSurface r) : Type 1 :=
  DirectSum ℤ fun m ↦
    decoratedStateSpace P (S.disjointUnion (DecoratedSurface.gradingSphere r (-m)))

/-- `F` is the degree-zero map induced by `M`: on the part of degree `m` it is the map of state
spaces of the disjoint union of `M` and an identity cylinder of the sphere of degree `-m`.

-/
def IsGradedStateSpaceMap {S T : DecoratedSurface r} (M : DecoratedCobordism S T)
    (F : gradedStateSpace P S →ₗ[ℂ] gradedStateSpace P T) : Prop :=
  ∀ m : ℤ, ∃ (I : DecoratedCobordism (DecoratedSurface.gradingSphere r (-m))
      (DecoratedSurface.gradingSphere r (-m)))
    (K : DecoratedCobordism (S.disjointUnion (DecoratedSurface.gradingSphere r (-m)))
      (T.disjointUnion (DecoratedSurface.gradingSphere r (-m))))
    (f : decoratedStateSpace P (S.disjointUnion (DecoratedSurface.gradingSphere r (-m))) →ₗ[ℂ]
      decoratedStateSpace P (T.disjointUnion (DecoratedSurface.gradingSphere r (-m)))),
    I.IsIdentity ∧
      DecoratedCobordism.IsDisjointUnion M I K ∧ IsStateSpaceMap P K f ∧
      ∀ x, F (DirectSum.lof ℂ ℤ _ m x) = DirectSum.lof ℂ ℤ _ m (f x)

/-- The part of multidegree `k` of the graded space: the vectors of multidegree `(k, -|k|)` in its
part of degree `|k| = ∑ kᵢ`.

-/
def gradedMultidegreePart (S : DecoratedSurface r) (k : Fin S.numComponents → ℤ) :
    Submodule ℂ (gradedStateSpace P S) :=
  Submodule.map (DirectSum.lof ℂ ℤ _ (∑ i, k i))
    (multidegreePart P (S.disjointUnion _) (Fin.append k fun _ ↦ -∑ i, k i))

end Canon

end
