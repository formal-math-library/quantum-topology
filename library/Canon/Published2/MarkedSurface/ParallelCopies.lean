import Canon.MarkedSurface.CurveDiagram
import Mathlib.Data.Finsupp.Defs

/-!
# Parallel copies of the curves of an integer lamination

An integer lamination `μ` of a marked surface is a finite collection of curves with multiplicities.
It is drawn by `μ C` parallel copies of every curve `C`.  The drawing is an irreducible diagram, and
its class in the skein algebra is the bangle of `μ`.

## Main definition

* `Published2.MarkedSurface.IsParallelCopies M μ K`: the subset `K` consists of `μ C` parallel
  copies of every curve `C` of `μ`.
-/

namespace Published2.MarkedSurface

open _root_.MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The subset `K` of `S` consists of **parallel copies** of the curves of the integer lamination
`μ` of the marked surface `(S, M)`: it is the union of `μ C` copies of every curve `C` of `μ`.
Every copy of `C` is the image of `C` under an isotopy of the surface which fixes the marked points,
and two different copies, of one curve or of two, meet at most in marked points.

See more: thurston-positive-basis-skein p.4
See more: thurston-positive-basis-skein p.5
Convention: `μ` is any collection of subsets with multiplicities, in the source an integer lamination; the copies of an arc have the same ends. -/
def IsParallelCopies (M : Set S) (μ : Set S →₀ ℕ) (K : Set S) : Prop :=
  ∃ P : (Σ C, Fin (μ C)) → Set S, (∀ x, AmbientIsotopic M x.1 (P x)) ∧
    (Pairwise fun x y => P x ∩ P y ⊆ M) ∧ K = ⋃ x, P x

end Published2.MarkedSurface
