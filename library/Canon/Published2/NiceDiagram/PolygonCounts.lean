/-
The count function of a Heegaard diagram: the number of holomorphic discs with a given domain.
-/
import Canon.FloerAnalysis.Domain

/-!
# The count function of a Heegaard diagram

The differential of the hat complex of a pointed Heegaard diagram counts holomorphic discs of Maslov
index one.  The discs are sorted by their domains, and the count function gives the number of discs
with a given domain.  It is the only part of the complex that is not combinatorial.  In a nice
diagram it is known: an empty embedded bigon or square has the count one, and every other domain
that avoids the basepoints has the count zero.

## Main definition

* `Published2.NiceDiagram.countFunction a b J x y f`: the number, modulo two, of holomorphic discs
  with the domain `f`.
-/

open HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

namespace Published2.NiceDiagram

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}

/-- The **count function** `c(f)` of a domain `f` of Maslov index one from `x` to `y`: the number of
points of `M(f) / ℝ`, counted modulo two.  Here `M(f)` is the moduli space of the holomorphic discs
from `x` to `y` with the domain `f`, on which the real numbers act by translations.

See more: sarkar-wang-algorithm-heegaard-floer p.4 ; sarkar-wang-algorithm-heegaard-floer p.5
Convention: the discs lie in the symmetric product of the surface, with a path `J` of almost complex structures. As in the source, they are counted by domain: classes may share one. An infinite number counts as zero; for a domain of another index the same formula is taken. -/
noncomputable def countFunction (a b : Fin d → Set S) (J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y : SymmetricProductSpace S d) (f : S → ℤ) : ZMod 2 :=
  ((⋃ (φ : WhitneyClass (torus a) (torus b) x y) (_ : IsDomain a b φ f),
    unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ).ncard : ZMod 2)

end Published2.NiceDiagram
