/-
The regions of a Heegaard diagram, its 2-chains with their multiplicities and boundaries, and the
domains between two generators.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.Links3.HeegaardDiagram.PositiveChart

/-!
# Two-chains of a Heegaard diagram

Let `a` and `b` be the `α`-curves and the `β`-curves of a Heegaard diagram on an oriented surface.
They cut the surface into regions, and a 2-chain has an integer on every region.  Its boundary is a
1-chain on the curves.  The part of this boundary on the `α`-curves has in turn a boundary, a
combination of intersection points of the two families: a 2-chain is a domain from `x` to `y` when
this is `y - x`.

## Main definitions

* `Published3.HeegaardDiagram.intersectionPoints a b`: the points on curves of both families.
* `Published3.HeegaardDiagram.Region a b`, `Published3.HeegaardDiagram.TwoChain a b`: the regions
  and their formal combinations.
* `Published3.HeegaardDiagram.TwoChain.multiplicity φ p`: the local multiplicity `n_p(φ)`.
* `Published3.HeegaardDiagram.TwoChain.alphaBoundary o φ p`: the coefficient at `p` of the boundary
  of the part of `∂φ` on the `α`-curves.
* `Published3.HeegaardDiagram.domains o a b w x y`: the domains from `x` to `y` that avoid the
  basepoints `w`.
* `Published3.HeegaardDiagram.TwoChain.IsPeriodicDomain w φ`: the periodic domains.
-/

open Set FloerAnalysis
open scoped Manifold

noncomputable section

namespace Published3.HeegaardDiagram

variable {S : Type*} [TopologicalSpace S] {d k : ℕ}

/-- The *intersection points between the `α`-curves and the `β`-curves*: the points of the surface
that lie on a curve of each of the two families `a` and `b`.

See more: ozsvath-szabo-holomorphic-disks p.43 -/
def intersectionPoints (a b : Fin d → Set S) : Set S :=
  curveUnion a ∩ curveUnion b

/-- The type of the *regions* of a Heegaard diagram with the `α`-curves `a` and the `β`-curves `b`:
the connected components of the surface without all these curves.

See more: sarkar-wang-algorithm-heegaard-floer p.3 ; ozsvath-szabo-holomorphic-disks p.12 -/
abbrev Region (a b : Fin d → Set S) : Type _ :=
  ↥(regions a b)

/-- The *2-chains* of a Heegaard diagram: the formal sums of regions with integer coefficients.

See more: sarkar-wang-algorithm-heegaard-floer p.3 -/
abbrev TwoChain (a b : Fin d → Set S) : Type _ :=
  Region a b →₀ ℤ

variable {a b : Fin d → Set S}

open Classical in
/-- The *local multiplicity* `n_p(φ)` of the 2-chain `φ` at the point `p` off the curves: the
coefficient in `φ` of the region that contains `p`.

See more: sarkar-wang-algorithm-heegaard-floer p.3
Convention: a point of the curves, which lies in no region, has multiplicity zero. -/
def TwoChain.multiplicity (φ : TwoChain a b) (p : S) : ℤ :=
  if hp : p ∈ offCurves a b then φ ⟨connectedComponentIn (offCurves a b) p, mem_image_of_mem _ hp⟩
  else 0

/-- The 2-chain `φ` is a *periodic domain* for the basepoints `w`: its boundary is a combination of
whole curves, which means that its part on the `α`-curves has no end points, and its multiplicity at
every basepoint is zero.

See more: ozsvath-szabo-holomorphic-disks p.13
Convention: any number of basepoints, one in the first source. -/
def TwoChain.IsPeriodicDomain (w : Fin k → S) (φ : TwoChain a b) : Prop :=
  Manifold3.IsPeriodicDomain univ (curveUnion a) (curveUnion b) (range w) φ.multiplicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H S] [IsManifold I 1 S]

open Classical in
/-- The coefficient at the point `p` of the 0-chain `∂(∂(φ)|_α)`, the boundary of the part of `∂φ`
on the `α`-curves, for a 2-chain `φ` of a Heegaard diagram on a surface with the orientation `o`.

Let the curves cross at `p`, and take a positive chart in which the `α`-curve is the real axis and
the `β`-curve the imaginary axis; let `n j` be the multiplicity of `φ` in the `j`-th quarter.  Every
region lies on the left of its boundary.  So, run through from left to right, the `α`-curve arrives
at `p` with the coefficient `n 1 - n 2` in `∂φ`, and leaves it with the coefficient `n 0 - n 3`.
The boundary has at `p` the first coefficient less the second.

See more: sarkar-wang-algorithm-heegaard-floer p.3
Convention: the boundary of a region has the region on its left, and the boundary of an arc is its end less its beginning; the coefficient is zero at the points where no two curves cross. -/
def TwoChain.alphaBoundary (o : Manifold.Orientation I S) (φ : TwoChain a b) (p : S) : ℤ :=
  if h : ∃ c, Manifold3.IsCrossingChart univ (curveUnion a) (curveUnion b) p c ∧
      IsPositiveChart o c then
    let n := fun j => φ.multiplicity (quadrantPoint h.choose j)
    (n 1 - n 2) - (n 0 - n 3)
  else 0

open Classical in
/-- The set `π₂⁰(x, y)` of the *domains from `x` to `y` that avoid the basepoints* `w`: the 2-chains
`φ` with `∂(∂(φ)|_α) = y - x` whose multiplicity at every basepoint is zero.  Here `x` and `y` are
unordered tuples of points, in the intended use generators, taken as the sums of their points.

See more: sarkar-wang-algorithm-heegaard-floer p.3
Convention: without basepoints, `k = 0`, this is the set `π₂(x, y)` of all domains from `x` to `y`. -/
def domains (o : Manifold.Orientation I S) (a b : Fin d → Set S) (w : Fin k → S)
    (x y : SymmetricProductSpace S d) : Set (TwoChain a b) :=
  {φ | (∀ p, φ.alphaBoundary o p =
      ((SymmetricProductSpace.points y).count p : ℤ) - (SymmetricProductSpace.points x).count p) ∧
    ∀ i, φ.multiplicity (w i) = 0}

end Published3.HeegaardDiagram
