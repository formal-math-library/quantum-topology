/-
The combinatorial complex of a nice Heegaard diagram, which counts empty embedded bigons and
squares.
-/
import Canon.HeegaardFloer.Holomorphic.HatComplex
import Canon.Published3.HeegaardDiagram.TwoChain

/-!
# The combinatorial complex of a nice Heegaard diagram

Let `a` and `b` be the `α`-curves and the `β`-curves of a nice admissible Heegaard diagram with the
basepoints `w`.  The complex has the generators `T_α ∩ T_β` as a basis over the field with two
elements, and its differential counts the empty embedded bigons and squares that avoid the
basepoints.  No holomorphic disk enters.

## Main definitions

* `Published3.HeegaardDiagram.polygonCount a b w x y`: the number, modulo two, of these bigons and
  squares from `x` to `y`.
* `Published3.HeegaardDiagram.polygonBoundary a b w`: the differential.
* `Published3.HeegaardDiagram.polygonHomology a b w`: its homology, which for a nice admissible
  diagram is `ĤF` with coefficients modulo two.
-/

open FloerAnalysis HeegaardFloer

noncomputable section

namespace Published3.HeegaardDiagram

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d k : ℕ}

/-- The number, modulo two, of the domains from `x` to `y` that avoid the basepoints `w` and are an
*empty embedded bigon or an empty embedded square*.

See more: sarkar-wang-algorithm-heegaard-floer p.5 ; sarkar-wang-algorithm-heegaard-floer p.8
Convention: domains are counted as 2-chains; an infinite number, which needs infinitely many regions, counts as zero. -/
def polygonCount (a b : Fin d → Set S) (w : Fin k → S) (x y : SymmetricProductSpace S d) : ZMod 2 :=
  ({φ : TwoChain a b | IsEmptyPolygon a b w 1 x y φ.multiplicity ∨
    IsEmptyPolygon a b w 2 x y φ.multiplicity}.ncard : ZMod 2)

/-- The *differential that counts empty embedded bigons and squares*: the linear map on the vector
space over the field with two elements with the basis `T_α ∩ T_β` that sends a generator `x` to the
sum over the generators `y` of the number of the bigons and squares from `x` to `y`, times `y`.

See more: sarkar-wang-algorithm-heegaard-floer p.8
See more: sarkar-wang-algorithm-heegaard-floer p.2
See more: sarkar-wang-algorithm-heegaard-floer p.9
Convention: any number of basepoints; the sum over infinitely many `y` with a nonzero number of polygons, which does not occur when the curves meet in finitely many points, counts as zero. -/
def polygonBoundary (a b : Fin d → Set S) (w : Fin k → S) :
    (↥(torus a ∩ torus b) →₀ ZMod 2) →ₗ[ZMod 2] (↥(torus a ∩ torus b) →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun x =>
    ∑ᶠ y : ↥(torus a ∩ torus b), Finsupp.single y (polygonCount a b w x.1 y.1)

/-- The *combinatorial hat Heegaard Floer homology* of a nice admissible Heegaard diagram with the
`α`-curves `a`, the `β`-curves `b` and the basepoints `w`: the kernel modulo the image of the
differential that counts empty embedded bigons and squares, without a grading.

See more: sarkar-wang-algorithm-heegaard-floer p.2
See more: sarkar-wang-algorithm-heegaard-floer p.9; sarkar-wang-algorithm-heegaard-floer p.8
Convention: any curves and basepoints; where the differential does not square to zero, which does not happen in the source's setting of a nice admissible diagram, the cycles modulo the boundaries that are cycles. -/
def polygonHomology (a b : Fin d → Set S) (w : Fin k → S) : ModuleCat (ZMod 2) :=
  differentialHomology (polygonBoundary a b w)

end Published3.HeegaardDiagram
