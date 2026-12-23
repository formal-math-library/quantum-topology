/-
The domain of a class of Whitney polygons.
-/
import Canon.Published2.WhitneyPolygon.Index

/-!
# Domains of Whitney polygons

Let `c_0, …, c_m` be families of `d` curves on a Riemann surface `S`.  A class of Whitney polygons
between their tori in the symmetric product has a multiplicity at every point of the surface off the
curves.  These multiplicities are the coefficients of the domain of the class, a combination of the
regions into which the curves cut the surface.

## Main definition

* `Published2.IsPolygonClassDomain c φ f`: the function `f` is the domain of the class `φ`.
-/

open HeegaardFloer

namespace Published2

/-- The function `f` on the surface `S` is the *domain* `D(φ)` of the class `φ` of Whitney polygons,
for the families `c_0, …, c_m` of curves: at every point `p` off all the curves `f p` is the one
multiplicity of `φ` at `p`, the coefficient of the region of `p`.

See more: ozsvath-szabo-branched-double-covers p.23 ; ozsvath-szabo-holomorphic-disks p.12
Convention: the second source defines the domain of a disk, and the same is done for polygons; a combination of regions is given by the function of its coefficients on the points off the curves, and the values of `f` on the curves are arbitrary. -/
def IsPolygonClassDomain {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d m : ℕ} {P : PolygonVertices m} (c : Fin (m + 1) → Fin d → Set S)
    {x : Fin m → SymmetricProductSpace S d} {y : SymmetricProductSpace S d}
    (φ : PolygonClass P (fun j => torus (c j)) x y) (f : S → ℤ) : Prop :=
  ∀ p ∉ ⋃ j, ⋃ k, c j k, ∀ n, IsPolygonMultiplicity p φ n ↔ n = f p

end Published2
