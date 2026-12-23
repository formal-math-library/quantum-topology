/-
The space of paths of nearly symmetric almost complex structures on a symmetric product.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath

/-!
# The space of nearly symmetric paths

Holomorphic disks in the symmetric product of a Riemann surface are counted for a path `J_s`,
`0 ≤ s ≤ 1`, of nearly symmetric almost complex structures.  These paths form a topological space,
in which a generic path is chosen.

## Main definition

* `Published2.NearlySymmetricPaths.pathSpace a b B V g`: the space of these paths.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace Published2.NearlySymmetricPaths

/-- The *space of paths of `(j, η, V)`-nearly symmetric almost complex structures* on the symmetric
product `Sym^d(S)`, for the curves `a`, `b` and the marked points `B` on the Riemann surface `S`:
the smooth paths `J_s`, `0 ≤ s ≤ 1`, of almost complex structures each of which is
`(j, η, V)`-nearly symmetric.  As a set of paths of endomorphisms of the tangent spaces it carries
the `C^∞` topology.

See more: ozsvath-szabo-holomorphic-disks p.22
Convention: `η` is given by its Hermitian metric `g`; the path is a function of all real `s`, of which only the values for `0 ≤ s ≤ 1` matter; the space is empty if `B`, `V` and `g` do not satisfy the conditions on such data. -/
def pathSpace {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    {d : ℕ} (a b : Fin d → Set S) (B : Set S) (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p) :
    Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :=
  nearlySymmetricPaths SymmetricProductSpace.mk V g {F | IsNearlySymmetric a b B V g F}

end Published2.NearlySymmetricPaths
