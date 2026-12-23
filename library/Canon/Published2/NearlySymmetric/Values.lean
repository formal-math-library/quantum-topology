/-
Values at a point of the nearly symmetric almost complex structures on a symmetric product.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.Published2.InducedArea.Density

/-!
# Values of nearly symmetric almost complex structures

The almost complex structures of Heegaard Floer homology on the symmetric product agree with its
complex structure over a given open set `V` and tame its area form off `V`.  The conditions at a
single point say which endomorphisms of the tangent space are admitted there.

## Main definitions

* `Published2.NearlySymmetric.values g V x`: the endomorphisms of the tangent space at `x` that
  satisfy the conditions on nearly symmetric almost complex structures.
-/

open scoped Manifold ContDiff

namespace Published2.NearlySymmetric

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The *values at the point* `x` of the symmetric product `Sym^d(S)` that a `(j, η, V)`-nearly
symmetric almost complex structure may take, for the complex structure `j` of the Riemann surface
`S`: the real linear endomorphisms `A` of the tangent space at `x` with square `-1` such that

* `A` is multiplication by `i`, the complex structure `Sym^d(j)`, if `x` lies in `V`;
* `A` tames the induced form `ω = π_*(η × ⋯ × η)` if `x` does not lie in `V`: the number `ω(v, A v)`
  is positive for every tangent vector `v ≠ 0`.

So the nearly symmetric structures are the smooth fields of endomorphisms with all their values in
these sets.

See more: ozsvath-szabo-holomorphic-disks p.19
Convention: these are the conditions of the source at one point; the Kähler form `η` is given by its Hermitian metric `g`; `V` is any subset. -/
def values
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (V : Set (SymmetricProductSpace S d)) (x : SymmetricProductSpace S d) :
    Set (TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
  {A | (∀ v, A (A v) = -v) ∧
    (x ∈ V → A = HeegaardFloer.complexStructure (SymmetricProductSpace S d) x) ∧
    (x ∉ V → ∀ v, v ≠ 0 → 0 < InducedArea.form g x v (A v))}

end Published2.NearlySymmetric
