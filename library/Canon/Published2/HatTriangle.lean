/-
The hat map of holomorphic triangles, counted with signs.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOrientation
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# The hat triangle map with signs

For three families `a`, `b`, `c` of curves on a surface the hat complexes of the three pairs are
spanned by the common points of two tori in the symmetric product. The holomorphic triangles of
index zero that avoid the basepoints, counted with signs, define a map from the tensor product of
the first two complexes to the third.

## Main definitions

* `Published2.HatTriangle.IsHatClass a b c w ψ`: the class `ψ` of Whitney triangles avoids the
  basepoints `w` and has Maslov index zero.
* `Published2.HatTriangle.hatTriangleMap R o w K`: the hat triangle map with coefficients in `R`.
-/

open scoped Manifold ContDiff TensorProduct
open HeegaardFloer FloerAnalysis FarFloer.ContactIndependence

namespace Published2.HatTriangle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k : ℕ}

/-- The class `ψ` of Whitney triangles is *counted by the hat triangle map*: it avoids the
basepoints `w`, that is its multiplicity at each of them is zero, and it has Maslov index zero.

See more: ozsvath-szabo-holomorphic-disks p.68
Convention: any finite number of basepoints, where the source has one; the two numbers are to be unique, which they are for transverse curves and basepoints off the curves. -/
def IsHatClass (a b c : Fin d → Set S) (w : Fin k → S) {x y v : SymmetricProductSpace S d}
    (ψ : TriangleClass (torus a) (torus b) (torus c) x y v) : Prop :=
  IsWFreeTriangle w ψ ∧ ∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0

variable {a b c : Fin d → Set S}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {oab : CoherentOrientation 𝒥ab (torus a) (torus b)}
  {obc : CoherentOrientation 𝒥bc (torus b) (torus c)}
  {oac : CoherentOrientation 𝒥ac (torus a) (torus c)}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {G : Set ↥(torus a ∩ torus b)}

/-- The *hat triangle map* of three families `a`, `b`, `c` of curves, with coefficients in the
commutative ring `R`, for a coherent system `o` of orientations and a family `K` of almost complex
structures over the triangle: the linear map that sends the tensor product of a point `x` of
`T_a ∩ T_b` and a point `y` of `T_b ∩ T_c` to the sum, over the points `v` of `T_a ∩ T_c`, of `v`
times the number of `K`-holomorphic triangles connecting `x`, `y`, `v` in the classes of Maslov
index zero that avoid the basepoints `w`, each counted with its sign.

See more: ozsvath-szabo-holomorphic-disks p.68
See more: hedden-ni-khovanov-module-detection p.13
Convention: `R = ℤ` in the first source, `R = ℤ/2` in the second; all classes, so the sum of the first source's maps over the Spin^c structures; any finite number of basepoints; meant for weakly admissible triples and generic families, where the numbers are finite: an infinite count or sum reads zero. -/
noncomputable def hatTriangleMap (R : Type*) [CommRing R]
    (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) (w : Fin k → S)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    (↥(torus a ∩ torus b) →₀ R) ⊗[R] (↥(torus b ∩ torus c) →₀ R) →ₗ[R]
      (↥(torus a ∩ torus c) →₀ R) :=
  (Finsupp.linearCombination R fun p : ↥(torus a ∩ torus b) × ↥(torus b ∩ torus c) =>
      ∑ᶠ v : ↥(torus a ∩ torus c),
        Finsupp.single v (o.signedCount K p.1 p.2 v (IsHatClass a b c w) : R)).comp
    (finsuppTensorFinsupp' R _ _).toLinearMap

end Published2.HatTriangle
