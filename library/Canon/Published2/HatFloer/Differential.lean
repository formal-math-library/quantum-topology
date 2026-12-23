/-
The differential of the hat complex over the integers.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation

/-!
# The differential of the hat complex over the integers

The hat complex of a pointed Heegaard diagram is the free abelian group on the points of the
intersection of the two tori.  For a coherent system of orientations its differential counts, with
signs, the rigid holomorphic disks that avoid the basepoints.

## Main definition

* `Published2.HatFloer.hatDifferential a b w o J G`: the differential.
-/

open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace Published2.HatFloer

/-- The differential of the hat complex in a model `X` of the symmetric product of the surface `S`,
with quotient map `q`. -/
def hatDifferential.model {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d k : ℕ}
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (q : (Fin d → S) → X) (a b : Fin d → Set S) (w : Fin k → S)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    (o : CoherentOrientation 𝒥 (torus.model q a) (torus.model q b))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (G : Set ↥(torus.model q a ∩ torus.model q b)) :
    (↥G →₀ ℤ) →ₗ[ℤ] (↥G →₀ ℤ) :=
  o.signedDifferential J (fun _ _ φ => (∀ μ, HasClassMaslovIndex q a b φ μ ↔ μ = 1) ∧
    ∀ i n, HasClassMultiplicity q a b (w i) φ n ↔ n = 0) G

/-- The **differential `∂` of the hat complex over the integers**, for two families `a`, `b` of `d`
curves and basepoints `w` on a Riemann surface `S`, a coherent system `o` of orientations of the
tori `T_a`, `T_b` in the symmetric product `Sym^d(S)`, and a path `J` of almost complex structures
on `Sym^d(S)`.  On the free abelian group spanned by a set `G` of points of `T_a ∩ T_b` it is given
by `∂ x = ∑ #(M(φ) / ℝ) y`.  The sum is over the points `y` in `G` and the classes `φ` of Whitney
disks from `x` to `y` of Maslov index one whose multiplicity is zero at every basepoint, and `#` is
the number of `J`-holomorphic disks in the class up to translation, counted with the signs of `o`.

See more: ozsvath-szabo-holomorphic-disks p.33 ; ozsvath-szabo-holomorphic-disks p.34
Convention: the source has one basepoint and takes for G the generators of one Spin^c structure; stated for any curves, points and path: a class counts if 1 is its only index and 0 its only multiplicity at each basepoint, a disk without a sign counts zero, and an infinite count is zero. -/
def hatDifferential {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d k : ℕ} (a b : Fin d → Set S) (w : Fin k → S)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (o : CoherentOrientation 𝒥 (torus a) (torus b))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (G : Set ↥(torus a ∩ torus b)) : (↥G →₀ ℤ) →ₗ[ℤ] (↥G →₀ ℤ) :=
  hatDifferential.model SymmetricProductSpace.mk a b w o J G

end Published2.HatFloer
