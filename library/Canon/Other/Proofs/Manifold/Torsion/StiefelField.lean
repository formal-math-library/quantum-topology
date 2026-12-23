import Canon.Other.Proofs.Manifold.Torsion.EulerStructure
import Canon.Other.Proofs.Manifold.Torsion.SmoothEulerStructure
import Canon.Other.Proofs.Manifold.Triangulation.Smooth
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Combinatorial and smooth Euler structures

On the realisation of a simplicial complex there is a tangent field that vanishes exactly at the
barycentres, attracting along each simplex and repelling across it, so that the index at the
barycentre of a simplex is `(-1) ^ dim`. Carried to a manifold by a smooth triangulation it turns a
spider into a nonsingular field, which gives Turaev's correspondence `Eul(M) = vect(M)`.

## Main definitions

* `simplexField`, `SmoothTriangulation.stiefelField`: the field on the realisation and on `M`.
* `SmoothTriangulation.Corresponds`: a combinatorial and a smooth Euler structure correspond.
-/

noncomputable section

open Metric Set Topology
open scoped Manifold

namespace Canon

/-- The field on the realisation of a simplicial complex: at `x` the coordinate `i` is
`xᵢ (∑ⱼ xⱼ² - xᵢ)`. It is parallel to the open simplex of `x` and vanishes just at barycentres;
there it attracts within the simplex and repels from it into the larger ones. -/
def simplexField {V : Type*} [Fintype V] (x : V → ℝ) : V → ℝ :=
  fun i => x i * (∑ j, x j ^ 2 - x i)

namespace SmoothTriangulation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] [Nonempty M] (T : SmoothTriangulation n M)

open Classical in
/-- The singular field of a smooth triangulation: the image of `simplexField` under the
differential along the smallest simplex through each point.


-/
def stiefelField (p : M) : TangentSpace (𝓡 n) p :=
  let x : Fin T.numVertices → ℝ := T.homeo.symm p
  mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 n) T.extend
    (closedSimplex (Finset.univ.filter fun v => x v ≠ 0)) x (simplexField x)

variable [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)]

/-- The combinatorial Euler structure `e` and the nonsingular field `u` correspond under Turaev's
bijection `Eul(M) = vect(M)`: for the cell structure of the triangulation some spider of `e` has
its arcs in a closed coordinate ball, outside which `u` is homotopic through nonsingular fields to
the singular field of the triangulation.


-/
def Corresponds (e : EulerStructure M) (u : NonsingularVectorField n M) : Prop :=
  T.IsBarycentricCellStructure ∧
    ∃ (f : EuclideanSpace ℝ (Fin n) → M) (x₀ : M) (s : EulerSpider M x₀),
      IsOpenEmbedding f ∧ x₀ ∈ f '' closedBall 0 1 ∧ s.eulerStructure = e ∧
        (∀ a, ∃ γ : Path x₀ (cellCenter a.1 a.2),
          Path.Homotopic.Quotient.mk γ = s.arc a ∧ ∀ t, γ t ∈ f '' closedBall 0 1) ∧
        AreHomotopicOn (f '' closedBall 0 1)ᶜ T.stiefelField u

end SmoothTriangulation

end Canon

end
