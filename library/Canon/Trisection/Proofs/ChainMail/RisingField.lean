/-
The fields that raise the functions of the chain mail.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Basic
import Canon.Trisection.Proofs.ChainMail.Velocity

/-!
# The fields that raise the functions of the chain mail

Such a field has linear zeros at the barycentres of the simplices, of index four less the
dimension, and elsewhere its velocities in the coordinates are rising.  An orbit into the
barycentre of a triangle passes where the defect is negative.

## Main definitions

* `HandleCalculus.ChainMail.carrier`: the places of the positive coordinates;
* `HandleCalculus.ChainMail.IsRisingField`: the fields.
-/

open Filter Topology AbstractSimplicialComplex
open Canon (IsFlowOf IsLinearZero)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.ChainMail

/-- The model of four-space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The places of the positive coordinates. -/
def carrier {ι : Type*} [Fintype ι] (a : ι → ℝ) : Finset ι := Finset.univ.filter fun i => 0 < a i

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The smooth field `V` has linear zeros at the barycentres, of index five less the number of
vertices, and away from them its velocity in every simplex of five vertices at a point is rising;
an orbit into the barycentre of a triangle passes where the defect is negative. -/
structure IsRisingField (T : TriangulationB M)
    (W : Finset (Fin T.numVertices) → M → E4 →L[ℝ] (Fin T.numVertices → ℝ)) (ε l c : ℝ)
    (V : M → E4) : Prop where
  /-- The field is smooth. -/
  contMDiff : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun y => (⟨y, V y⟩ : TangentBundle (𝓡 4) M)
  /-- It vanishes only at barycentres. -/
  eq_centre : ∀ y, V y = 0 → coord T y = carrierCentre (coord T y)
  /-- The barycentres are linear zeros. -/
  linear : ∀ y, coord T y = carrierCentre (coord T y) →
    IsLinearZero V y (5 - (carrier (coord T y)).card)
  /-- Elsewhere the velocities are rising. -/
  rising : ∀ y, coord T y ≠ carrierCentre (coord T y) → ∀ j, IsTop T j →
    coord T y ∈ closedFace j → IsRising ε l c (coord T y) (W j y (V y))
  /-- The orbits into the barycentres of triangles pass below the zero set of the defect. -/
  dips : ∀ φ, IsFlowOf φ V → ∀ x q, x ≠ q → coord T q = carrierCentre (coord T q) →
    (carrier (coord T q)).card = 3 → Tendsto (fun t => φ t x) atTop (𝓝 q) →
      ∃ t, defect l c (coord T (φ t x)) < 0

end HandleCalculus.ChainMail

end
