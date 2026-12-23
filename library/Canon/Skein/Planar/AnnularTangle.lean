import Canon.Skein.Planar.Algebra


noncomputable section

universe u

namespace PlanarAlgebra

namespace PlanarTangle

def IsAnnularTangle (j k : ℕ) (T : PlanarTangle) : Prop :=
  1 ≤ T.diagram.n ∧ T.diagram.colour 0 = k ∧ T.diagram.colour 1 = j ∧
    (k = 0 → ¬T.IsBlackAt 0) ∧ (j = 0 → ¬T.IsBlackAt 1)

end PlanarTangle

namespace LabelledPlanarTangle

def IsAnnularTangle {L : ℕ → Type u} (j k : ℕ)
    (A : LabelledPlanarTangle fun c => Option (L c)) : Prop :=
  A.toPlanarTangle.IsAnnularTangle j k ∧ ∀ i : Fin A.diagram.n, A.label i = none ↔ (i : ℕ) = 0

end LabelledPlanarTangle

end PlanarAlgebra
