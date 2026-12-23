import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelUnion
import Canon.Other.Proofs.TQFT.NonSemisimple.GradingSphere

/-!
# Unions of grading spheres

For a family of degrees, the disjoint union of the grading spheres of these degrees, bracketed to
the left, has one component for each degree.

## Main definitions

* `Canon.DecoratedSurface.sphereUnion r n`.
-/

noncomputable section

namespace Canon.DecoratedSurface

variable (r : ℕ) [r.AtLeastTwo]

/-- The disjoint union of the grading spheres of the degrees `n`. -/
def sphereUnion : {c : ℕ} → (Fin c → ℤ) → DecoratedSurface r
  | 0, _ => empty r
  | c + 1, n => (sphereUnion (Fin.init n)).disjointUnion (gradingSphere r (n (Fin.last c)))

/-- The union has one component for each degree. -/
theorem numComponents_sphereUnion : ∀ {c : ℕ} (n : Fin c → ℤ),
    (sphereUnion r n).numComponents = c
  | 0, _ => rfl
  | _ + 1, _ => congrArg (· + 1) (numComponents_sphereUnion _)

end Canon.DecoratedSurface

end
