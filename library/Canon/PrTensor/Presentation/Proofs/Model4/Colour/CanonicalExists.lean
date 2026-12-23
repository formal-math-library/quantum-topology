import Canon.PrTensor.Presentation.Proofs.Model4.Colour.CanonicalUnits
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PairingExists
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.SpanExists
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.TupleExists

/-!
# Tuples of planes

A finite family of planes of the Morita 4-category has a canonical tupling, so it is the family of
planes at the points of a Morita grid with canonical units.

## Main results

* `BraidedDualizability.BrTensModel.PlaneTupling.exists_isCanonical`.
* `BraidedDualizability.BrTensModel.GridData.exists_plane_eq`: grids with prescribed planes.
-/

noncomputable section

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {B : Fin m → Plane k P Q}

/-- Planes of the Morita 4-category have a canonical tupling with the given planes at the single
points. -/
theorem PlaneTupling.exists_isCanonical (hB : ∀ a, (B a).IsMorita) :
    ∃ M : PlaneTupling B, M.IsCanonical ∧ ∀ S a, S a = true → (∀ s, S s = true → s = a) →
      (M.span S).plane = B a :=
  exists_isCanonical_of_isComplete (PlaneSpan.exists_isComplete hB) exists_planePairing

/-- Planes of the Morita 4-category are the planes at the single colours of a Morita grid with
canonical units. -/
theorem GridData.exists_plane_eq (hB : ∀ a, (B a).IsMorita) :
    ∃ L : GridData k m P Q, L.IsMorita ∧ L.HasCanonicalUnits ∧
      ∀ S a, S a = true → (∀ s, S s = true → s = a) → L.plane S = B a := by
  obtain ⟨M, hM, h⟩ := PlaneTupling.exists_isCanonical hB
  exact ⟨M.grid, hM.isMorita_grid, hM.hasCanonicalUnits_grid, h⟩

end BraidedDualizability.BrTensModel

end
