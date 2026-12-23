import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.BracketValue
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.ColouredCircle

/-!
# The bracket of a link with a trivial circle

A trivial circle multiplies the bracket of a link in space by `-(A² + A⁻²)`.
-/

noncomputable section

open scoped Manifold

namespace Canon.Skein.SpaceBracket

open FrameParity WritheForm

/-- A trivial circle multiplies the bracket by `-(A² + A⁻²)`. -/
theorem linkValue_of_trivialCircle {R : Type*} [CommRing R] (A : Rˣ)
    {L L' : FramedLink (𝓡 3) E3}
    (h : Skein.IsTrivialCircleExtension (standardOrientation 3) L L') :
    linkValue A L' = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) * linkValue A L := by
  obtain ⟨φ, hφ, hL'⟩ := h
  exact (isDiagrammaticValue_linkValue A).eq_of_trivialCircle (χ := fun _ => ()) hφ hL'
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ h => absurd rfl h

end Canon.Skein.SpaceBracket
