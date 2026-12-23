import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.BracketValue
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.ColouredTriple

/-!
# The crossing relation for the bracket of links in space

The bracket of a link with a crossing in a ball is the combination of those of its smoothings
there that the skein relation prescribes.
-/

noncomputable section

open scoped Manifold

namespace Canon.Skein.SpaceBracket

open FrameParity WritheForm

/-- The bracket of links in space satisfies the crossing relation. -/
theorem linkValue_of_kauffmanTriple {R : Type*} [CommRing R] (A : Rˣ)
    {L LA LB : FramedLink (𝓡 3) E3} (h : IsKauffmanTriple (standardOrientation 3) L LA LB) :
    linkValue A L = (A : R) * linkValue A LA + (↑A⁻¹ : R) * linkValue A LB := by
  obtain ⟨φ, K, hφ, hX, hXA, hXB⟩ := h
  exact (isDiagrammaticValue_linkValue A).eq_of_triple (χ := fun _ => ()) hφ hX hXA hXB
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)

end Canon.Skein.SpaceBracket
