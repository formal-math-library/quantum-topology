import Canon.Other.Proofs.Lemmas.Braid.CodeSoundness
import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.Link

/-!
# Equivalent diagrams belong to one link

* `VolumeConjecture.Expansion.SignedWord.represents_of_reidemeisterEquiv`: a planar diagram that is
  equivalent to one of a link represents this link.
-/

namespace VolumeConjecture.Expansion.SignedWord

open Canon

/-- A planar diagram that is equivalent to the diagram of a link represents that link. -/
theorem represents_of_reidemeisterEquiv {D D' : LinkDiagram} {L : Canon.Link}
    (h : D.ReidemeisterEquiv D') (hD : D.Represents L) (hD' : D'.IsPlanar) : D'.Represents L := by
  obtain ⟨M, M', hM, hproj⟩ := LinkDiagram.IsPlanar.exists_represents hD'
  exact ⟨M', (h.isIsotopic_of_represents hD ⟨M', hM, hproj⟩).trans hM, hproj⟩

end VolumeConjecture.Expansion.SignedWord
