/-
The closed 2-cell of an open book is the class of the result of a surgery.
-/
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.ClosedBook
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Flip
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.PageMap
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Readings
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.DoubledPage

/-!
# The closed 2-cell of a monodromy and surgery

The monodromy of an open book with planar page is a framed pure braid.  Its closure is a framed
link, and the open book is the result of surgery on that link.  Hence the closed 2-cell of the
monodromy is the class of every connected bordism between empty manifolds which is, with the
opposite orientation, such a result.

## Main results

* `PlanarBook.closed_lift_cell_eq_mk`: the closed 2-cell is the class of the result of the surgery.
-/

open Set
open BordismB BordismPresentation.Model
open ReshetikhinTuraev.BookValue
open scoped Manifold

noncomputable section

namespace FurtherProofs.PlanarBook

variable {I : BuildInput} {n : ℕ}

/-- **The closed 2-cell of a monodromy** is the class of every manifold that is, with the opposite
orientation, the result of its surgery. -/
theorem closed_lift_cell_eq_mk (hI : I.IsCircleInput) (b : Monodromy n)
    (X : TwoBordism (BordismB.cylinder (.empty 1)) (BordismB.cylinder (.empty 1)))
    (hX : b.IsSurgery X.carrier (-X.orientation)) :
    closed I.data (lift I.data (b.cell I.data)).hom = TwoBordism.Class.mk X := by
  obtain ⟨K, hK, hS⟩ := hX
  obtain ⟨K, hK, hS⟩ := exists_isSurgery_reverse
    (by rw [Braid.strandPerm_reverse, b.strandPerm_word, inv_one]) hK hS
  rw [List.reverse_reverse] at hK
  have := hS.connectedSpace
  have : IsEmpty (BordismB.cylinder (.empty 1)).carrier := isEmpty_cylinder_carrier _
  have := TwoBordism.boundarylessManifold_of_isEmpty X
  obtain ⟨χ, hχ, hχi, hr, hb, ⟨p, hp, hpk, hps, hpo⟩, -, hL⟩ := exists_pageMap hI n
  obtain ⟨L, hbL, hL⟩ := hL b
  have hpint : (𝓡∂ (1 + 1)).IsInteriorPoint p := by
    refine ((𝓡∂ (1 + 1)).isInteriorPoint_or_isBoundaryPoint p).resolve_right fun h => ?_
    have h' : p ∈ (𝓡∂ (1 + 1)).boundary (glue (product I.data (n + 2)) I.data.counit).carrier := h
    rw [(glue (product I.data (n + 2)) I.data.counit).boundary_eq] at h'
    obtain ⟨q, -, e⟩ | ⟨q, -, -⟩ := h'
    · exact hp ⟨q, e⟩
    · exact q.2.elim
  obtain ⟨Φ, hΦ, hΦs, hΦd, hΦl⟩ := exists_isDoubledMap hK b.strandPerm_word hS hχ hχi hr hb hL
    hpint ((hb p).2 fun x e => hp ⟨_, e⟩) hpk hps hpo
  rw [hbL]
  exact closed_eq_mk hI L X hΦ hΦs hΦd hp hΦl

end FurtherProofs.PlanarBook

end
