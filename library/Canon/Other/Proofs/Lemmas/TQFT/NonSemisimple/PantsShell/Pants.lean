import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsEdges
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNetGraph
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.NetPlane

/-!
# Pants of opposite degrees drawn as the net of the shell

Pants of opposite non-zero degrees are diffeomorphic to pants whose graph, read in space, is
exactly the square and the arcs of the net in the shell, with planar bands.

## Main results

* `Canon.DecoratedCobordism.IsPants.exists_netReading`
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon

variable {r : ℕ} [r.AtLeastTwo] {l : ℤ}

open RoundPants (slot slots slotPort endpoint label source target)

namespace PantsShell

/-- The places of the net are those of the ports of the round pants. -/
theorem netPlace_eq_portPoint (hl : l ≠ 0) {i : Fin (slots l (-l)).length} {b : Fin 2}
    {p : (label l (-l) r).Port} (h : endpoint l (-l) r (i, b) = Sum.inl ⟨0, p⟩) :
    netPlace (slot l (-l) i) = (label l (-l) r).portPoint p := by
  rw [RoundPants.endpoint_eq_iff] at h
  rcases p with j | j
  · exact absurd (add_neg_cancel l) (RoundPants.label_lower l (-l) r j).1
  obtain ⟨-, -, h2, -, hx⟩ := RoundPants.label_upper l (-l) r j
  have hi : RoundPants.upperLeg (-l) j.val = slot l (-l) i := congrArg Prod.fst h
  have hδ : RoundPants.offset l (-l) = 1 / 12 :=
    if_neg (not_or.2 ⟨hl, neg_ne_zero.2 hl⟩)
  rw [hi, hδ] at hx
  have h45 : slot l (-l) i = 4 ∨ slot l (-l) i = 5 := by
    rw [← hi]
    unfold RoundPants.upperLeg
    split <;> simp
  rcases h45 with e | e <;> rw [e] at hx ⊢ <;>
    simp only [netPlace_four, netPlace_five, RoundPants.coreX, Matrix.cons_val] at hx ⊢ <;>
    refine Prod.ext ?_ h2.symm <;> norm_num [RoundPants.step_zero] at hx ⊢ <;> linarith

end PantsShell

open DecoratedSurface (gradingSphere)

/-- Pants of opposite non-zero degrees are diffeomorphic to pants that read as the net of the
shell. -/
theorem DecoratedCobordism.IsPants.exists_netReading (hl : l ≠ 0)
    {Q : DecoratedCobordism (source l (-l) r) (target l (-l) r)} (hQ : Q.IsPants l (-l)) :
    ∃ (Q' : DecoratedCobordism (source l (-l) r) (target l (-l) r))
      (ι : Q'.Carrier → EuclideanSpace ℝ (Fin 3))
      (e : Fin (slots l (-l)).length ≃ Fin Q'.graph.numEdges)
      (pos : Fin (slots l (-l)).length → ℝ × ℝ),
      Q.IsDiffeomorphic Q' ∧ Q'.IsPlanarIn RoundPants.region ι ∧
      (∀ x, ι (Q'.bordism.inFace (Sum.inl x)) = !₂[-2, 0, 0] + Subtype.val x) ∧
      (∀ x, ι (Q'.bordism.inFace (Sum.inr x)) = !₂[2, 0, 0] + Subtype.val x) ∧
      (∀ y, ι (Q'.bordism.outFace y) = (4 : ℝ) • Subtype.val y) ∧
      RoundPants.IsReading Q' ι e PantsShell.netSquare
        (fun i ↦ PantsShell.netArc (slot l (-l) i)) pos := by
  obtain ⟨-, -, -, -, -, -, -, ι, hι, hleft, hright, hout, a₁, a₂, a₃⟩ := id hQ
  obtain ⟨e, he⟩ := hQ.exists_edgeEquiv hι hleft hright hout a₁ a₂ a₃
  obtain ⟨sq, arc, pos, hread⟩ := hQ.exists_isReading hι hleft hright hout e (fun i ↦ (he i).1)
    (fun i b ↦ ((he i).2 b).1) fun i b ↦ ((he i).2 b).2
  obtain ⟨Q', ι', e', h⟩ := hread.exists_reading_of_net hQ (by omega) hι hleft hright hout
    (PantsShell.isPlaneNet_net l) PantsShell.netSquare_mem_slice
    (fun i _ hb ↦ PantsShell.netArc_free _ (PantsShell.slot_ne_three l i) hb)
    fun _ _ _ hp ↦ PantsShell.netPlace_eq_portPoint hl hp
  exact ⟨Q', ι', e', _, h⟩

end Canon

end
