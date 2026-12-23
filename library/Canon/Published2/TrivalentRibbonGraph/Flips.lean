/-
Sequences of flips of a trivalent ribbon graph, and the holes across a flip.
-/
import Canon.Lemmas.Links2.TrivalentRibbonGraph.FlipHole

/-!
# Sequences of flips, and the holes across a flip

The trivalent ribbon graphs of a surface are joined by flips.  A flip changes one edge and leaves
the surface as it is, so the edges of the two graphs correspond to each other, and so do their
holes.

## Main definitions

* `Published2.TrivalentRibbonGraph.flips Γ w`: the graph after the flips at the edges of a list.
* `Published2.TrivalentRibbonGraph.flipHole Γ k`: the correspondence of the holes across a flip.
-/

namespace Published2.TrivalentRibbonGraph

open FockGoncharov

variable {E : Type*} [DecidableEq E]

/-- The graph obtained from the trivalent ribbon graph `Γ` by **consecutive flips** at the edges of
the list `w`, the first edge of the list being flipped first.  Across a flip the new edge keeps the
name of the edge that it replaces, so every edge of the list is an edge of the graph that has been
reached.

See more: chekhov-fock-quantum-teichmuller p.3
Convention: the source writes the edges in the opposite order, the one flipped first at the end; a flip at a loop does nothing. -/
def flips (Γ : TrivalentRibbonGraph E) (w : List E) : TrivalentRibbonGraph E :=
  w.foldl (fun Δ k => Δ.flip k) Γ

/-- The **holes across a flip**: the bijection of the holes of the trivalent ribbon graph `Γ` with
those of the flipped graph `Γ.flip k`.  Both graphs lie on the same surface and have its holes, the
vertices of the dual triangulations.  The hole on the left of an oriented edge other than the two
orientations of `k` is on the left of the same oriented edge after the flip; from `k` one goes on to
the next edge of the face path.

See more: fock-goncharov-moduli-local-systems p.46
See more: fock-goncharov-moduli-local-systems p.47 -/
def flipHole (Γ : TrivalentRibbonGraph E) (k : E) : Γ.Hole ≃ (Γ.flip k).Hole where
  toFun := Quotient.map' (fun d => if d.1 = k then Γ.left d else d) fun _ _ h =>
    Quotient.exact (hole_flip_skip Γ (Quotient.sound h))
  invFun := Quotient.map' (fun d => if d.1 = k then (Γ.flip k).left d else d) fun _ _ h =>
    Quotient.exact (hole_skip_flip Γ (Quotient.sound h))
  left_inv := Quotient.ind' fun d => hole_skip_flip_skip Γ d
  right_inv := Quotient.ind' fun d => hole_flip_skip_skip Γ d

end Published2.TrivalentRibbonGraph
