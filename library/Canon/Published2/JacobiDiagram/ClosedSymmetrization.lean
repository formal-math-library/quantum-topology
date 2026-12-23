/-
The symmetrization of the coloured legs of a Jacobi diagram onto circles.
-/
import Canon.Jacobi.Symmetrization
import Canon.Lemmas.Jacobi.CloseStrands

/-!
# Symmetrization onto circles

The free legs of each colour of a Jacobi diagram are attached to a circle of their own in all
possible ways, and the results are averaged.

## Main definition

* `Published2.JacobiDiagram.closedSymmetrization k l κ κ' hl h hκ`: this map, for the colours of the
  list `l`.
-/

noncomputable section

namespace Published2.JacobiDiagram

open Jacobi

/-- The **symmetrization onto circles** along a list `l` of distinct labels: the legs with a label
of `l` are free in the source, and in the target each of these labels is an oriented circle of the
skeleton; the other sites are not touched.  A diagram is sent to the average, over all ways of
attaching the legs of every label of `l` to its circle, of the diagrams that arise.

It is the symmetrization onto oriented intervals, one for every label of `l`, after which each of
the intervals is closed into a circle.

See more: cdm-vassiliev-book p.145
See more: cdm-vassiliev-book p.157
Convention: the free legs of the source carry no link relations; the map is defined before these are divided out and sends them to zero. -/
def closedSymmetrization (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S] (l : List S)
    (κ κ' : S → SiteKind) (hl : l.Nodup)
    (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.circle)
    (hκ : ∀ t, t ∉ l → κ' t = κ t) : TangleSpace k κ →ₗ[k] TangleSpace k κ' :=
  TangleSpace.closeStrands k (strandKinds κ l) κ' (fun s => by
      by_cases hs : s ∈ l
      · exact Or.inr ⟨strandKinds_of_mem κ hs, (h s hs).2⟩
      · exact Or.inl ((hκ s hs).trans (strandKinds_of_notMem κ hs).symm)) ∘ₗ
    symmetrization k l κ (strandKinds κ l) hl
      (fun s hs => ⟨(h s hs).1, strandKinds_of_mem κ hs⟩) fun _ ht => strandKinds_of_notMem κ ht

end Published2.JacobiDiagram
