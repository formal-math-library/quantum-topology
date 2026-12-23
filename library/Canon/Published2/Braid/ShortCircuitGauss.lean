/-
The Gauss diagram of the short-circuit closure of a braid word.
-/
import Canon.GaussDiagram.Basic
import Canon.Lemmas.Links2.Braid.CrossingStrand

/-!
# The Gauss diagram of the short-circuit closure

The short-circuit closure joins the strands of a pure braid on an odd number of strands alternately
at the bottom and the top, which gives a knot.  The crossings of its diagram are those of the braid.

## Main definitions

* `Published2.Braid.shortCircuitGauss w`: the Gauss diagram of the short-circuit closure of the
  braid word `w`.
-/

namespace Published2.Braid

/-- The Gauss diagram of the short-circuit closure of a word `w` for a pure braid on `2 * m + 1`
strands.  It has an arrow for each letter of `w`, from the upper to the lower strand of this
crossing.  The circle runs along all strands from the left to the right, down the first one, up the
second one, and so on.  The sign of an arrow is the sign of the crossing for these directions: a
generator is a positive crossing when both of its strands run down or both run up.

See more: cdm-vassiliev-book p.366
See more: cdm-vassiliev-book p.34
Convention: one component; the ends of the long knot are joined; letters and strands are numbered from `0`, and a letter `(i, true)` is the generator in which the strand from the right passes over; for a word whose braid is not pure the strands are run through in the same order, by their upper ends. -/
def shortCircuitGauss {m : ℕ} (w : List (Fin (2 * m + 1 - 1) × Bool)) : GaussDiagramB 1 where
  arrows := w.length
  circle _ := ((List.finRange (2 * m + 1)).flatMap fun k =>
    if Even k.val then passages w k else (passages w k).reverse : List (Fin w.length × Bool))
  nodup _ := by
    refine Cycle.nodup_coe_iff.2 (List.nodup_flatMap.2 ⟨fun k _ => ?_, ?_⟩)
    · split_ifs
      · exact nodup_passages w k
      · exact List.nodup_reverse.2 (nodup_passages w k)
    · refine (List.nodup_finRange _).imp fun {k l} hkl e hk hl => hkl ?_
      have h : ∀ k : Fin (2 * m + 1),
          e ∈ (if Even k.val then passages w k else (passages w k).reverse) →
            crossingStrand w e = k := fun k hk => by
        split_ifs at hk
        · exact mem_passages.1 hk
        · exact mem_passages.1 (List.mem_reverse.1 hk)
      exact (h k hk).symm.trans (h l hl)
  mem_iff e := by
    refine ⟨0, fun j => iff_of_true (Cycle.mem_coe_iff.2 (List.mem_flatMap.2
      ⟨crossingStrand w e, List.mem_finRange _, ?_⟩)) (Subsingleton.elim _ _)⟩
    split_ifs
    · exact mem_passages.2 rfl
    · exact List.mem_reverse.2 (mem_passages.2 rfl)
  sign j := (if (w.get j).2 then 1 else -1) *
    (-1) ^ ((crossingStrand w (j, false)).val + (crossingStrand w (j, true)).val)

end Published2.Braid
