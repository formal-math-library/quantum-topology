/-
The isolated chord on a strand.
-/
import Canon.Lemmas.Links3.Jacobi.ChordCentral
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# The isolated chord on a strand

A change of the framing of a component of a string link multiplies its Kontsevich integral by a
power series in the isolated chord on this component: the Jacobi diagram that consists of a single
chord with both feet on the strand. By the sliding property this element commutes with all diagrams,
so it belongs to the centre of the algebra of Jacobi diagrams for string links.

## Main definitions

* `Published3.isolatedChord k n i`: the isolated chord on the strand `i`.
-/

noncomputable section

namespace Published3

open Jacobi

/-- The **isolated chord** on the strand `i`, an element of the centre of the algebra of Jacobi
diagrams for string links on `n` strands over `k`: the class of the diagram that consists of one
chord, whose two feet lie on the strand `i` next to each other, and of no trivalent vertex.  It
commutes with the class of every diagram, since the chord can be moved along the strand.

See more: bar-natan-le-thurston-wheels p.12
See more: bar-natan-le-thurston-wheels p.13
See more: cdm-vassiliev-book p.160
Convention: any commutative ring `k`; the strands are numbered from `0` to `n - 1`; no completion is taken. -/
def isolatedChord (k : Type*) [CommRing k] (n : ℕ) (i : Fin n) :
    Subalgebra.center k (stringLinkAlgebra k n) :=
  ⟨TangleSpace.of k (stringLinkKinds n) (SmallDiagram.strandChord i i),
    Subalgebra.mem_center_iff.mpr fun x => by
      have h : (TangleSpace.stack k (stringLinkKinds n) (stringLinkKinds_free n)).flip
            (TangleSpace.of k _ (SmallDiagram.strandChord i i)) =
          TangleSpace.stack k (stringLinkKinds n) (stringLinkKinds_free n)
            (TangleSpace.of k _ (SmallDiagram.strandChord i i)) :=
        TangleSpace.hom_ext fun E => by
          rw [LinearMap.flip_apply, TangleSpace.stack_of_of, TangleSpace.stack_of_of]
          exact (of_stack_chord_comm i rfl E).symm
      exact LinearMap.congr_fun h x⟩

end Published3

end
