/-
Handle slides of chord diagrams on circles.
-/
import Canon.ChordDiagram.CompletedSpace
import Canon.Lemmas.StrandChord.ClosuresRational
import Canon.StrandChord.Completion

/-!
# Handle slides of chord diagrams on circles

When a component `b` of a framed link is slid over a component `c`, the modified Kontsevich integral
of the link changes by an operation on chord diagrams.  The circles are cut open, those of `b` and
`c` where the band of the slide is attached.  The strand of `c` is doubled, every foot of a chord on
it going to either copy.  One copy is closed up to the circle `c` again; the other one is inserted
into the circle `b`.

A map on series of chord diagrams that does not see this operation gives an invariant of framed
links under handle slides, the second of Kirby's moves.

## Main definitions

* `Published2.ChordSlide.slide R b c`: the slide of the circle `b` over the circle `c`.
* `Published2.ChordSlide.IsInvariant b c F`: the map `F` is invariant under this slide.
-/

noncomputable section

namespace Published2.ChordSlide

open ChordDiagram StrandChord

variable (R : Type*) [CommRing R] {k : ℕ}

/-- The closure of chord diagrams on strands keeps the number of chords. -/
private theorem closures_mem_degree {ι : Type} [DecidableEq ι] (comp : ι → Fin k)
    (o : Fin k → List ι) (d : ℕ) (x : CompletedChordAlgebra R ι) :
    ChordAlgebra.closures R comp o (GradedCompletion.component (ChordAlgebra.degreePart R ι) d x) ∈
      Space.degree R k d := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ (GradedCompletion.component_mem d x)
  · rintro _ ⟨D, hD, rfl⟩
    exact hD ▸ ChordAlgebra.closures_of_mem_degree R comp o D
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro r a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ r ha

/-- Strands closed up to circles: the circle `i` runs through the strands of the list `o i`. -/
private def closeUp {ι : Type} [DecidableEq ι] (comp : ι → Fin k) (o : Fin k → List ι) :
    CompletedChordAlgebra R ι →ₗ[R] Space.Completed R k :=
  LinearMap.pi fun d => ((ChordAlgebra.closures R comp o).comp
    (GradedCompletion.component (ChordAlgebra.degreePart R ι) d)).codRestrict (Space.degree R k d)
      (closures_mem_degree R comp o d)

/-- The **handle slide** of the circle `b` over the circle `c`, on formal series of chord diagrams.
The series is given on `k` strands, the circles cut open.  The strand `c` is replaced by two
parallel copies, and a diagram goes to the sum of all diagrams that arise when each foot on `c`
moves to one of the copies.  Then the first copy is closed up to the circle `c`, the strand `b`
followed by the second copy to the circle `b`, and every other strand to its own circle.

See more: le-murakami-ohtsuki p.11
Convention: `b` and `c` are different circles; strands run downwards; every circle is cut open, where the source's figure shows only the places of the slide; `b` runs through the copy of `c` in the direction of `c`, as the slide preserves orientations. -/
def slide (b c : Fin k) : CompletedChordAlgebra R (Fin k) →ₗ[R] Space.Completed R k :=
  (closeUp R (fun s : Option (Fin k) => s.getD b) fun i =>
      if i = b then [some b, none] else [some i]).comp
    (CompletedChordAlgebra.pull R fun s : Option (Fin k) => some (s.getD c)).toLinearMap

variable {R}

/-- A map `F` on formal series of chord diagrams on `k` circles is **invariant under the handle
slide** of the circle `b` over the circle `c`: for every series on `k` strands, `F` has the same
value at the series with every strand closed up to a circle and at the one with the slide carried
out.

See more: le-murakami-ohtsuki p.24; le-murakami-ohtsuki p.11 -/
def IsInvariant {M : Type*} (b c : Fin k) (F : Space.Completed R k → M) : Prop :=
  ∀ x : CompletedChordAlgebra R (Fin k), F (slide R b c x) = F (closeUp R id (fun i => [i]) x)

end Published2.ChordSlide

end
