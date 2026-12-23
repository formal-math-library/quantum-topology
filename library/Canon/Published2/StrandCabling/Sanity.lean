import Canon.Published2.StrandCabling
import Canon.Published2.StrandPlacement
import Canon.Lemmas.StrandChord.ChordSum
import Canon.Lemmas.StrandChord.PullComp

/-!
# Tests for the cabling of series of chord diagrams
-/

namespace Published2.StrandCabling.Sanity

open StrandChord CompletedChordAlgebra

variable {R : Type*} [CommRing R] {ι κ μ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

/-- A chord diagram goes to the sum of its liftings. -/
theorem cabling_ofDiagram [Fintype κ] (f : κ → Option ι) (D : Diagram ι) :
    cabling R f (ofDiagram R D) = ((D.lifts f).map (ofDiagram R)).sum :=
  pull_ofDiagram R f D

/-- Cabling acts on each term of a series. -/
theorem component_cabling [Fintype κ] (f : κ → Option ι) (d : ℕ) (x : CompletedChordAlgebra R ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R κ) d (cabling R f x) =
      ChordAlgebra.pull R f (GradedCompletion.component (ChordAlgebra.degreePart R ι) d x) :=
  component_pull R f d x

/-- Half a chord between the strands `i` and `j` goes to the sum of the half chords between the
copies of `i` and the copies of `j`. -/
theorem cabling_halfChord [Algebra ℚ R] [Fintype κ] (f : κ → Option ι) (i j : ι) :
    cabling R f (halfChord R i j) = ∑ a with f a = some i, ∑ b with f b = some j, halfChord R a b :=
  pull_halfChord R f i j

/-- Cabling twice is cabling along the composite map of strands. -/
theorem cabling_cabling [Fintype κ] [Fintype μ] (f : κ → Option ι) (g : μ → Option κ)
    (x : CompletedChordAlgebra R ι) :
    cabling R g (cabling R f x) = cabling R (fun c => (g c).bind f) x :=
  pull_pull R f g x

/-- Replacing every strand by one copy of itself changes nothing. -/
theorem cabling_some [Fintype ι] (x : CompletedChordAlgebra R ι) :
    cabling R (some : ι → Option ι) x = x :=
  pull_some R x

/-- Doubling one strand is a cabling. -/
theorem cabling_double {n : ℕ} (i : Fin n) :
    cabling R (fun a => some (i.predAbove a)) = double R i :=
  rfl

/-- Deleting one strand is a cabling. -/
theorem cabling_delete {n : ℕ} (i : Fin (n + 1)) :
    cabling R (fun a => some (i.succAbove a)) = delete R i :=
  rfl

/-- Permuting the strands is a cabling. -/
theorem cabling_permute [Fintype ι] (σ : Equiv.Perm ι) :
    cabling R (fun a => some (σ.symm a)) = permute R σ :=
  rfl

/-- When the first of two strands is doubled, the chord between the strands goes to the sum of the
two chords from a copy of the first strand to the last one. -/
theorem cabling_chord :
    cabling ℚ ![some 0, some 0, some 1] (ofDiagram ℚ (Diagram.chord (0 : Fin 2) 1)) =
      ofDiagram ℚ (Diagram.chord (0 : Fin 3) 2) + ofDiagram ℚ (Diagram.chord 1 2) := by
  rw [cabling_ofDiagram, show Diagram.lifts ![some 0, some 0, some 1]
    (Diagram.chord (0 : Fin 2) 1) = {Diagram.chord (0 : Fin 3) 2, Diagram.chord 1 2} by decide]
  simp

/-- Placing the strands on some of the strands of a larger family is a cabling. -/
theorem cabling_partialInv [Fintype κ] (e : ι ↪ κ) :
    cabling R (Function.partialInv e) = StrandPlacement.placeSeries R e :=
  rfl

/-- Cabling of series is the extension of the cabling of chord diagrams to the completed
algebra. -/
theorem cabling_eq_pull [Fintype κ] (f : κ → Option ι) :
    cabling R f = CompletedChordAlgebra.pull R f :=
  rfl

end Published2.StrandCabling.Sanity
