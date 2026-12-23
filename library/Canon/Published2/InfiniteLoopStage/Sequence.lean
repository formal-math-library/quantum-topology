/-
The sequence of the loop spaces of a spectrum.
-/
import Canon.Published2.InfiniteLoopStage

/-!
# The sequence of the loop spaces of a spectrum

The infinite loop space of a spectrum `E` is the colimit of a sequence of spaces, the loop spaces
`Ω^n E_n` of its levels.  For the Madsen-Tillmann spectrum they are the loop spaces of the Thom
spaces of the orthogonal complements over the Grassmannians.

## Main definitions

* `Published2.InfiniteLoopStage.sequence E`: the sequence `E_0 → Ω E_1 → Ω² E_2 → …`.
-/

namespace Published2.InfiniteLoopStage

open CategoryTheory CobordismProgram

/-- The **sequence of the loop spaces** `E_0 → Ω E_1 → Ω² E_2 → …` of a spectrum `E`, a diagram of
simplicial sets whose colimit is the infinite loop space `Ω^∞ E`.  For the shift `Σ^k E` it is the
sequence of the spaces `Ω^n E_{n + k}`.

See more: gmtw-homotopy-type-cobordism p.12
See more: gmtw-homotopy-type-cobordism p.22
Convention: spaces are simplicial sets, each loop space is replaced by its singular set. -/
noncomputable def sequence (E : SequentialSpectrum.{0}) : ℕ ⥤ SSet.{0} :=
  loopSystem E

end Published2.InfiniteLoopStage
