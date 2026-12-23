/-
Tests of the curls of a link diagram.
-/
import Canon.Diagram.Reidemeister
import Canon.Lemmas.Diagram.ErasePlanar
import Canon.Lemmas.Homfly.Examples
import Canon.Published3.LinkDiagram.Curl

/-!
# Tests of curls

* The diagrams of the unknot with one crossing have a curl; the standard diagrams of the trefoil,
  the figure-eight knot and the Hopf link have none.
* A diagram has a curl exactly when the first Reidemeister move can make it simpler.
-/

namespace Published3

namespace CurlSanity

open Diagram LinkDiagram LinkPoly

/-- The crossing of each of the two diagrams of the unknot with one crossing is a curl. -/
theorem isCurl_kink : (∀ c, IsCurl HomflyExample.kinkPos c) ∧ ∀ c, IsCurl HomflyExample.kinkNeg c := by
  decide

/-- The trefoil, the figure-eight knot and the Hopf link have no curls in their standard diagrams.
-/
theorem not_isCurl_trefoil : (∀ c, ¬ IsCurl HomflyExample.trefoilLeft c) ∧
    (∀ c, ¬ IsCurl HomflyExample.figureEight c) ∧ ∀ c, ¬ IsCurl HomflyExample.hopf c := by
  decide

/-- **Curls and the first Reidemeister move**: a diagram has a curl exactly when it is another
diagram with a curl added. -/
theorem exists_isCurl_iff (D' : PD) :
    (∃ c, IsCurl D' c) ↔ ∃ (positive : Bool) (D : PD), PD.AddsCurl positive D D' := by
  constructor
  · rintro ⟨c, i, h⟩
    obtain ⟨D, hD, -⟩ := D'.isPlanar.exists_erases_curl (d := (c, i)) h
    exact ⟨!D'.isOver (c, i), D, (c, i), h, (Bool.not_not _).symm, hD⟩
  · rintro ⟨-, D, d, h, -⟩
    exact ⟨d.1, d.2, h⟩

end CurlSanity

end Published3
