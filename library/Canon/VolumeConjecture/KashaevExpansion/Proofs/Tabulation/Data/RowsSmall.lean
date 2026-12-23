import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.KernelChecker
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Data.Targets

/-!
# Chains of moves for three to five crossings

For every shadow, and every choice of upper strands without a bigon that can be taken out, a chain
of moves to fewer crossings or to a target word of that number of crossings; the kernel checks them.

* `VolumeConjecture.Expansion.SignedWord.rowsThree_settle`.
* `VolumeConjecture.Expansion.SignedWord.rowsFour_settle`.
* `VolumeConjecture.Expansion.SignedWord.rowsFive_settle`.
-/

namespace VolumeConjecture.Expansion.SignedWord

/-- Chains for shadows with 3 crossings. -/
def rowsThree : List ((List ℕ × List Bool) × List (List Bool × List Move)) := [
  (([3, 4, 5, 0, 1, 2],
    [false, true, false]), [
    ([false, true, false],
      [.turn 0]),
    ([true, false, true],
      [.turn 0])]),
  (([3, 4, 5, 0, 1, 2],
    [true, false, true]), [
    ([false, true, false],
      [.turn 1]),
    ([true, false, true],
      [.turn 1])])]

/-- The chains of `rowsThree` are checked. -/
theorem rowsThree_settle : ∀ row ∈ rowsThree, KernelChecker.rowTest 3 targetsThree row = true := by
  decide +kernel

/-- Chains for shadows with 4 crossings. -/
def rowsFour : List ((List ℕ × List Bool) × List (List Bool × List Move)) := [
  (([3, 6, 5, 0, 7, 2, 1, 4],
    [false, false, true, false]), [
    ([false, false, true, false],
      [.slide 2 0 1, .eraseLoop 0]),
    ([false, true, false, false],
      [.turn 0]),
    ([true, false, true, true],
      [.turn 0]),
    ([true, true, false, true],
      [.slide 0 1 3, .eraseLoop 1])]),
  (([3, 6, 5, 0, 7, 2, 1, 4],
    [true, true, false, true]), [
    ([false, false, true, false],
      [.slide 2 0 1, .eraseLoop 0]),
    ([false, true, false, false],
      [.turn 2]),
    ([true, false, true, true],
      [.turn 2]),
    ([true, true, false, true],
      [.slide 0 1 3, .eraseLoop 1])])]

/-- The chains of `rowsFour` are checked. -/
theorem rowsFour_settle : ∀ row ∈ rowsFour, KernelChecker.rowTest 4 targetsFour row = true := by
  decide +kernel

/-- Chains for shadows with 5 crossings. -/
def rowsFive : List ((List ℕ × List Bool) × List (List Bool × List Move)) := [
  (([3, 6, 7, 0, 9, 8, 1, 2, 5, 4],
    [false, true, false, false, true]), [
    ([false, false, true, false, true],
      [.slide 2 0 1, .eraseLoop 0]),
    ([false, true, false, false, true],
      [.insertLoop 0 true false, .slide 3 5 0, .slide 4 0 5, .turn 4]),
    ([true, false, true, true, false],
      [.insertLoop 0 false true, .slide 0 5 3, .slide 5 0 4, .turn 4]),
    ([true, true, false, true, false],
      [.slide 1 0 2, .eraseLoop 0])]),
  (([3, 6, 7, 0, 9, 8, 1, 2, 5, 4],
    [true, false, true, true, false]), [
    ([false, false, true, false, true],
      [.slide 2 0 1, .eraseLoop 0]),
    ([false, true, false, false, true],
      [.insertLoop 5 false true, .slide 4 5 3, .slide 5 4 0, .turn 9]),
    ([true, false, true, true, false],
      [.insertLoop 5 true false, .slide 3 5 4, .slide 0 4 5, .turn 9]),
    ([true, true, false, true, false],
      [.slide 1 0 2, .eraseLoop 0])]),
  (([5, 6, 7, 8, 9, 0, 1, 2, 3, 4],
    [false, true, false, true, false]), [
    ([false, true, false, true, false],
      [.turn 0]),
    ([true, false, true, false, true],
      [.turn 0])]),
  (([5, 6, 7, 8, 9, 0, 1, 2, 3, 4],
    [true, false, true, false, true]), [
    ([false, true, false, true, false],
      [.turn 1]),
    ([true, false, true, false, true],
      [.turn 1])])]

/-- The chains of `rowsFive` are checked. -/
theorem rowsFive_settle : ∀ row ∈ rowsFive, KernelChecker.rowTest 5 targetsFive row = true := by
  decide +kernel

end VolumeConjecture.Expansion.SignedWord
