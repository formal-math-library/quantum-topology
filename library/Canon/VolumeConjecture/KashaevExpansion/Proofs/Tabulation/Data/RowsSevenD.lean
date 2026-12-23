import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.KernelChecker
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Data.Targets

/-!
# Chains of moves for seven crossings, part D

For every shadow, and every choice of upper strands without a bigon that can be taken out, a chain
of moves to fewer crossings or to a target word of that number of crossings; the kernel checks them.

* `VolumeConjecture.Expansion.SignedWord.rowsSevenD_settle`.
-/

namespace VolumeConjecture.Expansion.SignedWord

/-- Chains for shadows with 7 crossings. -/
def rowsSevenD : List ((List ℕ × List Bool) × List (List Bool × List Move)) := [
  (([5, 8, 9, 10, 11, 0, 13, 12, 1, 2, 3, 4, 7, 6],
    [true, false, true, false, true, true, false]), [
    ([false, false, true, false, true, false, true],
      [.insertLoop 0 true true, .slide 5 7 0, .slide 6 0 7, .eraseBigon 0 1]),
    ([false, true, false, true, false, false, true],
      [.insertLoop 7 false true, .slide 6 7 5, .slide 7 6 0, .turn 9]),
    ([true, false, true, false, true, true, false],
      [.insertLoop 7 true false, .slide 5 7 6, .slide 0 6 7, .turn 9]),
    ([true, true, false, true, false, true, false],
      [.insertLoop 0 false false, .slide 0 7 5, .slide 7 0 6, .eraseBigon 0 1])]),
  (([5, 8, 11, 10, 9, 0, 13, 12, 1, 4, 3, 2, 7, 6],
    [false, true, false, true, false, false, true]), [
    ([false, false, false, true, false, false, true],
      [.slide 6 1 2, .slide 1 6 3, .eraseBigon 1 4]),
    ([false, false, true, false, true, false, true],
      [.slide 4 0 1, .slide 3 1 0, .slide 2 0 1, .eraseLoop 0]),
    ([false, true, false, true, false, false, true],
      [.insertLoop 7 false false, .slide 6 7 5, .insertLoop 12 true false, .slide 4 8 3,
       .slide 8 4 2, .turn 7]),
    ([false, true, true, false, true, false, true],
      [.slide 1 2 6, .slide 2 1 5, .slide 1 2 0, .eraseLoop 2]),
    ([true, false, false, true, false, true, false],
      [.slide 1 4 0, .slide 4 1 5, .slide 1 4 6, .eraseLoop 4]),
    ([true, false, true, false, true, true, false],
      [.insertLoop 7 true true, .slide 5 7 6, .insertLoop 12 false true, .slide 3 8 4, .slide 2 4 8,
       .turn 7]),
    ([true, true, false, true, false, true, false],
      [.slide 1 0 4, .slide 0 1 3, .slide 1 0 2, .eraseLoop 0]),
    ([true, true, true, false, true, true, false],
      [.slide 0 1 4, .slide 1 0 3, .eraseBigon 1 2])]),
  (([5, 8, 11, 10, 9, 0, 13, 12, 1, 4, 3, 2, 7, 6],
    [true, false, true, false, true, true, false]), [
    ([false, false, false, true, false, false, true],
      [.slide 6 1 2, .slide 1 6 3, .eraseBigon 1 4]),
    ([false, false, true, false, true, false, true],
      [.slide 4 0 1, .slide 3 1 0, .slide 2 0 1, .eraseLoop 0]),
    ([false, true, false, true, false, false, true],
      [.insertLoop 0 true true, .slide 5 7 0, .insertLoop 5 false true, .slide 3 8 2, .slide 4 2 8,
       .turn 0]),
    ([false, true, true, false, true, false, true],
      [.slide 1 2 6, .slide 2 1 5, .slide 1 2 0, .eraseLoop 2]),
    ([true, false, false, true, false, true, false],
      [.slide 1 4 0, .slide 4 1 5, .slide 1 4 6, .eraseLoop 4]),
    ([true, false, true, false, true, true, false],
      [.insertLoop 0 false false, .slide 0 7 5, .insertLoop 5 true false, .slide 2 8 3,
       .slide 8 2 4, .turn 0]),
    ([true, true, false, true, false, true, false],
      [.slide 1 0 4, .slide 0 1 3, .slide 1 0 2, .eraseLoop 0]),
    ([true, true, true, false, true, true, false],
      [.slide 0 1 4, .slide 1 0 3, .eraseBigon 1 2])]),
  (([7, 8, 9, 10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6],
    [false, true, false, true, false, true, false]), [
    ([false, true, false, true, false, true, false],
      [.turn 0]),
    ([true, false, true, false, true, false, true],
      [.turn 0])]),
  (([7, 8, 9, 10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6],
    [true, false, true, false, true, false, true]), [
    ([false, true, false, true, false, true, false],
      [.turn 1]),
    ([true, false, true, false, true, false, true],
      [.turn 1])])]

/-- The chains of `rowsSevenD` are checked, each row on its own. -/
theorem rowsSevenD_settle : ∀ row ∈ rowsSevenD, KernelChecker.rowTest 7 targetsSeven row = true := by
  simp only [rowsSevenD, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end VolumeConjecture.Expansion.SignedWord
