import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.KernelChecker
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Data.Targets

/-!
# Chains of moves for seven crossings, part C

For every shadow, and every choice of upper strands without a bigon that can be taken out, a chain
of moves to fewer crossings or to a target word of that number of crossings; the kernel checks them.

* `VolumeConjecture.Expansion.SignedWord.rowsSevenC_settle`.
-/

namespace VolumeConjecture.Expansion.SignedWord

/-- Chains for shadows with 7 crossings. -/
def rowsSevenC : List ((List ℕ × List Bool) × List (List Bool × List Move)) := [
  (([3, 8, 9, 0, 13, 10, 11, 12, 1, 2, 5, 6, 7, 4],
    [false, true, false, false, true, false, true]), [
    ([false, false, true, false, false, true, false],
      [.slide 2 0 1, .eraseLoop 0]),
    ([false, false, true, false, true, false, true],
      [.slide 2 0 1, .eraseLoop 0]),
    ([false, true, false, false, false, true, false],
      [.insertLoop 6 false false, .slide 5 7 4, .slide 6 4 7, .eraseBigon 4 3]),
    ([false, true, false, false, true, false, true],
      [.insertBigon 9 5 false true, .slide 6 8 3, .slide 5 3 7, .slide 4 7 3, .eraseLoop 7,
       .turn 5]),
    ([true, false, true, true, false, true, false],
      [.insertBigon 4 10 false true, .slide 3 8 6, .slide 8 3 5, .slide 3 8 4, .eraseLoop 8,
       .turn 5]),
    ([true, false, true, true, true, false, true],
      [.insertLoop 6 true true, .slide 4 7 5, .slide 7 3 6, .eraseBigon 3 4]),
    ([true, true, false, true, false, true, false],
      [.slide 1 0 2, .eraseLoop 0]),
    ([true, true, false, true, true, false, true],
      [.slide 1 0 2, .eraseLoop 0])]),
  (([3, 8, 9, 0, 13, 10, 11, 12, 1, 2, 5, 6, 7, 4],
    [true, false, true, true, false, true, false]), [
    ([false, false, true, false, false, true, false],
      [.slide 2 0 1, .eraseLoop 0]),
    ([false, false, true, false, true, false, true],
      [.slide 2 0 1, .eraseLoop 0]),
    ([false, true, false, false, false, true, false],
      [.insertLoop 6 false true, .slide 5 7 4, .slide 6 4 7, .eraseBigon 4 3]),
    ([false, true, false, false, true, false, true],
      [.insertBigon 3 11 false false, .slide 0 8 1, .slide 7 0 2, .eraseLoop 0, .slide 2 0 7,
       .turn 5]),
    ([true, false, true, true, false, true, false],
      [.insertBigon 10 4 false false, .slide 1 8 0, .slide 2 0 8, .eraseLoop 0, .slide 6 0 2,
       .turn 5]),
    ([true, false, true, true, true, false, true],
      [.insertLoop 6 true false, .slide 4 7 5, .slide 7 3 6, .eraseBigon 3 4]),
    ([true, true, false, true, false, true, false],
      [.slide 1 0 2, .eraseLoop 0]),
    ([true, true, false, true, true, false, true],
      [.slide 1 0 2, .eraseLoop 0])]),
  (([3, 8, 9, 0, 13, 12, 11, 10, 1, 2, 7, 6, 5, 4],
    [false, true, false, false, true, false, true]), [
    ([false, false, true, false, true, false, true],
      [.slide 2 0 1, .eraseLoop 0]),
    ([false, true, false, false, true, false, true],
      [.insertBigon 3 11 false true, .slide 0 8 1, .slide 7 0 2, .eraseLoop 0,
       .insertLoop 14 true false, .slide 4 8 3, .slide 8 4 2, .turn 9]),
    ([true, false, true, true, false, true, false],
      [.insertBigon 0 12 false true, .slide 0 8 2, .slide 8 0 1, .eraseLoop 0,
       .insertLoop 6 false true, .slide 4 8 3, .slide 5 3 8, .turn 1]),
    ([true, true, false, true, false, true, false],
      [.slide 1 0 2, .eraseLoop 0])]),
  (([3, 8, 9, 0, 13, 12, 11, 10, 1, 2, 7, 6, 5, 4],
    [true, false, true, true, false, true, false]), [
    ([false, false, true, false, true, false, true],
      [.slide 2 0 1, .eraseLoop 0]),
    ([false, true, false, false, true, false, true],
      [.insertBigon 1 13 false true, .slide 1 8 6, .slide 2 6 8, .eraseLoop 6,
       .insertLoop 7 false true, .slide 4 8 3, .slide 5 3 8, .turn 2]),
    ([true, false, true, true, false, true, false],
      [.insertBigon 2 10 false true, .slide 2 8 6, .slide 1 6 7, .eraseLoop 6,
       .insertLoop 15 true false, .slide 4 8 3, .slide 8 4 0, .turn 10]),
    ([true, true, false, true, false, true, false],
      [.slide 1 0 2, .eraseLoop 0])]),
  (([5, 8, 9, 10, 11, 0, 13, 12, 1, 2, 3, 4, 7, 6],
    [false, true, false, true, false, false, true]), [
    ([false, false, true, false, true, false, true],
      [.insertLoop 0 true false, .slide 5 7 0, .slide 6 0 7, .eraseBigon 0 1]),
    ([false, true, false, true, false, false, true],
      [.insertLoop 0 true false, .slide 5 7 0, .slide 6 0 7, .turn 2]),
    ([true, false, true, false, true, true, false],
      [.insertLoop 0 false true, .slide 0 7 5, .slide 7 0 6, .turn 2]),
    ([true, true, false, true, false, true, false],
      [.insertLoop 0 false true, .slide 0 7 5, .slide 7 0 6, .eraseBigon 0 1])])]

/-- The chains of `rowsSevenC` are checked, each row on its own. -/
theorem rowsSevenC_settle : ∀ row ∈ rowsSevenC, KernelChecker.rowTest 7 targetsSeven row = true := by
  simp only [rowsSevenC, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end VolumeConjecture.Expansion.SignedWord
