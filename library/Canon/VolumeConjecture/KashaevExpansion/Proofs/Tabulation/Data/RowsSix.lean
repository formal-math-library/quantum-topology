import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.KernelChecker
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Data.Targets

/-!
# Chains of moves for six crossings

For every shadow, and every choice of upper strands without a bigon that can be taken out, a chain
of moves to fewer crossings or to a target word of that number of crossings; the kernel checks them.

* `VolumeConjecture.Expansion.SignedWord.rowsSix_settle`.
-/

namespace VolumeConjecture.Expansion.SignedWord

/-- Chains for shadows with 6 crossings. -/
def rowsSix : List ((List ℕ × List Bool) × List (List Bool × List Move)) := [
  (([3, 6, 7, 0, 9, 10, 1, 2, 11, 4, 5, 8],
    [false, true, false, true, false, true]), [
    ([false, false, true, false, true, false],
      [.slide 2 0 1, .eraseLoop 0]),
    ([false, false, true, false, true, true],
      [.slide 2 0 5, .eraseBigon 1 5]),
    ([false, false, true, true, false, false],
      [.slide 2 0 1, .eraseLoop 0]),
    ([false, false, true, true, false, true],
      [.slide 2 0 5, .eraseBigon 2 3]),
    ([false, true, false, false, true, false],
      [.insertLoop 5 false false, .slide 4 6 3, .slide 3 5 4, .eraseLoop 5, .turn 5]),
    ([false, true, false, false, true, true],
      [.slide 2 5 0, .eraseBigon 2 3]),
    ([false, true, false, true, false, false],
      [.slide 4 5 3, .eraseLoop 5]),
    ([false, true, false, true, false, true],
      [.slide 3 0 5, .slide 4 5 0, .eraseLoop 5]),
    ([true, false, true, false, true, false],
      [.slide 5 0 3, .slide 0 5 4, .eraseLoop 5]),
    ([true, false, true, false, true, true],
      [.slide 3 5 4, .eraseLoop 5]),
    ([true, false, true, true, false, false],
      [.slide 4 5 3, .eraseLoop 5]),
    ([true, false, true, true, false, true],
      [.insertLoop 5 true true, .slide 3 6 4, .slide 4 5 3, .eraseLoop 5, .turn 5]),
    ([true, true, false, false, true, false],
      [.slide 1 0 2, .eraseLoop 0]),
    ([true, true, false, false, true, true],
      [.slide 1 0 2, .eraseLoop 0]),
    ([true, true, false, true, false, false],
      [.slide 1 0 2, .eraseLoop 0]),
    ([true, true, false, true, false, true],
      [.slide 1 0 2, .eraseLoop 0])]),
  (([3, 6, 7, 0, 9, 10, 1, 2, 11, 4, 5, 8],
    [true, false, true, false, true, false]), [
    ([false, false, true, false, true, false],
      [.slide 2 0 1, .eraseLoop 0]),
    ([false, false, true, false, true, true],
      [.slide 2 0 5, .eraseBigon 1 5]),
    ([false, false, true, true, false, false],
      [.slide 2 0 1, .eraseLoop 0]),
    ([false, false, true, true, false, true],
      [.slide 2 0 5, .eraseBigon 2 3]),
    ([false, true, false, false, true, false],
      [.turn 1]),
    ([false, true, false, false, true, true],
      [.slide 2 5 0, .eraseBigon 2 3]),
    ([false, true, false, true, false, false],
      [.slide 4 5 3, .eraseLoop 5]),
    ([false, true, false, true, false, true],
      [.slide 3 0 5, .slide 4 5 0, .eraseLoop 5]),
    ([true, false, true, false, true, false],
      [.slide 5 0 3, .slide 0 5 4, .eraseLoop 5]),
    ([true, false, true, false, true, true],
      [.slide 3 5 4, .eraseLoop 5]),
    ([true, false, true, true, false, false],
      [.slide 4 5 3, .eraseLoop 5]),
    ([true, false, true, true, false, true],
      [.turn 1]),
    ([true, true, false, false, true, false],
      [.slide 1 0 2, .eraseLoop 0]),
    ([true, true, false, false, true, true],
      [.slide 1 0 2, .eraseLoop 0]),
    ([true, true, false, true, false, false],
      [.slide 1 0 2, .eraseLoop 0]),
    ([true, true, false, true, false, true],
      [.slide 1 0 2, .eraseLoop 0])]),
  (([3, 8, 7, 0, 9, 10, 11, 2, 1, 4, 5, 6],
    [false, false, true, false, true, false]), [
    ([false, false, true, false, true, false],
      [.slide 2 0 1, .eraseLoop 0]),
    ([false, false, true, true, false, true],
      [.slide 2 0 1, .eraseLoop 0]),
    ([false, true, false, false, true, false],
      [.turn 4]),
    ([false, true, false, true, false, true],
      [.slide 0 3 1, .slide 3 0 2, .eraseLoop 0]),
    ([true, false, true, false, true, false],
      [.slide 1 3 0, .slide 2 0 3, .eraseLoop 0]),
    ([true, false, true, true, false, true],
      [.turn 4]),
    ([true, true, false, false, true, false],
      [.slide 1 0 3, .eraseBigon 2 3]),
    ([true, true, false, true, false, true],
      [.slide 1 0 2, .eraseLoop 0])]),
  (([3, 8, 7, 0, 9, 10, 11, 2, 1, 4, 5, 6],
    [true, true, false, true, false, true]), [
    ([false, false, true, false, true, false],
      [.slide 2 0 1, .eraseLoop 0]),
    ([false, false, true, true, false, true],
      [.slide 2 0 1, .eraseLoop 0]),
    ([false, true, false, false, true, false],
      [.insertLoop 8 true false, .slide 2 6 1, .slide 1 0 2, .eraseLoop 0, .turn 9]),
    ([false, true, false, true, false, true],
      [.slide 0 3 1, .slide 3 0 2, .eraseLoop 0]),
    ([true, false, true, false, true, false],
      [.slide 1 3 0, .slide 2 0 3, .eraseLoop 0]),
    ([true, false, true, true, false, true],
      [.insertLoop 8 false true, .slide 1 6 2, .slide 2 0 1, .eraseLoop 0, .turn 9]),
    ([true, true, false, false, true, false],
      [.slide 1 0 3, .eraseBigon 2 3]),
    ([true, true, false, true, false, true],
      [.slide 1 0 2, .eraseLoop 0])]),
  (([3, 8, 7, 0, 11, 10, 9, 2, 1, 6, 5, 4],
    [false, false, true, false, true, false]), [
    ([false, false, true, false, true, false],
      [.slide 2 0 1, .eraseLoop 0]),
    ([false, true, false, false, true, false],
      [.insertLoop 5 false false, .slide 4 6 3, .slide 6 4 0, .turn 13]),
    ([true, false, true, true, false, true],
      [.insertLoop 5 true true, .slide 3 6 4, .slide 0 4 6, .turn 13]),
    ([true, true, false, true, false, true],
      [.slide 1 0 2, .eraseLoop 0])]),
  (([3, 8, 7, 0, 11, 10, 9, 2, 1, 6, 5, 4],
    [true, true, false, true, false, true]), [
    ([false, false, true, false, true, false],
      [.slide 2 0 1, .eraseLoop 0]),
    ([false, true, false, false, true, false],
      [.insertLoop 2 true false, .slide 1 6 2, .slide 2 5 1, .eraseLoop 5, .insertLoop 0 true true,
       .slide 3 6 0, .slide 4 0 6, .turn 8]),
    ([true, false, true, true, false, true],
      [.insertLoop 2 false true, .slide 2 6 1, .slide 1 5 2, .eraseLoop 5,
       .insertLoop 0 false false, .slide 0 6 3, .slide 6 0 4, .turn 8]),
    ([true, true, false, true, false, true],
      [.slide 1 0 2, .eraseLoop 0])])]

/-- The chains of `rowsSix` are checked, each row on its own. -/
theorem rowsSix_settle : ∀ row ∈ rowsSix, KernelChecker.rowTest 6 targetsSix row = true := by
  simp only [rowsSix, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end VolumeConjecture.Expansion.SignedWord
