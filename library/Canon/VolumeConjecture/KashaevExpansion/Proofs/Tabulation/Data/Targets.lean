import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.SignedWord

/-!
# The words that the moves aim at

Each word is that of the closure diagram of a braid word, from its first crossing on, followed by
that of the word with all signs changed.  A chain for `n` crossings may end only at a word of a
knot with crossing number `n`.

* `VolumeConjecture.Expansion.SignedWord.tableTargetsFour`, …, `tableTargetsSeven`: the knots
  `4_1`, `5_2`, `6_1`, `6_2`, `6_3`, `7_2`, …, `7_7`.
* `VolumeConjecture.Expansion.SignedWord.excludedTargetsThree`, `excludedTargetsFive`,
  `excludedTargetsSeven`: the torus knots `3_1`, `5_1`, `7_1`.
* `VolumeConjecture.Expansion.SignedWord.targetsThree`, …, `targetsSeven`: both for one crossing
  number.
-/

namespace VolumeConjecture.Expansion.SignedWord

/-- The words of `3_1` and of its mirror image. -/
def excludedTargetsThree : List SignedWord := [
  ⟨[0, 3, 4, 1, 2, 5],
    [true, true, true]⟩,
  ⟨[1, 2, 5, 0, 3, 4],
    [false, false, false]⟩]

/-- The words of `4_1` and of its mirror image. -/
def tableTargetsFour : List SignedWord := [
  ⟨[0, 3, 4, 1, 6, 5, 2, 7],
    [true, false, false, true]⟩,
  ⟨[1, 2, 5, 0, 7, 4, 3, 6],
    [false, true, true, false]⟩]

/-- The words of `5_1` and of its mirror image. -/
def excludedTargetsFive : List SignedWord := [
  ⟨[0, 3, 4, 7, 8, 1, 2, 5, 6, 9],
    [true, true, true, true, true]⟩,
  ⟨[1, 2, 5, 6, 9, 0, 3, 4, 7, 8],
    [false, false, false, false, false]⟩]

/-- The words of `5_2` and of its mirror image. -/
def tableTargetsFive : List SignedWord := [
  ⟨[0, 2, 5, 7, 8, 1, 11, 4, 3, 10, 6, 9],
    [true, true, true, true, true, false]⟩,
  ⟨[1, 3, 4, 6, 9, 0, 10, 5, 2, 11, 7, 8],
    [false, false, false, false, false, true]⟩]

/-- The words of `6_1`, `6_2`, `6_3`, each followed by its mirror image. -/
def tableTargetsSix : List SignedWord := [
  ⟨[0, 2, 5, 6, 8, 1, 10, 9, 3, 12, 7, 4, 13, 11],
    [true, true, false, false, false, true, true]⟩,
  ⟨[1, 3, 4, 7, 9, 0, 11, 8, 2, 13, 6, 5, 12, 10],
    [false, false, true, true, true, false, false]⟩,
  ⟨[1, 2, 5, 6, 9, 0, 3, 4, 11, 8, 7, 10],
    [false, false, false, true, true, false]⟩,
  ⟨[0, 3, 4, 7, 8, 1, 2, 5, 10, 9, 6, 11],
    [true, true, true, false, false, true]⟩,
  ⟨[1, 2, 5, 6, 9, 0, 3, 10, 7, 8, 11, 4],
    [false, false, false, true, true, true]⟩,
  ⟨[0, 3, 4, 7, 8, 1, 2, 11, 6, 9, 10, 5],
    [true, true, true, false, false, false]⟩]

/-- The words of `7_1` and of its mirror image. -/
def excludedTargetsSeven : List SignedWord := [
  ⟨[0, 3, 4, 7, 8, 11, 12, 1, 2, 5, 6, 9, 10, 13],
    [true, true, true, true, true, true, true]⟩,
  ⟨[1, 2, 5, 6, 9, 10, 13, 0, 3, 4, 7, 8, 11, 12],
    [false, false, false, false, false, false, false]⟩]

/-- The words of `7_2`, …, `7_7`, each followed by its mirror image. -/
def tableTargetsSeven : List SignedWord := [
  ⟨[1, 2, 5, 7, 8, 10, 13, 14, 11, 0, 3, 4, 16, 9, 15, 12, 6, 17],
    [false, false, false, false, false, true, false, false, true]⟩,
  ⟨[0, 3, 4, 6, 9, 11, 12, 15, 10, 1, 2, 5, 17, 8, 14, 13, 7, 16],
    [true, true, true, true, true, false, true, true, false]⟩,
  ⟨[0, 3, 4, 7, 8, 10, 13, 1, 2, 5, 6, 9, 15, 12, 11, 14],
    [true, true, true, true, true, true, true, false]⟩,
  ⟨[1, 2, 5, 6, 9, 11, 12, 0, 3, 4, 7, 8, 14, 13, 10, 15],
    [false, false, false, false, false, false, false, true]⟩,
  ⟨[0, 3, 5, 6, 9, 11, 12, 15, 10, 1, 2, 16, 7, 8, 14, 13, 17, 4],
    [true, true, false, true, true, false, true, true, true]⟩,
  ⟨[1, 2, 4, 7, 8, 10, 13, 14, 11, 0, 3, 17, 6, 9, 15, 12, 16, 5],
    [false, false, true, false, false, true, false, false, false]⟩,
  ⟨[1, 2, 5, 6, 8, 11, 12, 0, 3, 4, 7, 15, 10, 13, 14, 9],
    [false, false, false, false, true, false, false, false]⟩,
  ⟨[0, 3, 4, 7, 9, 10, 13, 1, 2, 5, 6, 14, 11, 12, 15, 8],
    [true, true, true, true, false, true, true, true]⟩,
  ⟨[1, 2, 5, 6, 9, 10, 7, 0, 3, 12, 11, 8, 13, 4],
    [false, false, false, true, false, false, true]⟩,
  ⟨[0, 3, 4, 7, 8, 11, 6, 1, 2, 13, 10, 9, 12, 5],
    [true, true, true, false, true, true, false]⟩,
  ⟨[0, 3, 4, 7, 8, 11, 6, 1, 12, 5, 10, 9, 2, 13],
    [true, false, false, false, true, true, true]⟩,
  ⟨[1, 2, 5, 6, 9, 10, 7, 0, 13, 4, 11, 8, 3, 12],
    [false, true, true, true, false, false, false]⟩]

/-- The words at which a chain for three crossings may end. -/
def targetsThree : List SignedWord := excludedTargetsThree

/-- The words at which a chain for four crossings may end. -/
def targetsFour : List SignedWord := tableTargetsFour

/-- The words at which a chain for five crossings may end. -/
def targetsFive : List SignedWord := tableTargetsFive ++ excludedTargetsFive

/-- The words at which a chain for six crossings may end. -/
def targetsSix : List SignedWord := tableTargetsSix

/-- The words at which a chain for seven crossings may end. -/
def targetsSeven : List SignedWord := tableTargetsSeven ++ excludedTargetsSeven

end VolumeConjecture.Expansion.SignedWord
