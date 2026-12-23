import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.ClosureKnot
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Data.Targets

/-!
# The targets of the table are closed braids

For each number of crossings, the braid words of the hyperbolic table knots, each
followed by the word with all signs changed, in the order of the targets.

* `VolumeConjecture.Expansion.SignedWord.tableBraidsSix`, `tableBraidsSeven` and the other lists.
* `VolumeConjecture.Expansion.SignedWord.tableTargetsSix_isClosureTarget` and its companions: the
  targets pass `IsClosureTarget` with the braid words at their places.
-/

namespace VolumeConjecture.Expansion.SignedWord

/-- Braid words of `4_1` and of the mirror images. -/
def tableBraidsFour : List (Σ m : ℕ, List (Fin (m - 1) × Bool)) := [
  ⟨3, [(0, true), (1, false), (0, true), (1, false)]⟩,
  ⟨3, [(0, false), (1, true), (0, false), (1, true)]⟩]

/-- Braid words of `5_2` and of the mirror images. -/
def tableBraidsFive : List (Σ m : ℕ, List (Fin (m - 1) × Bool)) := [
  ⟨3, [(0, true), (1, true), (0, false), (1, true), (0, true), (0, true)]⟩,
  ⟨3, [(0, false), (1, false), (0, true), (1, false), (0, false), (0, false)]⟩]

/-- Braid words of `6_1`, `6_2`, `6_3` and of the mirror images. -/
def tableBraidsSix : List (Σ m : ℕ, List (Fin (m - 1) × Bool)) := [
  ⟨4, [(0, true), (1, true), (2, false), (1, true), (2, false), (0, true), (1, false)]⟩,
  ⟨4, [(0, false), (1, false), (2, true), (1, false), (2, true), (0, false), (1, true)]⟩,
  ⟨3, [(0, false), (0, false), (0, false), (1, true), (0, false), (1, true)]⟩,
  ⟨3, [(0, true), (0, true), (0, true), (1, false), (0, true), (1, false)]⟩,
  ⟨3, [(0, false), (0, false), (1, true), (0, false), (1, true), (1, true)]⟩,
  ⟨3, [(0, true), (0, true), (1, false), (0, true), (1, false), (1, false)]⟩]

/-- Braid words of `7_2`, …, `7_7` and of the mirror images. -/
def tableBraidsSeven : List (Σ m : ℕ, List (Fin (m - 1) × Bool)) := [
  ⟨4, [(0, false), (0, false), (0, false), (1, false), (0, true), (1, false), (2, false),
    (1, true), (2, false)]⟩,
  ⟨4, [(0, true), (0, true), (0, true), (1, true), (0, false), (1, true), (2, true),
    (1, false), (2, true)]⟩,
  ⟨3, [(0, true), (0, true), (0, true), (0, true), (0, true), (1, true), (0, false), (1, true)]⟩,
  ⟨3, [(0, false), (0, false), (0, false), (0, false), (0, false), (1, false), (0, true),
    (1, false)]⟩,
  ⟨4, [(0, true), (0, true), (1, true), (0, false), (1, true), (1, true), (2, true),
    (1, false), (2, true)]⟩,
  ⟨4, [(0, false), (0, false), (1, false), (0, true), (1, false), (1, false), (2, false),
    (1, true), (2, false)]⟩,
  ⟨3, [(0, false), (0, false), (0, false), (0, false), (1, false), (0, true), (1, false),
    (1, false)]⟩,
  ⟨3, [(0, true), (0, true), (0, true), (0, true), (1, true), (0, false), (1, true), (1, true)]⟩,
  ⟨4, [(0, false), (0, false), (1, true), (0, false), (2, false), (1, true), (2, false)]⟩,
  ⟨4, [(0, true), (0, true), (1, false), (0, true), (2, true), (1, false), (2, true)]⟩,
  ⟨4, [(0, true), (1, false), (0, true), (1, false), (2, true), (1, false), (2, true)]⟩,
  ⟨4, [(0, false), (1, true), (0, false), (1, true), (2, false), (1, true), (2, false)]⟩]

/-- The targets of `4_1` are the closures of the braid words at their places. -/
theorem tableTargetsFour_isClosureTarget :
    List.Forall₂ (fun V x => IsClosureTarget V x.2) tableTargetsFour tableBraidsFour := by
  decide +kernel

/-- The targets of `5_2` are the closures of the braid words at their places. -/
theorem tableTargetsFive_isClosureTarget :
    List.Forall₂ (fun V x => IsClosureTarget V x.2) tableTargetsFive tableBraidsFive := by
  decide +kernel

/-- The targets of `6_1`, `6_2`, `6_3` are the closures of the braid words at their places. -/
theorem tableTargetsSix_isClosureTarget :
    List.Forall₂ (fun V x => IsClosureTarget V x.2) tableTargetsSix tableBraidsSix := by
  decide +kernel

/-- The targets of `7_2`, …, `7_7` are the closures of the braid words at their places. -/
theorem tableTargetsSeven_isClosureTarget :
    List.Forall₂ (fun V x => IsClosureTarget V x.2) tableTargetsSeven tableBraidsSeven := by
  decide +kernel

end VolumeConjecture.Expansion.SignedWord
