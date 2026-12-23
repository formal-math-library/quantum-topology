import Canon.Other.Proofs.StableHomotopy.SymmetryType

/-!
# Symmetry types with time reversal

By the CRT theorem a symmetry type either maps onto the orthogonal groups, when there is time
reversal, or onto the special orthogonal groups.
-/

namespace Canon

namespace StableHomotopy

namespace StableSymmetryType

/-- The symmetry type has time reversal: its group maps onto `O(1)`, equivalently onto `O(m)` for
any positive `m`.

-/
def HasTimeReversal (P : StableSymmetryType) : Prop :=
  Function.Surjective (P.ρ 1)

end StableSymmetryType

end StableHomotopy

end Canon
