import Canon.AlgebraicTopology.TQFT.TCFT.Basic
import Canon.AlgebraicTopology.TQFT.TCFT.Basic.Sanity

namespace QT.Witnesses.AlgebraicTopology.TQFT.TCFT.Basic

open CategoryTheory CategoryTheory.TCFTSanity

/-- The open TCFT `(pt, id)` over the constant family `ℚ[ε]/ε²` (degenerate: identity functor
of a test category, not a functor `O^d_Λ → Comp_K`). -/
def openIdUnit : OpenTCFT ℚ (DualObj 0) (fam 0) := openId PUnit.{1}

/-- The open-closed TCFT `(pt, id)` over the constant family `ℚ[ε]/ε²` (degenerate: identity
functor of a test category, not a functor `OC^d_Λ → Comp_K`). -/
def openClosedIdUnit : OpenClosedTCFT ℚ (DualObj 0) (fam 0) := openClosedId PUnit.{1}

/-- Inclusions `i = j = id` of `ℚ[ε]/ε²` with every object the empty boundary, `Λ = pt`
(degenerate: not Costello's `O^d_Λ → OC^d_Λ ← C^d`). -/
theorem nonempty_openClosedInclusions_unit :
    Nonempty (OpenClosedInclusions ℚ PUnit.{1} (DualObj 0) (DualObj 0) (DualObj 0)) :=
  nonempty_openClosedInclusions_id PUnit.{1}

end QT.Witnesses.AlgebraicTopology.TQFT.TCFT.Basic

