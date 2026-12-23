import Canon.AlgebraicTopology.SimplexCategory.Graphical
import Canon.AlgebraicTopology.SimplexCategory.Graphical.Sanity

namespace QT.Witnesses.AlgebraicTopology.SimplexCategory.Graphical

open CategoryTheory

/-- Kock's ordinal `3`: the finite ordered set `{0 < 1 < 2}`, carried by `Fin 3` with its usual
order (Kock, Frobenius algebras and 2D TQFTs, §3.2.1). -/
def fin3 : FinLinOrd.{0} := FinLinOrd.of (Fin 3)

/-- The underlying type of `fin3` has three elements. -/
theorem card_fin3 : Nat.card fin3 = 3 := Nat.card_fin 3

/-- `fin3` is a genuine ordered set: `0 < 1 < 2` in it. -/
theorem fin3_chain : (0 : Fin 3) < 1 ∧ (1 : Fin 3) < 2 := by decide

/-- The column of three dots, the object `3` of Kock's strand calculus for `Φ`
(Kock, §3.2.8). -/
def col3 : StrandCat := ⟨3⟩

/-- A non-identity endomorphism of `col3`: the cyclic permutation of the three dots. -/
def cycle : col3 ⟶ col3 := (⟨![1, 2, 0]⟩ : StrandDiagram 3 3)

/-- The cyclic permutation is not the identity of `col3`. -/
theorem cycle_ne_id : cycle ≠ 𝟙 col3 := fun h =>
  absurd (congrArg (fun D : StrandDiagram 3 3 => D.target 0) h) (by decide)

end QT.Witnesses.AlgebraicTopology.SimplexCategory.Graphical
