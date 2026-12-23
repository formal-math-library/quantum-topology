import Canon.TangleGeneral.Higher.Proofs.CoveredSteps

/-!
# Twists onto parts with pairs

A part is twisted onto another under a smaller one by pieces local in it, whose decorations are
seen as none, and a map from the decorated pieces to the other part which is seen as an
equivalence, both keeping the smaller part.  A part twisted onto one with pairs then has pairs.

## Main definitions

* `TangleGeneral.Higher.TwistOver`: twists of a larger part onto an aligned one under a smaller.

## Main results

* `TangleGeneral.Higher.TwistOver.hasPairs_trans`: twists compose.
-/

open CategoryTheory Simplicial HigherCat
open TangleGeneral.Local (Diagram Sub IsLocal)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

/-- **A twist of `q` onto `A` under `p`**: pieces local in `q`, decorated by data which are seen
as none, carried onto `A` by a map seen as an equivalence, both keeping `p`. -/
structure TwistOver {N : ℕ} {F : Diagram N} {p : Sub F} (q : Sub F) {A : Sub F}
    (hpA : p ≤ A) where
  /-- The pieces. -/
  pieces : Sub F
  /-- They contain the smaller part. -/
  le_pieces : p ≤ pieces
  /-- They lie in the larger one. -/
  pieces_le : pieces ≤ q
  /-- They are local in it. -/
  isLocal_pieces : IsLocal (Sub.homOfLE pieces_le)
  /-- The pieces with their data. -/
  decorated : Diagram N
  /-- The smaller part with its data. -/
  bottom : p.toDiagram ⟶ decorated
  /-- Forgetting the data. -/
  forget : decorated ⟶ pieces.toDiagram
  /-- The twist. -/
  twist : decorated ⟶ A.toDiagram
  /-- The data are seen as none. -/
  isLocal_forget : IsLocal forget
  /-- The twist is seen as an equivalence. -/
  isLocal_twist : IsLocal twist
  /-- Forgetting keeps the smaller part. -/
  bottom_forget : bottom ≫ forget = Sub.homOfLE le_pieces
  /-- So does the twist. -/
  bottom_twist : bottom ≫ twist = Sub.homOfLE hpA

section Twist

variable {j k : ℕ} {C : Diagram (j + 2)} (hC : IsTangleTarget k C) (hk : k ≤ j + 1)
  {F : Diagram (j + 2)} {p q A : Sub F} {hpA : p ≤ A}

/-- **Twists compose**: a part twisted onto one with pairs has pairs. -/
theorem TwistOver.hasPairs_trans (t : TwistOver q hpA) (hpq : p ≤ q)
    {T : Set (SSet.π₀ (mapSpace p.toDiagram (Canon.InjectiveReplacement.obj C)))}
    (h : HasPairs hC hk T hpA) : HasPairs hC hk T hpq := by
  have hZ := Local.isTarget_replacement hC.isNFoldSegal.1 fun d ↦ hC.kanComplex d.unop
  obtain ⟨B, X', inc, u, hinc, hu, hT, hext⟩ := h
  refine ⟨B, X', inc, u, hinc, hu, hT, fun U hU ↦ Local.ExtendsOver.of_zigzag
    (Canon.InjectiveReplacement.isInjectivelyFibrant fun K ↦ hC.kanComplex K.unop)
    (g := t.bottom) (e₁ := t.forget ≫ Sub.homOfLE t.pieces_le) (e₂ := t.twist) ?_ t.bottom_twist
    ((t.isLocal_forget.comp t.isLocal_pieces) _ hZ) (t.isLocal_twist _ hZ) (hext U hU)⟩
  rw [← Category.assoc, t.bottom_forget, Sub.homOfLE_comp]

end Twist

end TangleGeneral.Higher
