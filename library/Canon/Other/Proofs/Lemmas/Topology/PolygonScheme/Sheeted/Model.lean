import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Sheeted.Basic

/-!
# The model of a sheeted scheme

The model is one polygon in the first sheet, with marked sides before and after each chord and the
chords told apart by their colours. A sheeted scheme has its keys when the marked sides have the
keys of those of the model at their ends, some of them turned round.

## Main definitions

* `Canon.PolygonScheme.IsModel`
* `Canon.PolygonScheme.HasKeysOf`
-/

open Set

namespace Canon

namespace PolygonScheme

variable {α β B G K : Type*} [Group G]

/-- A model: one polygon in the first sheet with separated chords of different colours. -/
structure IsModel (T : PolygonScheme Unit β G) (C : KeySpace G K) (D : Sheeting β B G K) :
    Prop where
  sheet_eq_one : ∀ a, D.sheet a = 1
  not_isGate : ∀ a, ¬ T.IsGate D a
  injOn_weight : InjOn T.weight {a | T.IsChord D a}
  start_piece_injective : Function.Injective (D.start ∘ D.piece)
  col_eq_one : ∀ a b, (a, b) ∈ (T.word ()).zip ((T.word ()).rotate 1) → a ∈ range D.piece →
    b ∈ range D.piece → C.col (D.fin a) = 1
  separated : ∀ a b, (a, b) ∈ (T.word ()).zip ((T.word ()).rotate 1) → T.IsChord D a →
    ¬ T.IsChord D b

/-- The marked sides have the keys of those of `D'` at their ends, turned round where `ε` says. -/
structure HasKeysOf (D : Sheeting α B G K) (D' : Sheeting β B G K) (ε : B → Bool) : Prop where
  start : ∀ x, D.start (D.piece x) = if ε x then D'.fin (D'.piece x) else D'.start (D'.piece x)
  fin : ∀ x, D.fin (D.piece x) = if ε x then D'.start (D'.piece x) else D'.fin (D'.piece x)

end PolygonScheme

end Canon
