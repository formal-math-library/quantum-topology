import Canon.Topology.Knot.QuantumInvariant.ReshetikhinTuraev

/-!
# Tests for the matrices of a Reshetikhin-Turaev invariant

* `ReshetikhinTuraev.TangleData.generatorEntry`: the two letters of a crossing have the same
  operator, so an exchange of letters changes no value.
* `ReshetikhinTuraev.TangleData.IsConsistent`: one-dimensional data with the weights `a` and `b` at
  the turning points give the circle the value `a / b` or `b / a`, according to the direction in
  which it is drawn.  They are consistent only if `(a / b) ^ 2 = 1`.
-/

namespace ComplementaryLemmas.ReshetikhinTuraev

open TangleGenerator _root_.ReshetikhinTuraev _root_.ReshetikhinTuraev.TangleData

variable {k : Type*} [CommRing k]

/-- The two letters of a positive crossing have the same operator, and so have the two letters of a
negative crossing. -/
theorem generatorEntry_crossing {N : ℕ} (D : TangleData k N) (rev : Bool) :
    D.generatorEntry (.pos, rev) = D.generatorEntry (.pos, false) ∧
      D.generatorEntry (.neg, rev) = D.generatorEntry (.neg, false) := by
  cases rev
  · exact ⟨rfl, rfl⟩
  · constructor <;> funext t b <;> rcases t with _ | ⟨a, _ | ⟨c, _ | ⟨e, t⟩⟩⟩ <;>
      rcases b with _ | ⟨a', _ | ⟨c', _ | ⟨e', b⟩⟩⟩ <;> rfl

/-- One-dimensional data: a crossing acts by `1`, a turning point to the right by `a` at a maximum
and by `a⁻¹` at a minimum, and a turning point to the left by `b` and `b⁻¹`. -/
def turning (a b : kˣ) : TangleData k 1 where
  rMatrix := 1
  rMatrixInv := 1
  minRight _ _ := ↑a⁻¹
  minLeft _ _ := ↑b⁻¹
  maxRight _ _ := a
  maxLeft _ _ := b

/-- There is one index word of each length for the index set with one element. -/
theorem basisWords_one (n : ℕ) : basisWords 1 n = [List.replicate n 0] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [basisWords, ih, List.replicate_succ, List.finRange_succ]

/-- The circle drawn clockwise has the value `a / b`, and the circle drawn anticlockwise `b / a`. -/
theorem framedInvariant_turning (a b : kˣ) :
    (turning a b).framedInvariant [[(.max, false)], [(.min, true)]] = a * b⁻¹ ∧
      (turning a b).framedInvariant [[(.max, true)], [(.min, false)]] = b * a⁻¹ := by
  simp [framedInvariant, stackEntry, wordEntry, basisWords_one, generatorEntry, turning, topSigns,
    bottomSigns, List.replicate_succ]

/-- The one-dimensional data are consistent only if the two circles have the same value: the framed
circle drawn clockwise is isotopic to the one drawn anticlockwise. -/
theorem framedInvariant_eq_of_isConsistent_turning (a b : kˣ) (h : (turning a b).IsConsistent) :
    (turning a b).framedInvariant [[(.max, false)], [(.min, true)]] =
      (turning a b).framedInvariant [[(.max, true)], [(.min, false)]] := by
  rw [(framedInvariant_turning a b).1, (framedInvariant_turning a b).2]
  have h' := congrFun (congrFun h.2.2.2.2 [0]) [0]
  simp [stackEntry, wordEntry, basisWords_one, generatorEntry, turning, topSigns, bottomSigns,
    List.replicate_succ] at h'
  linear_combination (b * ↑a⁻¹ : k) * h' - (a * ↑b⁻¹ * (b * ↑b⁻¹) : k) * a.mul_inv -
    (a * ↑b⁻¹ : k) * b.mul_inv

end ComplementaryLemmas.ReshetikhinTuraev
