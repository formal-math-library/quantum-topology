import Canon.Other.Proofs.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Basic
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Value

/-!
# The values of bead states do not see colours
-/

noncomputable section

open scoped TensorProduct

namespace Canon

open SlicedTangle BeadCalculus BeadCalculus.BeadState

universe u

namespace BeadCalculus

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
  (hv : IsRibbonElement R v) (μ : H →ₗ[k] k) {κ κ' : Type u}

/-- The value does not see the colours. -/
theorem value_colourStrands (g : κ → κ') :
    ∀ (w : List (Slice κ (NoCoupon κ))) (L : NamedLine) (st : BeadState k H),
      value hv μ (w.map (Slice.colourStrands (Coupon := NoCoupon κ') g)) L st = value hv μ w L st
  | [], _, _ => rfl
  | ⟨l, .crossing a b o, r⟩ :: w, L, st => by
    simp only [List.map_cons, Slice.colourStrands, Generator.colourStrands, value, List.length_map]
    rcases L.drop l.length with _ | ⟨x, _ | ⟨y, B⟩⟩ <;> simp [value_colourStrands g w]
  | ⟨l, .cup a, r⟩ :: w, L, st => by
    simp only [List.map_cons, Slice.colourStrands, Generator.colourStrands, value, List.length_map]
    exact value_colourStrands g w _ _
  | ⟨l, .cap a, r⟩ :: w, L, st => by
    simp only [List.map_cons, Slice.colourStrands, Generator.colourStrands, value, List.length_map]
    rcases L.drop l.length with _ | ⟨x, _ | ⟨y, B⟩⟩ <;> simp [value_colourStrands g w]
  | ⟨_, .coupon box, _⟩ :: _, _, _ => nomatch box

end BeadCalculus

end Canon

end
