import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.SurgerySegments
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Value

/-!
# Colours of the circles of surgery on a closed braid

A colouring of the circles of the code of surgery gives a colour to every component and to every
piece. As no circle is without crossings its weight is the product of the dimensions.

## Main results

* `Canon.BraidSurgery.segmentColour_segmentAt`: the colour of the segment of a slot.
* `Canon.BraidSurgery.categoryValue_code_eq_sum`: the value as a sum over both families of colours.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.BraidSurgery

universe w v u t

variable {n m : ℕ} {v : BraidWord (n + 1)} {c : Fin (n + 1) → Fin m}
  (hT : EveryStrandOver v) (hc : BraidWord.topColours c v = c)
  (hcyc : ∀ x y : Place v, colourAt v c x = colourAt v c y → (flow v).SameCycle x y)
include hT hc hcyc

variable {C : Type u} {ι : Type t}

/-- The colour of the segment of a slot at a place. -/
theorem segmentColour_segmentAt (h : (code v c).IsSimple)
    (hU : ∀ l, ∃ t, colourAt v c (t, underPos v t) = l) (J : ι → C)
    (col : Fin (m + v.length) → ι) (s : Slot) (x : Place v) :
    h.segmentColour J col (segmentAt v c s x) = J (col (slotCircle c s x)) := by
  rw [CrossingCode.IsSimple.segmentColour,
    h.upperCircle_eq_iff.2 (mem_upper_segmentAt hT hcyc hU hc s x)]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C]
  [Preadditive C] (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C] [Fintype ι] (J : ι → C)

/-- **The value of the code of surgery is a sum over the colours of the components and of the
pieces**, weighted by their dimensions. -/
theorem categoryValue_code_eq_sum (hU : ∀ l, ∃ t, colourAt v c (t, underPos v t) = l) :
    (code v c).categoryValue k J = ∑ a : Fin m → ι, ∑ j : Fin v.length → ι,
      (∏ l, qdim k (J (a l))) * (∏ t, qdim k (J (j t))) *
        (code v c).colouredTerm k
          ((isSimple_code hT hc hcyc).segmentColour_nextUpper J (Fin.append a j)) := by
  classical
  rw [(isSimple_code hT hc hcyc).categoryValue_eq k J, ← (Fin.appendEquiv m v.length).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  refine congrArg (· * _) ?_
  rw [CrossingCode.colourWeight]
  simp only [if_neg (upper_code_ne_nil hT hc hcyc hU _), mul_one, Fin.prod_univ_add]
  simp [Fin.appendEquiv]

end Canon.BraidSurgery
