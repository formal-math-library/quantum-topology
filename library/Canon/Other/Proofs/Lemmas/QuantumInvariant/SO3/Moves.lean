import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SO3.KnotSurgery
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SplitKirby
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SurgeryValue

/-!
# The value `⟨·⟩'_r` under isotopy and splitting

The even Kirby brackets of split diagrams multiply, and so `⟨·⟩'_r` multiplies up to one factor
`η'_r`, which is its value on each curl: a curl beside a diagram does not change it.
-/

noncomputable section

namespace Canon.LinkDiagram

open LaurentPolynomial

namespace Split

variable {U D D' : LinkDiagram} (h : Split U D D') {κ : D.Component ⊕ D'.Component ≃ U.Component}
  (hl : ∀ v, κ (Sum.inl (D.componentAt v)) = U.componentAt (h.crossingEquiv (Sum.inl v.1), v.2))
  (hr : ∀ v, κ (Sum.inr (D'.componentAt v)) = U.componentAt (h.crossingEquiv (Sum.inr v.1), v.2))

include hl hr

/-- The brackets coloured by the even Kirby colour multiply. -/
theorem evenKirbyBracket_eq (r : ℕ) :
    U.evenKirbyBracket r = D.evenKirbyBracket r * D'.evenKirbyBracket r := by
  rw [evenKirbyBracket, evenKirbyBracket, evenKirbyBracket, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((κ.arrowCongr (Equiv.refl (Fin ((r - 1) / 2)))).symm.trans
    (Equiv.sumArrowEquivProdArrow _ _ _)) _ _ fun c => ?_
  rw [h.coloredBracket_eq hl hr, ← κ.prod_comp, Fintype.prod_sum_type]
  simp [Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow, Function.comp_def]
  ring

omit hl hr in
/-- The value `⟨·⟩'_r` of a split diagram times `η'_r` is the product of those of its parts. -/
theorem so3RTValue_mul_eta (h : Split U D D') {r : ℕ} {a : ℂˣ} (hr : 3 ≤ r) (hodd : Odd r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) :
    U.so3RTValue r a * so3Eta r a = D.so3RTValue r a * D'.so3RTValue r a := by
  obtain ⟨κ, hl, hr'⟩ := h.exists_componentEquiv
  obtain ⟨hp, hn⟩ := h.index_eq hl hr'
  have hc : U.numComponents = D.numComponents + D'.numComponents := by
    rw [← UnorientedDiagram.card_component_eq_numComponents,
      ← UnorientedDiagram.card_component_eq_numComponents,
      ← UnorientedDiagram.card_component_eq_numComponents, ← Fintype.card_congr κ,
      Fintype.card_sum]
  have hκ : so3Eta r a * bracketEval a (curl.evenKirbyBracket r) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (so3Eta_sq_mul_curls hr hodd ha)
  rw [so3RTValue, so3RTValue, so3RTValue, h.evenKirbyBracket_eq hl hr', map_mul, hp, hn, hc,
    show -(((D.positiveIndex + D'.positiveIndex : ℕ) : ℤ) -
        ((D.negativeIndex + D'.negativeIndex : ℕ) : ℤ)) =
      -((D.positiveIndex : ℤ) - D.negativeIndex) + -((D'.positiveIndex : ℤ) - D'.negativeIndex) by
        push_cast; ring, zpow_add₀ hκ]
  ring

end Split

variable {r : ℕ} {a : ℂˣ} (hr : 3 ≤ r) (hodd : Odd r) (ha : IsPrimitiveRoot (a : ℂ) (2 * r))
include hr hodd ha

/-- The value of either curl is `η'_r`, that of the 3-sphere. -/
theorem so3RTValue_curls :
    curl.so3RTValue r a = so3Eta r a ∧ curl.mirror.so3RTValue r a = so3Eta r a := by
  have hK : curl.IsKnotDiagram := by
    unfold UnorientedDiagram.IsKnotDiagram
    decide +kernel
  have hK' : curl.mirror.IsKnotDiagram := by
    unfold UnorientedDiagram.IsKnotDiagram
    decide +kernel
  obtain ⟨p₁, n₁⟩ := IsKnotDiagram.indices hK
  obtain ⟨p₂, n₂⟩ := IsKnotDiagram.indices hK'
  rw [show curl.writhe = 1 by decide] at p₁ n₁
  rw [show curl.mirror.writhe = -1 by decide] at p₂ n₂
  norm_num at p₁ n₁ p₂ n₂
  have h := so3Eta_sq_mul_curls hr hodd ha
  have hκ := left_ne_zero_of_mul_eq_one h
  have hη := left_ne_zero_of_mul hκ
  constructor
  · rw [so3RTValue, p₁, n₁, show curl.numComponents = 1 from hK]
    norm_num
    field_simp [right_ne_zero_of_mul hκ]
  · rw [so3RTValue, p₂, n₂, show curl.mirror.numComponents = 1 from hK']
    norm_num
    linear_combination so3Eta r a * h

/-- A curl split from a diagram keeps its value `⟨·⟩'_r`. -/
theorem Split.so3RTValue_curl {U D D' : LinkDiagram} (h : Split U D D')
    (hD' : D' = curl ∨ D' = curl.mirror) : U.so3RTValue r a = D.so3RTValue r a := by
  have hη : so3Eta r a ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul_eq_one (so3Eta_sq_mul_curls hr hodd ha))
  refine mul_right_cancel₀ hη ((h.so3RTValue_mul_eta hr hodd ha).trans ?_)
  obtain ⟨h₁, h₂⟩ := so3RTValue_curls hr hodd ha
  rcases hD' with rfl | rfl
  · rw [h₁]
  · rw [h₂]

end Canon.LinkDiagram

end
