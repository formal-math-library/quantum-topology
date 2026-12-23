import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.SplitDiagram
import Canon.Other.Proofs.Lemmas.LinearAlgebra.InertiaBlocks
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySmallDiagrams
import Canon.Other.Proofs.QuantumInvariant.WRT.Basic

/-!
# The Kirby colour on a split diagram

Coloured brackets of split diagrams multiply and the indices of inertia add, so the surgery
invariants multiply. In particular a curl beside a diagram does not change them.
-/

noncomputable section

namespace Canon.LinkDiagram.Split

open LaurentPolynomial Matrix

variable {U D D' : LinkDiagram} (h : Split U D D') {κ : D.Component ⊕ D'.Component ≃ U.Component}
  (hl : ∀ v, κ (Sum.inl (D.componentAt v)) = U.componentAt (h.crossingEquiv (Sum.inl v.1), v.2))
  (hr : ∀ v, κ (Sum.inr (D'.componentAt v)) = U.componentAt (h.crossingEquiv (Sum.inr v.1), v.2))

include hl hr

/-- Coloured brackets of split diagrams multiply. -/
theorem coloredBracket_eq (c : U.Component → ℤ) : U.coloredBracket c =
    D.coloredBracket (c ∘ κ ∘ Sum.inl) * D'.coloredBracket (c ∘ κ ∘ Sum.inr) := by
  simp only [coloredBracket, decoratedBracket, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun j _ => (j ∘ κ ∘ Sum.inl, j ∘ κ ∘ Sum.inr))
    (fun q _ => Sum.elim q.1 q.2 ∘ κ.symm) (fun j hj => ?_) (fun q hq => ?_)
    (fun j _ => funext fun i => ?_) (fun q _ => Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    fun j _ => ?_
  · simp only [Finset.mem_product, Fintype.mem_piFinset] at hj ⊢
    exact ⟨fun i => hj (κ (.inl i)), fun i => hj (κ (.inr i))⟩
  · simp only [Finset.mem_product, Fintype.mem_piFinset] at hq ⊢
    intro i
    obtain ⟨a | a, rfl⟩ := κ.surjective i
    · simpa using hq.1 a
    · simpa using hq.2 a
  · obtain ⟨a | a, rfl⟩ := κ.surjective i <;> simp
  · simp
  · simp
  · obtain ⟨S⟩ := h.exists_cable hl hr j
    rw [S.kauffmanBracket_eq, ← κ.prod_comp, Fintype.prod_sum_type, map_mul]
    simp only [Function.comp_apply]
    ring

/-- The brackets coloured by the Kirby colour multiply. -/
theorem kirbyBracket_eq (N : ℕ) :
    U.kirbyBracket N = D.kirbyBracket N * D'.kirbyBracket N := by
  rw [kirbyBracket, kirbyBracket, kirbyBracket, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((κ.arrowCongr (Equiv.refl (Fin N))).symm.trans
    (Equiv.sumArrowEquivProdArrow _ _ _)) _ _ fun c => ?_
  rw [h.coloredBracket_eq hl hr, ← κ.prod_comp, Fintype.prod_sum_type]
  simp [Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow, Function.comp_def]
  ring

/-- Twice the linking matrix of a split diagram is block diagonal. -/
theorem doubledLinkingMatrix_eq : U.doubledLinkingMatrix =
    reindex κ κ (fromBlocks D.doubledLinkingMatrix 0 0 D'.doubledLinkingMatrix) := by
  ext x y
  obtain ⟨x, rfl⟩ := κ.surjective x
  obtain ⟨y, rfl⟩ := κ.surjective y
  simp only [doubledLinkingMatrix, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
    ← h.crossingEquiv.sum_comp, Fintype.sum_sum_type]
  have hsl : ∀ c, U.sign (h.crossingEquiv (.inl c)) = D.sign c := fun c => by
    simp only [sign, show U.isPositive (h.crossingEquiv (.inl c)) = D.isPositive c from
      h.left.isPositive_eq c]
  have hsr : ∀ c, U.sign (h.crossingEquiv (.inr c)) = D'.sign c := fun c => by
    simp only [sign, show U.isPositive (h.crossingEquiv (.inr c)) = D'.isPositive c from
      h.right.isPositive_eq c]
  have el : ∀ c b, U.componentAt (h.crossingEquiv (.inl c), b) = κ (.inl (D.componentAt (c, b))) :=
    fun c b => (hl (c, b)).symm
  have er : ∀ c b, U.componentAt (h.crossingEquiv (.inr c), b) = κ (.inr (D'.componentAt (c, b))) :=
    fun c b => (hr (c, b)).symm
  rcases x with x | x <;> rcases y with y | y <;>
    simp [hsl, hsr, el, er, κ.apply_eq_iff_eq, doubledLinkingMatrix]

/-- The indices of inertia of the linking matrix add. -/
theorem index_eq : U.positiveIndex = D.positiveIndex + D'.positiveIndex ∧
    U.negativeIndex = D.negativeIndex + D'.negativeIndex := by
  classical
  simp only [positiveIndex, negativeIndex]
  rw [h.doubledLinkingMatrix_eq hl hr,
    ← QuadraticMap.Equivalent.sigPos_eq (IntegralForm.equivalent_realForm_reindex κ _),
    ← QuadraticMap.Equivalent.sigNeg_eq (IntegralForm.equivalent_realForm_reindex κ _)]
  convert IntegralForm.sigPos_fromBlocks D.doubledLinkingMatrix D'.doubledLinkingMatrix

omit hl hr in
/-- The invariant `θ_p` of a split diagram is the product of those of its parts. -/
theorem thetaValue_eq (h : Split U D D') (p : ℕ) (a : ℂˣ) :
    U.thetaValue p a = D.thetaValue p a * D'.thetaValue p a := by
  obtain ⟨κ, hl, hr⟩ := h.exists_componentEquiv
  obtain ⟨hp, hn⟩ := h.index_eq hl hr
  rw [thetaValue, thetaValue, thetaValue, h.kirbyBracket_eq hl hr, hp, hn, map_mul, pow_add,
    pow_add]
  ring

end Canon.LinkDiagram.Split
