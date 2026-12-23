import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.AbelianHom

/-!
# Abelian characters of the group of a link

An abelian character of the group of a link in space is given by a non-zero number for each
component: at a loop it takes the product of their powers, the exponents being the linking
numbers, plus the inverse of the product.
-/

noncomputable section

namespace Canon.Link

variable (L : Link)

/-- The abelian character with the value `t i` at the meridians of component `i`. -/
def abelianCharacter (t : Fin L.numComponents → ℂˣ) (x : ↥L.complement)
    (g : FundamentalGroup ↥L.complement x) : ℂ :=
  ((∏ i, t i ^ (L.angleHom (L.complementMap x)
      (FundamentalGroup.map L.complementMap x g)).toAdd i : ℂˣ) : ℂ) +
    ((∏ i, t i ^ (L.angleHom (L.complementMap x)
      (FundamentalGroup.map L.complementMap x g)).toAdd i : ℂˣ) : ℂ)⁻¹

/-- For a homomorphism `h` to `ℂˣ` the function `h + h⁻¹` is an abelian character. -/
lemma exists_abelianCharacter_eq (x : ↥L.complement)
    (h : FundamentalGroup ↥L.complement x →* ℂˣ) :
    ∃ t, ∀ g, (h g : ℂ) + (h g : ℂ)⁻¹ = L.abelianCharacter t x g := by
  obtain ⟨t, ht⟩ := L.exists_eq_prod_zpow_angleHom x h
  exact ⟨t, fun g => by rw [abelianCharacter, ← ht g]⟩

end Canon.Link
