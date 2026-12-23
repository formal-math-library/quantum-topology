import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabCut
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.Product

/-!
# The value of a slab band cut at a level

When the framed points of a band below and above a level are, stretched, those of two slab bands,
its value is the product of their values, the lower first.

## Main results

* `Canon.QuantumTrace.slabValue_eq_mul_of_pieces`
-/

noncomputable section

open Set

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace QuantumTrace

variable {R : Type*} [CommRing R] (ω : Rˣ) {n₀ n₁ n₂ a l a₀ l₀ a₁ l₁ : ℕ} {c : ℝ}
  {eA : Fin a × Fin 2 ≃ Fin n₀ ⊕ Fin n₂} {eT : Fin a₀ × Fin 2 ≃ Fin n₀ ⊕ Fin n₁}
  {eX : Fin a₁ × Fin 2 ≃ Fin n₁ ⊕ Fin n₂} {γA WA : Fin a ⊕ Fin l → ℝ → E}
  {γT WT : Fin a₀ ⊕ Fin l₀ → ℝ → E} {γX WX : Fin a₁ ⊕ Fin l₁ → ℝ → E}

/-- **The value of a band cut at a level.** -/
theorem slabValue_eq_mul_of_pieces (hc : c ∈ Ioo (0 : ℝ) 1) (hA : IsSlabBand eA γA WA)
    (hT : IsSlabPiece 0 c (slabFramedPoints γA WA) eT γT WT)
    (hX : IsSlabPiece c 1 (slabFramedPoints γA WA) eX γX WX) :
    slabValue ω eA (γA, WA) = slabValue ω eT (γT, WT) * slabValue ω eX (γX, WX) := by
  obtain ⟨γA', WA', γT', WT', γX', WX', hA', hT', hX', homA, homT, homX, hgT, hgX, hpts⟩ :=
    exists_generic_halves hc hA hT hX
  rw [slabValue_eq_of_homotopic ω homA, slabValue_eq_of_homotopic ω homT,
    slabValue_eq_of_homotopic ω homX]
  exact slabValue_eq_mul ω hT' hX' hA' hgT hgX hpts

end QuantumTrace

end Canon
