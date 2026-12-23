import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.MatchedForms

/-!
# Forms with the signs of the rows

A symmetric form which is positive on the kernel of rows and negative on some subspace mapped onto
their values is matched with these rows.

## Main results

* `TangleGeneral.Higher.isMatchedForm_of_signs`: such forms are matched.
-/

open Matrix Set

noncomputable section

namespace TangleGeneral.Higher

variable {d j : ℕ} {R : Matrix (Fin j) (Fin d) ℝ} {H : Matrix (Fin d) (Fin d) ℝ}

/-- **Forms with the signs are matched with the rows.** -/
theorem isMatchedForm_of_signs (hsymm : Hᵀ = H)
    (hpos : ∀ u, R *ᵥ u = 0 → u ≠ 0 → 0 < u ⬝ᵥ H *ᵥ u) {V : Matrix (Fin d) (Fin j) ℝ}
    (hneg : ∀ c, c ≠ 0 → (V *ᵥ c) ⬝ᵥ H *ᵥ (V *ᵥ c) < 0) : IsMatchedForm R R H :=
  ⟨hsymm, fun u hu hle ↦ dotProduct_self_pos (d := j) fun h0 ↦ (hpos u h0 hu).not_ge hle,
    ⟨V, hneg⟩⟩

end TangleGeneral.Higher
