import Canon.Other.Proofs.Skein.TwicePuncturedDisc

/-!
# Membership in the twice-punctured disc
-/

namespace Canon.Skein

lemma mem_twicePuncturedDisc {p : ℝ × ℝ} : p ∈ twicePuncturedDisc ↔
    p.1 ^ 2 + p.2 ^ 2 < 16 ∧ p ≠ (2, 0) ∧ p ≠ (-2, 0) := by
  show _ ∧ _ ↔ _
  simp

end Canon.Skein
