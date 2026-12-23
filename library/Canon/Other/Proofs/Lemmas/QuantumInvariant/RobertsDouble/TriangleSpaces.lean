import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.RankOne.Tables
import Canon.Other.Proofs.QuantumInvariant.StateSum.Tetrahedron
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.Admissible

/-!
# The triangle spaces of `PSU(2)_k`

The fusion coefficients at level `k` are one on the admissible triples at level `r = k + 2` and
zero on the others, so the space of a triangle labelled by simple objects of even weight is a line
or zero accordingly.

## Main results

* `Canon.Sl2Level.fusionVector_eq_ite_isAdmissibleTriple`
* `Canon.Sl2Level.finrank_triangleSpace_integerObj`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.Sl2Level

open StateSum

open Classical in
/-- The fusion coefficients are one on admissible triples and zero elsewhere. -/
theorem fusionVector_eq_ite_isAdmissibleTriple {k : ℕ} :
    ∀ a b c : ℕ, a ≤ k → b ≤ k →
      fusionVector k a b c = if IsAdmissibleTriple (k + 2) a b c then 1 else 0
  | 0, b, c, _, hb => by
    simp only [fusionVector, IsAdmissibleTriple, Nat.even_iff]
    split_ifs <;> omega
  | 1, b, c, ha, hb => by
    simp only [fusionVector, stepVector, IsAdmissibleTriple, Nat.even_iff]
    split_ifs <;> omega
  | a + 2, b, c, ha, hb => by
    rw [fusionVector, fusionVector_eq_ite_isAdmissibleTriple a b c (by omega) hb]
    simp only [stepVector, fusionVector_eq_ite_isAdmissibleTriple (a + 1) b _ (by omega) hb]
    simp only [IsAdmissibleTriple, Nat.even_iff]
    split_ifs <;> omega

open Classical in
/-- The space of a triangle of simple objects of `PSU(2)_k` is a line when the weights are
admissible and zero otherwise. -/
theorem finrank_triangleSpace_integerObj {k : ℕ} (a b c : Fin (k / 2 + 1)) :
    Module.finrank ℂ (triangleSpace (integerObj a) (integerObj b) (integerObj c)) =
      if IsAdmissibleTriple (k + 2) (2 * a) (2 * b) (2 * c) then 1 else 0 := by
  have h := finrank_hom_integerObj_tensor a c b
  rw [fusionVector_eq_ite_isAdmissibleTriple _ _ _ (by omega) (by omega)] at h
  have hs : IsAdmissibleTriple (k + 2) (2 * a) (2 * c) (2 * b) ↔
      IsAdmissibleTriple (k + 2) (2 * a) (2 * b) (2 * c) := by
    simp only [IsAdmissibleTriple, Nat.even_iff]
    omega
  simp only [hs] at h
  split_ifs with hc <;> simp only [hc, if_true, if_false] at h <;> exact_mod_cast h

end Canon.Sl2Level

end
