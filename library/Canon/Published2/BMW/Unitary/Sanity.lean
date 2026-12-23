/-
Tests for the unitary representations of the Birman–Murakami–Wenzl algebras.
-/
import Canon.BMW.RootOfUnity
import Canon.Lemmas.BMW.MinusForm
import Canon.Published2.BMW.Unitary
import Canon.Subfactor.RadicalQuotient

/-!
# Tests for the unitary representations of the Birman–Murakami–Wenzl algebras

Two characters of the algebra on two strands, and the link with the involution of the algebra and
with the C*-algebras in Wenzl's theorem.
-/

namespace Published2.BMW.UnitarySanity

open BWMAlgebra

/-- Example, and what fails. The character that sends the crossing to `q` and `e` to zero is unitary
when `q` has modulus one, and only then. -/
theorem isUnitary_heckeChar_iff {r q : ℂˣ}
    (hz : (q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ) = -((q : ℂ)⁻¹ - q)) :
    IsUnitary (heckeChar r (loopValue (r : ℂ) q) _ q hz 2) ↔ ‖(q : ℂ)‖ = 1 := by
  have h1 : (q : ℂ) ∈ unitary ℂ ↔ ‖(q : ℂ)‖ = 1 := by
    rw [Unitary.mem_iff, mul_comm (q : ℂ), and_self, Complex.star_def, Complex.conj_mul']
    norm_cast
    exact pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero
  rw [← h1]
  refine ⟨fun h => ?_, fun h i => ⟨?_, ?_⟩⟩
  · simpa using (h 0).1
  · rwa [heckeChar_g]
  · rw [heckeChar_e]
    exact .zero ℂ

/-- Example. The character that sends the crossing to `r⁻¹` and `e` to the value of a loop is
unitary when `r` and `q` have modulus one. -/
theorem isUnitary_loopChar {r q : ℂˣ} (hr : ‖(r : ℂ)‖ = 1) (hq : ‖(q : ℂ)‖ = 1)
    (hz : ((r⁻¹ : ℂˣ) : ℂ) - r = ((q : ℂ)⁻¹ - q) * (loopValue (r : ℂ) q - 1)) :
    IsUnitary (loopChar r (loopValue (r : ℂ) q) _ hz) := by
  have h1 {u : ℂˣ} (hu : ‖(u : ℂ)‖ = 1) : star (u : ℂ) = (u : ℂ)⁻¹ :=
    (Complex.inv_eq_conj hu).symm
  refine fun i => ⟨?_, ?_⟩
  · rw [loopChar_g, Unitary.mem_iff, Units.val_inv_eq_inv_val, star_inv₀, h1 hr, inv_inv]
    simp
  · rw [loopChar_e, isSelfAdjoint_iff, loopValue]
    simp only [star_add, star_div₀, star_sub, star_inv₀, star_one, h1 hr, h1 hq, inv_inv]
    rw [← neg_sub, ← neg_sub (q : ℂ), neg_div_neg_eq]

variable {r q : ℂˣ} {n : ℕ}
  {st : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →
    BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n}

/-- Link. When the algebra has an involution for which its crossings are unitary, the unitary
representations are those that respect it. -/
theorem isUnitary_iff_map_star {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (h : IsUnitaryAdjoint r q n st)
    (π : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₐ[ℂ] A) :
    IsUnitary π ↔ ∀ a, π (st a) = star (π a) := by
  have h1 : st 1 = 1 := by
    have := h.map_mul (st 1) 1
    rwa [mul_one, h.involutive, mul_one, eq_comm] at this
  have h2 (a b) : st (a + b) = st a + st b := by
    have := h.map_add_smul 1 a b
    rwa [map_one, one_smul, one_smul] at this
  have h3 (c : ℂ) : st (algebraMap ℂ _ c) = algebraMap ℂ _ (star c) := by
    have h4 : st 0 = 0 := by simpa using h2 0 0
    have := h.map_add_smul c 0 1
    rwa [zero_add, h4, zero_add, h1, ← Algebra.algebraMap_eq_smul_one,
      ← Algebra.algebraMap_eq_smul_one] at this
  have h5 (hπ : IsUnitary π) (i : Fin (n - 1)) :
      π ((g r _ _ i)⁻¹).val = star (π (g r _ _ i).val) := by
    rw [← mul_one (π _), ← (Unitary.mem_iff.1 (hπ i).1).2, ← mul_assoc, ← map_mul, Units.inv_mul,
      map_one, one_mul]
  refine ⟨fun hπ a => ?_, fun hπ i => ⟨?_, ?_⟩⟩
  · induction a using induction r _ _ with
    | halg c => rw [h3, AlgHom.commutes, AlgHom.commutes, algebraMap_star_comm]
    | hg i => rw [h.map_g, h5 hπ]
    | hginv i => rw [h5 hπ, star_star, ← h.map_g, h.involutive]
    | he i => rw [h.map_e, (hπ i).2.star_eq]
    | hadd a b ha hb => rw [h2, map_add, map_add, ha, hb, star_add]
    | hmul a b ha hb => rw [h.map_mul, map_mul, map_mul, ha, hb, star_mul]
  · rw [Unitary.mem_iff, ← hπ, h.map_g, ← map_mul, ← map_mul, Units.inv_mul, Units.mul_inv, map_one]
    exact ⟨rfl, rfl⟩
  · rw [isSelfAdjoint_iff, ← hπ, h.map_e]

/-- Link. The representations in Wenzl's theorem are unitary. -/
theorem isUnitary_of_isRadicalCStarQuotient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (h : IsUnitaryAdjoint r q n st)
    {f : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₗ[ℂ] ℂ}
    {π : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₐ[ℂ] (H →L[ℂ] H)}
    (hπ : Subfactor.IsRadicalCStarQuotient f st π) : IsUnitary π :=
  (isUnitary_iff_map_star h π).2 hπ.map_adjoint

end Published2.BMW.UnitarySanity
