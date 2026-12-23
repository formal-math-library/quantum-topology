/-
Tests for the absorption of a crossing by the bimodule `B_i`.
-/
import Canon.Published3.Soergel.CrossingAbsorption
import Canon.Soergel.Bimodule.Sanity

/-!
# Tests for the absorption of a crossing

The values of the equivalence on pure tensors, the fact that it is a retraction, and the fact that
`B_i(-1)` cannot be replaced by another shift of `B_i`.
-/

namespace Published3.CrossingAbsorptionSanity

open scoped TensorProduct
open MvPolynomial Soergel Soergel.BimoduleComplex CrossingAbsorption

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- The equivalence sends `(f ⊗ g) ⊗ (g' ⊗ h)` to `f ⊗ ∂(g g') h`, with the divided difference of
the two variables of the crossing. -/
theorem f_tmul (f g g' h d : MvPolynomial (Fin n) k)
    (hd : (X (lo n i) - X (hi n i)) * d =
      g * g' - rename (Equiv.swap (lo n i) (hi n i)) (g * g')) :
    (crossingAbsorption k n i).f (tmul (positiveEH k n i) (soergel k n i)
      (f ⊗ₜ[invariants k n i] g, (0 : MvPolynomial (Fin n) k)) (g' ⊗ₜ[invariants k n i] h)) =
        f ⊗ₜ[invariants k n i] (d * h) := by
  rw [← demazure_eq_of_mul_eq (lo_ne_hi n i) hd]
  exact mergeMap_tmul k n i f g g' h

/-- The equivalence vanishes on the term `R(1) ⊗ B_i`. -/
theorem f_ring (p : MvPolynomial (Fin n) k) (b : (soergel k n i).carrier) :
    (crossingAbsorption k n i).f (tmul (positiveEH k n i) (soergel k n i)
      ((0 : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k), p) b) = 0 := by
  change mergeMap k n i (tmul (soergel k n i) (soergel k n i) 0 b) = 0
  rw [zero_tmul, map_zero]

/-- The inverse sends `1 ⊗ 1` to `(1 ⊗ x - x ⊗ 1) ⊗ (1 ⊗ 1)`. -/
theorem g_one : (crossingAbsorption k n i).g ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] 1) =
    tmul (positiveEH k n i) (soergel k n i)
      (1 ⊗ₜ[invariants k n i] X (lo n i) - X (lo n i) ⊗ₜ[invariants k n i] 1,
        (0 : MvPolynomial (Fin n) k)) (1 ⊗ₜ[invariants k n i] 1) := by
  have h := congrArg (onFirst k n i _ (isBimodHom_fromBimodule k n i)) (inclusionMap_mk k n i 1 1)
  rw [mul_one] at h
  exact h

/-- The complex retracts to `B_i(-1)`. -/
theorem f_g (b : ((soergel k n i).shift 1 0).carrier) :
    (crossingAbsorption k n i).f ((crossingAbsorption k n i).g b) = b :=
  absorbMap_emitMap k n i b

/-- A homotopy equivalence between complexes without differential is a bijection. -/
theorem g_f_of_d_eq_zero {M N : BimoduleComplex k n} (e : HtpyData M N) (hM : M.d = 0)
    (m : M.carrier) : e.g (e.f m) = m := by
  have h := e.gf m
  rwa [hM, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero, sub_eq_zero] at h

/-- A homotopy equivalence between two shifts of `B_1` preserves the homological shift and does not
raise the internal one, since `B_1` starts in bidegree `(-1, 0)`. -/
theorem le_of_htpyData {a b a' b' : ℤ}
    (e : HtpyData ((soergel ℚ 2 0).shift a b) ((soergel ℚ 2 0).shift a' b')) :
    a' ≤ a ∧ b = b' := by
  have h1 := e.hf.mem (a - 1) b ((1 : MvPolynomial (Fin 2) ℚ) ⊗ₜ[invariants ℚ 2 0] 1) (by
    change _ ∈ (soergel ℚ 2 0).piece (a - 1 - a) (b - b)
    rw [sub_self, show a - 1 - a = -1 by ring]
    exact BimoduleTests.one_tmul_one_mem_soergel_piece ℚ 2 0)
  have h2 : e.f ((1 : MvPolynomial (Fin 2) ℚ) ⊗ₜ[invariants ℚ 2 0] 1) ≠ 0 := fun h =>
    BimoduleTests.one_tmul_one_ne_zero ℚ 2 0
      ((g_f_of_d_eq_zero ℚ 2 e (shift_d_eq_zero _ a b rfl) _).symm.trans
        ((congrArg e.g h).trans (map_zero e.g)))
  have h3 : (soergel ℚ 2 0).piece (a - 1 + 0 - a') (b + 0 - b') ≠ ⊥ := fun h =>
    h2 ((Submodule.eq_bot_iff _).1 h _ h1)
  have hb : b = b' := by
    by_contra hb
    exact h3 (BimoduleTests.soergel_piece_of_ne ℚ 2 0 _ (by omega))
  refine ⟨?_, hb⟩
  by_contra ha
  rw [show b + 0 - b' = 0 by omega] at h3
  exact h3 (BimoduleTests.soergel_piece_eq_bot_of_lt ℚ 2 0 (by omega))

/-- On two strands `B_1(-1)` is the only shift of `B_1` homotopy equivalent to the complex of the
crossing tensored with `B_1`. -/
theorem eq_of_htpyEquiv {a b : ℤ} (h : HtpyEquiv ((positiveEH ℚ 2 0).tensor (soergel ℚ 2 0))
    ((soergel ℚ 2 0).shift a b)) : a = 1 ∧ b = 0 := by
  obtain ⟨e⟩ := h
  have h1 := le_of_htpyData ((crossingAbsorption ℚ 2 0).symm.trans e)
  have h2 := le_of_htpyData (e.symm.trans (crossingAbsorption ℚ 2 0))
  exact ⟨le_antisymm h1.1 h2.1, h2.2⟩

end Published3.CrossingAbsorptionSanity
