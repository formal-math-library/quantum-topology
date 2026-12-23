import Canon.Skein.PoissonOrder.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv

noncomputable section

open MvPolynomial

namespace PoissonOrderBasicWidening.PoissonIdeal

/-- The plane `(ℤ/4)[x, y]`, a non-reduced ring. -/
abbrev R4 := MvPolynomial (Fin 2) (ZMod 4)

/-- The Darboux bracket on `(ℤ/4)[x, y]`, `{x, y} = 1`. -/
def darboux4 : PoissonAlgebra (ZMod 4) R4 where
  bracket := LinearMap.mk₂ (ZMod 4) (fun f g => pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g)
    (fun f f' g => by simp only [map_add]; ring)
    (fun c f g => by simp only [smul_eq_C_mul, pderiv_C_mul]; ring)
    (fun f g g' => by simp only [map_add]; ring)
    (fun c f g => by simp only [smul_eq_C_mul, pderiv_C_mul]; ring)
  bracket_self f := by simp only [LinearMap.mk₂_apply]; ring
  leibniz f g h := by simp only [LinearMap.mk₂_apply, pderiv_mul]; ring
  jacobi f g h := by
    have hc : ∀ (m : Fin 2) (q : Prop) [Decidable q],
        pderiv m (if q then (1 : R4) else 0) = 0 := by
      intro m q _
      split_ifs <;> simp
    have comm : ∀ u : R4, pderiv 1 (pderiv 0 u) = pderiv 0 (pderiv 1 u) := by
      intro u
      induction u using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p n h =>
        simp only [pderiv_mul, map_add, pderiv_X, Pi.single_apply, hc, mul_zero, add_zero, h]
        ring
    simp only [LinearMap.mk₂_apply, pderiv_mul, map_sub, LinearMap.sub_apply, comm]
    ring

/-- The instance: `{x, y} = 1`, so the bracket is not zero. -/
theorem darboux4_X_X : darboux4.bracket (X 0) (X 1) = 1 := by
  simp [darboux4, pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)]

/-- The nil ideal `(2)` of `(ℤ/4)[x, y]` is a Poisson ideal for the Darboux bracket.
Catalogue: qt-def-poisson-ideal. -/
theorem isPoissonIdeal_span_two : darboux4.IsPoissonIdeal (Ideal.span {C 2}) := by
  intro a ha b
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  have e : c * C 2 = (2 : ZMod 4) • c := by rw [smul_eq_C_mul, mul_comm]
  rw [e, map_smul, LinearMap.smul_apply, smul_eq_C_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

/-- The source's standing assumption fails here: `(ℤ/4)[x, y]` is not reduced (`2 ≠ 0`,
`2² = 0`), so it is the coordinate ring of no variety.
Catalogue: qt-def-poisson-ideal. -/
theorem not_isReduced_R4 : ¬ IsReduced R4 := by
  intro h
  have h0 : (C 2 : R4) = 0 := h.eq_zero _ ⟨2, by rw [← map_pow]; exact C_eq_zero.mpr (by decide)⟩
  exact absurd (C_eq_zero.mp h0) (by decide)

end PoissonOrderBasicWidening.PoissonIdeal
