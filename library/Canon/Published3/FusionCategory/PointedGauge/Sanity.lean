import Canon.GroupCohomology.AbelianCohomology
import Canon.Published3.FusionCategory.PointedFSymbols
import Canon.Published3.FusionCategory.PointedGauge
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Tests for gauge transformations

An abelian 3-cocycle consists of an associator `ω` and of the scalars `R b a`, by which the exchange
of `a` and `b` acts.  On such pairs the two gauge transformations by `u` are the division by the
abelian coboundary of `u`, so they give an abelian 3-cocycle of the same class.  The F-symbols of
the new cocycle come from the old ones by the formula for a change of basis vectors.  The exchange
of two equal labels and the double exchange do not change.
-/

namespace Published3.PointedGaugeSanity

open groupCohomology

section Cocycle

variable {G A : Type*} [CommGroup G] [CommGroup A]

/-- The gauge transformations divide an abelian 3-cocycle by the coboundary of `u`. -/
theorem gauge_eq_div (u : G → G → A) (z : mulAbelianCocycles₃ G A) :
    (gaugeAssociator u z.1.1, fun a b => gaugeBraiding u (fun a b => z.1.2 b a) b a) =
      (z / mulAbelianCoboundary₃ u).1 := by
  refine Prod.ext (funext fun a => funext fun b => funext fun c => ?_)
    (funext fun a => funext fun b => ?_)
  · change u a b * u (a * b) c * z.1.1 a b c / (u b c * u a (b * c)) =
      z.1.1 a b c / (u b c / u (a * b) c * u a (b * c) / u a b)
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  · change u a b * z.1.2 a b / u b a = z.1.2 a b / (u b a / u a b)
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel

/-- The result is an abelian 3-cocycle. -/
theorem isAbelianMulCocycle₃_gauge (u : G → G → A) {ω : G → G → G → A} {R : G → G → A}
    (h : IsAbelianMulCocycle₃ ω fun a b => R b a) :
    IsAbelianMulCocycle₃ (gaugeAssociator u ω) fun a b => gaugeBraiding u R b a := by
  have h1 := (⟨(ω, fun a b => R b a), h⟩ / mulAbelianCoboundary₃ u : mulAbelianCocycles₃ G A).2
  rw [← gauge_eq_div] at h1
  exact h1

omit [CommGroup G] in
/-- The exchange of equal labels and the double exchange are invariant. -/
theorem gaugeBraiding_invariants (u R : G → G → A) (a b : G) :
    gaugeBraiding u R a a = R a a ∧
      gaugeBraiding u R a b * gaugeBraiding u R b a = R a b * R b a := by
  simp only [gaugeBraiding]
  constructor <;>
  · apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel

/-- Changing the basis vectors by `u` and then by `v` is changing them by `v * u`. -/
theorem gauge_gauge (u v R : G → G → A) (ω : G → G → G → A) :
    gaugeAssociator v (gaugeAssociator u ω) = gaugeAssociator (v * u) ω ∧
      gaugeBraiding v (gaugeBraiding u R) = gaugeBraiding (v * u) R := by
  refine ⟨funext fun a => funext fun b => funext fun c => ?_,
    funext fun a => funext fun b => ?_⟩ <;>
  · simp only [gaugeAssociator, gaugeBraiding, Pi.mul_apply]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel

end Cocycle

/-- The source's formula: with `Γ a b` multiplying the basis vector of the fusion of `a` and `b`,
the F-symbol at the inner labels `e` and `f` is multiplied by `Γ a b * Γ e c` and divided by
`Γ b c * Γ a f`. -/
theorem F_gaugeAssociator {k G : Type*} [CommRing k] [Group G] [Fintype G] [DecidableEq G]
    (Γ : G → G → kˣ) (ω : G → G → G → kˣ) (hω : IsNormalizedMulCocycle₃ ω)
    (hω' : IsNormalizedMulCocycle₃ (gaugeAssociator Γ ω)) (a b c d e f : G) :
    (pointedFSymbolSystem (gaugeAssociator Γ ω) hω').F a b c d e f =
      Γ a b * Γ e c * (pointedFSymbolSystem ω hω).F a b c d e f * ↑(Γ b c)⁻¹ * ↑(Γ a f)⁻¹ := by
  by_cases h : a * b = e ∧ b * c = f ∧ a * b * c = d
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [pointedFSymbolSystem, and_self, if_true, gaugeAssociator, ← Units.val_mul,
      div_eq_mul_inv, mul_inv, mul_assoc]
  · simp only [pointedFSymbolSystem, if_neg h, mul_zero, zero_mul]

/-- Values for the monoid of natural numbers and `u a b = a + 2 b + 1`. -/
theorem gauge_values :
    gaugeAssociator (fun a b : ℕ => (a + 2 * b + 1 : ℚ)) (fun _ _ _ => 7) 2 3 5 = 51 / 22 ∧
      gaugeBraiding (fun a b : ℕ => (a + 2 * b + 1 : ℚ)) (fun _ _ => 5) 2 3 = 40 / 9 := by
  norm_num [gaugeAssociator, gaugeBraiding]

end Published3.PointedGaugeSanity
