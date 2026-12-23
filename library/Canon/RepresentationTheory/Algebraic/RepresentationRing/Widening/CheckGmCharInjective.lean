import Canon.RepresentationTheory.Algebraic.RepresentationRing
import Canon.RepresentationTheory.Algebraic.RepresentationRing.Sanity
import Canon.RepresentationTheory.Algebraic.RepresentationRing.Widening.CheckCharacterHom

open CategoryTheory

namespace RepresentationRingGmCharInjective

/-- For a field `k` that is algebraically closed of characteristic `0`, the map sending `n : ℤ`
to the class `[χ_n]` of the character `χ_n : t ↦ t ^ n` of `G_m(k)` in the Grothendieck ring of
finite-dimensional representations of `G_m(k)` is injective: distinct integers give distinct
classes.
Catalogue: rt-def-representation-ring-2. -/
theorem gmChar_class_injective (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    Function.Injective fun n : ℤ =>
      (FDRep.ExactGrothendieckRing.of (FDRep.of (RepresentationRingSanity.gmChar k n)) :
        FDRep.ExactGrothendieckRing k (HopfAlgebra.Points k (LaurentPolynomial k) k)) := by
  intro m n h
  obtain ⟨φ, hφ⟩ := RepresentationRingCharacterHom.exists_characterHom k
    (HopfAlgebra.Points k (LaurentPolynomial k) k)
  have hc := congrArg φ h
  simp only [hφ] at hc
  let u : kˣ := Units.mk0 2 two_ne_zero
  let f : LaurentPolynomial k →ₐ[k] k :=
    { LaurentPolynomial.eval₂ (RingHom.id k) u with
      commutes' := fun r => by
        simp [← LaurentPolynomial.C_eq_algebraMap] }
  let g := HopfAlgebra.Points.ofAlgHom k (LaurentPolynomial k) f
  have hχ : ∀ j : ℤ,
      (FDRep.of (RepresentationRingSanity.gmChar k j)).character g = (((2 : ℚ) ^ j : ℚ) : k) := by
    intro j
    change LinearMap.trace k k (f (LaurentPolynomial.T j) • (1 : Module.End k k)) = _
    rw [map_smul, LinearMap.trace_one, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]
    change LaurentPolynomial.eval₂ (RingHom.id k) u (LaurentPolynomial.T j) = _
    rw [LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Rat.cast_zpow, Rat.cast_ofNat]
    rfl
  have h2 := congrFun hc g
  rw [hχ, hχ] at h2
  exact zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num) (Rat.cast_injective h2)

end RepresentationRingGmCharInjective
