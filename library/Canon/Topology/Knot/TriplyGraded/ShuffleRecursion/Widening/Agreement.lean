import Canon.Topology.Knot.TriplyGraded.ShuffleRecursion
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing

namespace TriplyGraded.ShuffleRecursionAgreement

/-- The ring of values of `eliasHogancampFamily`, `ℤ[q, a, t]` localised at `1 - q`, embeds in
`ℚ(q, a, t)`, the field of fractions of `MvPolynomial (Fin 3) ℚ`, by an injective ring map sending
the images of `X 0, X 1, X 2` (that is `q, a, t`) to `X 0, X 1, X 2`. -/
theorem exists_injective_ringHom_ratFunc :
    ∃ φ : Localization.Away (1 - MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) →+*
        FractionRing (MvPolynomial (Fin 3) ℚ),
      Function.Injective φ ∧ ∀ i : Fin 3,
        φ (algebraMap (MvPolynomial (Fin 3) ℤ)
            (Localization.Away (1 - MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ))
            (MvPolynomial.X i)) =
          algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))
            (MvPolynomial.X i) := by
  let g : MvPolynomial (Fin 3) ℤ →+* FractionRing (MvPolynomial (Fin 3) ℚ) :=
    (algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))).comp
      (MvPolynomial.map (Int.castRingHom ℚ))
  have hginj : Function.Injective g :=
    (IsFractionRing.injective (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))).comp
      (MvPolynomial.map_injective _ Int.cast_injective)
  have hne : (1 - MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ≠ 0 := by
    intro h
    have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (0 : ℤ))) h
    simp only [map_sub, map_one, MvPolynomial.eval_X, sub_zero, map_zero, one_ne_zero] at h0
  have hg : IsUnit (g (1 - MvPolynomial.X 0)) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff g hginj).mpr hne)
  have hloc : Function.Injective (algebraMap (MvPolynomial (Fin 3) ℤ)
      (Localization.Away (1 - MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ))) :=
    IsLocalization.injective (M := Submonoid.powers (1 - MvPolynomial.X 0)) _
      (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  refine ⟨IsLocalization.Away.lift (1 - MvPolynomial.X 0) hg, ?_, fun i => ?_⟩
  · rw [IsLocalization.injective_iff_map_algebraMap_eq
      (Submonoid.powers (1 - MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ))]
    intro x y
    rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
    exact ⟨fun h => congrArg g (hloc h), fun h => congrArg _ (hginj h)⟩
  · rw [IsLocalization.Away.lift_eq]
    simp only [g, RingHom.comp_apply, MvPolynomial.map_X]

end TriplyGraded.ShuffleRecursionAgreement
