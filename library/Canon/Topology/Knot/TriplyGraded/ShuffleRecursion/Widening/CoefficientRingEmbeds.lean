import Canon.Topology.Knot.TriplyGraded.ShuffleRecursion
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing

namespace TriplyGraded.ShuffleRecursionEmbedding

/-- In `ℤ[q, a, t]`, the element `1 - q` is not zero: its value at `q = a = t = 0` is `1`. -/
theorem one_sub_X_zero_ne_zero : (1 - MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ≠ 0 := by
  intro h
  have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (0 : ℤ))) h
  simp only [map_sub, map_one, MvPolynomial.eval_X, sub_zero, map_zero, one_ne_zero] at h0

/-- The ring `ℤ[q, a, t]` localised at `1 - q`, in which the module takes the values of the family
`f_v(q, a, t)`, embeds in the field of fractions of `ℤ[q, a, t]` (here `MvPolynomial (Fin 3) ℤ`,
with `q` the variable `X 0`): there is an injective ring map from the one to the other which is
the identity on `ℤ[q, a, t]` (it commutes with the two maps out of `ℤ[q, a, t]`). Since `1 - q`
is not zero, the localisation inverts only non-zero elements of a domain. -/
theorem exists_injective_ringHom_fractionRing :
    ∃ φ : Localization.Away (1 - MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) →+*
        FractionRing (MvPolynomial (Fin 3) ℤ),
      Function.Injective φ ∧ ∀ x : MvPolynomial (Fin 3) ℤ,
        φ (algebraMap (MvPolynomial (Fin 3) ℤ)
            (Localization.Away (1 - MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ)) x) =
          algebraMap (MvPolynomial (Fin 3) ℤ) (FractionRing (MvPolynomial (Fin 3) ℤ)) x := by
  have hginj : Function.Injective (algebraMap (MvPolynomial (Fin 3) ℤ)
      (FractionRing (MvPolynomial (Fin 3) ℤ))) :=
    IsFractionRing.injective (MvPolynomial (Fin 3) ℤ) (FractionRing (MvPolynomial (Fin 3) ℤ))
  have hg : IsUnit (algebraMap (MvPolynomial (Fin 3) ℤ) (FractionRing (MvPolynomial (Fin 3) ℤ))
      (1 - MvPolynomial.X 0)) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hginj).mpr one_sub_X_zero_ne_zero)
  have hloc : Function.Injective (algebraMap (MvPolynomial (Fin 3) ℤ)
      (Localization.Away (1 - MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ))) :=
    IsLocalization.injective (M := Submonoid.powers (1 - MvPolynomial.X 0)) _
      (powers_le_nonZeroDivisors_of_noZeroDivisors one_sub_X_zero_ne_zero)
  refine ⟨IsLocalization.Away.lift (1 - MvPolynomial.X 0) hg, ?_, fun x => ?_⟩
  · rw [IsLocalization.injective_iff_map_algebraMap_eq
      (Submonoid.powers (1 - MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ))]
    intro x y
    rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
    exact ⟨fun h => congrArg _ (hloc h), fun h => congrArg _ (hginj h)⟩
  · exact IsLocalization.Away.lift_eq (1 - MvPolynomial.X 0) hg x

end TriplyGraded.ShuffleRecursionEmbedding
