/-
Proof of the theorem on the skein dimension and the character count of the fillings of the
figure-eight knot and of the torus knots `T(2,2n+1)`.
-/
import Canon.Bridge.Proofs.Skein.FigureEightFillingFinite
import Canon.Lemmas.Skein.DehnFillingCount.FigureEightCharacters
import Canon.Skein.DehnFillingCount.Proofs.CountAway
import Canon.Skein.DehnFillingCount.Proofs.Torus
import Canon.Skein.DehnFillingCount.Statements

/-!
# Skein modules of the fillings of `4₁` and `T(2,2n+1)`: the proof

The excluded slopes of the figure-eight knot are the four pairs `±(4, 1)`, `±(4, -1)`.  At every
other slope with `p ≠ 0` the skein module of the filling is finitely generated away from a
coefficient which does not vanish at `A = -1`, and its character ring is reduced and finite, so
its dimension is the number of characters.

## Main results

* `Skein.rank_skeinModule_fillings_eq_characterCount_proved`
-/

open scoped Manifold ContDiff LaurentPolynomial

universe u

namespace Skein

/-- **Skein dimension and character count for fillings of `4₁` and `T(2,2n+1)`**
(Detcherry–Kalfagianni–Sikora, Theorem 1.5), with the excluded slopes `±4`.

Route: departs from the paper. Gelca and Sain's basis of the skein module of the figure-eight
exterior is not used: an explicit peripheral element kills the empty skein and three generators, in
place of Lê's for two-bridge knots, are moved into its peripheral translates by a polynomial of
degree five in the meridian (`exists_figureEight_relations_coeffChange`, through the pairing with
coloured Jones sequences). By `moduleFinite_filling_of_figureEight_relations`, in place of
Detcherry's criterion, the module is finitely generated over `ℂ[A, A⁻¹]` with one coefficient
inverted, which is non-zero at `A = -1` by evaluation at characters
(`exists_finite_skeinModule_figureEight_surgery`). The dimension then follows as in the paper's
Theorem 1.1 (`Filling.finrank_eq_ncard_of_finite_away`), with
`Filling.exists_root_ncard_le_finrank` for the characters at roots of unity and
`exists_skeinModule_neg_one_equiv_charRing_proved` for the theorem of Przytycki and Sikora on
`A = -1`. The number of characters, which the paper takes from Boden and Curtis, and the
reducedness, its Theorem 5.5, are both `figureEightFilling_characters_of_abs_ne`. For `T(2,2n+1)`
the case `n ≥ 1` is Theorem 8.5 (`finrank_skeinModule_torusKnot_surgery_proved`), the case `n < 0`
follows from it by reversing the orientation and `n = 0` is that of lens spaces
(`Filling.finrank_skeinModule_torusKnot_surgery_int`). -/
theorem rank_skeinModule_fillings_eq_characterCount_proved :
    (∃ F : Set (ℤ × ℤ), F.Finite ∧ (∀ q : ℤ, (1, q) ∉ F ∧ (-1, q) ∉ F) ∧
      ∀ p q : ℤ, IsCoprime p q → p ≠ 0 → (p, q) ∉ F → (-p, -q) ∉ F →
        ∀ (T : Knot.Tube Knot.figureEight.toSphere), T.IsZeroFramed →
        ∀ (M : Type u) [TopologicalSpace M] [T2Space M]
          [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
          (oM : Manifold.Orientation (𝓡 3) M),
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM →
          ∀ x : M,
            (CharacterVariety.characterSet (FundamentalGroup M x)).Finite ∧
              FiniteDimensional (RatFunc ℚ)
                (SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) ∧
              Module.finrank (RatFunc ℚ)
                  (SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
                (CharacterVariety.characterSet (FundamentalGroup M x)).ncard ∧
              ((CharacterVariety.characterSet (FundamentalGroup M x)).ncard : ℚ) =
                figureEightFillingCount p q + 1 + ⌊(|p| : ℚ) / 2⌋) ∧
    (∀ n p q : ℤ, IsCoprime p q → p ≠ 0 → p ≠ (4 * n + 2) * q →
      (¬ (4 : ℤ) ∣ p ∨ Int.gcd p (2 * n + 1) = 1) →
        ∀ (h : Int.gcd 2 (2 * n + 1) = 1) (T : Knot.Tube (Knot.torusKnot 2 (2 * n + 1) h)),
          T.IsZeroFramed →
        ∀ (M : Type u) [TopologicalSpace M] [T2Space M]
          [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
          (oM : Manifold.Orientation (𝓡 3) M),
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM →
          ∀ x : M,
            (CharacterVariety.characterSet (FundamentalGroup M x)).Finite ∧
              FiniteDimensional (RatFunc ℚ)
                (SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) ∧
              Module.finrank (RatFunc ℚ)
                  (SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
                (CharacterVariety.characterSet (FundamentalGroup M x)).ncard ∧
              ((CharacterVariety.characterSet (FundamentalGroup M x)).ncard : ℚ) =
                torusKnotFillingCount n p q + 1 + ⌊(|p| : ℚ) / 2⌋) := by
  refine ⟨⟨{(4, 1), (4, -1), (-4, 1), (-4, -1)}, Set.toFinite _, fun q => by simp,
    fun p q hpq hp hF _ T hT M _ _ _ _ oM hM x => ?_⟩,
    fun n p q hpq hp hs h4 h T hT M _ _ _ _ oM hM x =>
      Filling.finrank_skeinModule_torusKnot_surgery_int n hpq hp hs h4 h T hT hM x⟩
  have h4 : |p| ≠ 4 * |q| := fun h => by
    have hdvd : q ∣ p := by
      rw [← abs_dvd_abs, h]
      exact Dvd.intro_left 4 rfl
    have hu := Int.isUnit_iff.1 (hpq.isUnit_of_dvd' hdvd dvd_rfl)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hF
    rcases hu with rfl | rfl <;> rcases abs_cases p with ⟨hp1, -⟩ | ⟨hp1, -⟩ <;>
      rw [hp1] at h <;> simp at h <;> omega
  obtain ⟨hfin, hcount, hfd, hle⟩ :=
    figureEightFilling_characters_of_abs_ne hpq hp h4 T hT oM hM x
  obtain ⟨d, hd, hmod⟩ := exists_finite_skeinModule_figureEight_surgery hp h4 hT hM
  obtain ⟨-, h2, h3⟩ := Filling.finrank_eq_ncard_of_finite_away x hM d hd hmod hle
  exact ⟨hfin, h2, h3, hcount⟩

end Skein
