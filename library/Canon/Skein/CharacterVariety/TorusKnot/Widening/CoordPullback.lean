import Canon.Skein.CharacterVariety.TorusKnot

namespace Skein.WideningCoordPullback

open scoped MatrixGroups

/-- `SLRepRing.lift ρ` sends the generator `X_{g,i,j}` to the `(i, j)` entry of `ρ g`.

Catalogue: qt-con-pullback-of-sl2-c-characters-along-the-coordinate-projection. -/
theorem lift_mk_X {G : Type*} [Group G] {S : Type*} [CommRing S] [Algebra ℂ S]
    (ρ : G →* SL(2, S)) (g : G) (i j : Fin 2) :
    SLRepRing.lift (R := ℂ) ρ (Ideal.Quotient.mk (slRepIdeal ℂ 2 G) (MvPolynomial.X (g, i, j))) =
      (ρ g : Matrix (Fin 2) (Fin 2) S) i j :=
  MvPolynomial.aeval_X (R := ℂ)
    (fun y : G × Fin 2 × Fin 2 => (ρ y.1 : Matrix (Fin 2) (Fin 2) S) y.2.1 y.2.2) (g, i, j)

/-- The character of `ρ` takes the trace function of `g` to `tr ρ(g)`.

Catalogue: qt-con-pullback-of-sl2-c-characters-along-the-coordinate-projection. -/
theorem mk_characterTrace {G : Type*} [Group G] (ρ : G →* SL(2, ℂ)) (g : G) :
    SLnCharacterPoints.mk ρ (characterTrace ℂ 2 G g) =
      Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) ℂ) := by
  change SLRepRing.lift (R := ℂ) ρ
    (Matrix.trace (universalRep ℂ 2 G g : Matrix (Fin 2) (Fin 2) _)) = _
  simp only [Matrix.trace, Matrix.diag, map_sum]
  exact Finset.sum_congr rfl fun i _ => lift_mk_X ρ g i i

/-- Pulling back the character of `ρ` along `φ` gives the character of `ρ ∘ φ`.
See more: przytycki-sikora, p. 43, proof of Theorem 8.9.
Catalogue: qt-con-pullback-of-sl2-c-characters-along-the-coordinate-projection. -/
theorem comap_mk {G H : Type*} [Group G] [Group H] (φ : G →* H) (ρ : H →* SL(2, ℂ)) :
    SLnCharacterPoints.comap φ (SLnCharacterPoints.mk ρ) = SLnCharacterPoints.mk (ρ.comp φ) := by
  have key : (SLRepRing.lift (R := ℂ) ρ).comp
      (SLRepRing.lift (R := ℂ) ((universalRep ℂ 2 H).comp φ)) =
        SLRepRing.lift (R := ℂ) (ρ.comp φ) := by
    refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun ⟨g, i, j⟩ => ?_)
    show SLRepRing.lift (R := ℂ) ρ (SLRepRing.lift (R := ℂ) ((universalRep ℂ 2 H).comp φ)
      (Ideal.Quotient.mk _ (MvPolynomial.X (g, i, j)))) =
        SLRepRing.lift (R := ℂ) (ρ.comp φ) (Ideal.Quotient.mk _ (MvPolynomial.X (g, i, j)))
    rw [lift_mk_X ((universalRep ℂ 2 H).comp φ), lift_mk_X (ρ.comp φ)]
    exact lift_mk_X ρ (φ g) i j
  exact AlgHom.ext fun x => DFunLike.congr_fun key (x : SLRepRing ℂ 2 G)

/-- `h_{1,0} : ℤ² → ℤ²` swaps the coordinates: it sends `e₀` to `e₁` and `e₁` to `e₀`.
See more: przytycki-sikora, p. 43, proof of Theorem 8.9.
Catalogue: qt-con-pullback-of-sl2-c-characters-along-the-coordinate-projection. -/
theorem coordProjection_one_zero :
    coordProjection 2 1 0 (Multiplicative.ofAdd (Pi.single 0 1)) =
        Multiplicative.ofAdd (Pi.single 1 1) ∧
      coordProjection 2 1 0 (Multiplicative.ofAdd (Pi.single 1 1)) =
        Multiplicative.ofAdd (Pi.single 0 1) := by
  refine ⟨?_, ?_⟩ <;>
  · apply Multiplicative.toAdd.injective; funext k; fin_cases k <;> rfl

/-- `f_{1,0}` swaps the traces of the generators: `f_{1,0}(χ_ρ)(e₀) = tr ρ(e₁)`,
`f_{1,0}(χ_ρ)(e₁) = tr ρ(e₀)`.
See more: przytycki-sikora, p. 43, proof of Theorem 8.9.
Catalogue: qt-con-pullback-of-sl2-c-characters-along-the-coordinate-projection. -/
theorem coordPullback_one_zero_trace (ρ : Multiplicative (Fin 2 → ℤ) →* SL(2, ℂ)) :
    coordPullback 2 1 0 (SLnCharacterPoints.mk ρ)
        (characterTrace ℂ 2 _ (Multiplicative.ofAdd (Pi.single 0 1))) =
      Matrix.trace (ρ (Multiplicative.ofAdd (Pi.single 1 1)) : Matrix (Fin 2) (Fin 2) ℂ) ∧
    coordPullback 2 1 0 (SLnCharacterPoints.mk ρ)
        (characterTrace ℂ 2 _ (Multiplicative.ofAdd (Pi.single 1 1))) =
      Matrix.trace (ρ (Multiplicative.ofAdd (Pi.single 0 1)) : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp [coordPullback, comap_mk, mk_characterTrace, coordProjection_one_zero.1,
    coordProjection_one_zero.2]

/-- The source's assumption `s < t` fails at `(s, t) = (1, 0)`.
See more: przytycki-sikora, p. 43, proof of Theorem 8.9.
Catalogue: qt-con-pullback-of-sl2-c-characters-along-the-coordinate-projection. -/
theorem not_one_lt_zero : ¬ ((1 : Fin 2) < 0) := by
  decide

/-- Pulled back along the trivial homomorphism `ℤ² → ℤ²`, every character `χ_ρ` becomes the
trivial character.
See more: przytycki-sikora, p. 43, proof of Theorem 8.9.
Catalogue: qt-con-pullback-of-sl2-c-characters-along-the-coordinate-projection. -/
theorem comap_one_mk (ρ : Multiplicative (Fin 2 → ℤ) →* SL(2, ℂ)) :
    SLnCharacterPoints.comap (1 : Multiplicative (Fin 2 → ℤ) →* Multiplicative (Fin 2 → ℤ))
      (SLnCharacterPoints.mk ρ) = SLnCharacterPoints.mk 1 := by
  rw [comap_mk, MonoidHom.comp_one]

/-- The trivial homomorphism `ℤ² → ℤ²` is no coordinate projection `h_{s,t}`, whatever `s, t`.
See more: przytycki-sikora, p. 43, proof of Theorem 8.9.
Catalogue: qt-con-pullback-of-sl2-c-characters-along-the-coordinate-projection. -/
theorem coordProjection_ne_one (s t : Fin 2) :
    coordProjection 2 s t ≠ 1 := by
  intro h
  have h1 := congrArg (fun x : Multiplicative (Fin 2 → ℤ) => Multiplicative.toAdd x 0)
    (DFunLike.congr_fun h (Multiplicative.ofAdd (Pi.single s 1)))
  simp [coordProjection] at h1

end Skein.WideningCoordPullback
