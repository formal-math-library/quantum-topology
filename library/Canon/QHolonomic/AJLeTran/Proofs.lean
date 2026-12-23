/-
The proof of the theorem of Lê and Tran on the AJ conjecture.
-/
import Canon.QHolonomic.AJLeTran.Statements
import Canon.Bridge.Proofs.Hyperbolic.KnotClasses
import Canon.Bridge.Proofs.Knot.DoubleTwist
import Canon.Bridge.Proofs.Knot.Pretzel
import Canon.Bridge.Proofs.Skein.LocalizedSkein
import Canon.Bridge.Proofs.Knot.TwoBridgeRational
import Canon.Bridge.Proofs.Manifold3.LensClassification
import Canon.Bridge.Proofs.QHolonomic.KnotGroup
import Canon.Bridge.Proofs.QHolonomic.LeTran
import Canon.Bridge.Proofs.QHolonomic.TwoBridgeNames
import Canon.Lemmas.Knot.BranchedCoverUnique
import Canon.Other.Proofs.KnotPolynomial.AJProperty.LeTran.Proofs

/-!
# The Lê–Tran theorem on the AJ conjecture: proof

The two parts of the theorem and the irreducibility of the families of two-bridge knots follow
from `Canon.KnotPolynomial.hasAJProperty_leTran_proved`, read through the comparisons of knots,
coloured Jones functions, A-polynomials, character rings and skein modules.

## Main results

* `QHolonomic.exists_isTwoBridgeOfType_of_isTwoBridge`: the name of a two-bridge knot by its
  branched double cover is, up to hand, that by its rational tangle.
* `QHolonomic.aj_leTran_proved`
-/

open scoped Manifold

namespace QHolonomic

open LaurentPolynomial

/- With the imports of this file Lean finds other instances than the statement file does for
`IsDomain ℂ`, for unique sums in `ℤ` and for the faithful action of `ℂ[t, t⁻¹]` on itself. The
instances of the statement file get priority, so that the theorem below has the
type of the statement term for term. -/
attribute [local instance 2000] instIsDomain TwoUniqueSums.of_covariant_left
  Module.Free.instFaithfulSMulOfNontrivial Module.Free.self

variable {p : ℕ}

/-- A two-bridge knot `b(p, b)` is, up to hand, the closure of the rational tangle of that name. -/
theorem exists_isTwoBridgeOfType_of_isTwoBridge
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {b : ℤ} (hp : Odd p) (h : Knot.IsTwoBridge p b K) :
    1 < p ∧ ∃ K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, K.IsotopicB K₀.toSphere ∧
      (K₀.toPeriodOneKnot.1.IsTwoBridgeOfType p b ∨
        K₀.toPeriodOneKnot.1.IsTwoBridgeOfType p (-b)) := by
  obtain ⟨hp1, K₀, n, hiso, -, -, hty'⟩ := h.exists_isTwoBridgeOfType hp
  refine ⟨hp1, K₀, hiso, ?_⟩
  obtain ⟨m, hty⟩ : ∃ m : ℤ, K₀.toPeriodOneKnot.1.IsTwoBridgeOfType p m := by
    rcases hty' with h' | h' <;> exact ⟨_, h'⟩
  obtain ⟨hm, K₂, hiso₂, -, π', hπ'⟩ := Knot.isTwoBridge_toSphere_of_isTwoBridgeOfType hp1 hp hty
  obtain ⟨hb, K₁, hiso₁, -, π, hπ⟩ := h
  obtain ⟨e⟩ := Knot.Link.nonempty_homeomorph_of_isDoubleBranchedCover_of_isotopic
    (hiso₂.symm.trans (hiso.symm.trans hiso₁)) hπ' hπ
  exact hty.of_modEq (Manifold3.LensSpace.modEq_of_homeomorph hp.pos hm hb e)

/-- The theorem of Lê and Tran on the AJ conjecture.

Route: the proof of Lê and Tran, in `Canon.KnotPolynomial.hasAJProperty_leTran_proved`. That the
recurrence ideal is not zero, cited from Garoufalidis and Lê, is
`ColoredJones.IsJonesFunction.exists_recurrence`. For their Theorem 1, the curve of characters
through the discrete faithful representation, cited from Thurston and from Culler and Shalen, is
`Canon.exists_holonomyFamily` with `Canon.CharacterVariety.exists_curveModel`; the theorem of
Dunfield, that its restriction to the boundary torus is birational, is
`Canon.IsTube.exists_finset_character_eq`; the skein module at `t = -1`, cited from Bullock and from
Przytycki and Sikora, is used in `Canon.Knot.exists_span_of_character_count`, and the action of the
peripheral skeins, cited from Frohman, Gelca and Lofaro, in
`Canon.Knot.mEssentiallyEqual_reduceAtNegOne_of_span`; the factor `L - 1` of the A-polynomial, cited
from Cooper, Culler, Gillet, Long and Shalen, is
`Canon.CharacterVariety.exists_isReducedKnotAPolynomial`, and that of the recurrence polynomial,
cited from Lê, is `Canon.eval_one_reduceAtNegOne`. For their Theorem 2, the theorems of Lê on the
character rings, skein modules and recurrences of two-bridge knots are
`Canon.CharacterVariety.isReduced_characterRing_of_represents`,
`Canon.PlatModel.finite_aeval_meridian_twistWord` and `Canon.two_le_natDegree_of_isTwoBridgeOfType`;
the three families, cited from Macasieb, Petersen and van Luijk, from Burde and from the appendix,
are `Canon.CharacterVariety.ncard_componentIdeals_of_isDoubleTwist`,
`Canon.CharacterVariety.ncard_componentIdeals_of_isTwoBridgeOfType_three` and
`Canon.CharacterVariety.ncard_componentIdeals_of_isTwoBridgeOfType_prime`; the characters of the
pretzel knots, cited from Mattman, and their character ring are
`Canon.PretzelTwoThree.componentIdeals_of_mulEquiv`, and their skein modules are
`Canon.PretzelTwoThree.localizedSkeinModule_modelKnot_finite_of_three_le` and
`Canon.PretzelTwoThree.localizedSkeinModule_modelKnot_finite_of_neg`. The comparison with the
notions of the statement is `Skein.OtherBridge.hasFiniteLocalizedSkeinModule_iff_of_isotopicB`,
`Knot.isReduced_characterRing_iff`, `Knot.hasAbelianAndNonabelianComponent_iff` and
`QHolonomic.isMEssentiallyEqual_of_hasAJProperty`.
Departures: instead of the ideals of the quantum torus and the surjectivity of the peripheral map,
counting characters bounds the rank of the localised skein module, and that bounds the recurrence
polynomial. That its degree does not drop at `t = -1` comes from an annihilator that keeps its top
coefficient there (`Canon.KnotPolynomial.map_reduceAtNegOne_dvd`), not from the symmetry of the
recurrence ideal cited from Garoufalidis. That the recurrences of the pretzel knots have degree
above one comes from a semi-adequate diagram (`Canon.Knot.exists_semiAdequate_of_isPretzel`), not
from the breadth of the coloured Jones function cited from Garoufalidis. Their characters are
found with a resultant. Their complements are handled by an isotopy to a model
(`Canon.Knot.IsPretzel.isIsotopicUnoriented_modelKnot`), not by the theorem of Gordon and Luecke;
for the `(-2, 3, 2n + 1)` knots with `n ≤ -1`, where the bounds on degrees, as we read them, do not apply, twist
recursions replace them. A two-bridge knot is named here by its branched double cover, so the
classification of lens spaces, `Manifold3.LensSpace.modEq_of_homeomorph`, compares its names with
those of the rational tangles. The existence of the data is proved, not assumed. -/
theorem aj_leTran_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (t : ℂ[T;T⁻¹]ˣ) (ht : (t : ℂ[T;T⁻¹]) = T 1) :
    (∃ J : ℤ → ℂ[T;T⁻¹], ColoredJones.IsJonesFunction K J) ∧
    (∀ J : ℤ → ℂ[T;T⁻¹], ColoredJones.IsJonesFunction K J →
      (∃ P : Skein.QuantumTorus ℂ[T;T⁻¹] t Skein.detForm, P ≠ 0 ∧ P ∈ recurrenceIdeal t J) ∧
      ∃ α : Polynomial (Polynomial ℂ[T;T⁻¹]), IsRecurrencePolynomial t J α) ∧
    (∃ (x : K.complement) (μ ℓ : FundamentalGroup K.complement x),
      Knot.IsPeripheralPair K μ ℓ) ∧
    (∃ A : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K A) ∧
    ∀ J : ℤ → ℂ[T;T⁻¹], ColoredJones.IsJonesFunction K J →
    ∀ α : Polynomial (Polynomial ℂ[T;T⁻¹]), IsRecurrencePolynomial t J α →
    ∀ A : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K A →
    ∀ x : K.complement,
    (K.IsHyperbolic →
      (∃ C : Set (CharacterVariety.characterSet (FundamentalGroup K.complement x)),
        C ≠ CharacterVariety.abelianCharacters (FundamentalGroup K.complement x) ∧
        AlgebraicSet.irreducibleComponents
            (CharacterVariety.characterCoordinateRing (FundamentalGroup K.complement x)) =
          {CharacterVariety.abelianCharacters (FundamentalGroup K.complement x), C}) →
      IsReduced (CharacterVariety.CharRing ℂ (FundamentalGroup K.complement x)) →
      Skein.HasFiniteLocalizedSkeinModule K → 1 < α.natDegree →
      IsMEssentiallyEqual (α.map (Polynomial.mapRingHom (eval₂ (RingHom.id ℂ) (-1))))
        (MvPolynomial.aeval ![Polynomial.X, Polynomial.C Polynomial.X] A)) ∧
    (K.IsHyperbolic →
      ((∃ n : ℤ, Knot.IsPretzel [-2, 3, 6 * n + 1] K ∨ Knot.IsPretzel [-2, 3, 6 * n - 1] K) ∨
        (∃ (p : ℕ) (b : ℤ), Odd p ∧ Odd b ∧ IsCoprime (p : ℤ) b ∧ Knot.IsTwoBridge p b K) ∧
          ∃ C : Set (CharacterVariety.characterSet (FundamentalGroup K.complement x)),
            C ≠ CharacterVariety.abelianCharacters (FundamentalGroup K.complement x) ∧
            AlgebraicSet.irreducibleComponents
                (CharacterVariety.characterCoordinateRing (FundamentalGroup K.complement x)) =
              {CharacterVariety.abelianCharacters (FundamentalGroup K.complement x), C}) →
      (∃ C : Set (CharacterVariety.characterSet (FundamentalGroup K.complement x)),
        C ≠ CharacterVariety.abelianCharacters (FundamentalGroup K.complement x) ∧
        AlgebraicSet.irreducibleComponents
            (CharacterVariety.characterCoordinateRing (FundamentalGroup K.complement x)) =
          {CharacterVariety.abelianCharacters (FundamentalGroup K.complement x), C}) ∧
      IsReduced (CharacterVariety.CharRing ℂ (FundamentalGroup K.complement x)) ∧
      Skein.HasFiniteLocalizedSkeinModule K ∧ 1 < α.natDegree ∧
      IsMEssentiallyEqual (α.map (Polynomial.mapRingHom (eval₂ (RingHom.id ℂ) (-1))))
        (MvPolynomial.aeval ![Polynomial.X, Polynomial.C Polynomial.X] A)) ∧
    (K.IsHyperbolic →
      ((∃ k l : ℤ, k ≠ l ∧ Knot.IsDoubleTwist k l K) ∨
        (∃ p : ℕ, Odd p ∧ Nat.Coprime p 3 ∧ Knot.IsTwoBridge p 3 K) ∨
        ∃ (p : ℕ) (b : ℤ), p.Prime ∧ Odd p ∧ Odd b ∧ 0 < b ∧ b < p ∧
          Int.gcd (((p : ℤ) - 1) / 2) ((b - 1) / 2) = 1 ∧ Knot.IsTwoBridge p b K) →
      (∃ (p : ℕ) (b : ℤ), Odd p ∧ Odd b ∧ IsCoprime (p : ℤ) b ∧ Knot.IsTwoBridge p b K) ∧
        ∃ C : Set (CharacterVariety.characterSet (FundamentalGroup K.complement x)),
          C ≠ CharacterVariety.abelianCharacters (FundamentalGroup K.complement x) ∧
          AlgebraicSet.irreducibleComponents
              (CharacterVariety.characterCoordinateRing (FundamentalGroup K.complement x)) =
            {CharacterVariety.abelianCharacters (FundamentalGroup K.complement x), C}) := by
  obtain ⟨part1, part2, part3⟩ := Canon.KnotPolynomial.hasAJProperty_leTran_proved
  refine ⟨ColoredJones.exists_isJonesFunction ℂ K, fun J hJ => hJ.exists_recurrence t ht,
    Knot.exists_basePoint_isPeripheralPair K, Knot.exists_isAPolynomial K,
    fun J hJ α hα A hA x => ⟨?_, ?_, ?_⟩⟩
  · intro hH hC hR hF hdeg
    obtain ⟨K₀, D, hiso, -⟩ := Knot.exists_isotopicB_represents K
    have hH' := (hH.isHyperbolicKnot_and_hasHyperbolicVolume hiso.symm).1
    exact isMEssentiallyEqual_of_hasAJProperty hiso
      (part1 K₀.toPeriodOneKnot hH'
        ((Knot.hasAbelianAndNonabelianComponent_iff hiso.symm x).2 hC)
        ((Knot.isReduced_characterRing_iff hiso.symm x).2 hR)
        ((Skein.OtherBridge.hasFiniteLocalizedSkeinModule_iff_of_isotopicB hiso).1 hF)
        (hJ.exists_recurrence_one_lt ht hα hiso hdeg)) hJ ht hα hA
  · intro hH hfam
    obtain ⟨K₀, hiso, hfam'⟩ : ∃ K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K₀.toSphere ∧
        ((∃ n : ℤ, K₀.toPeriodOneKnot.IsPretzel [-2, 3, 6 * n + 1] ∨
            K₀.toPeriodOneKnot.IsPretzel [-2, 3, 6 * n - 1]) ∨
          (K₀.toPeriodOneKnot.1.IsTwoBridge ∧
            ∀ y : ↥(K₀.toPeriodOneKnot.1.sphereImage)ᶜ, (Canon.CharacterVariety.componentIdeals
              (Canon.knotGroup K₀.toPeriodOneKnot.1.sphereImage y)).ncard = 2)) := by
      rcases hfam with ⟨n, h | h⟩ | ⟨⟨p, b, hp, -, -, h⟩, hC⟩
      · obtain ⟨K₀, hiso, h'⟩ := h.exists_isotopicB_two_three (by omega)
        exact ⟨K₀, hiso, .inl ⟨n, .inl h'⟩⟩
      · obtain ⟨K₀, hiso, h'⟩ := h.exists_isotopicB_two_three (by omega)
        exact ⟨K₀, hiso, .inl ⟨n, .inr h'⟩⟩
      · obtain ⟨-, K₀, m, hiso, -, -, ⟨l, hl, -⟩ | ⟨l, hl, -⟩⟩ := h.exists_isTwoBridgeOfType hp
        all_goals exact ⟨K₀, hiso, .inr ⟨⟨l, hl⟩, Knot.ncard_componentIdeals_eq_two hiso.symm x hC⟩⟩
    have hH' := (hH.isHyperbolicKnot_and_hasHyperbolicVolume hiso.symm).1
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := part2 K₀.toPeriodOneKnot hH' hfam'
    exact ⟨(Knot.hasAbelianAndNonabelianComponent_iff hiso.symm x).1 h₁,
      (Knot.isReduced_characterRing_iff hiso.symm x).1 h₂,
      (Skein.OtherBridge.hasFiniteLocalizedSkeinModule_iff_of_isotopicB hiso).2 h₃,
      hJ.one_lt_natDegree ht hα hiso h₄,
      isMEssentiallyEqual_of_hasAJProperty hiso h₅ hJ ht hα hA⟩
  · intro hH hfam
    obtain ⟨K₀, hiso, hfam', hname⟩ : ∃ K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K₀.toSphere ∧
        ((∃ k l : ℤ, k ≠ l ∧ K₀.toPeriodOneKnot.1.IsDoubleTwist k l) ∨
          (∃ p : ℕ, Odd p ∧ p.Coprime 3 ∧ 3 < p ∧
            (K₀.toPeriodOneKnot.1.IsTwoBridgeOfType p 3 ∨
              K₀.toPeriodOneKnot.1.IsTwoBridgeOfType p (-3))) ∨
          ∃ p m : ℕ, p.Prime ∧ Odd p ∧ Odd m ∧ m < p ∧ p.Coprime m ∧
            Nat.gcd ((p - 1) / 2) ((m - 1) / 2) = 1 ∧
              (K₀.toPeriodOneKnot.1.IsTwoBridgeOfType p m ∨
                K₀.toPeriodOneKnot.1.IsTwoBridgeOfType p (-m))) ∧
        (∃ (p : ℕ) (b : ℤ), Odd p ∧ Odd b ∧ IsCoprime (p : ℤ) b ∧ Knot.IsTwoBridge p b K) := by
      rcases hfam with ⟨k, l, hkl, h⟩ | ⟨p, hp, hp3, h⟩ | ⟨p, b, hpr, hp, hb, hb0, hbp, hg, h⟩
      · obtain ⟨K₀, hiso, h'⟩ := h.exists_knot_isotopicB_toSphere
        have hH' := (hH.isHyperbolicKnot_and_hasHyperbolicVolume hiso.symm).1
        obtain ⟨hk, hl⟩ := Canon.Knot.two_le_natAbs_of_isHyperbolicKnot h' hH'
        obtain ⟨p, m, hp, hp1, hm, hty⟩ :=
          Canon.Link.IsDoubleTwist.exists_isTwoBridgeOfType h' hk hl
        obtain ⟨hc, K₂, hK₂, hbr, hπ⟩ := Knot.isTwoBridge_toSphere_of_isTwoBridgeOfType hp1 hp hty
        obtain ⟨b, hb, hpb, hK⟩ := Knot.exists_odd_name_of_isTwoBridge hp
          (show Knot.IsTwoBridge p m K from ⟨hc, K₂, hiso.trans hK₂, hbr, hπ⟩)
        exact ⟨K₀, hiso, .inl ⟨k, l, hkl, h'⟩, p, b, hp, hb, hpb, hK⟩
      · obtain ⟨hp1, K₀, hiso, h'⟩ := exists_isTwoBridgeOfType_of_isTwoBridge hp h
        refine ⟨K₀, hiso, .inr (.inl ⟨p, hp, hp3, ?_, h'⟩), p, 3, hp, by decide, h.1, h⟩
        rcases hp with ⟨i, rfl⟩
        have : 2 * i + 1 ≠ 3 := fun e => by rw [e] at hp3; norm_num at hp3
        omega
      · obtain ⟨hp1, K₀, hiso, h'⟩ := exists_isTwoBridgeOfType_of_isTwoBridge hp h
        lift b to ℕ using hb0.le
        have hb' : Odd b := by exact_mod_cast hb
        refine ⟨K₀, hiso, .inr (.inr ⟨p, b, hpr, hp, hb', by omega, ?_, ?_, h'⟩),
          p, b, hp, hb, h.1, h⟩
        · exact Nat.coprime_of_lt_prime hb'.pos.ne' (by omega) hpr
        · rw [← hg, ← Int.gcd_natCast_natCast]
          congr 1 <;> omega
    have hH' := (hH.isHyperbolicKnot_and_hasHyperbolicVolume hiso.symm).1
    obtain ⟨htwo, h2⟩ := part3 K₀.toPeriodOneKnot hH' hfam'
    exact ⟨hname, (Knot.hasAbelianAndNonabelianComponent_iff hiso.symm x).1
      (Canon.Knot.characterConditions_of_isTwoBridge htwo hH' h2).1⟩

end QHolonomic
