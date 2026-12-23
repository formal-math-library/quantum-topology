/-
The conclusion of the modularity theorem, knot by knot of the table.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.FiveTwo
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFive.Assembly
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFour.Assembly
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Assembly
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Assembly
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Assembly
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixOne.Assembly
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Assembly
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixTwo.Assembly
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Table
import Canon.VolumeConjecture.Modularity.Proofs.FigureEight.Case
import Canon.VolumeConjecture.Modularity.Proofs.KnotTransfer
import Canon.VolumeConjecture.Modularity.Proofs.TableFiveTwo

/-!
# Modularity, knot by knot of the table

A hyperbolic knot with crossing number at most seven other than `7_2` is the figure-eight knot, or
is presented by one of the words of the table for `5_2`, …, `7_7`.  For these words the Kashaev
invariant has its expansion, so the theorem follows from expansions at every cusp and absence of
zeros.

## Main results

* `VolumeConjecture.ModularityAux.hasKashaevExpansion_of_isClosureKnot`
* `VolumeConjecture.ModularityAux.exists_modularity_of_table`
-/

noncomputable section

open scoped Manifold MatrixGroups Real

open Complex Filter Asymptotics Metric

namespace VolumeConjecture.ModularityAux

open Expansion Expansion.SignedWord

attribute [local instance 0] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 TopCat.of.chartedSpace

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The words of the table for `5_2` to `7_7`, without those of `7_2`. -/
def modularTable : List (Σ m : ℕ, List (Fin (m - 1) × Bool)) :=
  tableBraidsFive ++ tableBraidsSix ++ tableBraidsSeven.drop 2

/-- The words for which the expansions of `6_1`, `6_2`, `6_3` are proved, once for each word of
the table. -/
def provedBraidsSix : List (Σ m : ℕ, List (Fin (m - 1) × Bool)) := [
  ⟨4, Canon.SixOne.word⟩, ⟨4, Canon.SixOne.word⟩,
  ⟨3, Expansion.SixTwo.word⟩, ⟨3, Expansion.SixTwo.word⟩,
  ⟨3, Expansion.SixThree.braidWord⟩, ⟨3, Expansion.SixThree.braidWord⟩]

/-- The words for which the expansions of `7_3`, …, `7_7` are proved, once for each word of the
table. -/
def provedBraidsSeven : List (Σ m : ℕ, List (Fin (m - 1) × Bool)) := [
  ⟨3, Expansion.SevenThree.braidWord⟩, ⟨3, Expansion.SevenThree.braidWord⟩,
  ⟨4, Expansion.SevenFour.word⟩, ⟨4, Expansion.SevenFour.word⟩,
  ⟨3, Expansion.SevenFive.word⟩, ⟨3, Expansion.SevenFive.word⟩,
  ⟨4, Expansion.SevenSix.word⟩, ⟨4, Expansion.SevenSix.word⟩,
  ⟨4, Expansion.SevenSeven.word⟩, ⟨4, Expansion.SevenSeven.word⟩]

/-- The targets of `6_1`, `6_2`, `6_3` close the proved words or their mirror words. -/
theorem tableTargetsSix_proved : List.Forall₂ (fun V x => IsClosureTarget V x.2 ∨
    IsClosureTarget V (x.2.map fun y => (y.1, !y.2))) tableTargetsSix provedBraidsSix := by
  decide +kernel

/-- The targets of `7_3`, …, `7_7` close the proved words or their mirror words. -/
theorem tableTargetsSeven_proved : List.Forall₂ (fun V x => IsClosureTarget V x.2 ∨
    IsClosureTarget V (x.2.map fun y => (y.1, !y.2))) (tableTargetsSeven.drop 2)
      provedBraidsSeven := by
  decide +kernel

/-- A target of a word or of its mirror word is one of the mirror word or of the word. -/
theorem isClosureTarget_or_mirror {V : SignedWord} {m : ℕ} {w w' : List (Fin (m - 1) × Bool)}
    (h : IsClosureTarget V w ∨ IsClosureTarget V (w.map fun y => (y.1, !y.2)))
    (e : w' = w.map fun y => (y.1, !y.2)) :
    IsClosureTarget V w' ∨ IsClosureTarget V (w'.map fun y => (y.1, !y.2)) := by
  subst e
  simpa [List.map_map, Function.comp_def] using h.symm

/-- The knots of these words have the expansion of the Kashaev invariant. -/
theorem hasKashaevExpansion_of_isClosureKnot {x : Σ m : ℕ, List (Fin (m - 1) × Bool)}
    (hx : x ∈ modularTable) (hK : IsClosureKnot x K)
    {oU : Manifold.Orientation (𝓡 3) ↥K.complement}
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val) :
    HasKashaevExpansion K oU := by
  rcases List.mem_append.1 hx with hx | hx
  on_goal 1 => rcases List.mem_append.1 hx with hx | hx
  on_goal 1 => exact (FiveTwo.isHyperbolic_and_hasKashaevExpansion
    (isFiveTwo_of_isClosureKnot hx hK) hU).2
  all_goals simp only [tableBraidsSix, tableBraidsSeven, List.drop_succ_cons, List.drop_zero,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  on_goal 1 => rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 7 => rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SixOne.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSix[0]) (ms := [])
      (tableTargetsSix_isClosureTarget.get (i := 0) (by decide) (by decide)) (.inl rfl)
      (isClosureTarget_or_mirror
        (tableTargetsSix_proved.get (i := 0) (by decide) (by decide)) rfl) hK hU).2
  · exact (isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SixOne.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSix[1]) (ms := [])
      (tableTargetsSix_isClosureTarget.get (i := 1) (by decide) (by decide)) (.inl rfl)
      (isClosureTarget_or_mirror
        (tableTargetsSix_proved.get (i := 1) (by decide) (by decide)) rfl) hK hU).2
  · exact (isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SixTwo.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSix[2]) (ms := [])
      (tableTargetsSix_isClosureTarget.get (i := 2) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSix_proved.get (i := 2) (by decide) (by decide)) hK hU).2
  · exact (isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SixTwo.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSix[3]) (ms := [])
      (tableTargetsSix_isClosureTarget.get (i := 3) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSix_proved.get (i := 3) (by decide) (by decide)) hK hU).2
  · exact (isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SixThree.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSix[4]) (ms := [])
      (tableTargetsSix_isClosureTarget.get (i := 4) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSix_proved.get (i := 4) (by decide) (by decide)) hK hU).2
  · exact (isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SixThree.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSix[5]) (ms := [])
      (tableTargetsSix_isClosureTarget.get (i := 5) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSix_proved.get (i := 5) (by decide) (by decide)) hK hU).2
  · exact (isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SevenThree.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSeven[2]) (ms := [])
      (tableTargetsSeven_isClosureTarget.get (i := 2) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSeven_proved.get (i := 0) (by decide) (by decide)) hK hU).2
  · exact (isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SevenThree.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSeven[3]) (ms := [])
      (tableTargetsSeven_isClosureTarget.get (i := 3) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSeven_proved.get (i := 1) (by decide) (by decide)) hK hU).2
  · exact (isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SevenFour.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSeven[4]) (ms := [])
      (tableTargetsSeven_isClosureTarget.get (i := 4) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSeven_proved.get (i := 2) (by decide) (by decide)) hK hU).2
  · exact (isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SevenFour.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSeven[5]) (ms := [])
      (tableTargetsSeven_isClosureTarget.get (i := 5) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSeven_proved.get (i := 3) (by decide) (by decide)) hK hU).2
  · exact (isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SevenFive.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSeven[6]) (ms := [])
      (tableTargetsSeven_isClosureTarget.get (i := 6) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSeven_proved.get (i := 4) (by decide) (by decide)) hK hU).2
  · exact (isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SevenFive.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSeven[7]) (ms := [])
      (tableTargetsSeven_isClosureTarget.get (i := 7) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSeven_proved.get (i := 5) (by decide) (by decide)) hK hU).2
  · exact (isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SevenSix.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSeven[8]) (ms := [])
      (tableTargetsSeven_isClosureTarget.get (i := 8) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSeven_proved.get (i := 6) (by decide) (by decide)) hK hU).2
  · exact (isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SevenSix.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSeven[9]) (ms := [])
      (tableTargetsSeven_isClosureTarget.get (i := 9) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSeven_proved.get (i := 7) (by decide) (by decide)) hK hU).2
  · exact (isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SevenSeven.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSeven[10]) (ms := [])
      (tableTargetsSeven_isClosureTarget.get (i := 10) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSeven_proved.get (i := 8) (by decide) (by decide)) hK hU).2
  · exact (isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
      SevenSeven.isHyperbolic_and_hasKashaevExpansion (V := tableTargetsSeven[11]) (ms := [])
      (tableTargetsSeven_isClosureTarget.get (i := 11) (by decide) (by decide)) (.inl rfl)
      (tableTargetsSeven_proved.get (i := 9) (by decide) (by decide)) hK hU).2

/-- The knots of the words of `4_1` are the figure-eight knot. -/
theorem isotopicB_figureEight_of_isClosureKnot {x : Σ m : ℕ, List (Fin (m - 1) × Bool)}
    (hx : x ∈ tableBraidsFour) (hK : IsClosureKnot x K) :
    K.IsotopicB Knot.figureEight.toSphere := by
  obtain ⟨L₀, hL₀, hdir⟩ := hK
  have hL : L₀.IsotopicB Knot.figureEight := by
    have key : Braid.IsClosure (Braid.BraidGroup.mk x.1 (FreeGroup.mk x.2)) Knot.figureEight := by
      simp only [tableBraidsFour, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [Braid.ClosedBraid.mk_figureEightWord]
        exact Braid.ClosedBraid.isClosure_figureEight
      · rw [Braid.ClosedBraid.mk_figureEightWord_inv]
        exact Braid.ClosedBraid.isClosure_figureEight_inv
    obtain ⟨σ, hσ⟩ := Braid.IsClosure.equivalent hL₀ key
    rw [Subsingleton.elim σ (Equiv.refl _)] at hσ
    exact hσ
  rcases hdir with h | h
  · exact h.symm.trans hL.toSphere
  · rw [← Knot.Link.toSphere_reverse] at h
    exact h.symm.trans (hL.reverse.trans Knot.figureEight_isotopic_reverse.symm).toSphere

/-- **Modularity from the cases of the table**: if the knots of the words for `5_2` to `7_7`
without `7_2` have expansions at every cusp and no zero, the theorem of Bettin and Drappeau
holds, with series whose constant terms are not zero. -/
theorem exists_modularity_of_table
    (h : ∀ x ∈ modularTable, ∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsClosureKnot x K → HasModularValues K)
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (h₀ : K₀.toSphere.IsotopicB K)
    (h7 : Knot.crossingNumber K₀ ≤ 7) (hK : K.IsHyperbolic)
    (h72 : ¬ (Knot.IsDoubleTwist 2 (-5) K ∨ Knot.IsDoubleTwist (-2) 5 K))
    (oU : Manifold.Orientation (𝓡 3) ↥K.complement)
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val)
    (J : ℚ → ℂ)
    (hJ : ∀ x : ℚ, J x = LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (Complex.exp (2 * π * Complex.I * x / 4)) (Complex.exp_ne_zero _))
      (ColoredJones.ofLink K x.den)) :
    ∃ (V : ℂ) (c : ℝ) (φ : ℚ → ℕ → ℂ), Hyperbolic.IsChernSimonsInvariant oU c ∧
      V = Complex.I * ((Hyperbolic.volume ↥K.complement).toReal + Complex.I * c) ∧
      V.im = (Hyperbolic.volume ↥K.complement).toReal ∧ (∀ α, φ α 0 ≠ 0) ∧
      ∀ (γ : SL(2, ℤ)), 0 < γ 1 0 → ∀ (D m : ℕ), 1 ≤ D →
        ∃ E : ℚ → ℂ,
          (E =O[atTop ⊓ 𝓟 {x : ℚ | x.den ≤ D}] fun x : ℚ =>
            (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1)) ^ m) ∧
          ∀ᶠ x : ℚ in atTop ⊓ 𝓟 {x : ℚ | x.den ≤ D},
            J (((γ 0 0 : ℚ) * x + γ 0 1) / ((γ 1 0 : ℚ) * x + γ 1 1)) =
              J x * (2 * π / (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1))) ^ (3 / 2 : ℂ) *
                Complex.exp (V / ((γ 1 0 : ℂ) * (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1)))) *
                ((∑ k ∈ Finset.range m, φ ((γ 0 0 : ℚ) / γ 1 0) k *
                  (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1)) ^ k) + E x) := by
  obtain ⟨x, hx, hxK⟩ := exists_isClosureKnot_atMostSeven h₀ h7 hK
  rcases List.mem_append.1 hx with hx | hx
  on_goal 1 => rcases List.mem_append.1 hx with hx | hx
  on_goal 1 => rcases List.mem_append.1 hx with hx | hx
  · exact FigureEight.exists_modularity (isotopicB_figureEight_of_isClosureKnot hx hxK) oU J hJ
  all_goals
    suffices hm : x ∈ modularTable by
      obtain rfl : J = jonesValue K := funext hJ
      exact (h x hm K hxK).modularity (hasKashaevExpansion_of_isClosureKnot hm hxK hU)
  · exact List.mem_append_left _ (List.mem_append_left _ hx)
  · exact List.mem_append_left _ (List.mem_append_right _ hx)
  · refine List.mem_append_right _ ?_
    rw [← List.take_append_drop 2 tableBraidsSeven, List.mem_append] at hx
    refine hx.resolve_left fun hx => h72 (isDoubleTwist_of_isClosureKnot_sevenTwo ?_ hxK)
    simpa [tableBraidsSeven] using hx

end VolumeConjecture.ModularityAux

end
