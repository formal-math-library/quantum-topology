/-
Hitchin's connection is the WZW connection: proof.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.QuantumModuli
import Canon.Lemmas.FurtherProofs.LaszloRoute.Proofs.Theorem
import Canon.QuantumRep.SUn.Laszlo.Statements

/-!
# Laszlo's theorem: proof

* `StatementNotions.carriesHitchinToWZW_thetaIdentification_proved`
* `QuantumRep.SUn.isWZWHorizontal_thetaIdentification_proved`: the same for a given ample line
  bundle.
-/

open FlatConnection QuantumRep.SUn LaszloHitchin LaszloRoute FurtherProofs.LaszloSection

noncomputable section

/-- **Laszlo: Hitchin's connection coincides with the WZW connection.**

Route: Laszlo's argument, with the results that he cites. Uniformisation of bundles (Beauville and
Laszlo, Drinfeld and Simpson) is `LaszloRoute.exists_glues`; theta functions are vacua (Beauville
and Laszlo, Faltings, Kumar, Narasimhan and Ramanathan) is `LaszloVacuum.hasVacua`. Tsuchiya, Ueno
and Yamada's connection: the vacua have smooth frames which it moves by one number, so that it is
projectively flat (`LaszloRoute.exists_isVacuumFrame`). Hitchin's connection by heat operators
exists (`LaszloHitchin.exists_hasHeatLaws`), the line bundle is ample (`LaszloHitchin.isAmple`), and
operators with one symbol differ by a number (`LaszloRigidity.isRigid`: but for genus and rank two
the moduli space has no vector fields). The operators of Sugawara have Hitchin's symbol
(`LaszloHitchin.exists_isOperatorAt_isVelocityAt`), so the connections agree
(`LaszloHitchin.movesVacua`). Departures: instead of the stack of bundles, words of root factors
that glue flat bundles along a circle, over smooth families of markings
(`FurtherProofs.LaszloSection.exists_comparisonFamily`); Hitchin's connection is built from the
operators of Sugawara; its flatness is not cited but follows from the comparison
(`LaszloRoute.isProjectivelyFlat_of_movesVacua`). -/
theorem StatementNotions.carriesHitchinToWZW_thetaIdentification_proved (g n : ℕ) (hg : 2 ≤ g)
    (hn : 2 ≤ n) (k : ℕ+) :
    Nonempty (QuantumModuli g n 0) ∧ ∀ Q : QuantumModuli g n 0, Q.IsAmple ∧
      (∀ h hh, ∃ e, Q.IsThetaIdentification hn k h hh e ∧
        ∀ e', Q.IsThetaIdentification hn k h hh e' →
          ∃ a : ℂ, a ≠ 0 ∧ ∀ s, e' s = a • e s) ∧
      (∃ u, Q.IsProjectiveHitchinConnection k u) ∧
      ∀ (u : _) (hu : Q.IsProjectiveHitchinConnection k u),
        (∀ h hh, ∀ s ∈ Q.verlindeFibre k h hh, s ≠ 0 →
          ∃ S, Q.IsCovariantConstant k u hu.toIsHitchinOperator S ∧ S h = s) ∧
        ∀ (e : ∀ h hh, Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hn k (mirrorMarking h)),
          (∀ h hh, Q.IsThetaIdentification hn k h hh (e h hh)) →
          QuantisationTheory.CarriesHitchinToWZW Q hn k u hu e := by
  refine ⟨FurtherTheory.Faithful.nonempty_quantumModuli hg (by omega) 0, fun Q =>
    ⟨isAmple Q hn, fun h hh => ?_,
      (hasFlatVerlindeBundles hn Q).exists_isProjectiveHitchinConnection k,
      fun u hu => ⟨fun h hh s hs hne => ?_, fun e he => carriesHitchinToWZW hu he⟩⟩⟩
  · obtain ⟨W, κ, h0, hκ⟩ := exists_comparisonFamily Q hn (h := fun _ : ℝ => h) (fun _ => hh)
      (fun _ _ _ => contDiff_const) 0
    obtain ⟨e, he, -, he'⟩ := exists_unique_isThetaIdentification
      (hκ.isComparison (fun _ _ _ => contDiff_const) h0) k
    exact ⟨e, he, he'⟩
  · obtain ⟨S, hS, hSh, -⟩ :=
      (hasFlatVerlindeBundles hn Q).hasSmoothFlatSections hu.hasHeatLaws h hh s hs hne
    exact ⟨S, hS, hSh⟩

/-- **Laszlo's theorem for an ample line bundle**: the form in which the comparison of the quantum
representations uses it.

Route: a part of `StatementNotions.carriesHitchinToWZW_thetaIdentification_proved`, which proves the
ampleness too. -/
theorem QuantumRep.SUn.isWZWHorizontal_thetaIdentification_proved (g n : ℕ) (hg : 2 ≤ g)
    (hn : 2 ≤ n) (k : ℕ+) :
    (∃ Q : QuantumModuli g n 0, Q.IsAmple) ∧ ∀ Q : QuantumModuli g n 0, Q.IsAmple →
      (∀ h hh, ∃ e, Q.IsThetaIdentification hn k h hh e ∧
        ∀ e', Q.IsThetaIdentification hn k h hh e' →
          ∃ a : ℂ, a ≠ 0 ∧ ∀ s, e' s = a • e s) ∧
      (∃ u, Q.IsProjectiveHitchinConnection k u) ∧
      ∀ (u : _) (hu : Q.IsProjectiveHitchinConnection k u),
        (∀ h hh, ∀ s ∈ Q.verlindeFibre k h hh, s ≠ 0 →
          ∃ S, Q.IsCovariantConstant k u hu.toIsHitchinOperator S ∧ S h = s) ∧
        ∀ (e : ∀ h hh, Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hn k (mirrorMarking h)),
          (∀ h hh, Q.IsThetaIdentification hn k h hh (e h hh)) →
          QuantisationTheory.CarriesHitchinToWZW Q hn k u hu e := by
  obtain ⟨⟨Q₀⟩, h⟩ := StatementNotions.carriesHitchinToWZW_thetaIdentification_proved g n hg hn k
  exact ⟨⟨Q₀, (h Q₀).1⟩, fun Q _ => (h Q).2⟩

end
