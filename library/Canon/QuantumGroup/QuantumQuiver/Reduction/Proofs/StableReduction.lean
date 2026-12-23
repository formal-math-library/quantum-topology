/-
The Azumaya theorem for quantised multiplicative quiver varieties, from the stable points.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Centre
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Induction
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.LoopLarge
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.MatrixFibres
import Canon.QuantumGroup.QuantumQuiver.Reduction.MomentSquare
import Canon.QuantumGroup.QuantumQuiver.Reduction.Proofs.SheafExistence

/-!
# The Azumaya theorem from the stable points

All clauses of the Azumaya theorem for quantised multiplicative quiver varieties hold once the
sections of the reduction are an Azumaya algebra on the basic open sets of stable points, and the
kernel of `S → R` vanishes at these points.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry QuantumGroup SourceTargetQuiver QuantumGroup.QuiverFrobenius
  ShortProofs.QuiverReduction ShortProofs.QuiverSheaf ShortProofs.AlgebraSheaf
  DetLocalizedQuantumQuiverAlgebra

open scoped TensorProduct

namespace FurtherTheory.QuiverAzumaya

/-- The algebra maps onto matrices over the points of the big cell. -/
theorem hasMatrixFibres {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀]
    [Fintype Q.I₁] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (hc : ∀ (z : FramedCoordinateRing ℂ Q d) (a : DetLocalizedQuantumQuiverAlgebra q Q d),
      frobeniusEmbedding Q d hℓ hℓ1 hq z * a = a * frobeniusEmbedding Q d hℓ hℓ1 hq z) :
    HasMatrixFibres hℓ hℓ1 hq hc :=
  hasMatrixFibres_of_hasLargeModules hℓ hℓ1 hq hc (hasLargeModules_of_hasLargeLoops hℓ hℓ1 hq
    (fun N => hasLargeLoops hℓ hℓ1 hq (hasLargeEdges_of_isPrimitiveRoot hℓ hℓ1 hq N N)) Q d)

/-- The localised algebra is finite over its centre. -/
theorem finite_center_detLocalized {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀]
    [Fintype Q.I₁] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    Module.Finite (Subalgebra.center ℂ (DetLocalizedQuantumQuiverAlgebra q Q d))
      (DetLocalizedQuantumQuiverAlgebra q Q d) := by
  have hcen := frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq
  have hc : ∀ (z : FramedCoordinateRing ℂ Q d) (a : DetLocalizedQuantumQuiverAlgebra q Q d),
      frobeniusEmbedding Q d hℓ hℓ1 hq z * a = a * frobeniusEmbedding Q d hℓ hℓ1 hq z :=
    fun z a => (Subalgebra.mem_center_iff.1 (hcen z) a).symm
  let := (frobeniusEmbedding Q d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
  refine ⟨⟨(Set.finite_range fun m : Q.Entry d → Fin ℓ =>
    monomial (gen q Q d) fun e => (m e : ℕ)).toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset, eq_top_iff]
  intro a _
  have ha := (span_monomial_frobenius hℓ hℓ1 hq hc).ge (Submodule.mem_top (x := a))
  induction ha using Submodule.span_induction with
  | mem a ha => exact Submodule.subset_span ha
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem (ha trivial) (hb trivial)
  | smul z a _ ha =>
    exact Submodule.smul_mem _ (⟨_, hcen z⟩ :
      Subalgebra.center ℂ (DetLocalizedQuantumQuiverAlgebra q Q d)) (ha trivial)

/-- **The theorem from the stable points**: all its clauses, given that, under the constraint on the
scalars, the kernel of `S → R` vanishes at the stable points and the sections are Azumaya on the
basic open sets of stable points. -/
theorem frobenius_reduction_isAzumaya_of_stable (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (q : ℂˣ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) (Q : SourceTargetQuiver.{0, 0}) [DecidableEq Q.I₀]
    [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] (d : Q.I₀ → ℕ)
    (hker : ∀ (θ : Q.I₀ → ℤ) (ξ : Q.I₀ → ℂˣ),
      ∏ v, ξ v ^ d v = q ^ (2 * ∑ e, d (Q.s e) * d (Q.t e)) →
      ∀ m, ∀ z ∈ classicalSemi (d := d) ξ ℓ θ m,
        frobeniusEmbedding Q d hℓ hℓ1 hq z ∈ reductionIdeal q ξ →
          ∀ x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ, (∀ y ∈ reductionFibre ℓ ξ, x y = 0) →
            FramedCoordinateRing.IsStablePoint θ x → x z = 0)
    (haz : ∀ (θ : Q.I₀ → ℤ) (ξ : Q.I₀ → ℂˣ),
      ∏ v, ξ v ^ d v = q ^ (2 * ∑ e, d (Q.s e) * d (Q.t e)) → ∀ m : ℕ, 0 < m →
      ∀ (f : (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ m)
        (φ : (FramedCoordinateRing.action Q d).sections (reductionFibre ℓ ξ) θ f →ₐ[ℂ]
          FrobeniusSections hℓ hℓ1 hq ξ θ f),
        IsFrobeniusSectionsMap hℓ hℓ1 hq ξ f φ →
        ∀ hc : ∀ s r, φ.toRingHom s * r = r * φ.toRingHom s,
          (∀ x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ,
            (∀ z ∈ reductionFibre ℓ ξ, x z = 0) → x (f : FramedCoordinateRing ℂ Q d) ≠ 0 →
              FramedCoordinateRing.IsStablePoint θ x) →
          letI := φ.toRingHom.toAlgebra' hc
          IsAzumaya ((FramedCoordinateRing.action Q d).sections (reductionFibre ℓ ξ) θ f)
            (FrobeniusSections hℓ hℓ1 hq ξ θ f)) :
    let Z := FramedCoordinateRing ℂ Q d
    let Fr := frobeniusEmbedding Q d hℓ hℓ1 hq
    let σ := FramedCoordinateRing.action Q d
    let hρ := isStandardAction_action Q d q
    (Nonempty (Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d) ≃ₐ[ℂ] QuiverCoordinateRing ℂ Q d) ∧
      Module.Finite (Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d))
        (QuantumQuiverAlgebra q Q d)) ∧
    (Function.Injective Fr ∧
      Fr.range = Subalgebra.center ℂ (DetLocalizedQuantumQuiverAlgebra q Q d) ∧
      Module.Finite (Subalgebra.center ℂ (DetLocalizedQuantumQuiverAlgebra q Q d))
        (DetLocalizedQuantumQuiverAlgebra q Q d)) ∧
    IsFrobeniusSquare ℓ Fr ∧
    (∃ hc : ∀ (z : Z) (a : DetLocalizedQuantumQuiverAlgebra q Q d),
        Fr.toRingHom z * a = a * Fr.toRingHom z,
      letI := Fr.toRingHom.toAlgebra' hc
      ∀ p : PrimeSpectrum Z,
        (∀ v, (FramedCoordinateRing.momentMap ℂ Q d v).map
            (algebraMap Z (Localization.AtPrime p.asIdeal)) ∈
          bigCell (Localization.AtPrime p.asIdeal) (d v)) →
        IsAzumaya (Localization.AtPrime p.asIdeal)
          (Localization.AtPrime p.asIdeal ⊗[Z] DetLocalizedQuantumQuiverAlgebra q Q d)) ∧
    ∀ (θ : Q.I₀ → ℤ) (ξ : Q.I₀ → ℂˣ),
      let Iq := momentIdeal q Q d (fun v => (ξ v : ℂ))
      let I := FramedCoordinateRing.fibreIdeal ℂ Q d (fun v => (ξ v : ℂ) ^ ℓ)
      let R := QuantumGlModuleAlgebra.semiInvariants hρ hℓ hℓ1 hq ξ θ
      (∀ z ∈ I, Fr z ∈ Iq) ∧
      (∀ a ∈ QuantumGlModuleAlgebra.smallInvariantLifts q ξ,
        ∀ b ∈ QuantumGlModuleAlgebra.smallInvariantLifts q ξ,
          a * b ∈ QuantumGlModuleAlgebra.smallInvariantLifts q ξ ∧ ∀ z ∈ Iq, z * b ∈ Iq) ∧
      (∀ m n, ∀ a ∈ R m, ∀ b ∈ R n, a * b ∈ R (m + n)) ∧
      (∀ m, ∀ z ∈ σ.semiInvariants I θ m, Fr z ∈ R m) ∧
      ∃ (A : TopCat.Sheaf RingCat (frobeniusVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ))
        (ι : (frobeniusVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ).ringCatSheaf ⟶ A),
        IsFrobeniusReductionSheaf hℓ hℓ1 hq ξ θ A ι ∧ IsCoherent A ι ∧
          (∏ v, ξ v ^ d v = q ^ (2 * ∑ e, d (Q.s e) * d (Q.t e)) →
            IsAzumayaOn A ι (frobeniusStableLocus Q d (fun v => (ξ v : ℂ) ^ ℓ) θ) ∧
            ∀ m, ∀ z ∈ σ.semiInvariants I θ m, Fr z ∈ Iq → ∀ x : Z →ₐ[ℂ] ℂ,
              (∀ y ∈ I, x y = 0) → FramedCoordinateRing.IsStablePoint θ x → x z = 0) := by
  intro Z Fr σ hρ
  have hcen := frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq
  have hc : ∀ (z : Z) (a : DetLocalizedQuantumQuiverAlgebra q Q d), Fr z * a = a * Fr z :=
    fun z a => (Subalgebra.mem_center_iff.1 (hcen z) a).symm
  have H := hasMatrixFibres hℓ hℓ1 hq hc
  refine ⟨⟨H.nonempty_center_equiv, H.finite_center⟩,
    ⟨frobeniusEmbedding_injective hℓ hℓ1 hq, H.range_eq_center,
      finite_center_detLocalized hℓ hℓ1 hq⟩,
    fun v => ⟨reflectionCoeff q (d v) ℓ, fun _ _ _ _ f hz hc j => row_mul_pow hq hℓ hℓ1 hz f hc j,
      ShortProofs.QuiverMoment.exists_momentHom_frobeniusEmbedding hℓ hℓ1 hq v⟩,
    ⟨hc, fun p hp => H.isAzumaya _ hp⟩, fun θ ξ => ?_⟩
  intro Iq I R
  obtain ⟨A, ι, hR, hcoh, h⟩ := exists_isReductionSheaf_isCoherent (d := d) hℓ hℓ1 hq ξ θ
  exact ⟨fun z hz => ShortProofs.QuiverMoment.frobeniusEmbedding_mem_momentIdeal hℓ hℓ1 hq ξ hz,
    fun a ha b hb => ⟨mul_mem_smallInvariants ha hb, fun z hz => mul_mem_reductionIdeal hb hz⟩,
    fun m n a ha b hb => mul_mem_semiInvariants ha hb,
    fun m z hz => frobeniusEmbedding_mem_semiInvariants' hℓ hℓ1 hq hz,
    A, ι, hR, hcoh, fun hξ => ⟨h (haz θ ξ hξ), hker θ ξ hξ⟩⟩

end FurtherTheory.QuiverAzumaya

end
