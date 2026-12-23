/-
The central equivariant Frobenius embeddings: the proof.
-/
import Canon.QuantumGroup.QuantumQuiver.Statements
import Canon.QuantumGroup.QuantumQuiver.Proofs.GlFrobenius
import Canon.Lemmas.ChainFactorization.Quiver.LocusChart
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.FrobeniusInjective
import Canon.Lemmas.FurtherNotions.QuantumQuiver.FullEquivariance

/-!
# The central quantum Frobenius embeddings: the proof

* `QuantumGroup.exists_central_equivariant_frobeniusEmbedding_quantumQuiver_proved`: the theorem.
-/

noncomputable section

open SourceTargetQuiver FurtherNotions.QuantumQuiver

namespace QuantumGroup

open ReductiveDatum

namespace QuiverFrobenius

open FurtherTheory.QuiverAzumaya FurtherNotions.QuantumQuiver

variable {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)

include hℓ hℓ1 hq

/-- The embedding of `O(GL_N × GL_N)` for one loop. -/
theorem exists_frobeniusEmbedding_glPair (N : ℕ) :
    ∃ (ρ : QuantumGlModuleAlgebra (Q := oneLoop) q (fun _ => N)
        (DetLocalizedQuantumQuiverAlgebra q oneLoop fun _ => N))
      (σ : GlModuleAlgebra (Q := oneLoop) (fun _ => N) (GlPairCoordinateRing ℂ N))
      (Fr : GlPairCoordinateRing ℂ N →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q oneLoop fun _ => N),
      IsStandardAction (DetLocalizedQuantumQuiverAlgebra.gen q oneLoop fun _ => N) ρ ∧
      IsNaturalAction (GlPairCoordinateRing.gen ℂ N) σ ∧ Function.Injective Fr ∧
      IsFrobeniusEquivariant σ ρ Fr ∧
      ∀ f, Fr f ∈ Subalgebra.center ℂ (DetLocalizedQuantumQuiverAlgebra q oneLoop fun _ => N) := by
  have hdet : framedDeterminant ℂ oneLoop (fun _ => N) = glPairDeterminant ℂ N := by
    simp [framedDeterminant, glPairDeterminant, sourceFactor, targetFactor]
  obtain ⟨c, hcp⟩ : ∃ c : FramedCoordinateRing ℂ oneLoop (fun _ => N) ≃ₐ[ℂ]
      GlPairCoordinateRing ℂ N, ∀ x i j,
        c (FramedCoordinateRing.gen ℂ oneLoop (fun _ => N) x i j) =
          GlPairCoordinateRing.gen ℂ N x i j := by
    obtain ⟨c, hcp⟩ := exists_awayCongr hdet
    exact ⟨c, fun x i j => hcp _⟩
  have hFr := frobeniusEmbedding_injective (Q := oneLoop) (d := fun _ => N) hℓ hℓ1 hq
  have heq := isFrobeniusEquivariant_frobeniusEmbedding (Q := oneLoop) (d := fun _ => N) hℓ hℓ1 hq
    fun _ => isLusztigFrobenius_lusztigFrobenius_gl N hℓ hℓ1 hq
  have hc := frobeniusEmbedding_mem_center oneLoop (fun _ => N) hℓ hℓ1 hq
  generalize frobeniusEmbedding oneLoop (fun _ => N) hℓ hℓ1 hq = Fr at hFr heq hc
  refine ⟨_, glCongr framedAction c, Fr.comp c.symm.toAlgHom,
    DetLocalizedQuantumQuiverAlgebra.isStandardAction_action _ _ q,
    isNaturalAction_glCongr isNaturalAction_framedAction c hcp, ?_, heq.comp _ fun v u z => ?_,
    fun f => ?_⟩
  · rw [AlgHom.coe_comp]
    exact hFr.comp c.symm.injective
  · obtain ⟨z, rfl⟩ := c.surjective z
    simp only [glCongr, congrModuleAlgebra_apply]
    exact (c.symm_apply_apply _).trans (congrArg _ (c.symm_apply_apply z).symm)
  · rw [AlgHom.comp_apply]
    exact hc _

/-- The embedding of `O(M_fr(Q, d)°)`, through the chart at the loops. -/
theorem exists_frobeniusEmbedding_locus (Q : SourceTargetQuiver.{0, 0}) [DecidableEq Q.I₀]
    [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] (d : Q.I₀ → ℕ) :
    ∃ (ρ : QuantumGlModuleAlgebra q d (DetLocalizedQuantumQuiverAlgebra q Q d))
      (σ : GlModuleAlgebra d (FramedLocusRing ℂ Q d))
      (Fr : FramedLocusRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d),
      IsStandardAction (DetLocalizedQuantumQuiverAlgebra.gen q Q d) ρ ∧
      IsNaturalAction (FramedLocusRing.gen ℂ Q d) σ ∧
      Function.Injective Fr ∧ IsFrobeniusEquivariant σ ρ Fr ∧
      (∀ f, Fr f ∈ Subalgebra.center ℂ (DetLocalizedQuantumQuiverAlgebra q Q d)) ∧
      ∀ e (h : Q.s e = Q.t e), IsUnit (Fr (Matrix.det (Matrix.of fun i j : Fin (d (Q.s e)) =>
        FramedLocusRing.gen ℂ Q d (.inl e) i (Fin.cast (m := d (Q.t e)) (congrArg d h) j)))) := by
  obtain ⟨σ, χ, hσ, hχ, hequiv, hdet⟩ := exists_locusChart (Q := Q) (d := d)
  have hFr := frobeniusEmbedding_injective (Q := Q) (d := d) hℓ hℓ1 hq
  have heq := isFrobeniusEquivariant_frobeniusEmbedding (Q := Q) (d := d) hℓ hℓ1 hq
    fun v => isLusztigFrobenius_lusztigFrobenius_gl (d v) hℓ hℓ1 hq
  have hc := frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq
  generalize frobeniusEmbedding Q d hℓ hℓ1 hq = Fr at hFr heq hc
  refine ⟨_, σ, Fr.comp χ, DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q, hσ, ?_,
    heq.comp χ hequiv, fun f => ?_, fun e h => ?_⟩
  · rw [AlgHom.coe_comp]
    exact hFr.comp hχ
  · rw [AlgHom.comp_apply]
    exact hc (χ f)
  · rw [AlgHom.comp_apply]
    exact (hdet e h).map Fr

end QuiverFrobenius

open QuiverFrobenius FurtherNotions.QuantumQuiver

/-- **The central quantum Frobenius embeddings** (Ganev–Jordan–Safronov, Theorem 5.21(1)–(3)).

Route: at an edge the `ℓ`-th powers of the generators are central by the relations, as in the source
(`QuantumGroup.QuiverFrobenius.commute_quiverGen_pow`). At a loop, for which the source refers to
character varieties (Section 4), the centre comes from the matrix `C` of the reflection algebra
(`QuantumGroup.frobeniusEmbedding_mem_center`). Injectivity, clear to the source, is proved by
splitting off one arrow at a time and by models of a single arrow
(`QuantumGroup.QuiverFrobenius.powersIndependent_oneArrow`). The source has equivariance from
`q`-symmetric algebras (Lemma 5.20) and braided tensor products; here it is checked, for the
homomorphism of `QuantumGroup.ReductiveDatum.isLusztigFrobenius_lusztigFrobenius_gl`, on generators
of the quantum groups and of the algebras, the divided powers of the torus seeing only that the
weights are multiplied by `ℓ`
(`FurtherNotions.QuantumQuiver.isFrobeniusEquivariant_of_isRestrictedEquivariant`). At a loop this gives
`O(GL_N × GL_N)`, into which `O(M_fr(Q, d)°)` maps injectively and equivariantly by the chart
`(A, D) ↦ (D⁻¹, D (A⁻¹ - 1))` (`QuantumGroup.QuiverFrobenius.exists_locusChart`), with which the
embedding of (3) is composed; so `det X` of a loop goes to the unit `Fr (det D⁻¹)`. -/
theorem exists_central_equivariant_frobeniusEmbedding_quantumQuiver_proved (ℓ : ℕ) (hℓ : Odd ℓ)
    (hℓ1 : 1 < ℓ) (q : ℂˣ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    (∀ N M : ℕ,
      let Q : SourceTargetQuiver := SourceTargetQuiver.mk (Fin 2) (Fin 1) (fun _ => 0) fun _ => 1
      let d : Fin 2 → ℕ := ![N, M]
      ∃ (ρ : QuantumGlModuleAlgebra (Q := Q) q d (QuantumQuiverAlgebra q Q d))
        (σ : GlModuleAlgebra (Q := Q) d (QuiverCoordinateRing ℂ Q d))
        (Fr : QuiverCoordinateRing ℂ Q d →ₐ[ℂ] QuantumQuiverAlgebra q Q d),
        IsStandardAction (QuantumQuiverAlgebra.gen q Q d) ρ ∧
        IsNaturalAction (QuiverCoordinateRing.gen ℂ Q d) σ ∧
        Function.Injective Fr ∧
        IsFrobeniusEquivariant σ ρ Fr ∧
        (∀ f, Fr f ∈ Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d)) ∧
        Fr.range = QuantumQuiverAlgebra.powerSubalgebra q Q d ℓ) ∧
    (∀ N : ℕ,
      let Q : SourceTargetQuiver := SourceTargetQuiver.mk (Fin 1) (Fin 1) (fun _ => 0) fun _ => 0
      let d : Fin 1 → ℕ := fun _ => N
      ∃ (ρ : QuantumGlModuleAlgebra (Q := Q) q d (DetLocalizedQuantumQuiverAlgebra q Q d))
        (σ : GlModuleAlgebra (Q := Q) d (GlPairCoordinateRing ℂ N))
        (Fr : GlPairCoordinateRing ℂ N →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d),
        IsStandardAction (DetLocalizedQuantumQuiverAlgebra.gen q Q d) ρ ∧
        IsNaturalAction (Q := Q) (GlPairCoordinateRing.gen ℂ N) σ ∧
        Function.Injective Fr ∧
        IsFrobeniusEquivariant σ ρ Fr ∧
        ∀ f, Fr f ∈ Subalgebra.center ℂ (DetLocalizedQuantumQuiverAlgebra q Q d)) ∧
    ∀ (Q : SourceTargetQuiver.{0, 0}) [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
      [LinearOrder Q.I₁] (d : Q.I₀ → ℕ),
      ∃ (ρ : QuantumGlModuleAlgebra q d (DetLocalizedQuantumQuiverAlgebra q Q d))
        (σ : GlModuleAlgebra d (FramedLocusRing ℂ Q d))
        (Fr : FramedLocusRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d),
        IsStandardAction (DetLocalizedQuantumQuiverAlgebra.gen q Q d) ρ ∧
        IsNaturalAction (FramedLocusRing.gen ℂ Q d) σ ∧
        Function.Injective Fr ∧
        IsFrobeniusEquivariant σ ρ Fr ∧
        (∀ f, Fr f ∈ Subalgebra.center ℂ (DetLocalizedQuantumQuiverAlgebra q Q d)) ∧
        ∀ e (h : Q.s e = Q.t e), IsUnit (Fr (Matrix.det (Matrix.of fun i j : Fin (d (Q.s e)) =>
          FramedLocusRing.gen ℂ Q d (.inl e) i (Fin.cast (m := d (Q.t e)) (congrArg d h) j)))) := by
  refine ⟨fun N M => ?_, fun N => exists_frobeniusEmbedding_glPair hℓ hℓ1 hq N,
    fun Q _ _ _ _ d => exists_frobeniusEmbedding_locus hℓ hℓ1 hq Q d⟩
  intro Q d
  have hne : ∀ e, Q.s e ≠ Q.t e := fun _ => show (0 : Fin 2) ≠ 1 by decide
  have hFr : ∀ v, (gl (d v)).IsLusztigFrobenius q ((gl (d v)).lusztigFrobenius q) := fun v =>
    isLusztigFrobenius_lusztigFrobenius_gl (d v) hℓ hℓ1 hq
  obtain ⟨ρ, σ, Fr, hρ, hσ, hinj, hval, hc, hrange⟩ :=
    exists_embedding_edge hℓ hℓ1 hq (C := fun N => reflectionCoeff q N ℓ) Q d hne
      (injective_single hℓ hℓ1 hq (powersIndependent_oneArrow hℓ hℓ1 hq) Q d)
  exact ⟨ρ, σ, Fr, hρ, hσ, hinj,
    isFrobeniusEquivariant_quiverPowers hℓ hq hFr hρ hne hσ Fr hval, hc, hrange⟩

end QuantumGroup

end
