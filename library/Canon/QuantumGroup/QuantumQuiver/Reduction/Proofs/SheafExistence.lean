/-
The sheaf of algebras of Frobenius quantum Hamiltonian reduction exists and is coherent.
-/
import Canon.Lemmas.ShortProofs.QuiverFinite.SectionsNoetherian
import Canon.Lemmas.ShortProofs.QuiverSheaf.ReductionSheaf
import Canon.QuantumGroup.QuantumQuiver.Reduction.Proofs.Coherence
import Canon.QuantumGroup.QuantumQuiver.Reduction.Proofs.SemiInvariants

/-!
# The sheaf `A^θ_ξ` exists and is coherent

Quantum Frobenius is central, takes the ideal of the fibre into the moment ideal and
semi-invariants to semi-invariants, and the sections on each basic open set are finite over the
functions there, a Noetherian ring; so the sheaf of `R` is the sheaf of algebras attached to `R`,
and it is coherent.
It is Azumaya on the stable locus as soon as it is so on each stable basic open set.

## Main results

* `ShortProofs.QuiverSheaf.exists_isReductionSheaf_isCoherent`: existence, coherence and the
  reduction of the Azumaya property to the stable basic open sets.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry QuantumGroup ShortProofs.QuiverReduction
  ShortProofs.AlgebraSheaf

namespace ShortProofs.QuiverSheaf

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]
  [Fintype Q.I₀] {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ}

/-- **The sheaf of algebras attached to `R` exists and is coherent**, and it is Azumaya on the
stable locus if its sections are Azumaya on each `D(f)` all of whose points are stable. -/
theorem exists_isReductionSheaf_isCoherent (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) (ξ : Q.I₀ → ℂˣ) (θ : Q.I₀ → ℤ) :
    ∃ (A : TopCat.Sheaf RingCat (frobeniusVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ))
      (ι : (frobeniusVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ).ringCatSheaf ⟶ A),
      IsFrobeniusReductionSheaf hℓ hℓ1 hq ξ θ A ι ∧ IsCoherent A ι ∧
        ((∀ m : ℕ, 0 < m →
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
                (FrobeniusSections hℓ hℓ1 hq ξ θ f)) →
          IsAzumayaOn A ι (frobeniusStableLocus Q d (fun v => (ξ v : ℂ) ^ ℓ) θ)) := by
  have hcen : ∀ z, frobeniusEmbedding Q d hℓ hℓ1 hq z ∈
      Subalgebra.center ℂ (DetLocalizedQuantumQuiverAlgebra q Q d) :=
    (frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq)
  let H : FrobeniusCompatible (d := d) hℓ hℓ1 hq ξ θ :=
    ⟨hcen, fun z hz => QuiverMoment.frobeniusEmbedding_mem_momentIdeal hℓ hℓ1 hq ξ hz,
      fun M z hz => frobeniusEmbedding_mem_semiInvariants' hℓ hℓ1 hq hz⟩
  have hmap := fun (m : ℕ) (f : classicalSemi (d := d) ξ ℓ θ m) =>
    exists_isFrobeniusSectionsMap hℓ hℓ1 hq ξ H.central H.semi H.fibre f
  refine ⟨reductionSheaf H, reductionUnit H, isReductionSheaf_gradedSheaf H,
    isCoherent_reductionSheaf H (fun _ _ f => QuiverFinite.isNoetherianRing_sections f)
      fun m _ f => ?_, fun haz =>
    isAzumayaOn_reductionSheaf H fun m hm f hs => ?_⟩
  · obtain ⟨φ, hφ, hc⟩ := hmap m f
    exact ⟨φ, hφ, hc, moduleFinite_sections hℓ hℓ1 hq ξ H.central f φ hφ hc⟩
  · obtain ⟨φ, hφ, hc⟩ := hmap m f
    exact ⟨φ, hφ, hc, haz m hm f φ hφ hc hs⟩

end ShortProofs.QuiverSheaf

end
