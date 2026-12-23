/-
The Azumaya theorem for quiver varieties, from the non-vanishing of the reduction.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.FrobeniusInjective
import Canon.Lemmas.ShortProofs.QuiverStability.LieSemiInvariant
import Canon.QuantumGroup.QuantumQuiver.Reduction.Proofs.SheafExistence
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The clauses of the Azumaya theorem for quantised multiplicative quiver varieties

All clauses of the theorem hold once two facts about stable points do: the kernel of `S → R`
vanishes at them, and the sections on a basic open set of stable points are an Azumaya algebra
over the functions there.

## Main results

* `ShortProofs.QuiverSheaf.frobenius_reduction_isAzumaya_of_stable`: the reduction of the theorem
  to these two facts.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry QuantumGroup SourceTargetQuiver QuantumGroup.QuiverFrobenius
  ShortProofs.QuiverReduction ShortProofs.AlgebraSheaf

namespace ShortProofs.QuiverSheaf

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ}

/-- **The theorem from the non-vanishing of the reduction at stable points**: all its clauses,
given that the kernel of `S → R` vanishes at the stable points and that the sections are Azumaya
on the basic open sets of stable points. -/
theorem frobenius_reduction_isAzumaya_of_stable [Fintype Q.I₀] (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) (θ : Q.I₀ → ℤ) (ξ : Q.I₀ → ℂˣ)
    (hker : ∀ m, ∀ z ∈ classicalSemi (d := d) ξ ℓ θ m,
      frobeniusEmbedding Q d hℓ hℓ1 hq z ∈ reductionIdeal q ξ →
        ∀ x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ, (∀ y ∈ reductionFibre ℓ ξ, x y = 0) →
          FramedCoordinateRing.IsStablePoint θ x → x z = 0)
    (haz : ∀ m : ℕ, 0 < m →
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
    let hρ := DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q
    let I := reductionFibre (Q := Q) (d := d) ℓ ξ
    let Iq := reductionIdeal (Q := Q) (d := d) q ξ
    let R := QuantumGlModuleAlgebra.semiInvariants hρ hℓ hℓ1 hq ξ θ
    (Function.Injective Fr ∧
      ∀ z, Fr z ∈ Subalgebra.center ℂ (DetLocalizedQuantumQuiverAlgebra q Q d)) ∧
    (∀ z ∈ I, Fr z ∈ Iq) ∧
    (∀ a ∈ QuantumGlModuleAlgebra.smallInvariantLifts q ξ,
      ∀ b ∈ QuantumGlModuleAlgebra.smallInvariantLifts q ξ,
        a * b ∈ QuantumGlModuleAlgebra.smallInvariantLifts q ξ ∧ ∀ z ∈ Iq, z * b ∈ Iq) ∧
    (∀ m n, ∀ a ∈ R m, ∀ b ∈ R n, a * b ∈ R (m + n)) ∧
    (∀ m, ∀ z ∈ σ.semiInvariants I θ m, Fr z ∈ R m ∧
      (Fr z ∈ Iq → ∀ x : Z →ₐ[ℂ] ℂ, (∀ y ∈ I, x y = 0) →
        FramedCoordinateRing.IsStablePoint θ x → x z = 0)) ∧
    (∀ x : Z →ₐ[ℂ] ℂ, (∀ z ∈ I, x z = 0) → FramedCoordinateRing.IsStablePoint θ x →
      ∃ m, 0 < m ∧ ∃ f ∈ σ.semiInvariants I θ m, x f ≠ 0 ∧ ∀ y : Z →ₐ[ℂ] ℂ,
        (∀ z ∈ I, y z = 0) → y f ≠ 0 → FramedCoordinateRing.IsStablePoint θ y) ∧
    (∀ m : ℕ, 0 < m → ∀ f : σ.semiInvariants I θ m, ∀ k : ℕ, ∀ r ∈ R (m * k),
      ∃ s : FrobeniusSections hℓ hℓ1 hq ξ θ f, s.IsFraction r k) ∧
    ∃ (A : TopCat.Sheaf RingCat (frobeniusVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ))
      (ι : (frobeniusVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ).ringCatSheaf ⟶ A),
      IsFrobeniusReductionSheaf hℓ hℓ1 hq ξ θ A ι ∧ IsCoherent A ι ∧
        IsAzumayaOn A ι (frobeniusStableLocus Q d (fun v => (ξ v : ℂ) ^ ℓ) θ) := by
  intro Z Fr σ hρ I Iq R
  refine ⟨⟨FurtherTheory.QuiverAzumaya.frobeniusEmbedding_injective hℓ hℓ1 hq,
      (frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq)⟩,
    fun z hz => QuiverMoment.frobeniusEmbedding_mem_momentIdeal hℓ hℓ1 hq ξ hz,
    fun a ha b hb => ⟨mul_mem_smallInvariants ha hb, fun z hz => mul_mem_reductionIdeal hb hz⟩,
    fun m n a ha b hb => mul_mem_semiInvariants ha hb,
    fun m z hz => ⟨frobeniusEmbedding_mem_semiInvariants' hℓ hℓ1 hq hz, hker m z hz⟩,
    fun x _ hs => ?_, fun m _ f k r hr => exists_isFraction hℓ hℓ1 hq ξ f hr, ?_⟩
  · obtain ⟨m, hm, f, hf, hfx, h⟩ :=
      QuiverStability.exists_semiInvariant_ne_zero_forall_isStablePoint I θ x hs
    exact ⟨m, hm, f, hf, hfx, fun y _ hy => h y hy⟩
  · obtain ⟨A, ι, hR, hcoh, h⟩ := exists_isReductionSheaf_isCoherent hℓ hℓ1 hq ξ θ
    exact ⟨A, ι, hR, hcoh, h haz⟩

end ShortProofs.QuiverSheaf

end
