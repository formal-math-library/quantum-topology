/-
The sections over the stable points are Azumaya.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.GlobalDual
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.LocalDual
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.LocalSpan
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.ProjectiveFibre
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.Proofs.SectionsAzumaya
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.SemiInvariantDual
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.SimplePoints.StableFromSimple
import Canon.QuantumGroup.QuantumQuiver.Reduction.Proofs.StableReduction

/-!
# The sections over the stable points

Suppose that at every stable point of the classical fibre the quantum moment ideal and the functions
that vanish there do not generate the whole algebra.  Then near such a point the invariants of the
small quantum group have dual operators and are spanned by semi-invariants, so the sections on a
basic open set of stable points have dual operators, and are Azumaya.

## Main results

* `FurtherProofs.QuiverAzumaya.apply_eq_zero_of_frobenius_mem`: the kernel at a stable point.
* `FurtherProofs.QuiverAzumaya.isAzumaya_sections_of_stable`: the sections are Azumaya.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver

namespace FurtherProofs.QuiverAzumaya

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁]
  {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ}

/-- **The kernel at a stable point**: a function that goes into the quantum moment ideal vanishes
where the ideal is proper. -/
theorem apply_eq_zero_of_frobenius_mem (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (ξ : Q.I₀ → ℂˣ) {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ}
    (h : 1 ∉ pointIdeal hℓ hℓ1 hq ξ x) {z : FramedCoordinateRing ℂ Q d}
    (hz : frobeniusEmbedding Q d hℓ hℓ1 hq z ∈ reductionIdeal q ξ) : x z = 0 := by
  by_contra hxz
  refine h ?_
  have e : (1 : DetLocalizedQuantumQuiverAlgebra q Q d) =
      frobeniusEmbedding Q d hℓ hℓ1 hq ((x z)⁻¹ • z) +
        frobeniusEmbedding Q d hℓ hℓ1 hq (1 - (x z)⁻¹ • z) := by
    rw [← map_add, add_sub_cancel, map_one]
  rw [e]
  refine Submodule.add_mem_sup ?_ (Submodule.subset_span ⟨_, ?_, rfl⟩)
  · rw [map_smul]
    exact Submodule.smul_of_tower_mem _ _ hz
  · simp [hxz]

variable [Fintype Q.I₀]

/-- **The sections over the stable points are Azumaya.** -/
theorem isAzumaya_sections_of_stable (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (ξ : Q.I₀ → ℂˣ) {θ : Q.I₀ → ℤ}
    (h : ∀ x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ, (∀ z ∈ reductionFibre ℓ ξ, x z = 0) →
      FramedCoordinateRing.IsStablePoint θ x → 1 ∉ pointIdeal hℓ hℓ1 hq ξ x)
    {m : ℕ} (hm : 0 < m)
    (f : (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ m)
    (φ : (FramedCoordinateRing.action Q d).sections (reductionFibre ℓ ξ) θ f →ₐ[ℂ]
      FrobeniusSections hℓ hℓ1 hq ξ θ f)
    (hφ : IsFrobeniusSectionsMap hℓ hℓ1 hq ξ f φ)
    (hc : ∀ s r, φ.toRingHom s * r = r * φ.toRingHom s)
    (hf : ∀ x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ, (∀ z ∈ reductionFibre ℓ ξ, x z = 0) →
      x (f : FramedCoordinateRing ℂ Q d) ≠ 0 → FramedCoordinateRing.IsStablePoint θ x) :
    letI := φ.toRingHom.toAlgebra' hc
    IsAzumaya ((FramedCoordinateRing.action Q d).sections (reductionFibre ℓ ξ) θ f)
      (FrobeniusSections hℓ hℓ1 hq ξ θ f) := by
  have hloc := fun x hx hxf => exists_local_dualOperators hℓ hℓ1 hq ξ (x := x) hx
    (exists_of_isStablePoint hℓ hℓ1 hq ξ hx (hf x hx hxf)) (h x hx (hf x hx hxf))
  obtain ⟨ι, _, K, r, M, z, hr, hz⟩ := exists_global_dualOperators hℓ hℓ1 hq ξ f
    (fun x hx hxf => (hloc x hx hxf).2)
    fun x hx hxf a ha => exists_span_semiInvariants hℓ hℓ1 hq ξ hm (hf x hx hxf) ha
  obtain ⟨M', y, hy, h⟩ := exists_semiInvariant_dualOperators hℓ hℓ1 hq ξ f K r hr M z hz
  exact isAzumaya_sections_of_dualOperators hℓ hℓ1 hq ξ f φ hφ hc
    (exists_pow_mul_mem hℓ hℓ1 hq ξ f fun x hx hxf => (hloc x hx hxf).1) K r hr M' y hy h

end FurtherProofs.QuiverAzumaya

end
