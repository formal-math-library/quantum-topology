/-
Proof of the existence of the Rozansky–Witten weight system.
-/
import Canon.RozanskyWitten.Statements
import Canon.Lemmas.RozanskyWitten.Existence
import Canon.Lemmas.RozanskyWitten.Ihx
import Canon.Lemmas.RozanskyWitten.ProductWeightSystem

/-!
# The weight system built from the Atiyah class

* `RozanskyWitten.exists_weightSystem_proved`: existence and well-definedness of the weight
  system.
-/

open scoped Manifold ContDiff DirectSum

noncomputable section

namespace RozanskyWitten

open Manifold

/-- The weight system built from the Atiyah class exists and is well defined.

Route: Kapranov's construction in his Section 5, made with differential forms.  Representatives of
`Θ` are the lowered (1,1)-parts of the curvatures of connections of type `(1, 0)`, as in his
Proposition (1.3.1), and such connections exist by a partition of unity
(`RozanskyWitten.isThetaRepresentative_iff`, `Manifold.exists_isConnectionOneZero`).  The symmetry
of Proposition (5.1.1): permuting the three slots changes such a form by `∂̄` of the torsion or of
the covariant derivative of `σ`, so permuted representatives are representatives and a symmetric
one exists (`RozanskyWitten.IsThetaRepresentative.perm`,
`RozanskyWitten.exists_symmetric_representative`).  The form of a diagram is a contraction with
`σ⁻¹`, closed, and changed by an exact form when a factor is changed by `∂̄` of a tensor field
(`RozanskyWitten.dolbeault_contractField`, `RozanskyWitten.contractField_sub_mem_exact`); the
sign of the shuffle of the half-edges replaces the determinant lines of Lemma (5.3.2)
(`RozanskyWitten.orderedField_eq_of_iso`, `RozanskyWitten.orderedField_swap_slots`).  IHX is the
Bianchi identity, Proposition (1.2.2), in the form (5.2.4): the three forms differ by `∂̄` of the
contraction with the covariant derivative of `Θ` (`RozanskyWitten.orderedField_ihx`).
Departure: the symmetry is proved on forms, without the torsor of symplectic connections, and the
Poisson bracket on symmetric tensors (5.2.3) is not used, the identity is contracted directly. -/
theorem exists_weightSystem_proved (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanSpace ℂ (Fin (2 * n))) X]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin (2 * n))) ω X]
    (σ : (x : X) →
      TangentSpace 𝓘(ℂ, EuclideanSpace ℂ (Fin (2 * n))) x [⋀^Fin 2]→L[ℂ] ℂ)
    (hσ : IsNondegenerateHolomorphicTwoForm σ) :
    (∃ Φ, IsThetaRepresentative σ Φ) ∧
    (∀ Φ, IsThetaRepresentative σ Φ → ∀ p : Equiv.Perm (Fin 3),
      IsThetaRepresentative σ fun x =>
        ((ContinuousMultilinearMap.domDomCongrₗᵢ ℂ (EuclideanSpace ℂ (Fin (2 * n))) ℂ
            p).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
              ℝ).compContinuousAlternatingMap (Φ x)) ∧
    (∀ (k : ℕ) (D : Jacobi.Diagram (Fin (2 * k)) Empty),
      Nonempty (Choices D) ∧
      ∀ Φ, IsThetaRepresentative σ Φ → ∀ c : Choices D,
        ∃ a, DolbeaultCohomology.IsClassOf (weightForm σ Φ D c) a) ∧
    (∀ (k : ℕ) (D D' : Jacobi.Diagram (Fin (2 * k)) Empty), D.IsIsomorphicTo D' →
      ∀ Φ Φ', IsThetaRepresentative σ Φ → IsThetaRepresentative σ Φ' →
      ∀ (c : Choices D) (c' : Choices D') a a',
        DolbeaultCohomology.IsClassOf (weightForm σ Φ D c) a →
        DolbeaultCohomology.IsClassOf (weightForm σ Φ' D' c') a' → a = a') ∧
    ∃ W : Jacobi.Space ℂ Empty →ₗ[ℂ] ⨁ k : ℕ,
        DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X (2 * k),
      IsWeightSystem σ W ∧
      ∃ a : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X (2 * 0),
        DolbeaultCohomology.IsClassOf
          (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
            (EuclideanSpace ℂ (Fin (2 * n))) (Fin 0) 1) a ∧
        W 1 = DirectSum.lof ℂ ℕ (fun k =>
            DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X (2 * k)) 0 a := by
  have hrep := exists_isThetaRepresentative (σ := σ) hσ
  obtain ⟨W, hW⟩ := exists_isWeightSystem_of_ihx hσ fun Γ hΓ hsym {k} D {v w} hvw h c c' c'' =>
    orderedField_ihx hσ hΓ hsym D hvw h c c' c''
  exact ⟨hrep, fun Φ h p => h.perm hσ p, fun k D =>
      ⟨nonempty_choices D, fun Φ h c => exists_class_weightForm hσ h c⟩,
    fun k D D' hD Φ Φ' h h' c c' a a' ha ha' => class_weightForm_unique hσ hD h h' c c' ha ha',
    W, hW, hW.exists_apply_one hrep⟩

end RozanskyWitten

end
