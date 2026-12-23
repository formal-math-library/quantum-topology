import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.TraceApproximation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.TwistCartanValues
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.TwistTrace

/-!
# The twist forms approximated by quantum traces of colours

The twist form of either sign, as a functional on the core subalgebra, has the values at the
`K_{-2y}` and the trace property from which it is approximated by quantum traces: for colours on
whose weights no nonzero polynomial of degree at most `G` vanishes, one combination of their
quantum traces agrees with `t ^ G T_ε` at every rescaled monomial to order `G`, and to order
`G + N` at those of degree at most `G + 1 - N`.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.exists_twistTraceFunctional`: the twist form as such a
  functional.
* `Canon.FormalQuantumGroup.IsStandardData.exists_trace_approx`: the approximation.
-/

noncomputable section

open PowerSeries

namespace Canon.FormalQuantumGroup.IsStandardData

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w)

/-- The twist form as a functional, with its values at the `K_{-2y}` and its trace property. -/
theorem exists_twistTraceFunctional (ε : ℤˣ) :
    ∃ τ : coreTensorPower D d w h 1 →ₗ[PowerSeries k] PowerSeries k,
      (∀ x : coreTensorPower D d w h 1,
        IsTwistFormValue D d w ε (x : RootPower D.a d 1) (τ x)) ∧
      (∀ y : I →₀ ℤ, D.weightLattice.IsDominant (D.weightLattice.rootHom y) → ∀ hy,
        τ ⟨rootLeg D.a d 0 (K D.a d (2 • (-y))), hy⟩ =
          ((rootParameter k ^ (-(ε : ℤ) * D.twistExponentOfRoot y) : (PowerSeries k)ˣ) :
            PowerSeries k)) ∧
      (∀ a ∈ h.defectLattice, ∀ b ∈ h.defectLattice, ∀ hab hba,
        τ ⟨rootLeg D.a d 0
            (a * b * FormalQuantumGroup.mk D.a d (balancedSeries D d w (-1))), hab⟩ =
          τ ⟨rootLeg D.a d 0
            (b * a * FormalQuantumGroup.mk D.a d (balancedSeries D d w (-1))), hba⟩) := by
  obtain ⟨τ, hτ⟩ := h.exists_twistFunctional ε
  exact ⟨τ, hτ,
    fun y hy hmem ↦ (hτ ⟨_, hmem⟩).unique h.isTopologicalBasis h.isUnit_det
      (h.isTwistFormValue_K ε hy),
    fun a ha b hb hab hba ↦ h.twistFunctional_trace ε τ hτ ha hb hab hba⟩

/-- **The twist forms approximated by quantum traces.** -/
theorem exists_trace_approx (ε : ℤˣ) (G : ℕ) {ι : Type*} [Fintype ι] (m : ι → I → ℤ)
    (hm : ∀ i, D.weightLattice.IsDominant (m i))
    (hsep : ∀ P : MvPolynomial I k, P.totalDegree ≤ G →
      (∀ i, MvPolynomial.eval (fun j ↦ (m i j : k)) P = 0) → P = 0)
    {n : ι → ℕ} (Λ : ∀ i, LatticeRep D (1 : k) d (n i)) (top : ∀ i, Fin (n i))
    (hχ : ∀ i, D.weylCharacter (m i) = ∑ a, AddMonoidAlgebra.single ((Λ i).weight a) 1) :
    ∃ b : ι → PowerSeries k, ∀ (J : PBWIndex w) (t : PowerSeries k),
      IsTwistFormValue D d w ε (coreTensorBasis D d w h fun _ ↦ J) t →
      (X : PowerSeries k) ^ G ∣ (∑ i, b i * (Λ i).toMatrixRep.rootTrace w
          (coreTensorBasis D d w h fun _ ↦ J)) - X ^ G * t ∧
        ∀ N, J.degree + N ≤ G + 1 → (X : PowerSeries k) ^ (G + N) ∣
          (∑ i, b i * (Λ i).toMatrixRep.rootTrace w
            (coreTensorBasis D d w h fun _ ↦ J)) - X ^ G * t := by
  obtain ⟨τ, hτ, hK, htr⟩ := h.exists_twistTraceFunctional ε
  obtain ⟨b, -, hb⟩ := h.exists_trace_approx_of_functional ε G m hm hsep Λ top hχ
  refine ⟨b, fun J t ht ↦ ?_⟩
  obtain rfl : τ (h.coreMonomial J) = t :=
    (hτ (h.coreMonomial J)).unique h.isTopologicalBasis h.isUnit_det ht
  exact h.X_pow_dvd_trace_approx (fun i ↦ (Λ i).toMatrixRep) b _ J (hb τ hK htr J)

end Canon.FormalQuantumGroup.IsStandardData

end
