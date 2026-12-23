import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CorePowers
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TwistValues
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.CartanTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.RootValue

/-!
# Tables for the slots of a tensor of the core subalgebra

A value of the product of twist forms is the pairing of the coefficients with the tables of the
twist forms on the rescaled monomials, whatever the colours. Every colour has the representation
of its dominant weight.

## Main results

* `Canon.FormalQuantumGroup.IsTwistTensorValue.exists_slotPairing`: the value as a pairing.
* `Canon.FormalQuantumGroup.exists_colourReps`: the representations of all colours.
-/

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}

/-- The value of the product of twist forms is the pairing with the tables of the signs. -/
theorem IsTwistTensorValue.exists_slotPairing {n : ℕ} {ε : Fin n → ℤˣ} {x : RootPower D.a d n}
    {z : PowerSeries ℂ} (hz : IsTwistTensorValue D d w ε x z) (h : IsStandardData D d w) :
    ∃ (c : (Fin n → PBWIndex w) → PowerSeries ℂ)
      (hc : IsAdicNull (PowerSeries.X : PowerSeries ℂ) c)
      (t : ℤˣ → PBWIndex w → PowerSeries ℂ),
      HasAdicSum (PowerSeries.X : PowerSeries ℂ) (fun J ↦ c J • coreTensorBasis D d w h J) x ∧
      (∀ e K, IsTwistFormValue D d w e (coreTensorBasis D d w h fun _ : Fin 1 ↦ K) (t e K)) ∧
      ∀ tr : (I → ℕ) → PBWIndex w → PowerSeries ℂ,
        slotPairing hc (BottomTangleDiagram.slotTable t tr ε) (fun _ ↦ none) = z := by
  obtain ⟨_, c, t₀, hc, hsum, ht₀, hval⟩ := hz
  choose t ht using fun (e : ℤˣ) (K : PBWIndex w) ↦ (h.existsUnique_isTwistFormValue e
    (h.coreTensorBasis_mem_coreTensorPower fun _ : Fin 1 ↦ K)).exists
  refine ⟨c, hc, t, hsum, ht, fun tr ↦ (eq_tensorPairing hc ?_).symm⟩
  convert hval using 4 with J i
  exact (ht (ε i) (J i)).unique h.isTopologicalBasis h.isUnit_det (ht₀ i (J i))

/-- Every colour has a lattice representation with a highest weight vector of its weight and with
the weights of the Weyl character. -/
theorem exists_colourReps (h : IsStandardData D d w) :
    ∃ (size : (I → ℕ) → ℕ) (Λ : ∀ l, LatticeRep D (1 : ℂ) d (size l))
      (top : ∀ l, Fin (size l)), ∀ l : I → ℕ,
      (Λ l).IsHighest (top l) (fun i ↦ (l i : ℤ)) ∧
      IsSimpleLattice (Λ l) (fun i ↦ (l i : ℤ)) (top l) ∧
      D.weylCharacter (fun i ↦ (l i : ℤ)) =
        ∑ a, AddMonoidAlgebra.single ((Λ l).weight a) 1 := by
  choose size Λ top hΛ using fun l : I → ℕ ↦ exists_colourRep h (m := fun i ↦ (l i : ℤ))
    fun i ↦ by simp [CartanDatum.weightLattice]
  exact ⟨size, Λ, top, hΛ⟩

end Canon.FormalQuantumGroup

end
