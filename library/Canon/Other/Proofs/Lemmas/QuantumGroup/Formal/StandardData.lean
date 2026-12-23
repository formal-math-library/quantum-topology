import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.GramMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TopologicalPBW
import Canon.Other.Proofs.Lemmas.QuantumGroup.FormalRMatrixSl2
import Canon.Other.Proofs.Lemmas.QuantumGroup.NaturalModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankTwoSimple
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylCharacterTypeA
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.StandardData

/-!
# Consequences of standard data

For standard data over a field of characteristic zero the PBW monomials are a topological basis
and the Gram matrix of the coroots is invertible. Quantum `sl₂` is standard.

## Main definitions

* `Canon.FormalQuantumGroup.typeA1Long`: the datum of type `A₁` with symmetriser `2`.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.isTopologicalBasis`: the topological PBW basis.
* `Canon.FormalQuantumGroup.isStandardData_A1`, `isStandardData_rankOne`: quantum `sl₂`.
-/

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I}

/-- The PBW monomials of standard data are a topological basis. -/
theorem IsStandardData.isTopologicalBasis (h : IsStandardData D d w) :
    IsTopologicalBasis (k := k)
      fun p : (Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ) ↦
        pbwMonomial D d w p.1 p.2.1 p.2.2 :=
  isTopologicalBasis_pbwMonomial h.isFiniteType h.isLongestWord one_ne_zero fun i ↦ by
    rw [one_mul, h.coe_scaling]

omit [CharZero k] in
/-- The Gram matrix of standard data is invertible. -/
theorem IsStandardData.isUnit_det (h : IsStandardData D d w) :
    IsUnit (gramMatrix D.a d).det :=
  isUnit_det_gramMatrix h.isFiniteType d

/-- Quantum `sl₂` with scaling `1` and its word of one letter is standard. -/
theorem isStandardData_A1 :
    IsStandardData (CartanDatum.typeA 1) (fun _ ↦ (1 : ℚˣ)) [0] :=
  ⟨CartanDatum.isSimple_fin_one _, ⟨0, rfl⟩, NaturalModule.isLongestWord_A1,
    fun i ↦ by simp [CartanDatum.typeA]⟩

/-- The datum of type `A₁` with symmetriser `2`, whose root has squared length four. -/
abbrev typeA1Long : CartanDatum (Fin 1) :=
  { CartanDatum.typeA 1 with
    d := fun _ ↦ 2
    d_pos := fun _ ↦ two_pos
    symmetrizable := fun i j ↦ by simp [Subsingleton.elim i j] }

/-- Quantum `sl₂` indexed by `Unit` is standard. -/
theorem isStandardData_rankOne :
    IsStandardData RankOne.datum RankOne.scaling [()] := by
  refine ⟨⟨⟨inferInstance, fun x hx ↦ ?_⟩, inferInstance, fun t ht hne ↦
    absurd (Set.eq_univ_of_forall fun j ↦ Subsingleton.elim ht.some j ▸ ht.some_mem) hne⟩,
    ⟨(), rfl⟩, RankOne.isLongestWord_singleton,
    fun i ↦ by simp [RankOne.scaling, RankOne.datum]⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, x = Finsupp.single () n :=
    ⟨x (), Finsupp.ext fun i ↦ by rw [Finsupp.single_eq_same]⟩
  have hn : n ≠ 0 := fun e ↦ hx (by simp [e])
  simp only [CartanDatum.form_single, CartanDatum.dot, RankOne.datum]
  simp [RankOne.cartan]
  nlinarith [mul_self_pos.2 hn]

end Canon.FormalQuantumGroup

end
