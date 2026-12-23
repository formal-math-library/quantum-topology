/-
Tests for the transposed representation of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.Sl2WeylRep
import Canon.Published3.QuantumGroup.TransposedRep

/-!
# Tests for the transposed representation

* The generators `E_i`, `F_i` and `K_μ` act by the transposes of `F_i`, `E_i` and `K_μ`.
* The transposed representation of the transposed representation is the representation itself.
* The natural representation of `𝔰𝔩₂` is equal to its transposed representation.
-/

noncomputable section

namespace Published3.QuantumGroup.TransposedRepSanity

open _root_.QuantumGroup Matrix

variable {k : Type*} [Field k] {q : kˣ} {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  {R : LatticeDatum C Λ} {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrices of the generators. -/
theorem transposedRep_generators (ρ : Uq k q R →ₐ[k] Matrix n n k) :
    (∀ i, transposedRep ρ (Uq.E k q R i) = (ρ (Uq.F k q R i))ᵀ) ∧
      (∀ i, transposedRep ρ (Uq.F k q R i) = (ρ (Uq.E k q R i))ᵀ) ∧
      ∀ μ, transposedRep ρ (Uq.K k q R μ) = (ρ (Uq.K k q R μ))ᵀ := by
  refine ⟨fun i => ?_, fun i => ?_, fun μ => ?_⟩ <;>
    simp [transposedRep, sigma, chevalleyInvolution, Uq.chevalley]

/-- Transposing twice gives the representation back. -/
theorem transposedRep_transposedRep (ρ : Uq k q R →ₐ[k] Matrix n n k) :
    transposedRep (transposedRep ρ) = ρ := by
  obtain ⟨hE, hF, hK⟩ := transposedRep_generators ρ
  obtain ⟨hE', hF', hK'⟩ := transposedRep_generators (transposedRep ρ)
  refine Uq.hom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_
  · rw [hE', hF, transpose_transpose]
  · rw [hF', hE, transpose_transpose]
  · rw [hK', hK, transpose_transpose]

/-- The natural representation of `𝔰𝔩₂`. -/
theorem transposedRep_natural (hv : ((q ^ (CartanDatum.typeA 1).d default : kˣ) : k) -
      (((q ^ (CartanDatum.typeA 1).d default)⁻¹ : kˣ) : k) ≠ 0) :
    transposedRep (Sl2Weyl.rootLatticeRep (C := CartanDatum.typeA 1) q 1 hv) =
      Sl2Weyl.rootLatticeRep q 1 hv := by
  obtain ⟨hE, hF, hK⟩ :=
    transposedRep_generators (Sl2Weyl.rootLatticeRep (C := CartanDatum.typeA 1) q 1 hv)
  have h (v : kˣ) : (Sl2Weyl.F v 1)ᵀ = Sl2Weyl.E v 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Sl2Weyl.E, Sl2Weyl.F, Sl2Weyl.up_apply, Sl2Weyl.down_apply]
  refine Uq.hom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_
  · rw [hE, Sl2Weyl.rootLatticeRep_E, Sl2Weyl.rootLatticeRep_F, h]
  · rw [hF, Sl2Weyl.rootLatticeRep_E, Sl2Weyl.rootLatticeRep_F, ← h, transpose_transpose]
  · rw [hK, Sl2Weyl.rootLatticeRep, Sl2Weyl.rep_K, Sl2Weyl.torus, diagonal_transpose]

end Published3.QuantumGroup.TransposedRepSanity

end
