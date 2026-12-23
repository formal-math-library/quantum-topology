import Canon.Published3.TensorCat.SixjProduct
import Canon.Lemmas.Links3.TensorCat.SixjGroup
import Canon.Lemmas.Links3.TensorCat.SixjLine
import Canon.Published3.TensorCat.SixjSymbols.Sanity
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for the tensor product of families over a system of 6j-symbols

The dimensions of a tensor product; the fusion rules of the lines at the labels; groups, the
Fibonacci and the Ising theory.
-/

namespace Published3.SixjProductSanity

universe u w

open CategoryTheory TensorProduct DirectSum SixjSymbols SixjSymbolsSanity

noncomputable section

variable {k : Type u} [Field k] {M : Type w} [Fintype M] [DecidableEq M] {D : SixjSymbols k M}

/-- The dimension of a tensor product:
`dim (A ⊗ B)_c = ∑_{a, b} dim V_c^{ab} · dim A_a · dim B_b`. -/
theorem finrank_tensorObj (A B : D.Cat) (c : M) :
    Module.finrank k ((tensorObj A B).space c) =
      ∑ a, ∑ b, Fintype.card (D.V a b c) *
        (Module.finrank k (A.space a) * Module.finrank k (B.space b)) := by
  change Module.finrank k (DirectSum (Σ a b, D.V a b c) fun p => A.space p.1 ⊗[k] B.space p.2.1) = _
  rw [Module.finrank_directSum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  change ∑ _ξ : D.V a b c, Module.finrank k (A.space a ⊗[k] B.space b) = _
  rw [Finset.sum_const, Module.finrank_tensorProduct, Finset.card_univ, smul_eq_mul]

/-- The fusion rules: the line at `c` occurs in the product of the lines at `a` and `b` as often
as `c` splits into `a` and `b`. -/
theorem finrank_line_tensor_line (a b c : M) :
    Module.finrank k ((tensorObj (line D a) (line D b)).space c) = Fintype.card (D.V a b c) := by
  rw [finrank_tensorObj, Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp [finrank_line]
  · intro b' _ hb
    simp [finrank_line, hb]
  · simp
  · intro a' _ ha
    simp [finrank_line, ha]
  · simp

/-- For a finite group the product of the lines at `a` and `b` is the line at `a b`. -/
theorem finrank_group {G : Type w} [Group G] [Fintype G] [DecidableEq G] (a b c : G) :
    Module.finrank k ((tensorObj (line (ofGroup k G) a) (line (ofGroup k G) b)).space c) =
      if c = a * b then 1 else 0 := by
  rw [finrank_line_tensor_line]
  change Fintype.card (PLift (a * b = c)) = _
  split_ifs with h
  · exact Fintype.card_eq_one_iff.mpr ⟨⟨h.symm⟩, fun _ => rfl⟩
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun x => h x.down.symm⟩

/-- In the Fibonacci category `τ ⊗ τ = 𝟙 ⊕ τ`. -/
theorem finrank_fibonacci (c : Bool) :
    Module.finrank ℂ ((tensorObj (line (ofFusionTheory FusionTheory.fibonacci) true)
      (line (ofFusionTheory FusionTheory.fibonacci) true)).space c) = 1 := by
  rw [finrank_line_tensor_line]
  change Fintype.card (PLift (Anyon.fibN true true c)) = 1
  cases c <;> simp [Anyon.fibN]

/-- In the Ising category the product of two vortices is the sum of the unit object and the
fermion. -/
theorem finrank_ising (c : Anyon.Ising) :
    Module.finrank ℂ ((tensorObj (line (ofFusionTheory FusionTheory.ising) Anyon.Ising.σ)
      (line (ofFusionTheory FusionTheory.ising) Anyon.Ising.σ)).space c) =
        if c = Anyon.Ising.σ then 0 else 1 := by
  rw [finrank_line_tensor_line]
  change Fintype.card (PLift (Anyon.Ising.fusion Anyon.Ising.σ Anyon.Ising.σ c)) = _
  cases c <;> simp [Anyon.Ising.fusion]

end

end Published3.SixjProductSanity
