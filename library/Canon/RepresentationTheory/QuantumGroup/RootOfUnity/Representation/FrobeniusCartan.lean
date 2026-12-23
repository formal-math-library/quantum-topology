import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.SmallQuantumGroup
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Chevalley
import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.Representation.CaseTwoWeight


noncomputable section

open scoped Matrix


namespace RootPairing.Base

variable {ιR M N : Type*} [AddCommGroup M] [AddCommGroup N] {Pr : RootPairing ιR ℤ M N}
  (b : Pr.Base) (d : Pr.RootSymmetriser) {ι : Type*} (e : b.support ≃ ι)

def drinfeldJimboGram : Matrix ι ι ℤ :=
  Matrix.of fun i j => (d.d (e.symm i) : ℤ) * Pr.pairing (e.symm j) (e.symm i)

theorem drinfeldJimboGram_transpose : (b.drinfeldJimboGram d e)ᵀ = b.drinfeldJimboGram d e := by
  ext i j
  simp only [drinfeldJimboGram, Matrix.transpose_apply, Matrix.of_apply]
  exact (d.symm _ _).symm

theorem drinfeldJimboGram_diag (i : ι) :
    b.drinfeldJimboGram d e i i = 2 * d.d (e.symm i) ∧
      b.drinfeldJimboGram d e i i / 2 = d.d (e.symm i) := by
  have h : b.drinfeldJimboGram d e i i = 2 * d.d (e.symm i) := by
    simp only [drinfeldJimboGram, Matrix.of_apply, RootPairing.pairing_same]
    ring
  exact ⟨h, by rw [h]; omega⟩

theorem drinfeldJimboGram_eq_cartanMatrix (α β : b.support) :
    b.drinfeldJimboGram d e (e α) (e β) = d.d α * b.cartanMatrix β α := by
  have h := b.algebraMap_cartanMatrixIn_apply ℤ β α
  rw [Algebra.algebraMap_self, RingHom.id_apply] at h
  rw [drinfeldJimboGram, Matrix.of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    cartanMatrix, h]

def IsDrinfeldJimboData [Fintype ι] (A P C : Matrix ι ι ℤ) : Prop :=
  A = b.drinfeldJimboGram d e ∧ C * P = A

theorem isDrinfeldJimboData_gram [Fintype ι] [DecidableEq ι] :
    b.IsDrinfeldJimboData d e (b.drinfeldJimboGram d e) (b.drinfeldJimboGram d e) 1 :=
  ⟨rfl, Matrix.one_mul _⟩

theorem IsDrinfeldJimboData.cartanExponent_root [Fintype ι] {A P C : Matrix ι ι ℤ}
    (h : b.IsDrinfeldJimboData d e A P C) (α β : b.support) :
    b.cartanExponent d (Pr.root β) (Finsupp.single α 1) = (C * P) (e α) (e β) := by
  rw [h.2, h.1, cartanExponent, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single,
    one_smul, drinfeldJimboGram, Matrix.of_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, RootPairing.root_coroot'_eq_pairing]

theorem IsDrinfeldJimboData.weightCharacter_root [Fintype ι] {A P C : Matrix ι ι ℤ}
    (h : b.IsDrinfeldJimboData d e A P C) {k : Type*} [Field k] (ζ : kˣ) (α β : b.support) :
    b.weightCharacter d ζ (Pr.root β) (AddMonoidAlgebra.single (Finsupp.single α 1) 1) =
      ((ζ ^ (C * P) (e α) (e β) : kˣ) : k) := by
  rw [weightCharacter_single, h.cartanExponent_root]

end RootPairing.Base



namespace RootPairing.Base

open QuantumGroup QuantumGroup.DrinfeldJimbo

variable {ιR M N : Type*} [AddCommGroup M] [AddCommGroup N] {Pr : RootPairing ιR ℤ M N}
  (b : Pr.Base) (d : Pr.RootSymmetriser) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A P C : Matrix ι ι ℤ} (w : List ι) {k : Type*} [Field k]
  (ζ : kˣ) (p : ℕ) (e : b.support ≃ ι)

omit [DecidableEq ι] in
theorem IsDrinfeldJimboData.vecMul_sum_eq_cartanExponent (h : b.IsDrinfeldJimboData d e A P C)
    (β : b.support) (r : b.support →₀ ℤ) :
    ((∑ a, (Finsupp.domCongr e r) a • C a) ᵥ* P) (e β) = b.cartanExponent d (Pr.root β) r := by
  induction r using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_smul,
      Finset.sum_const_zero, Matrix.zero_vecMul]
  | add f g hf hg =>
    rw [map_add (b.cartanExponent d (Pr.root β)), ← hf, ← hg]
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib,
      Matrix.add_vecMul]
  | single α n =>
    have hs : (∑ a, (Finsupp.single (e α) n : ι →₀ ℤ) a • C a) = n • C (e α) := by
      rw [Finset.sum_eq_single (e α)
        (fun a _ ha => by rw [Finsupp.single_eq_of_ne ha, zero_smul])
        (fun h' => absurd (Finset.mem_univ _) h'), Finsupp.single_eq_same]
    have hCP : (C (e α) ᵥ* P) (e β) = (C * P) (e α) (e β) := by
      simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply]
    rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_single, hs, Matrix.smul_vecMul,
      Pi.smul_apply, hCP, h.2, h.1, cartanExponent, LinearMap.toAddMonoidHom_coe,
      Finsupp.linearCombination_single, drinfeldJimboGram, Matrix.of_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, RootPairing.root_coroot'_eq_pairing]

end RootPairing.Base
