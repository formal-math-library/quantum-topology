/-
Representations of Serre's Lie algebra in which no Chevalley generator acts by zero.
-/
import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.InvariantForm
import Mathlib.Algebra.Lie.Killing

/-!
# Faithfulness on Serre's Lie algebra

In finite type every ideal of Serre's Lie algebra has a complementary ideal, and the degrees of
`e_i` and `-α_i` are lines; so each `e_i` and `f_i` lies in the ideal or in its complement.

* `QuantumGroup.CartanDatum.injective_of_gen_ne_zero`: a homomorphism of Lie algebras out of
  Serre's Lie algebra that sends no `e_i` and no `f_i` to zero is injective.
-/

noncomputable section

open Canon.SerreAlgebra

namespace QuantumGroup.CartanDatum

variable {I : Type*} [DecidableEq I] (C : CartanDatum I) {k : Type*} [Field k] [CharZero k]

/-- A homomorphism out of Serre's Lie algebra of finite type is injective when the images of all
Chevalley generators `e_i`, `f_i` are nonzero. -/
theorem injective_of_gen_ne_zero [Fintype I] (hC : C.IsFiniteType) {L : Type*} [LieRing L]
    [LieAlgebra k L] (σ : Matrix.ToLieAlgebra k C.cartan →ₗ⁅k⁆ L)
    (he : ∀ i, σ (genE k C.cartan i) ≠ 0) (hf : ∀ i, σ (genF k C.cartan i) ≠ 0) :
    Function.Injective σ := by
  classical
  have hD := C.isFiniteType_toOther hC
  let D := C.toOther
  have : FiniteDimensional k (D.lieAlgebra k) := finiteDimensional (k := k) hD
  have := isKilling (k := k) hD
  let σ' : D.lieAlgebra k →ₗ⁅k⁆ L := σ
  let J : LieIdeal k (D.lieAlgebra k) := σ'.ker
  have hJ := J.isCompl_killingCompl
  set J' := LieIdeal.killingCompl k (D.lieAlgebra k) J
  have hline : ∀ (i : I) (x : D.lieAlgebra k),
      (∀ j, ⁅genH k (Matrix.of D.a) j, x⁆ =
        D.rootLattice.coroot j (Finsupp.single i 1) • x) →
      ∃ c : k, x = c • genE k (Matrix.of D.a) i := by
    intro i x hx
    have h := (piece_single_le (D := D) (k := k) i one_pos).1 ((mem_piece_iff hD).2 hx)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨c, hc.symm⟩
  have hsplit : ∀ (z : D.lieAlgebra k), ∃ a ∈ J, ∃ b ∈ J', a + b = z ∧
      ∀ (y : D.lieAlgebra k) (c : ℤ), ⁅y, z⁆ = c • z → ⁅y, a⁆ = c • a := by
    intro z
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
      (show z ∈ J.toSubmodule ⊔ J'.toSubmodule by
        rw [← LieSubmodule.sup_toSubmodule, hJ.sup_eq_top, LieSubmodule.top_toSubmodule]
        exact Submodule.mem_top)
    refine ⟨a, ha, b, hb, hab, fun y c hyz => sub_eq_zero.1 ?_⟩
    have h1 : ⁅y, a⁆ - c • a ∈ J := sub_mem (J.lie_mem ha) (zsmul_mem ha c)
    have h2 : ⁅y, a⁆ - c • a ∈ J' := by
      have e : ⁅y, a⁆ - c • a = -(⁅y, b⁆ - c • b) := by
        rw [← hab, lie_add, smul_add] at hyz
        rw [eq_neg_iff_add_eq_zero, sub_add_sub_comm, hyz, sub_self]
      rw [e]
      exact neg_mem (sub_mem (J'.lie_mem hb) (zsmul_mem hb c))
    exact (LieSubmodule.mem_bot _).1 (hJ.inf_eq_bot ▸ LieSubmodule.mem_inf _ _ _ |>.2 ⟨h1, h2⟩)
  have hE : ∀ i, genE k (Matrix.of D.a) i ∈ J' := by
    intro i
    obtain ⟨a, ha, b, hb, hab, hw⟩ := hsplit (genE k (Matrix.of D.a) i)
    obtain ⟨c, hc⟩ := hline i a fun j => hw _ _ (lie_genH_of_mem (genE_mem i) j)
    have hc0 : c = 0 := by
      by_contra h0
      refine he i (LieHom.mem_ker.1 (?_ : genE k (Matrix.of D.a) i ∈ J))
      rw [← inv_smul_smul₀ h0 (genE k (Matrix.of D.a) i), ← hc]
      exact J.smul_mem _ ha
    rw [← hab, hc, hc0, zero_smul, zero_add]
    exact hb
  have hF : ∀ i, genF k (Matrix.of D.a) i ∈ J' := by
    intro i
    obtain ⟨a, ha, b, hb, hab, hw⟩ := hsplit (genF k (Matrix.of D.a) i)
    have hmem : chevalley D k a ∈ piece D k (Finsupp.single i 1) := by
      have h := chevalley_mem ((mem_piece_iff hD).2 fun j =>
        hw _ _ (lie_genH_of_mem (genF_mem i) j))
      rwa [neg_neg] at h
    obtain ⟨c, hc⟩ := hline i _ ((mem_piece_iff hD).1 hmem)
    have hca : a = (-c) • genF k (Matrix.of D.a) i := by
      rw [← chevalley_chevalley a, hc, map_smul, (chevalley_gen i).2.1, smul_neg, neg_smul]
    have hc0 : c = 0 := by
      by_contra h0
      refine hf i (LieHom.mem_ker.1 (?_ : genF k (Matrix.of D.a) i ∈ J))
      rw [← inv_smul_smul₀ (neg_ne_zero.2 h0) (genF k (Matrix.of D.a) i), ← hca]
      exact J.smul_mem _ ha
    rw [← hab, hca, hc0, neg_zero, zero_smul, zero_add]
    exact hb
  suffices h : ∀ x : D.lieAlgebra k, σ' x = 0 → x = 0 from
    (injective_iff_map_eq_zero σ).2 h
  intro x hx
  have hx' : x ∈ J' :=
    eq_top_of_genE_genF_mem (Matrix.of D.a) (LieIdeal.toLieSubalgebra k _ J') hE hF x
  exact (LieSubmodule.mem_bot _).1
    (hJ.inf_eq_bot ▸ (LieSubmodule.mem_inf _ _ _).2 ⟨LieHom.mem_ker.2 hx, hx'⟩)

end QuantumGroup.CartanDatum

end
