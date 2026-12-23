import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.PiRMatrix

/-!
# The quantum group at parameter one

At `q = 1` every `K γ` fixes weight vectors, so the pivotal element is one on modules of type one
and the R-matrix reduces to its Cartan part.
-/

noncomputable section

open TensorProduct Finsupp

namespace Canon.LusztigSpecialisation

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] [CharZero k]
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D (1 : kˣ)) V]
  [IsScalarTower k (LusztigSpecialisation D (1 : kˣ)) V]

lemma ofForm_K_smul_one {μ : I → ℤ} {v : V} (hv : v ∈ weightSpace D (1 : kˣ) V μ) (γ : I →₀ ℤ) :
    ofForm D (1 : kˣ) (lusztigForm.K D γ) • v = v := by
  have hadd : ∀ γ δ, lusztigForm.K D (γ + δ) = lusztigForm.K D γ * lusztigForm.K D δ :=
    fun γ δ => Subtype.ext (QuantumGroup.K_mul_K γ δ).symm
  have h0 : lusztigForm.K D 0 = 1 := Subtype.ext QuantumGroup.K_zero
  have h1 : ∀ i, ofForm D (1 : kˣ) (lusztigForm.K D (single i 1)) • v = v := fun i => by
    simpa using (mem_weightSpace.1 hv).1 i
  have hneg : ∀ δ, ofForm D (1 : kˣ) (lusztigForm.K D δ) • v = v →
      ofForm D (1 : kˣ) (lusztigForm.K D (-δ)) • v = v := fun δ h => by
    conv_lhs => rw [← h]
    rw [← mul_smul, ← map_mul, ← hadd, neg_add_cancel, h0, map_one, one_smul]
  induction γ using Finsupp.induction_linear with
  | zero => rw [h0, map_one, one_smul]
  | add γ δ hγ hδ => rw [hadd, map_mul, mul_smul, hδ, hγ]
  | single i a =>
    induction a using Int.induction_on with
    | zero => rw [single_zero, h0, map_one, one_smul]
    | succ a ha => rw [single_add, hadd, map_mul, mul_smul, h1, ha]
    | pred a ha =>
      rw [sub_eq_add_neg, single_add, hadd, map_mul, mul_smul, single_neg (a := i) (b := (1 : ℤ)),
        hneg _ (h1 i), ha]

/-- At parameter one the pivotal element is one on modules of type one. -/
lemma pivotalElement_smul_one (hV : IsTypeOne D (1 : kˣ) V) (v : V) :
    pivotalElement D (1 : kˣ) • v = v :=
  Submodule.iSup_induction (motive := fun v => pivotalElement D (1 : kˣ) • v = v) _
    (hV ▸ Submodule.mem_top (x := v)) (fun _ _ hv => ofForm_K_smul_one hv _) (smul_zero _)
    fun a b ha hb => by rw [smul_add, ha, hb]

variable [Fintype I] {s : kˣ} {word : List I}
  {W : Type*} [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D (1 : kˣ)) W]
  [IsScalarTower k (LusztigSpecialisation D (1 : kˣ)) W]

/-- At parameter one the R-matrix is the scalar `c` wherever its Cartan part is. -/
lemma isRMatrixAction_one (hV : IsTypeOne D (1 : kˣ) V) (hW : IsTypeOne D (1 : kˣ) W) {c : k}
    (hs : s ^ D.weightDenominator = 1)
    (hword : D.IsLongestWord word)
    (hc : ∀ μ ν, weightSpace D (1 : kˣ) V μ ≠ ⊥ → weightSpace D (1 : kˣ) W ν ≠ ⊥ →
      ((s ^ (D.symmetriserGcd * D.weightExponent μ ν) : kˣ) : k) = c) :
    IsRMatrixAction D (1 : kˣ) s word V W (c • LinearMap.id) := by
  refine ⟨hs, hword, hV, hW, fun μ ν v hv w hw => ?_⟩
  have hne : ∀ m, m ≠ 0 → rMatrixTerm D (1 : kˣ) s word V W m μ ν v w = 0 :=
      fun m hm => by
    obtain ⟨r, hr⟩ := Function.ne_iff.1 hm
    have h0 : rMatrixCoefficient D (1 : kˣ) word m = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by simp [zero_pow (show m r ≠ 0 from hr)])
    rw [rMatrixTerm, h0, zero_mul, zero_smul]
  refine ⟨(Set.finite_singleton 0).subset fun m hm => by_contra fun h => hm (hne m h), ?_⟩
  rw [finsum_eq_single _ 0 hne, rMatrixTerm, formMonomialE_zero, formMonomialF_zero, map_one,
    one_smul, one_smul]
  simp only [rMatrixCoefficient, monomialWeight, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    add_zero, sub_zero, LinearMap.smul_apply, LinearMap.id_apply]
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  rw [hc μ ν (fun h => hv0 (by simpa [h] using hv)) fun h => hw0 (by simpa [h] using hw)]
  simp [qFactorial]

end Canon.LusztigSpecialisation

end
