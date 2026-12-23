import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModule
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Weyl modules in rank one

The vectors `F^(r) v_λ`, `r ≤ λ`, form a basis of the Weyl module of `sl₂` at every parameter.
-/

noncomputable section

open Finsupp

namespace Canon

open QuantumGroup lusztigForm

variable {I : Type*} {D : CartanDatum I} {n : I → ℕ}

lemma lusztigForm.fWeight_single (i : I) (r : ℕ) :
    fWeight D n [(i, r)] i = (n i : ℤ) - 2 * r := by
  simp [fWeight, fDegree, CartanDatum.weightLattice, RootDatum.rootHom, linearCombination_single,
    D.a_self]
  ring

namespace QuantumGroup

lemma dividedE_dividedF_smul_highestWeightVector (i : I) (r : ℕ) :
    (dividedE i r : GenericQuantumGroup D) • (dividedF i r : GenericQuantumGroup D) •
      highestWeightVector D n = qBinom (qVar ^ D.d i) (n i) r • highestWeightVector D n := by
  rw [← mul_smul (dividedE i r : GenericQuantumGroup D),
      dividedE_mul_dividedF r r, min_self,
    Finset.sum_range_succ, add_smul, Finset.sum_smul, Finset.sum_eq_zero fun j hj => ?_, zero_add]
  · simp only [Nat.sub_self, dividedE, dividedF, qFactorial_zero, inv_one, one_smul, pow_zero,
      one_mul, mul_one]
    rw [kBinom_smul_of_Ki_smul (Ki_smul_highestWeightVector i),
      show (n i : ℤ) + (2 * (r : ℤ) - r - r) = n i by ring, qChoose_natCast]
  · obtain ⟨s, hs⟩ : ∃ s, r - j = s + 1 :=
      Nat.exists_eq_add_one.2 (Nat.sub_pos_of_lt (Finset.mem_range.1 hj))
    have h0 : (dividedE i (s + 1) : GenericQuantumGroup D) • highestWeightVector D n = 0 := by
      rw [dividedE, smul_assoc, pow_succ, mul_smul, E_smul_highestWeightVector, smul_zero,
        smul_zero]
    rw [mul_smul, mul_smul, hs, h0, smul_zero, smul_zero]

lemma dividedF_smul_highestWeightVector_ne_zero {i : I} {r : ℕ} (hr : r ≤ n i) :
    (dividedF i r : GenericQuantumGroup D) • highestWeightVector D n ≠ 0 := fun h => by
  have e := dividedE_dividedF_smul_highestWeightVector (D := D) (n := n) i r
  rw [h, smul_zero] at e
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hr
  refine qFactorial_ne_zero (parameterIsGeneric_qVar (D := D) i) (n i) ?_
  rw [hb, ← qBinom_mul_qFactorial, ← hb,
    (smul_eq_zero.1 e.symm).resolve_right highestWeightVector_ne_zero, zero_mul, zero_mul]

lemma linearIndependent_dividedF_smul_highestWeightVector (i : I) :
    LinearIndependent (RatFunc ℚ) fun r : Fin (n i + 1) =>
      (dividedF i r : GenericQuantumGroup D) • highestWeightVector D n := by
  refine Module.End.eigenvectors_linearIndependent'
    (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (HighestWeightModule D n)
      (Ki i : GenericQuantumGroup D))
    (fun r : Fin (n i + 1) =>
      (((qVar ^ D.d i) ^ fWeight D n [(i, (r : ℕ))] i : (RatFunc ℚ)ˣ) : RatFunc ℚ))
    (fun a b h => Fin.ext ?_) _ fun r => ⟨?_,
        dividedF_smul_highestWeightVector_ne_zero (Nat.lt_succ_iff.1 r.2)⟩
  · by_contra hne
    have h' := Units.ext h
    refine parameterIsGeneric_qVar (D := D) i (fWeight D n [(i, (a : ℕ))] i -
      fWeight D n [(i, (b : ℕ))] i) ?_ (by rw [zpow_sub, h', mul_inv_cancel])
    rw [fWeight_single, fWeight_single]
    omega
  · rw [Module.End.mem_eigenspace_iff]
    simpa [fVector_cons] using Ki_smul_fVector (n := n) i [(i, (r : ℕ))]

end QuantumGroup

namespace LusztigSpecialisation

variable {k : Type*} [Field k] [CharZero k] {ζ : kˣ}

lemma dividedF_smul_weylVector_ne_zero [Subsingleton I] (i : I) {r : ℕ} (hr : r ≤ n i) :
    ofForm D ζ (lusztigForm.dividedF D i r) • weylVector D ζ n ≠ 0 := by
  classical
  have hli := linearIndependent_dividedF_smul_highestWeightVector (D := D) (n := n) i
  obtain ⟨φ₀, hφ⟩ := LinearMap.exists_extend
    ((lapply (⟨r, Nat.lt_succ_iff.2 hr⟩ : Fin (n i + 1))).comp hli.repr)
  let φ : GenericQuantumGroup D →ₗ[RatFunc ℚ] RatFunc ℚ :=
    φ₀.comp ((HighestWeightModule.mk D n).restrictScalars (RatFunc ℚ))
  have hδ : ∀ s, φ (QuantumGroup.dividedF i s) = if s = r then 1 else 0 := fun s => by
    change φ₀ (HighestWeightModule.mk D n _) = _
    rw [HighestWeightModule.mk_eq_smul]
    rcases lt_or_ge s (n i + 1) with hs | hs
    · have hm := Submodule.subset_span (R := RatFunc ℚ) (Set.mem_range_self (f := fun r :
        Fin (n i + 1) => (QuantumGroup.dividedF i r : GenericQuantumGroup D) •
          highestWeightVector D n) ⟨s, hs⟩)
      have := LinearMap.congr_fun hφ ⟨_, hm⟩
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at this
      refine this.trans ?_
      rw [hli.repr_eq_single ⟨s, hs⟩ ⟨_, hm⟩ rfl]
      simp [single_apply, Fin.ext_iff]
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
      rw [if_neg (by omega), QuantumGroup.dividedF, smul_assoc, add_comm, pow_add, mul_smul,
        F_pow_smul_highestWeightVector, smul_zero, smul_zero, map_zero]
  refine smul_weylVector_ne_zero D ζ n φ (fun u => ?_)
    (fun u hu => by change φ₀ (HighestWeightModule.mk D n u) = 0
                    rw [HighestWeightModule.mk_eq_zero hu, map_zero])
    (u := lusztigForm.dividedF D i r) (c := 1) ((hδ r).trans (by simp)) (by simp)
  obtain ⟨g, hg, hug⟩ := exists_sub_mem_highestWeightIdeal n u
  have e : φ (u : GenericQuantumGroup D) = φ (g : GenericQuantumGroup D) := by
    have h0 : φ ((u - g : lusztigForm D) : GenericQuantumGroup D) = 0 := by
      change φ₀ (HighestWeightModule.mk D n _) = 0
      rw [HighestWeightModule.mk_eq_zero hug, map_zero]
    rw [AddSubgroupClass.coe_sub, map_sub, sub_eq_zero] at h0
    exact h0
  rw [e]
  clear e hug u
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w, rfl⟩ := hg
    obtain ⟨c, s, hc⟩ := exists_fMonomial_eq_smul (D := D) i w
    refine ⟨if s = r then c else 0, ?_⟩
    rw [hc, SetLike.val_smul, laurent_smul_def, map_smul]
    show _ = rationalLaurentHom c • φ (QuantumGroup.dividedF i s)
    rw [hδ]
    split_ifs <;> simp
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨c', hc'⟩ := hb
    exact ⟨c + c', by simp [hc, hc']⟩
  | smul t a _ ha =>
    obtain ⟨c, hc⟩ := ha
    exact ⟨t * c, by rw [map_mul, hc, SetLike.val_smul, laurent_smul_def, map_smul, smul_eq_mul]⟩

/-- In rank one the vectors `F^(r) v_λ`, `r ≤ λ`, are linearly independent at every parameter. -/
lemma linearIndependent_dividedF_smul_weylVector [Subsingleton I] (i : I) :
    LinearIndependent k fun r : Fin (n i + 1) =>
      ofForm D ζ (lusztigForm.dividedF D i r) • weylVector D ζ n :=
  ((iSupIndep_weightSpace (D := D) (ζ := ζ) (V := WeylModule D ζ n)).comp
    (f := fun r : Fin (n i + 1) => fWeight D n [(i, (r : ℕ))])
    fun a b h => Fin.ext (by
      have := congrFun h i
      simp only [fWeight_single] at this
      omega)).linearIndependent _
    (fun r => by simpa [fMonomial] using
      fMonomial_smul_weylVector_mem_weightSpace D ζ n [(i, (r : ℕ))])
    fun r => dividedF_smul_weylVector_ne_zero i (Nat.lt_succ_iff.1 r.2)

variable (ζ) in
/-- In rank one Weyl modules are finite-dimensional. -/
lemma finite_weylModule [Subsingleton I] (i : I) : Module.Finite k (WeylModule D ζ n) :=
  Module.Finite.of_basis (Module.Basis.mk
      (linearIndependent_dividedF_smul_weylVector (D := D) (ζ := ζ) i)
    (span_dividedF_smul_weylVector i).ge)

variable (ζ) in
/-- The Weyl module of highest weight `λ` in rank one has dimension `λ + 1`. -/
lemma finrank_weylModule [Subsingleton I] (i : I) :
    Module.finrank k (WeylModule D ζ n) = n i + 1 := by
  rw [Module.finrank_eq_card_basis (Module.Basis.mk
      (linearIndependent_dividedF_smul_weylVector (D := D) (ζ := ζ) i)
    (span_dividedF_smul_weylVector i).ge), Fintype.card_fin]

/-- In rank one the weights of the Weyl module of highest weight `λ` are `λ - 2 r`, `r ≤ λ`. -/
lemma exists_weight_weylModule [Subsingleton I] (i : I) {μ : I → ℤ}
    (h : weightSpace D ζ (WeylModule D ζ n) μ ≠ ⊥) : ∃ r ≤ n i, μ i = (n i : ℤ) - 2 * r := by
  by_contra! hc
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine hne (Submodule.disjoint_def.1 (iSupIndep_weightSpace (D := D) (ζ := ζ)
    (V := WeylModule D ζ n) μ) x hx ?_)
  refine Submodule.span_le.2 ?_ ((span_dividedF_smul_weylVector (D := D) (ζ := ζ) (n := n) i).ge
    (Submodule.mem_top (x := x)))
  rintro _ ⟨r, rfl⟩
  refine Submodule.mem_iSup_of_mem (fWeight D n [(i, (r : ℕ))])
    (Submodule.mem_iSup_of_mem (fun e => hc r (Nat.lt_succ_iff.1 r.2)
      ((congrFun e i).symm.trans (fWeight_single i r))) ?_)
  simpa [fMonomial] using fMonomial_smul_weylVector_mem_weightSpace D ζ n [(i, (r : ℕ))]

end LusztigSpecialisation

end Canon
