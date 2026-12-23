import Canon.Other.Proofs.Lemmas.QuantumGroup.StandardVectorPairing
import Canon.Other.Proofs.Lemmas.QuantumGroup.TwistedShapovalovNondegenerate
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Adjunction of `E` and `F` on standard vectors

Against a standard vector the twisted Shapovalov form turns `F i` into a multiple of `E i`, and a
vector orthogonal to all standard vectors in the second argument vanishes.

## Main statements

* `Canon.QuantumGroup.HighestWeightTensor.quasiRTwistedForm_F_smul_standardVector`
* `Canon.QuantumGroup.HighestWeightTensor.eq_zero_of_forall_standardVector_left`
-/

noncomputable section

open MulOpposite

namespace Canon.QuantumGroup.HighestWeightTensor

universe u

variable {I : Type u} {D : CartanDatum I} {ℓ : ℕ} {n : Fin ℓ → I → ℕ}

/-- `F i` on a standard vector of weight `c` at `i` is adjoint to `q_i ^ (c - 1) E i`. -/
theorem quasiRTwistedForm_F_smul_standardVector (i : I) (l : List (Option I))
    (y : HighestWeightTensor D n) :
    quasiRTwistedForm D n ((F i : QuantumGroup D.rootLattice qVar) • standardVector D n l) y =
      (((qVar ^ D.d i) ^ (strandWeight D n l i - 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        quasiRTwistedForm D n (standardVector D n l)
          ((E i : QuantumGroup D.rootLattice qVar) • y) := by
  set c := strandWeight D n l i
  have hK : (K (-D.rootLattice.root i) : QuantumGroup D.rootLattice qVar) • standardVector D n l =
      (((qVar ^ D.d i) ^ (-c) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • standardVector D n l := by
    have h := congrArg (fun v => (((qVar ^ D.d i) ^ (-c) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
      (K (-D.rootLattice.root i) : QuantumGroup D.rootLattice qVar) • v)
      (Ki_smul_standardVector (D := D) i n l)
    simp only [Ki_eq, ← mul_smul, K_mul_K, neg_add_cancel, K_zero, one_smul] at h
    rw [smul_comm (K (-D.rootLattice.root i) : QuantumGroup D.rootLattice qVar), smul_smul,
      ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul] at h
    exact h.symm
  have hKi : ∀ x : HighestWeightTensor D n, quasiRTwistedForm D n (standardVector D n l)
      ((Ki i : QuantumGroup D.rootLattice qVar) • x) =
      (((qVar ^ D.d i) ^ c : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        quasiRTwistedForm D n (standardVector D n l) x := fun x => by
    have h := quasiRTwistedForm_smul n (K (-D.rootLattice.root i)) (standardVector D n l) x
    rw [tau_K, unop_op, neg_neg, hK, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul] at h
    rw [Ki_eq, ← h]
    congr 1
    simp
  rw [quasiRTwistedForm_smul, tau_F, unop_op, smul_assoc, mul_smul, map_smul, smul_eq_mul,
    hKi, ← mul_assoc, ← Units.val_mul, sub_eq_neg_add, zpow_add, zpow_neg_one]

/-- A list of strands is its red strands and the colours of its black ones. -/
lemma coe_eq_replicate_add_map (z : List (Option I)) :
    (z : Multiset (Option I)) =
      Multiset.replicate (redStrands z) none +
        ((z.filterMap id : List I) : Multiset I).map some := by
  induction z with
  | nil => simp [redStrands]
  | cons s z ih =>
    cases s <;> simp [redStrands, ← Multiset.cons_coe, ih, Multiset.replicate_succ]

open scoped Classical in
/-- Standard vectors of lists that are not permutations of each other are orthogonal. -/
lemma quasiRTwistedForm_standardVector_eq_zero_of_not_perm (w z : List (Option I))
    (h : ¬ w.Perm z) :
    quasiRTwistedForm D n (standardVector D n w) (standardVector D n z) = 0 := by
  by_cases hw : redStrands w = ℓ
  swap
  · simp [standardVector_eq_zero n hw]
  by_cases hz : redStrands z = ℓ
  swap
  · simp [standardVector_eq_zero n hz]
  refine quasiRTwistedForm_standardVector_eq_zero n w z fun hp => h ?_
  rw [← Multiset.coe_eq_coe, coe_eq_replicate_add_map w, coe_eq_replicate_add_map z, hw, hz,
    Multiset.coe_eq_coe.2 hp]

/-- The twisted form has no kernel in the second argument. -/
theorem eq_zero_of_forall_standardVector_left {x : HighestWeightTensor D n}
    (h : ∀ z, quasiRTwistedForm D n (standardVector D n z) x = 0) : x = 0 := by
  classical
  obtain ⟨L, hL, hx⟩ := Submodule.mem_span_finite_of_mem_span
    (show x ∈ Submodule.span (RatFunc ℚ) (Set.range (standardVector D n)) by
      rw [span_standardVector]; trivial)
  choose! l hl using fun v (hv : v ∈ Set.range (standardVector D n)) => hv
  let S : Finset (List (Option I)) := L.biUnion fun v => (l v).permutations.toFinset
  let U := Submodule.span (RatFunc ℚ) (standardVector D n '' S)
  have : FiniteDimensional (RatFunc ℚ) U :=
    FiniteDimensional.span_of_finite _ (S.finite_toSet.image _)
  have hxU : x ∈ U := by
    refine Submodule.span_le.2 (fun v hv => ?_) hx
    refine Submodule.subset_span ⟨l v, ?_, ?_⟩
    · simp only [S, Finset.coe_biUnion, Set.mem_iUnion, SetLike.mem_coe, List.mem_toFinset]
      exact ⟨v, hv, List.mem_permutations.2 (List.Perm.refl _)⟩
    · exact hl v (hL hv)
  have hleft : ∀ u ∈ U, (∀ y ∈ U, quasiRTwistedForm D n u y = 0) → u = 0 := fun u hu h0 =>
    eq_zero_of_forall_standardVector fun z => by
      by_cases hz : z ∈ S
      · exact h0 _ (Submodule.subset_span ⟨z, hz, rfl⟩)
      · clear h0
        induction hu using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨w, hw, rfl⟩ := hu
          refine quasiRTwistedForm_standardVector_eq_zero_of_not_perm w z fun hp => hz ?_
          simp only [S, SetLike.mem_coe, Finset.mem_biUnion, List.mem_toFinset,
            List.mem_permutations] at hw ⊢
          obtain ⟨v, hv, hwv⟩ := hw
          exact ⟨v, hv, hp.symm.trans hwv⟩
        | zero => simp
        | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
        | smul c a _ ha => rw [map_smulₛₗ, LinearMap.smul_apply, ha, smul_zero]
  let b := Module.finBasis (RatFunc ℚ) U
  let f : Fin _ → Module.Dual (RatFunc ℚ) U := fun j =>
    (quasiRTwistedForm D n (b j : U).1).comp U.subtype
  have hf : LinearIndependent (RatFunc ℚ) f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : ∑ j, barQ (g j) • b j = 0 := by
      refine Subtype.ext (hleft _ (∑ j, barQ (g j) • b j).2 fun y hy => ?_)
      have := LinearMap.congr_fun hg ⟨y, hy⟩
      simpa [f, map_sum, map_smulₛₗ, LinearMap.sum_apply] using this
    intro j
    have := Fintype.linearIndependent_iff.1 b.linearIndependent _ h0 j
    rwa [map_eq_zero] at this
  have htop := hf.span_eq_top_of_card_eq_finrank'
    (by simp [Subspace.dual_finrank_eq])
  refine congrArg Subtype.val ((Module.forall_dual_apply_eq_zero_iff (RatFunc ℚ)
    (⟨x, hxU⟩ : U)).1 fun φ => ?_)
  have hker : ∀ j, f j ⟨x, hxU⟩ = 0 := fun j => by
    have hb : ∀ u ∈ U, quasiRTwistedForm D n u x = 0 := fun u hu => by
      induction hu using Submodule.span_induction with
      | mem u hu => obtain ⟨z, -, rfl⟩ := hu; exact h z
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
      | smul c a _ ha => rw [map_smulₛₗ, LinearMap.smul_apply, ha, smul_zero]
    exact hb _ (b j : U).2
  have hφ : φ ∈ Submodule.span (RatFunc ℚ) (Set.range f) := htop ▸ Submodule.mem_top
  have hle : Submodule.span (RatFunc ℚ) (Set.range f) ≤
      LinearMap.ker (LinearMap.applyₗ (⟨x, hxU⟩ : U)) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 hker)
  exact hle hφ

end Canon.QuantumGroup.HighestWeightTensor

end
