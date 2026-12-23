/-
Tests for the highest weight modules of the h-adic quantum group.
-/
import Canon.Lemmas.Links3.QuantumGroup.HadicHighestWeight
import Canon.Lemmas.QuantumGroup.UhStandardHighestWeight
import Canon.Lemmas.RootSystem.FiniteType
import Canon.Published3.QuantumGroup.HadicHighestWeight
import Canon.Published3.QuantumGroup.UhHighestWeightModule
import Canon.QuantumGroup.UhHopf

/-!
# Tests for the weight spaces and highest weight modules of `U_h(𝔤)`

* The generators `E_i` and `F_i` raise and lower the weights by the simple root `α_i`, and vectors
  of different weights are independent.
* A highest weight module of finite rank is spanned by the words in the `F_i` applied to a highest
  weight vector; its weights are the highest weight minus sums of simple roots, and in finite type
  the highest weight is unique and its weight space is spanned by the highest weight vector.
* The representation `V_n` of `U_h(𝔰𝔩₂)` is a highest weight module of highest weight `n`; the
  trivial representation of rank two is no highest weight module.
* The irreducible representations of finite rank `DrinfeldJimbo.IsHighestWeightModule` are the
  highest weight modules that are free of finite rank.
-/

namespace Published3.QuantumGroup

open PowerSeries _root_.QuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}
  {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] (ρ : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ V)

/-- An irreducible representation of finite rank is a highest weight module that is free of finite
rank. -/
theorem isHighestWeightModule_iff {μ : I → ℤ} {e : V} :
    DrinfeldJimbo.IsHighestWeightModule ρ μ e ↔
      Module.Free k⟦X⟧ V ∧ Module.Finite k⟦X⟧ V ∧ IsHadicHighestWeightVector ρ μ e :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.ne_zero, h.2.2.map_E, h.2.2.mem_weightSpace, h.2.2.exists_map_eq⟩⟩

/-- `H_α = d_i • H_i` acts on `V[μ]` as the scalar `(α_i, μ) = d_i ⟨μ, α_i^∨⟩`. -/
theorem map_smul_H_of_mem {μ : I → ℤ} {v : V} (hv : v ∈ hadicWeightSpace ρ μ) (i : I) :
    ρ (C.d i • UhB.H k C t i) v = (((C.d i : ℤ) * μ i : ℤ) : k⟦X⟧) • v := by
  rw [map_nsmul, LinearMap.smul_apply, hv i, ← Nat.cast_smul_eq_nsmul k⟦X⟧, smul_smul]
  push_cast
  rfl

/-- `F_i` lowers the weights by `α_i`. -/
theorem map_F_mem {μ : I → ℤ} {v : V} (hv : v ∈ hadicWeightSpace ρ μ) (i : I) :
    ρ (UhB.F k C t i) v ∈ hadicWeightSpace ρ (μ - C.simpleRoot i) :=
  HadicHighestWeight.map_F_mem ρ hv i

/-- `E_i` raises the weights by `α_i`. -/
theorem map_E_mem {μ : I → ℤ} {v : V} (hv : v ∈ hadicWeightSpace ρ μ) (i : I) :
    ρ (UhB.E k C t i) v ∈ hadicWeightSpace ρ (μ + C.simpleRoot i) := fun j => by
  have h := congrArg (fun x => ρ x v) (UhB.H_mul_E_sub k C t j i)
  simp only [map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply, hv j, map_smul] at h
  rw [sub_eq_iff_eq_add.1 h, Pi.add_apply, CartanDatum.simpleRoot]
  rw [Int.cast_add, add_smul, map_zsmul, LinearMap.smul_apply,
    Int.cast_smul_eq_zsmul k⟦X⟧ (C.cartan j i)]
  abel

/-- A vector of weight `ν` that is a combination of vectors of other weights is zero. -/
theorem eq_zero_of_mem_span {ν : I → ℤ} {v : V} (hv : v ∈ hadicWeightSpace ρ ν)
    (hspan : v ∈ Submodule.span k⟦X⟧ {u | ∃ μ : I → ℤ, μ ≠ ν ∧ u ∈ hadicWeightSpace ρ μ}) :
    v = 0 := by
  suffices h : ∀ x ∈ Submodule.span k⟦X⟧ {u | ∃ μ : I → ℤ, μ ≠ ν ∧ u ∈ hadicWeightSpace ρ μ},
      ∃ P ∈ Algebra.adjoin k⟦X⟧ (Set.range (UhB.H k C t)),
        (∀ w ∈ hadicWeightSpace ρ ν, ρ P w = w) ∧ ρ P x = 0 by
    obtain ⟨P, -, h1, h2⟩ := h v hspan
    rw [← h1 v hv, h2]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨μ, hμ, hu⟩ := hu
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hμ
    have hc : (PowerSeries.C (algebraMap ℚ k ((ν i : ℚ) - μ i)⁻¹) : k⟦X⟧) *
        ((ν i : k⟦X⟧) - (μ i : k⟦X⟧)) = 1 := by
      have h1 : ((ν i : k⟦X⟧) - (μ i : k⟦X⟧)) =
          PowerSeries.C (algebraMap ℚ k ((ν i : ℚ) - μ i)) := by simp
      rw [h1, ← map_mul, ← map_mul, inv_mul_cancel₀
        (sub_ne_zero.2 fun h => hi (Int.cast_injective h).symm), map_one, map_one]
    refine ⟨(PowerSeries.C (algebraMap ℚ k ((ν i : ℚ) - μ i)⁻¹) : k⟦X⟧) •
      (UhB.H k C t i - algebraMap k⟦X⟧ _ (μ i : k⟦X⟧)), Subalgebra.smul_mem _ (sub_mem
        (Algebra.subset_adjoin (Set.mem_range_self i)) (Subalgebra.algebraMap_mem _ _)) _,
        fun w hw => ?_, ?_⟩
    · rw [map_smul, map_sub, AlgHom.commutes, LinearMap.smul_apply, LinearMap.sub_apply, hw i,
        Module.algebraMap_end_apply, ← sub_smul, smul_smul, hc, one_smul]
    · rw [map_smul, map_sub, AlgHom.commutes, LinearMap.smul_apply, LinearMap.sub_apply, hu i,
        Module.algebraMap_end_apply, sub_self, smul_zero]
  | zero => exact ⟨1, one_mem _, fun w _ => by rw [map_one, Module.End.one_apply], map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, hP1, hPx⟩ := hx
    obtain ⟨Q, hQ, hQ1, hQy⟩ := hy
    have hPQ : Commute P Q := Algebra.commute_of_mem_adjoin_of_forall_mem_commute hQ fun b hb =>
      (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hP fun a ha => by
        obtain ⟨i, rfl⟩ := ha
        obtain ⟨j, rfl⟩ := hb
        exact UhB.H_mul_H k C t j i).symm
    refine ⟨P * Q, mul_mem hP hQ, fun w hw => ?_, ?_⟩
    · rw [map_mul, Module.End.mul_apply, hQ1 w hw, hP1 w hw]
    · rw [map_add, map_mul, Module.End.mul_apply, Module.End.mul_apply, hQy, map_zero, add_zero,
        ← Module.End.mul_apply, ← map_mul, hPQ.eq, map_mul, Module.End.mul_apply, hPx, map_zero]
  | smul c x _ hx =>
    obtain ⟨P, hP, hP1, hPx⟩ := hx
    exact ⟨P, hP, hP1, by rw [map_smul, hPx, smul_zero]⟩

/-- A word in the `F_i` applied to a vector of weight `μ` has the weight `μ - ∑ α_i`. -/
theorem map_word_mem {μ : I → ℤ} {e : V} (he : e ∈ hadicWeightSpace ρ μ) (w : List I) :
    ρ (w.map (UhB.F k C t)).prod e ∈ hadicWeightSpace ρ (μ - (w.map C.simpleRoot).sum) :=
  HadicHighestWeight.map_word_mem ρ he w

/-- **Words in the `F_i` span**: a highest weight module of finite rank is spanned by the words in
the `F_i` applied to a highest weight vector. -/
theorem span_words_eq_top [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V] [Module.Finite k⟦X⟧ V]
    {μ : I → ℤ} {e : V} (he : IsHadicHighestWeightVector ρ μ e) :
    Submodule.span k⟦X⟧ (Set.range fun w : List I => ρ (w.map (UhB.F k C t)).prod e) = ⊤ :=
  HadicHighestWeight.span_words_eq_top ρ he

/-- The weights of a highest weight module of finite rank are the highest weight minus sums of
simple roots. -/
theorem exists_eq_sub_sum [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V] [Module.Finite k⟦X⟧ V]
    {μ : I → ℤ} (hμ : IsHadicHighestWeightModule ρ μ) {ν : I → ℤ} (hν : hadicWeightSpace ρ ν ≠ ⊥) :
    ∃ w : List I, ν = μ - (w.map C.simpleRoot).sum := by
  obtain ⟨e, he⟩ := hμ
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hν
  by_contra hc
  push Not at hc
  refine hv0 (eq_zero_of_mem_span ρ hv ?_)
  have h : v ∈ (⊤ : Submodule k⟦X⟧ V) := Submodule.mem_top
  rw [← span_words_eq_top ρ he] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨w, rfl⟩
  exact ⟨_, (hc w).symm, map_word_mem ρ he.mem_weightSpace w⟩

/-- In finite type an empty sum of simple roots is the only one that vanishes. -/
theorem eq_nil_of_sum_eq_zero [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) {w : List I}
    (hw : (w.map C.simpleRoot).sum = 0) : w = [] := by
  have h : ∀ w : List I, C.toWeight (fun i => (w.count i : ℤ)) = (w.map C.simpleRoot).sum := by
    intro w
    induction w with
    | nil => exact C.toWeight_zero
    | cons j w ih =>
      have e : (fun i => ((j :: w).count i : ℤ)) = Pi.single j 1 + fun i => (w.count i : ℤ) := by
        funext i
        rw [List.count_cons, Pi.add_apply, Pi.single_apply, beq_eq_decide]
        push_cast
        simp only [decide_eq_true_eq, eq_comm (a := i)]
        ring
      rw [e, C.toWeight_add, ih, C.toWeight_single, List.map_cons, List.sum_cons]
  have h0 := hC.toWeight_injective ((h w).trans (hw.trans C.toWeight_zero.symm))
  refine List.eq_nil_iff_forall_not_mem.2 fun i hi => ?_
  exact (List.count_pos_iff.2 hi).ne' (by simpa using congrFun h0 i)

/-- **The highest weight space**: in finite type, the vectors of the highest weight are the
multiples of the highest weight vector. -/
theorem hadicWeightSpace_eq_span [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V] [Module.Finite k⟦X⟧ V]
    {μ : I → ℤ} {e : V} (he : IsHadicHighestWeightVector ρ μ e) :
    hadicWeightSpace ρ μ = Submodule.span k⟦X⟧ {e} := by
  refine le_antisymm (fun v hv => ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).2 he.mem_weightSpace)
  have h : (⊤ : Submodule k⟦X⟧ V) ≤ Submodule.span k⟦X⟧ {e} ⊔
      Submodule.span k⟦X⟧ {u | ∃ ν : I → ℤ, ν ≠ μ ∧ u ∈ hadicWeightSpace ρ ν} := by
    rw [← span_words_eq_top ρ he, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    rcases eq_or_ne w [] with rfl | hw
    · exact Submodule.mem_sup_left (by simp)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨_, fun h => hw
        (eq_nil_of_sum_eq_zero hC (by simpa using h)), map_word_mem ρ he.mem_weightSpace w⟩)
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (h (Submodule.mem_top (x := v)))
  have hy' : y ∈ hadicWeightSpace ρ μ :=
    (Submodule.span_singleton_le_iff_mem _ _).2 he.mem_weightSpace hy
  rw [eq_zero_of_mem_span ρ ((Submodule.add_mem_iff_right _ hy').1 hv) hz, add_zero]
  exact hy

/-- In finite type the highest weight of a highest weight module of finite rank is unique. -/
theorem highestWeight_unique [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V] [Module.Finite k⟦X⟧ V] {μ ν : I → ℤ}
    (hμ : IsHadicHighestWeightModule ρ μ) (hν : IsHadicHighestWeightModule ρ ν) : μ = ν := by
  have hbot : ∀ {μ}, IsHadicHighestWeightModule ρ μ → hadicWeightSpace ρ μ ≠ ⊥ := fun h => by
    obtain ⟨e, he⟩ := h
    exact Submodule.ne_bot_iff _ |>.2 ⟨e, he.mem_weightSpace, he.ne_zero⟩
  obtain ⟨w, hw⟩ := exists_eq_sub_sum ρ hμ (hbot hν)
  obtain ⟨w', hw'⟩ := exists_eq_sub_sum ρ hν (hbot hμ)
  have h : w ++ w' = [] := eq_nil_of_sum_eq_zero hC (by
    rw [List.map_append, List.sum_append]
    rw [hw, sub_sub, eq_comm, sub_eq_self] at hw'
    exact hw')
  rw [hw, (List.append_eq_nil_iff.1 h).1, List.map_nil, List.sum_nil, sub_zero]

section Examples

variable (k : Type*) [Field k] [CharZero k]

/-- **The representation `V_n`** of `U_h(𝔰𝔩₂)`, of rank `n + 1`, is a highest weight module of
highest weight `n`. -/
theorem isHadicHighestWeightModule_stdEnd (n : ℕ) :
    IsHadicHighestWeightModule (UhB.stdEnd k (CartanDatum.typeA 1) (UhB.halfParameter k) n
      (UhB.constantCoeff_halfParameter_ne_zero k)) fun _ => (n : ℤ) := by
  obtain ⟨hE, hH, -, hgen⟩ := UhB.stdVec_zero_highestWeight k n
    (UhB.constantCoeff_halfParameter_ne_zero k)
  refine ⟨UhB.stdVec k n 0, fun h => ?_, fun i => ?_, fun i => ?_, hgen⟩
  · have h0 := congrFun h 0
    simp [UhB.stdVec] at h0
  · rw [Subsingleton.elim i 0, hH, Int.cast_natCast]
  · rw [Subsingleton.elim i 0, hE]

end Examples

/-- The trivial representation of rank two, on which the algebra acts through the counit, is no
highest weight module. -/
theorem not_isHadicHighestWeightModule_trivial [Nontrivial k] (μ : I → ℤ) :
    ¬ IsHadicHighestWeightModule ((Algebra.ofId k⟦X⟧ (Module.End k⟦X⟧ (Fin 2 → k⟦X⟧))).comp
      (UhB.counit k C t)) μ := by
  rintro ⟨e, he⟩
  have h : ∀ v : Fin 2 → k⟦X⟧, ∃ a : k⟦X⟧, a • e = v := fun v => by
    obtain ⟨x, hx⟩ := he.exists_map_eq v
    exact ⟨UhB.counit k C t x, hx⟩
  obtain ⟨a, ha⟩ := h ![1, 0]
  obtain ⟨b, hb⟩ := h ![0, 1]
  have a0 : a * e 0 = 1 := congrFun ha 0
  have a1 : a * e 1 = 0 := congrFun ha 1
  have b1 : b * e 1 = 1 := congrFun hb 1
  have h1 : (1 : k⟦X⟧) = 0 := by
    calc (1 : k⟦X⟧) = a * e 0 * (b * e 1) := by rw [a0, b1, one_mul]
      _ = a * e 1 * (b * e 0) := by ring
      _ = 0 := by rw [a1, zero_mul]
  exact one_ne_zero h1

end Published3.QuantumGroup
