import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.LowestWeight
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Finsupp.Span

/-!
# Counting weights in a basis of weight vectors

In a basis of weight vectors the vectors of one weight form a basis of that weight space. For the
simple module of a dominant weight `l` the number of basis vectors of weight `l - η` is, for `η`
below `l`, the number of exponents of degree `η` of a reduced word of the longest element, and all
weights lie below `l`; for a lowest weight the same holds with signs changed.
-/

noncomputable section

open Finsupp

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V] [Module (QuantumGroup D.rootLattice q) V]
  [IsScalarTower k (QuantumGroup D.rootLattice q) V] {ι : Type*} (b : Module.Basis ι k V)
  {μ : ι → I → ℤ} (hb : ∀ t, b t ∈ weightSpace D q V (μ t))
  (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

include hb hq

/-- The basis vectors of one weight span its weight space. -/
theorem span_basis_eq_weightSpace (χ : I → ℤ) :
    Submodule.span k (b '' {t | μ t = χ}) = weightSpace D q V χ := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
  · rintro _ ⟨t, rfl, rfl⟩
    exact hb t
  rw [Module.Basis.mem_span_image]
  intro t ht
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at ht
  refine funext fun i => ?_
  have h : (Algebra.lsmul k k V (Ki i : QuantumGroup D.rootLattice q)) x =
      ∑ s ∈ (b.repr x).support, (b.repr x s * (((q ^ D.d i) ^ μ s i : kˣ) : k)) • b s := by
    conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, Algebra.lsmul_coe]
    dsimp only
    rw [mem_weightSpace.1 (hb s) i, smul_smul]
  have h2 := congrArg (fun y => b.repr y t) h
  simp only [Algebra.lsmul_coe, mem_weightSpace.1 hx i, map_smul, map_sum, Finsupp.smul_apply,
    smul_eq_mul, b.repr_self, Finsupp.smul_single, mul_one, Finsupp.finsetSum_apply] at h2
  rw [Finset.sum_eq_single t (fun s _ hs => Finsupp.single_eq_of_ne (Ne.symm hs))
    fun hn => by simp [Finsupp.notMem_support_iff.1 hn], Finsupp.single_eq_same, mul_comm] at h2
  exact (injective_zpow_iff_not_isOfFinOrder.2 (Pos.not_isOfFinOrder_qi D hq i))
    (Units.ext (mul_left_cancel₀ ht h2)).symm

/-- The dimension of a weight space is the number of basis vectors of that weight. -/
theorem finrank_weightSpace_eq_card [Finite ι] (χ : I → ℤ) :
    Module.finrank k (weightSpace D q V χ) = Nat.card {t // μ t = χ} := by
  classical
  let _ := Fintype.ofFinite {t // μ t = χ}
  rw [← span_basis_eq_weightSpace b hb hq χ,
    show b '' {t | μ t = χ} = Set.range fun t : {t // μ t = χ} => b t.1 by ext; simp,
    finrank_span_eq_card (show LinearIndependent k fun t : {t // μ t = χ} => b t.1 from
      b.linearIndependent.comp _ Subtype.val_injective), Nat.card_eq_fintype_card]

variable [FiniteDimensional k V] [IsSimpleModule (QuantumGroup D.rootLattice q) V] {l : I → ℤ}
  {u : V} (hD : D.IsFiniteType)

include hD

omit [FiniteDimensional k V] hD in
/-- For a simple module of highest weight `l` the weights of a basis lie below `l`. -/
theorem exists_weight_eq_sub (hu : IsHighestWeightVector D q V l u) (t : ι) :
    ∃ η, 0 ≤ η ∧ μ t = l - D.weightLattice.rootHom η :=
  hasWeightsBelow_of_generated hu.2.1 hu.2.2 (IsSimpleModule.span_singleton_eq_top _ hu.1) hq _
    ((Submodule.ne_bot_iff _).2 ⟨_, hb t, b.ne_zero t⟩)

/-- For a simple module of highest weight `l` and `η` below `l`, there are as many basis vectors of
weight `l - η` as exponents of degree `η`. -/
theorem card_weight_eq_sub [Finite ι] (hu : IsHighestWeightVector D q V l u) {w : List I}
    (hw : D.IsLongestWord w) {η : I →₀ ℤ} (hη : ∀ i, η i ≤ l i) :
    Nat.card {t // μ t = l - D.weightLattice.rootHom η} =
      Nat.card {m : Fin w.length → ℕ // ∑ r, m r • D.wordRoot w r = η} := by
  obtain ⟨hli, hspan⟩ := linearIndependent_and_span_pbwF_smul hq hD hu hw hη
  have := hli.finite
  let _ := Fintype.ofFinite {m : Fin w.length → ℕ // ∑ r, m r • D.wordRoot w r = η}
  rw [← finrank_weightSpace_eq_card b hb hq, ← hspan, finrank_span_eq_card hli,
    Nat.card_eq_fintype_card]

omit [FiniteDimensional k V] hD in
/-- For a simple module of lowest weight `l` the weights of a basis lie above `l`. -/
theorem exists_weight_eq_add (hu0 : u ≠ 0) (hu : u ∈ weightSpace D q V l)
    (hF : ∀ i, (F i : QuantumGroup D.rootLattice q) • u = 0) (t : ι) :
    ∃ η, 0 ≤ η ∧ μ t = l + D.weightLattice.rootHom η := by
  obtain ⟨η, hη, e⟩ := exists_weight_eq_sub (b.map (Flipped.mk D q V)) (μ := fun t => -μ t)
    (fun t => by rw [Module.Basis.map_apply]; exact Flipped.mk_mem_weightSpace (hb t)) hq
    (l := -l) ⟨by simpa using hu0, Flipped.mk_mem_weightSpace hu,
      fun i => by rw [Flipped.smul_mk, flipHom_E, hF, map_zero]⟩ t
  exact ⟨η, hη, by rw [← neg_neg (μ t), e, neg_sub, sub_neg_eq_add, add_comm]⟩

/-- For a simple module of lowest weight `l` and `η` below `-l`, there are as many basis vectors of
weight `l + η` as exponents of degree `η`. -/
theorem card_weight_eq_add [Finite ι] (hu0 : u ≠ 0) (hu : u ∈ weightSpace D q V l)
    (hF : ∀ i, (F i : QuantumGroup D.rootLattice q) • u = 0) {w : List I}
    (hw : D.IsLongestWord w) {η : I →₀ ℤ} (hη : ∀ i, η i ≤ -l i) :
    Nat.card {t // μ t = l + D.weightLattice.rootHom η} =
      Nat.card {m : Fin w.length → ℕ // ∑ r, m r • D.wordRoot w r = η} := by
  rw [← card_weight_eq_sub (b.map (Flipped.mk D q V)) (μ := fun t => -μ t)
    (fun t => by rw [Module.Basis.map_apply]; exact Flipped.mk_mem_weightSpace (hb t)) hq hD
    (l := -l) ⟨by simpa using hu0, Flipped.mk_mem_weightSpace hu,
      fun i => by rw [Flipped.smul_mk, flipHom_E, hF, map_zero]⟩ hw hη]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun t => ?_)
  rw [show -l - D.weightLattice.rootHom η = -(l + D.weightLattice.rootHom η) by abel, neg_inj]

end Canon.QuantumGroup

end
