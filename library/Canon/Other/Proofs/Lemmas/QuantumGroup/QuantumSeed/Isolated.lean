import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Adjacent
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Isolated quantum cluster algebras

A seed is isolated when the principal part of its exchange matrix vanishes. Each exchange sum is
then homogeneous for the degree by the exponents at the mutable indices. So the homogeneous parts
of an element of the upper cluster algebra can be moved, one negative exponent at a time, into
seeds where all of these exponents are non-negative.
-/

namespace Canon.QuantumSeed

open Set Submodule

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  (S : QuantumSeed v F ex)

/-- The exponents of a vector at the mutable indices. -/
def mutableDegree (α : ι → ℤ) (l : ex) : ℤ :=
  α l

/-- The monomials of a given degree at the mutable indices span the homogeneous part. -/
def homogeneousPart (γ : ex → ℤ) : Submodule k F :=
  span k (S.M '' {α | mutableDegree α = γ})

/-- Mutating an isolated seed gives an isolated seed. -/
lemma mutate_isolated (h : ∀ j l : ex, S.B j l = 0) (i j l : ex) :
    (S.mutate i).B j l = 0 := by
  change mutateExchangeMatrix S.B i j l = 0
  simp [mutateExchangeMatrix, h]

variable {S}

/-- In an isolated seed a product with a power of the exchange sum at `i` is homogeneous. -/
lemma M_mul_pow_exchangeSum_mem_homogeneousPart (h : ∀ j l : ex, S.B j l = 0) (i : ex)
    (α : ι → ℤ) (n : ℕ) :
    S.M α * S.exchangeSum i ^ n ∈
      S.homogeneousPart (mutableDegree α - (n : ℤ) • Pi.single i 1) := by
  induction n with
  | zero => exact subset_span ⟨α, by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    generalize S.M α * S.exchangeSum i ^ n = y at ih ⊢
    induction ih using span_induction with
    | mem y hy =>
      obtain ⟨β, hβ : mutableDegree β = _, rfl⟩ := hy
      rw [exchangeSum_eq, mul_add, M_mul_M, M_mul_M]
      refine add_mem (smul_mem _ _ (subset_span ⟨_, ?_, rfl⟩))
        (smul_mem _ _ (subset_span ⟨_, ?_, rfl⟩)) <;>
      · ext l
        have hl := congr_fun hβ l
        simp only [mutableDegree, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hl ⊢
        rcases eq_or_ne l i with rfl | hli
        · simp [hl]; ring
        · simp [exchangePos, exchangeNeg, hl, h, Pi.single_eq_of_ne hli,
            Pi.single_eq_of_ne (Subtype.coe_ne_coe.2 hli)]
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact smul_mem _ c ha

/-- In an isolated seed a monomial of the mutation at `i` with non-negative exponent at `i` is
homogeneous, of the degree with the sign at `i` changed. -/
lemma mutate_M_mem_homogeneousPart (h : ∀ j l : ex, S.B j l = 0) {i : ex} {α : ι → ℤ}
    (hα : 0 ≤ α i) :
    (S.mutate i).M α ∈ S.homogeneousPart (Function.update (mutableDegree α) i (-α i)) := by
  change S.mutatedFrame i α ∈ _
  rw [mutatedFrame_def, ← Int.toNat_of_nonneg hα, zpow_natCast]
  refine smul_mem _ _ ?_
  convert M_mul_pow_exchangeSum_mem_homogeneousPart h i _ (α i).toNat using 2
  ext l
  rcases eq_or_ne l i with rfl | hli
  · simp [mutableDegree, Int.toNat_of_nonneg hα]
  · simp [mutableDegree, Function.update_of_ne hli, Pi.single_eq_of_ne hli,
      Pi.single_eq_of_ne (Subtype.coe_ne_coe.2 hli)]

/-- A component of negative degree at `i` of an element of the two tori is the component of the
changed degree in the mutation at `i`. -/
lemma exists_component_mutate (h : ∀ j l : ex, S.B j l = 0) {i : ex} {γ : ex → ℤ} (hγ : γ i < 0)
    {x x₁ x₂ : F} (hx : x ∈ (S.mutate i).laurentTorus) (h₁ : x₁ ∈ S.homogeneousPart γ)
    (h₂ : x₂ ∈ span k (S.M '' {α | mutableDegree α ≠ γ})) (hsum : x₁ + x₂ = x) :
    x₁ ∈ (S.mutate i).homogeneousPart (Function.update γ i (-γ i)) ∧
      x₂ ∈ span k ((S.mutate i).M '' {α | mutableDegree α ≠ Function.update γ i (-γ i)}) := by
  have hxS : x ∈ S.laurentTorus := hsum ▸ add_mem (S.span_image_le_laurentTorus _ h₁)
    (S.span_image_le_laurentTorus _ h₂)
  obtain ⟨y, hy, z, hz, hyz⟩ := S.exists_add_of_mem_adjacent hxS hx
  set γ' := Function.update γ i (-γ i) with hγ'
  have hγ'' : Function.update γ' i (-γ' i) = γ := by simp [hγ']
  have hsplit : z ∈ span k ((S.mutate i).M '' ({α | mutableDegree α = γ'} ∩ {α | 0 ≤ α i})) ⊔
      span k ((S.mutate i).M '' ({α | mutableDegree α ≠ γ'} ∩ {α | 0 ≤ α i})) := by
    rw [← span_union, ← image_union]
    have hcover : {α : ι → ℤ | 0 ≤ α i} ⊆ {α | mutableDegree α = γ'} ∩ {α | 0 ≤ α i} ∪
        {α | mutableDegree α ≠ γ'} ∩ {α | 0 ≤ α i} :=
      fun α hα => (em (mutableDegree α = γ')).imp (fun e => ⟨e, hα⟩) fun e => ⟨e, hα⟩
    exact span_mono (image_mono hcover) hz
  obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := mem_sup.1 hsplit
  have hS₁ : z₁ ∈ S.homogeneousPart γ := by
    refine (span_le.2 ?_) hz₁
    rintro _ ⟨α, ⟨hdeg, hα⟩, rfl⟩
    convert mutate_M_mem_homogeneousPart h hα
    rw [← hγ'', ← hdeg]
    rfl
  have hS₂ : z₂ ∈ span k (S.M '' {α | mutableDegree α ≠ γ}) := by
    refine (span_le.2 ?_) hz₂
    rintro _ ⟨α, ⟨hdeg, hα⟩, rfl⟩
    refine span_mono (image_mono ?_) (mutate_M_mem_homogeneousPart h hα)
    intro β (hβ : mutableDegree β = _) (hβ' : mutableDegree β = γ)
    apply hdeg
    rw [hγ', ← hβ', hβ]
    simp [mutableDegree]
  have hne : {α : ι → ℤ | 0 ≤ α i} ⊆ {α | mutableDegree α ≠ γ} :=
    fun α (hα : 0 ≤ α i) e => (lt_irrefl (0 : ℤ)) (hα.trans_lt ((congr_fun e i).trans_lt hγ))
  have he : x₁ - z₁ = 0 := by
    refine S.eq_zero_of_mem_span_of_mem_span (A := {α | mutableDegree α = γ})
      (B := {α | mutableDegree α ≠ γ}) (disjoint_left.2 fun α e e' => e' e) (sub_mem h₁ hS₁) ?_
    rw [show x₁ - z₁ = y + z₂ - x₂ by
      rw [← sub_eq_zero, ← sub_eq_zero.2 (hsum.trans hyz.symm), ← hz12]; abel]
    exact sub_mem (add_mem (span_mono (image_mono hne) hy) hS₂) h₂
  rw [sub_eq_zero] at he
  subst he
  refine ⟨span_mono (image_mono inter_subset_left) hz₁, ?_⟩
  rw [show x₂ = y + z₂ by
    rw [← sub_eq_zero, ← sub_eq_zero.2 (hsum.trans hyz.symm), ← hz12]; abel]
  refine add_mem ((span_le.2 ?_) hy) (span_mono (image_mono inter_subset_left) hz₂)
  rintro _ ⟨α, hα : 0 ≤ α i, rfl⟩
  have := mutate_M_mem_homogeneousPart (S.mutate_isolated h i) (i := i) hα
  rw [mutate_mutate] at this
  refine span_mono (image_mono ?_) this
  intro β (hβ : mutableDegree β = _) (hβ' : mutableDegree β = γ')
  have e := congr_fun (hβ.symm.trans hβ') i
  simp only [hγ', Function.update_self] at e
  omega

/-- A homogeneous component of an element of the upper cluster algebra of an isolated seed lies
in the cluster algebra. -/
lemma component_mem_quantumClusterAlgebra (n : ℕ) :
    ∀ (S : QuantumSeed v F ex), (∀ j l : ex, S.B j l = 0) → ∀ (γ : ex → ℤ),
      (Finset.univ.filter fun l => γ l < 0).card = n → ∀ x ∈ S.quantumUpperClusterAlgebra,
      ∀ x₁ ∈ S.homogeneousPart γ, ∀ x₂ ∈ span k (S.M '' {α | mutableDegree α ≠ γ}),
      x₁ + x₂ = x → x₁ ∈ S.quantumClusterAlgebra := by
  induction n with
  | zero =>
    intro S h γ hn x hx x₁ h₁ x₂ h₂ hsum
    refine (span_le (p := Subalgebra.toSubmodule S.quantumClusterAlgebra)).2 ?_ h₁
    rintro _ ⟨α, hα : mutableDegree α = γ, rfl⟩
    refine S.M_mem_quantumClusterAlgebra α fun l hl => ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hn
    exact (congr_fun hα ⟨l, hl⟩).ge.trans' (not_lt.1 (hn (Finset.mem_univ _)))
  | succ n ih =>
    intro S h γ hn x hx x₁ h₁ x₂ h₂ hsum
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (n.succ_pos.trans_eq hn.symm)
    have hγ : γ i < 0 := (Finset.mem_filter.1 hi).2
    have heq : MutationEquivalent S (S.mutate i) :=
      .rel _ _ (.inl ⟨i, S.isMutationAt_mutate i⟩)
    rw [quantumClusterAlgebra_eq_of_equivalent heq]
    rw [quantumUpperClusterAlgebra_eq_of_equivalent heq] at hx
    obtain ⟨h₁', h₂'⟩ := exists_component_mutate h hγ
      ((S.mutate i).quantumUpperClusterAlgebra_le_laurentTorus hx) h₁ h₂ hsum
    refine ih _ (S.mutate_isolated h i) _ ?_ x hx x₁ h₁' x₂ h₂' hsum
    rw [← Nat.add_sub_cancel (n := n) (m := 1), ← hn, ← Finset.card_erase_of_mem hi]
    congr 1
    ext l
    rcases eq_or_ne l i with rfl | hli
    · simp [hγ.le]
    · simp [hli]

/-- Muller's Proposition 8.2: for an isolated seed the upper cluster algebra is contained in the
cluster algebra. -/
theorem quantumUpperClusterAlgebra_le_of_isolated (S : QuantumSeed v F ex)
    (h : ∀ j l : ex, S.B j l = 0) :
    S.quantumUpperClusterAlgebra ≤ S.quantumClusterAlgebra := by
  classical
  intro x hx
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (S.quantumUpperClusterAlgebra_le_laurentTorus hx)
  set f : (ι → ℤ) → F := fun α => c α • S.M α
  change ∑ α ∈ c.support, f α = x at hc
  rw [← hc, ← Finset.sum_fiberwise_of_maps_to (fun α => Finset.mem_image_of_mem mutableDegree)]
  refine sum_mem fun γ _ => component_mem_quantumClusterAlgebra _ S h γ rfl x hx _
    (sum_mem fun α hα => smul_mem _ _ (subset_span ⟨α, (Finset.mem_filter.1 hα).2, rfl⟩))
    (∑ α ∈ c.support.filter (fun α => ¬mutableDegree α = γ), f α)
    (sum_mem fun α hα => smul_mem _ _ (subset_span ⟨α, (Finset.mem_filter.1 hα).2, rfl⟩)) ?_
  rw [Finset.sum_filter_add_sum_filter_not, hc]

end Canon.QuantumSeed
