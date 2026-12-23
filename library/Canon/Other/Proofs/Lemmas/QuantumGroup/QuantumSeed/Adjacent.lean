import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Reindex

/-!
# The based quantum tori of two adjacent seeds

An element of the tori of a seed and of its mutation at `i` is the sum of monomials of the seed
and of monomials of the mutated seed, all with non-negative exponent at `i`.
-/

namespace Canon.QuantumSeed

open Set Submodule

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  (S : QuantumSeed v F ex)

/-- A span of monomials lies in the based quantum torus. -/
lemma span_image_le_laurentTorus (A : Set (ι → ℤ)) {x : F} (hx : x ∈ span k (S.M '' A)) :
    x ∈ S.laurentTorus :=
  span_mono (image_subset_range S.M A) hx

/-- An element of the based quantum torus splits along any set of exponents. -/
lemma exists_add_of_mem_laurentTorus {x : F} (hx : x ∈ S.laurentTorus) (A : Set (ι → ℤ)) :
    ∃ y ∈ span k (S.M '' A), ∃ z ∈ span k (S.M '' Aᶜ), y + z = x := by
  refine mem_sup.1 ?_
  rw [← span_union, ← image_union, union_compl_self, image_univ]
  exact hx

/-- Sums of monomials with disjoint sets of exponents meet in zero only. -/
lemma eq_zero_of_mem_span_of_mem_span {A B : Set (ι → ℤ)} (h : Disjoint A B) {x : F}
    (hA : x ∈ span k (S.M '' A)) (hB : x ∈ span k (S.M '' B)) : x = 0 :=
  disjoint_def.1 (S.linearIndependent_M.disjoint_span_image h) x hA hB

/-- The mutation at `i` of the mutation at `i` is the seed. -/
lemma mutate_mutate (i : ex) : (S.mutate i).mutate i = S :=
  ((S.isMutationAt_mutate i).symm).eq_mutate.symm

/-- A monomial with non-negative exponent at `i` lies in the torus of the mutation at `i`. -/
lemma M_mem_laurentTorus_mutate {i : ex} {α : ι → ℤ} (h : 0 ≤ α i) :
    S.M α ∈ (S.mutate i).laurentTorus :=
  S.M_mem_span_mutatedFrame i (α i).toNat α (Int.toNat_of_nonneg h).symm

/-- Sums of monomials with non-negative exponent at `i` lie in the torus of the mutation at
`i`. -/
lemma span_nonneg_le_laurentTorus_mutate {i : ex} {x : F}
    (hx : x ∈ span k (S.M '' {α | 0 ≤ α i})) : x ∈ (S.mutate i).laurentTorus := by
  have h : span k (S.M '' {α | 0 ≤ α i}) ≤
      Subalgebra.toSubmodule (S.mutate i).laurentTorus := by
    rw [span_le]
    rintro _ ⟨α, hα, rfl⟩
    exact S.M_mem_laurentTorus_mutate hα
  exact h hx

/-- Monomials of the mutation at `i` with non-negative exponent at `i` lie in the torus of the
seed. -/
lemma span_mutate_nonneg_le_laurentTorus {i : ex} {x : F}
    (hx : x ∈ span k ((S.mutate i).M '' {α | 0 ≤ α i})) : x ∈ S.laurentTorus := by
  have := (S.mutate i).span_nonneg_le_laurentTorus_mutate hx
  rwa [mutate_mutate] at this

/-- Multiplying by a power of the exchange sum at `i` lowers the exponent at `i` by the power. -/
lemma mul_pow_exchangeSum_mem {i : ex} {p : ℤ → Prop} {x : F}
    (hx : x ∈ span k (S.M '' {α | p (α i)})) (N : ℕ) :
    x * S.exchangeSum i ^ N ∈ span k (S.M '' {α | p (α i + N)}) := by
  induction N with
  | zero => simpa using hx
  | succ N ih =>
    rw [pow_succ, ← mul_assoc]
    generalize x * S.exchangeSum i ^ N = y at ih ⊢
    induction ih using span_induction with
    | mem y hy =>
      obtain ⟨α, hα, rfl⟩ := hy
      rw [exchangeSum_eq, mul_add, M_mul_M, M_mul_M]
      refine add_mem (smul_mem _ _ (subset_span ⟨_, ?_, rfl⟩))
        (smul_mem _ _ (subset_span ⟨_, ?_, rfl⟩)) <;>
      · change p _
        rw [Pi.add_apply]
        simpa [add_assoc] using hα
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact smul_mem _ c ha

/-- A sum of monomials of the mutation at `i` with negative exponent at `i`, times a high power
of the exchange sum, has exponents at `i` above minus that power. -/
lemma exists_mutate_neg_mul_pow_mem {i : ex} {w : F}
    (hw : w ∈ span k ((S.mutate i).M '' {α | α i < 0})) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      w * S.exchangeSum i ^ N ∈ span k (S.M '' {α | 0 < α i + N}) := by
  induction hw using span_induction with
  | mem w hw =>
    obtain ⟨α, hα : α i < 0, rfl⟩ := hw
    refine ⟨(-α i).toNat, fun N hN => ?_⟩
    change S.mutatedFrame i α * _ ∈ _
    rw [mutatedFrame_def, smul_mul_assoc, mul_assoc, ← zpow_natCast (S.exchangeSum i) N,
      ← zpow_add₀ (S.exchangeSum_ne_zero i),
      ← Int.toNat_of_nonneg (show 0 ≤ α i + N by omega), zpow_natCast]
    refine smul_mem _ _ (span_mono (image_mono ?_) (S.mul_pow_exchangeSum_mem (p := fun m => m = 0)
      (subset_span ⟨α - α i • Pi.single (i : ι) 1, by simp, rfl⟩) _))
    intro β hβ
    simp only [mem_ofPred_eq] at hβ ⊢
    omega
  | zero => exact ⟨0, fun N _ => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨N₁, h₁⟩ := ha
    obtain ⟨N₂, h₂⟩ := hb
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    rw [add_mul]
    exact add_mem (h₁ N (le_of_max_le_left hN)) (h₂ N (le_of_max_le_right hN))
  | smul c a _ ha =>
    obtain ⟨N₀, h₀⟩ := ha
    exact ⟨N₀, fun N hN => by rw [smul_mul_assoc]; exact smul_mem _ c (h₀ N hN)⟩

/-- An element of the tori of a seed and of its mutation at `i` is a sum of monomials of the
seed and of monomials of the mutation, all with non-negative exponents at `i`. -/
theorem exists_add_of_mem_adjacent {i : ex} {x : F} (hx : x ∈ S.laurentTorus)
    (hx' : x ∈ (S.mutate i).laurentTorus) :
    ∃ y ∈ span k (S.M '' {α | 0 ≤ α i}),
      ∃ z ∈ span k ((S.mutate i).M '' {α | 0 ≤ α i}), y + z = x := by
  obtain ⟨z, hz, w, hw, hzw⟩ :=
    (S.mutate i).exists_add_of_mem_laurentTorus hx' {α | 0 ≤ α i}
  have hwS : w ∈ S.laurentTorus := by
    rw [eq_sub_of_add_eq' hzw]
    exact sub_mem hx (S.span_mutate_nonneg_le_laurentTorus hz)
  obtain ⟨a, ha, b, hb, hab⟩ := S.exists_add_of_mem_laurentTorus hwS {α | 0 ≤ α i}
  simp only [compl_ofPred, not_le] at hw hb
  obtain ⟨N, hN⟩ := S.exists_mutate_neg_mul_pow_mem hw
  have hb0 : b * S.exchangeSum i ^ N = 0 := by
    refine S.eq_zero_of_mem_span_of_mem_span
      (A := {α | α i + (N : ℤ) < 0}) (B := {α | 0 ≤ α i + (N : ℤ)}) ?_
      (S.mul_pow_exchangeSum_mem (p := fun m => m < 0) hb N) ?_
    · exact disjoint_left.2 fun α (h : α i + (N : ℤ) < 0) (h' : 0 ≤ α i + (N : ℤ)) => by omega
    · have hsub : {α : ι → ℤ | 0 < α i + (N : ℤ)} ⊆ {α | 0 ≤ α i + (N : ℤ)} :=
        fun α (h : 0 < α i + (N : ℤ)) => h.le
      rw [eq_sub_of_add_eq' hab, sub_mul]
      exact sub_mem (span_mono (image_mono hsub) (hN N le_rfl))
        (S.mul_pow_exchangeSum_mem (p := fun m => 0 ≤ m) ha N)
  rw [(mul_eq_zero.1 hb0).resolve_right (pow_ne_zero _ (S.exchangeSum_ne_zero i)),
    add_zero] at hab
  exact ⟨a, ha, z, hz, by rw [hab, add_comm, hzw]⟩

end Canon.QuantumSeed
