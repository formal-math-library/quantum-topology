/-
Tests of the dominant weights of a given level.
-/
import Canon.RootSystem.LevelWeights
import Canon.RootSystem.Alcove.Sanity
import Canon.RootSystem.Highest.Sanity
import Canon.Lemmas.RootSystem.Highest
import Canon.Lemmas.RootSystem.SmallRank
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests of `Canon.RootSystem.LevelWeights`

Weights are given by their coordinates in the basis of fundamental weights.

* General facts.  For the datum of a simple Lie algebra the pairing `⟨x, θ^∨⟩` of a dominant
  weight with the coroot of the highest root is never negative, so the weights of level `K` are
  the dominant weights with `⟨x, θ^∨⟩ ≤ K`; with the invariant form they are the dominant
  weights with `2 (θ, x) ≤ K (θ, θ)`, which reads `(θ, x) ≤ K` when `(θ, θ) = 2`.  The zero
  weight has every level, the sets grow with `K`, and a datum that is decomposable or not of
  finite type has no weights of any level.
* The link with the alcove of the highest root: the weights of level `K` are the dominant
  weights `x` with `⟨x + ρ, θ^∨⟩ < K + h^∨`, for the dual Coxeter number `h^∨`.
* Values.  For `sl₂` the weights of level `K` are `0, …, K`, and there are `K + 1` of them; for
  `sl₃` they are the pairs with `x₀ + x₁ ≤ K`, at level `1` the zero weight and the two
  fundamental weights; for `B₂` they are the pairs with `x₀ + x₁ ≤ K` and for `G₂` those with
  `x₀ + 2 x₁ ≤ K`, the first simple root being short in both.  In `B₂` the fundamental weight
  of the long simple root has level `1`, while its pairing with the coroot of the highest short
  root is `2`.
-/

namespace QuantumGroup

namespace CartanDatum

namespace LevelWeightsSanity

section General

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- A datum that is not of finite type, or not indecomposable, has no weights of any level. -/
theorem levelWeights_eq_empty (h : ¬ (C.IsFiniteType ∧ C.IsIndecomposable)) (K : ℕ) :
    C.levelWeights K = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ hx => h ⟨hx.1, hx.2.1⟩

/-- The affine datum `A₁⁽¹⁾`, which is not of finite type, has no weights of any level. -/
theorem levelWeights_affineA1 (K : ℕ) : affineA1.levelWeights K = ∅ :=
  levelWeights_eq_empty _ (fun h => RootSanity.not_isFiniteType_affineA1 h.1) K

/-- The datum of type `A₁ × A₁`, which is decomposable, has no weights of any level. -/
theorem levelWeights_typeA1A1 (K : ℕ) : RootSanity.typeA1A1.levelWeights K = ∅ :=
  levelWeights_eq_empty _
    (fun h => RootSanity.typeA1A1_isFiniteType_and_not_isIndecomposable.2 h.2) K

/-- The weights of a level are dominant. -/
theorem isDominant_of_mem_levelWeights {K : ℕ} {x : I → ℤ} (hx : x ∈ C.levelWeights K) :
    C.IsDominant x :=
  hx.2.2.1

/-- The sets of weights grow with the level. -/
theorem levelWeights_mono {K K' : ℕ} (h : K ≤ K') : C.levelWeights K ⊆ C.levelWeights K' :=
  fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1,
    hx.2.2.2.2.trans (Int.ofNat_le.2 h)⟩

/-- The highest root of a datum of finite type that is indecomposable is zero or a root with
nonnegative coefficients. -/
theorem highestRoot_eq_zero_or_mem (h2 : C.IsIndecomposable) :
    C.highestRoot = 0 ∨ (C.highestRoot ∈ C.roots ∧ 0 ≤ C.highestRoot) := by
  classical
  by_cases h : ∃ θ, IsGreatest C.roots θ
  · have hg : IsGreatest C.roots C.highestRoot := isGreatest_greatestRoot h
    obtain ⟨i⟩ := h2.1
    refine Or.inr ⟨hg.1, fun j => ?_⟩
    have hle := hg.2 (RootSanity.single_mem_roots C i) j
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same] at hle
      exact le_trans zero_le_one hle
    · rwa [Pi.single_eq_of_ne hj] at hle
  · exact Or.inl (greatestRoot_eq_zero h)

/-- **The lower bound is automatic.** For the datum of a simple Lie algebra the pairing of a
dominant weight with the coroot of the highest root is not negative. -/
theorem corootPairing_highestRoot_nonneg (h1 : C.IsFiniteType) (h2 : C.IsIndecomposable)
    {x : I → ℤ} (hx : C.IsDominant x) : 0 ≤ C.corootPairing C.highestRoot x := by
  rcases highestRoot_eq_zero_or_mem C h2 with h | ⟨-, hθ⟩
  · rw [h, RootSanity.corootPairing_zero_left]
  · refine Int.ediv_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ => ?_))
      (RootSanity.rootNorm_nonneg C h1 _)
    exact mul_nonneg (hθ i) (mul_nonneg (Int.natCast_nonneg _) (hx i))

/-- **The source's set.** For the datum of a simple Lie algebra the weights of level `K` are the
dominant weights whose pairing with the coroot of the highest root is at most `K`. -/
theorem levelWeights_eq (h1 : C.IsFiniteType) (h2 : C.IsIndecomposable) (K : ℕ) :
    C.levelWeights K = {x | C.IsDominant x ∧ C.corootPairing C.highestRoot x ≤ K} :=
  Set.ext fun _ => ⟨fun h => ⟨h.2.2.1, h.2.2.2.2⟩,
    fun h => ⟨h1, h2, h.1, corootPairing_highestRoot_nonneg C h1 h2 h.1, h.2⟩⟩

/-- The zero weight has every level. -/
theorem zero_mem_levelWeights (h1 : C.IsFiniteType) (h2 : C.IsIndecomposable) (K : ℕ) :
    (0 : I → ℤ) ∈ C.levelWeights K := by
  have h0 : C.corootPairing C.highestRoot 0 = 0 := by
    simp [corootPairing, form]
  exact ⟨h1, h2, fun _ => le_rfl, h0.ge, h0.le.trans (Int.natCast_nonneg K)⟩

/-- **The form of the source.** For the datum of a simple Lie algebra whose highest root `θ` is
a root, the weights of level `K` are the dominant weights `x` with `2 (θ, x) ≤ K (θ, θ)` in the
invariant form: with `(θ, θ) = 2` this is `(θ, x) ≤ K`. -/
theorem mem_levelWeights_iff_form (h1 : C.IsFiniteType) (h2 : C.IsIndecomposable)
    (hθ : C.highestRoot ∈ C.roots) (K : ℕ) (x : I → ℤ) :
    x ∈ C.levelWeights K ↔
      C.IsDominant x ∧ 2 * C.form C.highestRoot x ≤ K * C.rootNorm C.highestRoot := by
  have hpos := RootSanity.rootNorm_pos_of_mem_roots C hθ
  rw [levelWeights_eq C h1 h2, Set.mem_ofPred_eq,
    ← RootSanity.corootPairing_mul_rootNorm C h1 hθ x]
  exact and_congr_right fun _ => (mul_le_mul_iff_of_pos_right hpos).symm

/-- **The link with the alcove.** The weights of level `K` are the weights of the alcove of the
highest root at `K + h^∨`: the dominant weights `x` with `⟨x + ρ, θ^∨⟩ < K + h^∨`. -/
theorem levelWeights_eq_alcoveLong (K : ℕ) :
    C.levelWeights K = C.alcoveLong (K + C.dualCoxeterNumber) := by
  by_cases h : C.IsFiniteType ∧ C.IsIndecomposable
  · obtain ⟨h1, h2⟩ := h
    rw [levelWeights_eq C h1 h2, alcoveLong, AlcoveSanity.alcoveOf_eq C h1 h2]
    have hadd : ∀ x : I → ℤ, C.corootPairing C.highestRoot (x + C.rho) =
        C.corootPairing C.highestRoot x + C.corootPairing C.highestRoot C.rho := by
      intro x
      rcases highestRoot_eq_zero_or_mem C h2 with h0 | ⟨hθ, -⟩
      · simp [h0, RootSanity.corootPairing_zero_left]
      · have hpos := RootSanity.rootNorm_pos_of_mem_roots C hθ
        apply Int.eq_of_mul_eq_mul_right hpos.ne'
        rw [add_mul, RootSanity.corootPairing_mul_rootNorm C h1 hθ,
          RootSanity.corootPairing_mul_rootNorm C h1 hθ,
          RootSanity.corootPairing_mul_rootNorm C h1 hθ, RootSanity.form_add_right]
        ring
    have hρ : 0 ≤ C.corootPairing C.highestRoot C.rho :=
      corootPairing_highestRoot_nonneg C h1 h2 (fun _ => zero_le_one)
    ext x
    simp only [Set.mem_ofPred_eq, hadd, dualCoxeterNumber]
    refine and_congr_right fun _ => ?_
    push_cast
    rw [Int.toNat_of_nonneg hρ]
    omega
  · rw [levelWeights_eq_empty C h, alcoveLong, AlcoveSanity.alcoveOf_eq_empty C h]

end General

section TypeA1

/-- The pairing of a weight of `sl₂` with the coroot of the highest root is its coordinate. -/
theorem corootPairing_typeA1 (x : Fin 1 → ℤ) :
    (typeA 1).corootPairing (typeA 1).highestRoot x = x 0 := by
  have h1 : (typeA 1).form ![1] x = x 0 := by
    simp [form, typeA, ofSymm]
  have h2 : (typeA 1).rootNorm ![1] = 2 := by decide
  rw [typeA1_highestRoot, corootPairing, h1, h2]
  exact Int.mul_ediv_cancel_left _ two_ne_zero

/-- **The weights of `sl₂`.** The weights of level `K` of `sl₂` are `0, 1, …, K`. -/
theorem mem_levelWeights_typeA1 (K : ℕ) (x : Fin 1 → ℤ) :
    x ∈ (typeA 1).levelWeights K ↔ 0 ≤ x 0 ∧ x 0 ≤ K := by
  rw [levelWeights_eq _ typeA1_isFiniteType_and_isIndecomposable.1
    typeA1_isFiniteType_and_isIndecomposable.2, Set.mem_ofPred_eq, corootPairing_typeA1]
  exact and_congr_left fun _ =>
    ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩

/-- At level `2` the weights `0`, `1`, `2` of `sl₂` occur, and the weights `3` and `-1` do
not. -/
theorem levelWeights_typeA1_two :
    (![0] : Fin 1 → ℤ) ∈ (typeA 1).levelWeights 2 ∧ ![1] ∈ (typeA 1).levelWeights 2 ∧
      ![2] ∈ (typeA 1).levelWeights 2 ∧ ![3] ∉ (typeA 1).levelWeights 2 ∧
      ![-1] ∉ (typeA 1).levelWeights 2 := by
  simp only [mem_levelWeights_typeA1]
  decide

/-- At level `0` the only weight of `sl₂` is zero. -/
theorem levelWeights_typeA1_zero : (typeA 1).levelWeights 0 = {0} := by
  ext x
  rw [mem_levelWeights_typeA1, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    funext i
    rw [Subsingleton.elim i 0]
    exact le_antisymm (by simpa using h2) h1
  · rintro rfl
    exact ⟨le_rfl, by simp⟩

/-- **The number of labels of `sl₂`.** There are `K + 1` weights of level `K` of `sl₂`. -/
theorem ncard_levelWeights_typeA1 (K : ℕ) : ((typeA 1).levelWeights K).ncard = K + 1 := by
  have h : (typeA 1).levelWeights K =
      (fun n : ℕ => fun _ : Fin 1 => (n : ℤ)) '' (Finset.range (K + 1) : Set ℕ) := by
    ext x
    rw [mem_levelWeights_typeA1]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(x 0).toNat, ?_, ?_⟩
      · rw [Finset.coe_range, Set.mem_Iio]
        omega
      · funext i
        rw [Subsingleton.elim i 0]
        exact Int.toNat_of_nonneg h1
    · rintro ⟨n, hn, rfl⟩
      rw [Finset.coe_range, Set.mem_Iio] at hn
      exact ⟨Int.natCast_nonneg n, Int.ofNat_le.2 (Nat.lt_succ_iff.1 hn)⟩
  rw [h, Set.ncard_image_of_injective _ (fun a b hab => by
    simpa using congrFun hab 0), Set.ncard_coe_finset, Finset.card_range]

end TypeA1

section TypeA2

/-- **The weights of `sl₃`.** The weights of level `K` of `sl₃` are the pairs of natural numbers
of sum at most `K`. -/
theorem mem_levelWeights_typeA2 (K : ℕ) (x : Fin 2 → ℤ) :
    x ∈ (typeA 2).levelWeights K ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ K := by
  rw [levelWeights_eq _ typeA2_isFiniteType_and_isIndecomposable.1
    typeA2_isFiniteType_and_isIndecomposable.2, Set.mem_ofPred_eq, typeA2_highestRoot,
    AlcoveSanity.corootPairing_typeA2_highest, IsDominant, Fin.forall_fin_two, and_assoc]

/-- At level `1` the weights of `sl₃` are zero and the two fundamental weights. -/
theorem levelWeights_typeA2_one :
    (typeA 2).levelWeights 1 = {![0, 0], ![1, 0], ![0, 1]} := by
  ext x
  rw [mem_levelWeights_typeA2]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩
    have h2' : x 0 + x 1 ≤ 1 := by exact_mod_cast h2
    have hx : x = ![x 0, x 1] := by
      funext i
      fin_cases i <;> rfl
    rcases (by omega : (x 0 = 0 ∧ x 1 = 0) ∨ (x 0 = 1 ∧ x 1 = 0) ∨ (x 0 = 0 ∧ x 1 = 1)) with
      ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl (by rw [hx, a, b])
    · exact Or.inr (Or.inl (by rw [hx, a, b]))
    · exact Or.inr (Or.inr (by rw [hx, a, b]))
  · rintro (rfl | rfl | rfl) <;> simp

/-- The adjoint weight `(1, 1)` of `sl₃` has level `2` and not level `1`, and the weight
`(2, -1)`, which is not dominant, has no level. -/
theorem levelWeights_typeA2_adjoint (K : ℕ) :
    (![1, 1] : Fin 2 → ℤ) ∈ (typeA 2).levelWeights 2 ∧ ![1, 1] ∉ (typeA 2).levelWeights 1 ∧
      ![2, -1] ∉ (typeA 2).levelWeights K := by
  simp only [mem_levelWeights_typeA2]
  refine ⟨by decide, by decide, fun h => ?_⟩
  exact absurd h.2.1 (by decide)

end TypeA2

section TypeB2

/-- **The weights of `B₂`.** With the first simple root short, the weights of level `K` of `B₂`
are the pairs of natural numbers of sum at most `K`. -/
theorem mem_levelWeights_typeB2 (K : ℕ) (x : Fin 2 → ℤ) :
    x ∈ typeB2.levelWeights K ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ K := by
  rw [levelWeights_eq _ typeB2_isFiniteType_and_isIndecomposable.1
    typeB2_isFiniteType_and_isIndecomposable.2, Set.mem_ofPred_eq, typeB2_highestRoot,
    AlcoveSanity.corootPairing_typeB2_long, IsDominant, Fin.forall_fin_two, and_assoc]

/-- **The highest root, not the highest short root.** The fundamental weight of the long simple
root of `B₂` has level `1`, although its pairing with the coroot of the highest short root is
`2`; and the level of the fundamental weight of the short simple root is `1` as well. -/
theorem levelWeights_typeB2_one :
    (![0, 1] : Fin 2 → ℤ) ∈ typeB2.levelWeights 1 ∧ ![1, 0] ∈ typeB2.levelWeights 1 ∧
      ![1, 1] ∉ typeB2.levelWeights 1 ∧
      typeB2.corootPairing typeB2.highestShortRoot ![0, 1] = 2 := by
  simp only [mem_levelWeights_typeB2, typeB2_highestShortRoot,
    AlcoveSanity.corootPairing_typeB2_short]
  decide

end TypeB2

section TypeG2

/-- The pairing of a weight of `G₂` with the coroot of the highest root `3 α₀ + 2 α₁`. -/
theorem corootPairing_typeG2 (x : Fin 2 → ℤ) :
    typeG2.corootPairing typeG2.highestRoot x = x 0 + 2 * x 1 := by
  have h1 : 2 * typeG2.form ![3, 2] x = 6 * (x 0 + 2 * x 1) := by
    simp [form, typeG2, Fin.sum_univ_two]
    ring
  have h2 : typeG2.rootNorm ![3, 2] = 6 := by decide
  rw [typeG2_highestRoot, corootPairing, h1, h2]
  exact Int.mul_ediv_cancel_left _ (by norm_num)

/-- **The weights of `G₂`.** With the first simple root short, the weights of level `K` of `G₂`
are the pairs of natural numbers with `x₀ + 2 x₁ ≤ K`: the fundamental weight of the short
simple root has level `1` and that of the long simple root, the highest root, has level `2`. -/
theorem mem_levelWeights_typeG2 (K : ℕ) (x : Fin 2 → ℤ) :
    x ∈ typeG2.levelWeights K ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + 2 * x 1 ≤ K := by
  rw [levelWeights_eq _ typeG2_isFiniteType_and_isIndecomposable.1
    typeG2_isFiniteType_and_isIndecomposable.2, Set.mem_ofPred_eq, corootPairing_typeG2,
    IsDominant, Fin.forall_fin_two, and_assoc]

/-- At level `1` the weights of `G₂` are zero and the fundamental weight of the short simple
root; the fundamental weight of the long simple root has level `2`. -/
theorem levelWeights_typeG2_one :
    (![0, 0] : Fin 2 → ℤ) ∈ typeG2.levelWeights 1 ∧ ![1, 0] ∈ typeG2.levelWeights 1 ∧
      ![0, 1] ∉ typeG2.levelWeights 1 ∧ ![0, 1] ∈ typeG2.levelWeights 2 := by
  simp only [mem_levelWeights_typeG2]
  decide

end TypeG2

end LevelWeightsSanity

end CartanDatum

end QuantumGroup
