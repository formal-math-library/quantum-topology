import Canon.Export.FiniteType.StrandInclusion
import Canon.Lemmas.Braid.Combing.Basic
import Canon.Lemmas.Braid.LeftGreedy
import Canon.Lemmas.Braid.Stabilisation
import Canon.Published3.Braid.Shift
import Canon.SymplecticKhovanov.Braid
import Mathlib.GroupTheory.NoncommCoprod

/-!
# Tests for braids on some of the strands

Values on generators and on permutations, the exponent sum, injectivity, blocks of blocks and
disjoint blocks, the ranges, and the agreement with the inclusions that add one strand or double
the number of strands.
-/

namespace Published3.Braid.ShiftSanity

open _root_.Braid _root_.Braid.BraidGroup

variable {k l m n N : ℕ}

/-! ### A braid on the strands `k + 1, …, k + m` -/

/-- The index of a generator is raised by `k`. -/
theorem shift_σ (h : k + m ≤ n) (i : Fin (m - 1)) :
    shift k h (σ i) = σ ⟨k + i.val, by omega⟩ :=
  shiftHom_σ k h i

/-- The crossing of two strands on the last two of three strands. -/
theorem shift_one_three : shift (m := 2) (n := 3) 1 le_rfl (σ 0) = σ 1 :=
  shift_σ le_rfl 0

/-- The strands of the block move as in the braid. -/
theorem toPerm_shift (h : k + m ≤ n) (β : BraidGroup m) (j : Fin m) :
    (toPerm n (shift k h β) ⟨k + j.val, by omega⟩).val = k + (toPerm m β j).val :=
  congrArg Fin.val (toPerm_shiftHom_apply h β j)

/-- The added strands keep their places. -/
theorem toPerm_shift_of_notMem (h : k + m ≤ n) (β : BraidGroup m) (j : Fin n)
    (hj : j.val < k ∨ k + m ≤ j.val) : toPerm n (shift k h β) j = j :=
  toPerm_shiftHom_apply_of_notMem h β j hj

/-- The exponent sum does not change. -/
theorem exponentSum_shift (h : k + m ≤ n) (β : BraidGroup m) :
    exponentSum n (shift k h β) = exponentSum m β := by
  have e : (exponentSum n).comp (shift k h) = exponentSum m := hom_ext fun i => by
    rw [MonoidHom.comp_apply, shift_σ, exponentSum, exponentSum, lift_σ, lift_σ]
  exact DFunLike.congr_fun e β

/-- Braids on disjoint blocks of strands commute. -/
theorem commute_shift (hk : k + m ≤ N) (hl : l + n ≤ N) (hkl : k + m ≤ l) (α : BraidGroup m)
    (β : BraidGroup n) : Commute (shift k hk α) (shift l hl β) :=
  commute_shiftHom hk hl hkl α β

/-- A block of a block is a block. -/
theorem shift_shift (h : k + m ≤ n) (h' : l + n ≤ N) (β : BraidGroup m) :
    shift l h' (shift k h β) = shift (l + k) (by omega) β :=
  shiftHom_shiftHom h h' β

/-- A braid with added straight strands is pure exactly when the braid is. -/
theorem shift_mem_pureBraidGroup_iff (h : k + m ≤ n) (β : BraidGroup m) :
    shift k h β ∈ PureBraidGroup n ↔ β ∈ PureBraidGroup m := by
  refine ⟨fun hβ => ?_, shiftHom_mem_pureBraidGroup k h⟩
  have hβ' : toPerm n (shift k h β) = 1 := hβ
  change toPerm m β = 1
  ext j
  have hj := toPerm_shift h β j
  rw [hβ'] at hj
  simpa using hj.symm

/-- The full twist of three strands, performed on the strands `k`, `k + 1` and `k + 2`. -/
theorem shift_fullTwist (h : k + 3 ≤ n) :
    shift k h (garside 3 ^ 2) =
      (σ ⟨k, by omega⟩ * σ ⟨k + 1, by omega⟩ * σ ⟨k, by omega⟩) ^ 2 := by
  rw [garside_three_eq, map_pow, map_mul, map_mul, shift_σ, shift_σ]
  rfl

/-! ### The standard inclusion -/

/-- The inclusion keeps the index of a generator. -/
theorem inclusion_σ (h : m ≤ n) (i : Fin (m - 1)) :
    inclusion h (σ i) = σ ⟨i.val, by omega⟩ :=
  (shift_σ _ i).trans (congrArg σ (Fin.ext (Nat.zero_add _)))

/-- Adding no strand changes nothing. -/
theorem inclusion_refl (n : ℕ) : inclusion (le_refl n) = MonoidHom.id _ :=
  hom_ext fun i => inclusion_σ _ i

/-- Straight strands on the right can be added after those on the left. -/
theorem inclusion_shift (h : k + m ≤ n) (h' : n ≤ N) (β : BraidGroup m) :
    inclusion h' (shift k h β) = shift k (h.trans h') β := by
  rw [inclusion, shift_shift]
  simp only [Nat.zero_add]

/-- Straight strands on the right can be added before those on the left. -/
theorem shift_inclusion (h : m ≤ n) (h' : k + n ≤ N) (β : BraidGroup m) :
    shift k h' (inclusion h β) = shift k (by omega) β :=
  shift_shift _ h' β

/-- The inclusions are compatible with one another. -/
theorem inclusion_inclusion (h : m ≤ n) (h' : n ≤ N) (β : BraidGroup m) :
    inclusion h' (inclusion h β) = inclusion (h.trans h') β :=
  shift_shift _ _ β

/-- For one added strand it is the inclusion `ι : B_n → B_{n+1}`. -/
theorem inclusion_succ (n : ℕ) : inclusion (Nat.le_succ n) = Export.strandInclusion n :=
  hom_ext fun i => (inclusion_σ _ i).trans (inclSucc_σ n i).symm

/-- For `n` added strands it is the inclusion `β ↦ β × 1_n`. -/
theorem inclusion_two_mul (n : ℕ) :
    inclusion (Nat.le_mul_of_pos_left n two_pos) = SymplecticKhovanov.addTrivialStrands n :=
  hom_ext fun i => by rw [inclusion_σ, SymplecticKhovanov.addTrivialStrands, lift_σ]

/-- The inclusion is injective. -/
theorem inclusion_injective (h : m ≤ n) : Function.Injective (inclusion h) := by
  induction n, h using Nat.le_induction with
  | base => rw [inclusion_refl]; exact Function.injective_id
  | succ n h ih =>
    intro α β e
    rw [← inclusion_inclusion h (Nat.le_succ n), ← inclusion_inclusion h (Nat.le_succ n),
      inclusion_succ] at e
    exact ih (Combing.inclSucc_injective n e)

/-- The two ways of adding `k` straight strands are conjugate, by the crossing of a band of `m`
strands with a band of `k` strands. -/
theorem shift_mul_blockCrossing (m k : ℕ) (β : BraidGroup m) :
    shift k (Nat.add_comm k m).le β * blockCrossing m k =
      blockCrossing m k * inclusion (Nat.le_add_right m k) β :=
  shiftHom_mul_blockCrossing m k β

/-- Placing a braid on a block of neighbouring strands is injective. -/
theorem shift_injective (h : k + m ≤ n) : Function.Injective (shift (m := m) k h) := by
  intro α β e
  have h' : m + k ≤ n := (Nat.add_comm m k).trans_le h
  have e' : inclusion h' (shift k (Nat.add_comm k m).le α) =
      inclusion h' (shift k (Nat.add_comm k m).le β) := by
    rw [inclusion, shift_shift, shift_shift]
    simpa only [Nat.zero_add] using e
  replace e' := congrArg (· * blockCrossing m k) (inclusion_injective h' e')
  simp only [shift_mul_blockCrossing] at e'
  exact inclusion_injective _ (mul_left_cancel e')

/-- The range of the inclusion is generated by the crossings of the first `m` strands. -/
theorem range_inclusion (h : m ≤ n) :
    (inclusion h).range =
      Subgroup.closure {x | ∃ i : Fin (n - 1), i.val + 1 < m ∧ x = σ i} := by
  rw [MonoidHom.range_eq_map, ← closure_range_σ, MonoidHom.map_closure]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨⟨i.val, by omega⟩, by simp only; omega, inclusion_σ h i⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨σ ⟨i.val, by omega⟩, ⟨_, rfl⟩, inclusion_σ h _⟩

/-- The crossing of the last two of three strands is not the image of a braid on two strands. -/
theorem σ_notMem_range_inclusion :
    σ 1 ∉ (inclusion (m := 2) (n := 3) (Nat.le_succ 2)).range := by
  rintro ⟨β, h⟩
  have h' := congrArg (fun b => toPerm 3 b 2) h
  rw [inclusion, toPerm_shift_of_notMem _ β 2 (Or.inr (le_refl 2)), toPerm_σ] at h'
  exact absurd h' (by decide)

/-- Putting a braid on `m` strands and a braid on `n` strands side by side is a homomorphism from
the product of the braid groups, with the two homomorphisms above as its restrictions. -/
theorem exists_sideBySide (m n : ℕ) :
    ∃ φ : BraidGroup m × BraidGroup n →* BraidGroup (m + n),
      (∀ α, φ (α, 1) = inclusion (Nat.le_add_right m n) α) ∧ ∀ β, φ (1, β) = shift m le_rfl β := by
  have h : ∀ (α : BraidGroup m) (β : BraidGroup n),
      Commute (inclusion (Nat.le_add_right m n) α) (shift m le_rfl β) :=
    fun α β => commute_shift _ _ (Nat.zero_add m).le α β
  exact ⟨(inclusion (Nat.le_add_right m n)).noncommCoprod (shift m le_rfl) h,
    fun α => by rw [MonoidHom.noncommCoprod_apply, map_one, mul_one],
    fun β => by rw [MonoidHom.noncommCoprod_apply, map_one, one_mul]⟩

end Published3.Braid.ShiftSanity
