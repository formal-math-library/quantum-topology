import Canon.Published3.Braid.BraidArrangement
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

/-!
# Tests of the chambers of the braid arrangement and of inversions

* A point off the hyperplanes `x i = x j` lies in exactly one chamber, and every connected component
  of their complement is the chamber of exactly one permutation.
* The inversions of `α` and `β` are the pairs whose hyperplane separates the two chambers. Relative
  to the identity they are the inversions of a permutation, and their number gives its sign.
* They vanish only for equal orders, and those of `α` and `γ` are the pairs inverted once on the way
  over `β`.
* Values on two and three labels.
-/

namespace Published3

namespace BraidArrangementSanity

variable {n : ℕ}

/-- Example. The point `(α 0, …, α (n - 1))` lies in the chamber of `α`. -/
theorem mem_braidChamber_self (α : Equiv.Perm (Fin n)) :
    (fun k => ((α k : ℕ) : ℝ)) ∈ braidChamber α :=
  mem_braidChamber_iff.2 fun _ _ h => Nat.cast_lt.2 h

/-- Property. A point lies in a chamber exactly when its coordinates are distinct, and then in only
one. -/
theorem existsUnique_mem_braidChamber_iff (x : Fin n → ℝ) :
    (∃! α : Equiv.Perm (Fin n), x ∈ braidChamber α) ↔ Function.Injective x := by
  simp only [mem_braidChamber_iff]
  constructor
  · rintro ⟨α, hα, -⟩ i j h
    by_contra hij
    rcases lt_or_gt_of_ne (α.injective.ne hij) with h' | h'
    exacts [(hα i j h').ne h, (hα j i h').ne' h]
  · intro hx
    have hs : StrictMono (x ∘ Tuple.sort x) :=
      (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)
    refine ⟨(Tuple.sort x)⁻¹, fun i j h => ?_, fun β hβ => ?_⟩
    · simpa using hs h
    · have hm : StrictMono (β * Tuple.sort x) := fun i j h => by
        by_contra hn
        rcases (not_lt.1 hn).eq_or_lt with e | e
        · exact h.ne' ((β * Tuple.sort x).injective e)
        · exact (hs h).not_gt (hβ _ _ e)
      have h1 : β * Tuple.sort x = 1 := Equiv.ext fun i => by
        exact congrArg (fun e : Fin n ≃o Fin n => e i) (Subsingleton.elim
          (hm.orderIsoOfSurjective _ (β * Tuple.sort x).surjective) (OrderIso.refl (Fin n)))
      exact eq_inv_of_mul_eq_one_left h1

/-- Property. Every connected component of the complement of the hyperplanes `x i = x j` is the
chamber of exactly one permutation. -/
theorem existsUnique_braidChamber_eq {x : Fin n → ℝ} (hx : ∀ i j, i ≠ j → x i ≠ x j) :
    ∃! α, braidChamber α = connectedComponentIn {y | ∀ i j, i ≠ j → y i ≠ y j} x := by
  obtain ⟨α, hα, h⟩ := (existsUnique_mem_braidChamber_iff x).2 fun i j h => by
    by_contra hij
    exact hx i j hij h
  exact ⟨α, connectedComponentIn_eq hα, fun β hβ => h β (hβ.superset (mem_connectedComponentIn hx))⟩

/-- Value. On two labels the chambers are the two sides of the line `x 0 = x 1`. -/
theorem braidChamber_two (x : Fin 2 → ℝ) :
    (x ∈ braidChamber 1 ↔ x 0 < x 1) ∧ (x ∈ braidChamber (Equiv.swap 0 1) ↔ x 1 < x 0) := by
  constructor <;> simp [mem_braidChamber_iff, Fin.forall_fin_two]

/-- Value. For the cycle `0 ↦ 1 ↦ 2 ↦ 0` the label `2` comes first, then `0`, then `1`. -/
theorem mem_braidChamber_finRotate (x : Fin 3 → ℝ) :
    x ∈ braidChamber (finRotate 3) ↔ x 2 < x 0 ∧ x 0 < x 1 := by
  rw [mem_braidChamber_iff]
  constructor
  · exact fun h => ⟨h 2 0 (by decide), h 0 1 (by decide)⟩
  · rintro ⟨h, h'⟩ i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact h
      | exact h'
      | exact h.trans h'

/-- Property. Relative to the identity, the inversions are those of a map `φ`: the pairs with
`i < j` and `φ j < φ i`. -/
theorem inversions_id {ι μ : Type*} [Fintype ι] [LinearOrder ι] [LinearOrder μ] (φ : ι → μ) :
    inversions id φ = ({p | p.1 < p.2 ∧ φ p.2 < φ p.1} : Finset (ι × ι)) := by
  ext p
  rw [inversions, Finset.mem_filter_univ, Finset.mem_filter_univ]
  exact and_congr_right fun h => ⟨fun h' => (h'.resolve_right fun e => e.1.asymm h).2,
    fun h' => .inl ⟨h, h'⟩⟩

/-- Property. The inversions are the pairs `i < j` whose hyperplane `x i = x j` separates the two
chambers. -/
theorem mem_inversions_iff_separates (α β : Equiv.Perm (Fin n)) (i j : Fin n) :
    (i, j) ∈ inversions α β ↔ i < j ∧ ∀ x ∈ braidChamber α, ∀ y ∈ braidChamber β,
      (x i - x j) * (y i - y j) < 0 := by
  simp only [inversions, Finset.mem_filter_univ]
  refine and_congr_right fun hij => ⟨fun h x hx y hy => ?_, fun h => ?_⟩
  · rw [mem_braidChamber_iff] at hx hy
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_neg_of_neg_of_pos (sub_neg.2 (hx i j h1)) (sub_pos.2 (hy j i h2))
    · exact mul_neg_of_pos_of_neg (sub_pos.2 (hx j i h1)) (sub_neg.2 (hy i j h2))
  · have h1 := mul_neg_iff.1 (h _ (mem_braidChamber_self α) _ (mem_braidChamber_self β))
    simp only [sub_pos, sub_neg, Nat.cast_lt, Fin.val_fin_lt] at h1
    exact h1.symm

/-- Property. The inversions do not depend on which order is named first. -/
theorem inversions_comm (α β : Equiv.Perm (Fin n)) : inversions α β = inversions β α := by
  ext ⟨i, j⟩
  rw [mem_inversions_iff_separates, mem_inversions_iff_separates]
  refine and_congr_right fun _ => ⟨fun h x hx y hy => ?_, fun h x hx y hy => ?_⟩ <;>
    simpa only [mul_comm] using h y hy x hx

/-- Property. Two orders without inversions are equal. -/
theorem inversions_eq_empty_iff (α β : Equiv.Perm (Fin n)) : inversions α β = ∅ ↔ α = β := by
  constructor
  · intro h
    obtain ⟨γ, -, hγ⟩ := (existsUnique_mem_braidChamber_iff fun k => ((α k : ℕ) : ℝ)).2
      fun i j (e : ((α i : ℕ) : ℝ) = (α j : ℕ)) => α.injective (Fin.ext (by exact_mod_cast e))
    refine (hγ α (mem_braidChamber_self α)).trans
      (hγ β (mem_braidChamber_iff.2 fun i j hij => ?_)).symm
    have hn : ∀ i j : Fin n, i < j →
        ¬ (α i < α j ∧ β j < β i ∨ α j < α i ∧ β i < β j) := fun i j hij h' => by
      have : (i, j) ∈ inversions α β := by
        simpa only [inversions, Finset.mem_filter_univ] using ⟨hij, h'⟩
      simp [h] at this
    show ((α i : ℕ) : ℝ) < (α j : ℕ)
    have h1 : α i < α j := by
      by_contra h2
      rcases lt_trichotomy i j with h3 | rfl | h3
      · exact hn i j h3 (.inr ⟨(lt_or_gt_of_ne (α.injective.ne h3.ne)).resolve_left h2, hij⟩)
      · exact hij.false
      · exact hn j i h3 (.inl ⟨(lt_or_gt_of_ne (α.injective.ne h3.ne)).resolve_right h2, hij⟩)
    exact_mod_cast h1
  · rintro rfl
    refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
    simp only [inversions, Finset.mem_filter_univ] at hp
    rcases hp.2 with h | h
    exacts [h.1.asymm h.2, h.1.asymm h.2]

/-- Property. The number of inversions gives the sign of the permutation that leads from one order
to the other. -/
theorem sign_eq_neg_one_pow_card_inversions (α β : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (β * α⁻¹) = (-1) ^ (inversions α β).card := by
  have h : ∀ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ =
      ∏ p : Fin n × Fin n with p.1 < p.2, if σ p.1 < σ p.2 then 1 else -1 := fun σ => by
    rw [σ.sign_eq_prod_prod_Ioi, Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter]
    exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, h, h, ← Finset.prod_mul_distrib, inversions,
    ← Finset.filter_filter, ← Finset.prod_const, Finset.prod_filter (fun p => _ ∨ _)]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' : p.1 < p.2 := by simpa using hp
  rcases lt_or_gt_of_ne (α.injective.ne hp'.ne) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (β.injective.ne hp'.ne) with h2 | h2 <;>
    simp [h1, h2, h1.not_gt, h2.not_gt]

/-- Value. The order `2, 1, 0` inverts every pair of three labels, and the cycle `0 ↦ 1 ↦ 2 ↦ 0`
inverts the two pairs with the label `2`. -/
theorem inversions_three :
    inversions id (Equiv.swap (0 : Fin 3) 2) = {(0, 1), (0, 2), (1, 2)} ∧
      inversions id (finRotate 3) = {(0, 2), (1, 2)} ∧
      inversions (Equiv.swap (0 : Fin 3) 2) (finRotate 3) = {(0, 1)} := by
  decide

/-- Value. The bijection `1 ↦ 5`, `2 ↦ 3`, `4 ↦ 4` of `{1, 2, 4}` onto `{3, 4, 5}` has the two
inversions with the label `1`; the identity inverts nothing. -/
theorem inversions_subsets :
    inversions ![1, 2, 4] ![5, 3, 4] = {(0, 1), (0, 2)} ∧
      inversions ![1, 2, 4] ![1, 2, 4] = ∅ := by
  decide

end BraidArrangementSanity

end Published3
