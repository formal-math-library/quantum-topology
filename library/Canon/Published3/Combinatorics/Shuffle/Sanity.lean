import Canon.FieldTheory.BV.Functional
import Canon.Published3.Combinatorics.Shuffle
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Basic

/-!
# Tests for shuffles

The three `(1, 2)`-shuffles, a permutation that is no shuffle, and the factorisation of every
permutation into a shuffle and a permutation of each of the two blocks, which is unique; it gives
the number of shuffles. The inverses of the shuffles are the permutations of the library's shuffle
product of functionals.
-/

namespace Published3.ShuffleSanity

variable {p q : ℕ}

/-- Example. There are three `(1, 2)`-shuffles. Placing each of the letters `0`, `1`, `2` at the
place to which the shuffle sends it gives the words `012`, `102` and `120`. -/
theorem shuffles_one_two :
    (shuffles 1 2).image (fun σ => List.ofFn σ.symm) = {[0, 1, 2], [1, 0, 2], [1, 2, 0]} := by
  decide

/-- Example. The identity is a `(p, q)`-shuffle for all `p` and `q`. -/
theorem one_mem_shuffles : (1 : Equiv.Perm (Fin (p + q))) ∈ shuffles p q :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ h => h,
    fun _ _ h => (Fin.natAdd_lt_natAdd_iff p).mpr h⟩

/-- Non-example. Exchanging the last two of three places is a `(2, 1)`-shuffle and no
`(1, 2)`-shuffle. -/
theorem swap_mem_shuffles :
    Equiv.swap (1 : Fin 3) 2 ∈ shuffles 2 1 ∧ Equiv.swap (1 : Fin 3) 2 ∉ shuffles 1 2 := by
  decide

/-- The permutation of `p + q` places that moves the first `p` places by `α` and the last `q` places
by `β`. -/
def blockPerm (α : Equiv.Perm (Fin p)) (β : Equiv.Perm (Fin q)) : Equiv.Perm (Fin (p + q)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr α β)

theorem blockPerm_castAdd (α : Equiv.Perm (Fin p)) (β : Equiv.Perm (Fin q)) (i : Fin p) :
    blockPerm α β (Fin.castAdd q i) = Fin.castAdd q (α i) := by
  simp [blockPerm, Equiv.permCongr_apply]

theorem blockPerm_natAdd (α : Equiv.Perm (Fin p)) (β : Equiv.Perm (Fin q)) (i : Fin q) :
    blockPerm α β (Fin.natAdd p i) = Fin.natAdd p (β i) := by
  simp [blockPerm, Equiv.permCongr_apply]

theorem blockPerm_mul (α α' : Equiv.Perm (Fin p)) (β β' : Equiv.Perm (Fin q)) :
    blockPerm α β * blockPerm α' β' = blockPerm (α * α') (β * β') := by
  ext i
  induction i using Fin.addCases <;>
    simp only [Equiv.Perm.mul_apply, blockPerm_castAdd, blockPerm_natAdd]

theorem blockPerm_one : blockPerm (1 : Equiv.Perm (Fin p)) (1 : Equiv.Perm (Fin q)) = 1 := by
  ext i
  induction i using Fin.addCases <;>
    simp only [Equiv.Perm.one_apply, blockPerm_castAdd, blockPerm_natAdd]

/-- A permutation that puts the values of an injective family in increasing order is the inverse of
the sorting permutation. -/
theorem inv_eq_sort {n m : ℕ} {f : Fin n → Fin m} (hf : Function.Injective f)
    {α : Equiv.Perm (Fin n)} (h : ∀ i j, i < j → f (α⁻¹ i) < f (α⁻¹ j)) : α⁻¹ = Tuple.sort f :=
  Equiv.ext fun i => hf (congrFun (Tuple.unique_monotone (f := f) (σ := α⁻¹)
    (StrictMono.monotone fun i j hij => h i j hij) (Tuple.monotone_sort f)) i)

/-- Property. Every permutation of `p + q` places is, in exactly one way, a permutation of each of
the two blocks followed by a `(p, q)`-shuffle. -/
theorem existsUnique_mul_blockPerm (σ : Equiv.Perm (Fin (p + q))) :
    ∃! t : shuffles p q × Equiv.Perm (Fin p) × Equiv.Perm (Fin q),
      (t.1 : Equiv.Perm (Fin (p + q))) * blockPerm t.2.1 t.2.2 = σ := by
  have hf : Function.Injective fun i : Fin p => σ (Fin.castAdd q i) :=
    σ.injective.comp (Fin.castAdd_injective p q)
  have hg : Function.Injective fun i : Fin q => σ (Fin.natAdd p i) :=
    σ.injective.comp (Fin.natAdd_injective q p)
  set α := Tuple.sort fun i : Fin p => σ (Fin.castAdd q i) with hα
  set β := Tuple.sort fun i : Fin q => σ (Fin.natAdd p i) with hβ
  refine ⟨(⟨σ * blockPerm α β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => ?_,
    fun i j hij => ?_⟩⟩, α⁻¹, β⁻¹), ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, blockPerm_castAdd, blockPerm_castAdd]
    exact ((Tuple.monotone_sort _).strictMono_of_injective (hf.comp α.injective)) hij
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, blockPerm_natAdd, blockPerm_natAdd]
    exact ((Tuple.monotone_sort _).strictMono_of_injective (hg.comp β.injective)) hij
  · change σ * blockPerm α β * blockPerm α⁻¹ β⁻¹ = σ
    rw [mul_assoc, blockPerm_mul, mul_inv_cancel, mul_inv_cancel, blockPerm_one, mul_one]
  · rintro ⟨⟨ω, hω⟩, α', β'⟩ h
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hω
    change ω * blockPerm α' β' = σ at h
    have hα' : α'⁻¹ = α := inv_eq_sort hf fun i j hij => by
      simpa [← h, blockPerm_castAdd] using h1 i j hij
    have hβ' : β'⁻¹ = β := inv_eq_sort hg fun i j hij => by
      simpa [← h, blockPerm_natAdd] using h2 i j hij
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (inv_eq_iff_eq_inv.mp hα')
      (inv_eq_iff_eq_inv.mp hβ'))
    change ω = σ * blockPerm α β
    rw [← h, ← hα', ← hβ', mul_assoc, blockPerm_mul, mul_inv_cancel, mul_inv_cancel, blockPerm_one,
      mul_one]

/-- Value. There are `(p + q)! / (p! q!)` shuffles. -/
theorem card_shuffles (p q : ℕ) : (shuffles p q).card = (p + q).choose p := by
  have h : Fintype.card (shuffles p q × Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) =
      Fintype.card (Equiv.Perm (Fin (p + q))) :=
    Fintype.card_of_bijective (Function.bijective_iff_existsUnique _ |>.mpr
      existsUnique_mul_blockPerm)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at h
  have h2 := Nat.add_choose_mul_factorial_mul_factorial p q
  rw [← Nat.choose_symm_add] at h2
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos p.factorial_pos q.factorial_pos)
    (by rw [h, ← mul_assoc, h2])

/-- Link. The permutations over which the library's product of functionals sums, the ones written
`shuffles` there, are the inverses of the shuffles. -/
theorem mem_shuffles_iff_inv_mem (σ : Equiv.Perm (Fin (p + q))) :
    σ ∈ shuffles p q ↔ σ⁻¹ ∈ BVTheory.shuffles p q := by
  unfold shuffles BVTheory.shuffles
  rw [Finset.mem_filter, Finset.mem_filter]
  exact and_congr (iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
    (and_congr ⟨fun h _ _ => h _ _, fun h _ _ => @h _ _⟩ ⟨fun h _ _ => h _ _, fun h _ _ => @h _ _⟩)

end Published3.ShuffleSanity
