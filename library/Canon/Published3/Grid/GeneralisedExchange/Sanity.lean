/-
Tests for the generalised exchange moves of grid diagrams.
-/
import Canon.Published3.Grid.GeneralisedExchange
import Canon.Published3.Grid.ElementaryMoves
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.GeneralisedExchange
import Canon.Lemmas.Links3.Grid.BlockExchange

/-!
# Tests for generalised exchange moves

* A grid diagram of grid number 6 in which two blocks of two columns change places.
* Two columns of the Hopf link that may not change places.
* With blocks of one column each, the moves are the commutations of two adjacent columns.
* The inverse of a generalised exchange move is one, and a cyclic renumbering of the rows changes
  nothing.
* Every generalised exchange move is a sequence of commutations and cyclic permutations.
-/

namespace Published3.GeneralisedExchangeSanity

open Published3.Grid

open LowDimensionalTopology.GridMoves (blockSwap InBlock)

variable {n : ℕ}

/-- A knot diagram of grid number 6. -/
def before : Grid.Diagram 6 where
  O := ⟨![5, 3, 1, 4, 2, 0], ![5, 2, 4, 1, 3, 0], by decide, by decide⟩
  X := ⟨![1, 0, 3, 2, 5, 4], ![1, 0, 3, 2, 5, 4], by decide, by decide⟩
  O_ne_X := by decide

/-- The same diagram, with the second and the third column moved behind the fourth and the fifth. -/
def after : Grid.Diagram 6 where
  O := ⟨![5, 4, 2, 3, 1, 0], ![5, 4, 2, 3, 1, 0], by decide, by decide⟩
  X := ⟨![1, 2, 5, 0, 3, 4], ![3, 0, 1, 4, 5, 2], by decide, by decide⟩
  O_ne_X := by decide

/-- The rows below the fourth one respect the second block, the other rows the first block. -/
theorem isExchangeable_before : IsExchangeable before 1 3 5 0 3 := by
  unfold IsExchangeable
  decide

/-- The two blocks of two columns may change places, although no column of the first block commutes
with a column of the second. -/
theorem isGeneralisedExchange_before_after : IsGeneralisedExchange before after ∧
    ∀ i j : Fin 6, (i : ℕ) ∈ Set.Ico 1 3 → (j : ℕ) ∈ Set.Ico 3 5 →
      ¬ Grid.Diagram.OnOneArc (before.O i) (before.X i) (before.O j) (before.X j) :=
  ⟨⟨1, 3, 5, 0, 3, isExchangeable_before,
    ⟨![0, 3, 4, 1, 2, 5], ![0, 3, 4, 1, 2, 5], by decide, by decide⟩, by decide, by decide⟩,
    by decide⟩

/-- The row `r` is in the band that goes up from the cut `t` to the cut `u`. -/
abbrev InBand (t u r : ℕ) : Prop := t ≤ r ∧ r < u ∨ u < t ∧ (t ≤ r ∨ r < u)

/-- Blocks of one column each: the two columns may change places when the band contains both
decorations of the first column and none of the second. -/
theorem isExchangeable_iff_of_adjacent (G : Grid.Diagram n) {i j : Fin n} (hij : (j : ℕ) = i + 1)
    {t u : ℕ} : IsExchangeable G i (i + 1) (i + 2) t u ↔
      (InBand t u (G.O i) ∧ InBand t u (G.X i)) ∧ ¬ InBand t u (G.O j) ∧ ¬ InBand t u (G.X j) := by
  have hi : ∀ k : Fin n, (k : ℕ) ∈ Set.Ico (i : ℕ) (i + 1) ↔ k = i := fun k => by
    rw [Set.mem_Ico, Fin.ext_iff]
    omega
  have hj : ∀ k : Fin n, (k : ℕ) ∈ Set.Ico (i + 1 : ℕ) (i + 2) ↔ k = j := fun k => by
    rw [Set.mem_Ico, Fin.ext_iff]
    omega
  have hO : ∀ k, G.X.symm (G.O k) ≠ k := fun k h => G.O_ne_X k (G.X.symm_apply_eq.mp h)
  have hX : ∀ k, G.O.symm (G.X k) ≠ k := fun k h => G.O_ne_X k (G.O.symm_apply_eq.mp h).symm
  change (_ ∧ _ ∧ ∀ r : Fin n, if InBand t u r then _ else _) ↔ _
  simp only [hi, hj]
  constructor
  · rintro ⟨-, -, h⟩
    refine ⟨⟨?_, ?_⟩, fun h1 => ?_, fun h1 => ?_⟩
    · by_contra h1
      simpa only [if_neg h1, Equiv.symm_apply_apply, hO, true_iff] using h (G.O i)
    · by_contra h1
      simpa only [if_neg h1, Equiv.symm_apply_apply, hX, iff_true] using h (G.X i)
    · simpa only [if_pos h1, Equiv.symm_apply_apply, hO, true_iff] using h (G.O j)
    · simpa only [if_pos h1, Equiv.symm_apply_apply, hX, iff_true] using h (G.X j)
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨by omega, by omega, fun r => ?_⟩
    by_cases h : InBand t u r
    · rw [if_pos h]
      refine iff_of_false ?_ ?_
      · rintro h5
        exact h3 (by rwa [← h5, Equiv.apply_symm_apply])
      · rintro h5
        exact h4 (by rwa [← h5, Equiv.apply_symm_apply])
    · rw [if_neg h]
      refine iff_of_false ?_ ?_
      · rintro h5
        exact h (by rwa [← h5, Equiv.apply_symm_apply] at h1)
      · rintro h5
        exact h (by rwa [← h5, Equiv.apply_symm_apply] at h2)

/-- The exchange of two adjacent columns that may change places is a generalised exchange move. -/
theorem isGeneralisedExchange_swapColumns {G : Grid.Diagram n} {i j : Fin n}
    (hij : (j : ℕ) = i + 1) {t u : ℕ} (h : IsExchangeable G i (i + 1) (i + 2) t u) :
    IsGeneralisedExchange G (swapColumns G i j) := by
  refine ⟨_, _, _, _, _, h, Equiv.swap i j, fun k l hkl => ?_, fun k => ?_⟩
  · simp only [Equiv.swap_apply_def, Set.mem_Ico, Fin.lt_def, Fin.ext_iff] at hkl ⊢
    split_ifs <;> omega
  · simp [swapColumns]

/-- Adjacent columns may change places exactly when they commute. -/
theorem exists_isExchangeable_iff (G : Grid.Diagram n) {i j : Fin n} (hij : (j : ℕ) = i + 1) :
    (∃ t u, IsExchangeable G i (i + 1) (i + 2) t u) ↔
      Grid.Diagram.OnOneArc (G.O i) (G.X i) (G.O j) (G.X j) := by
  have h0 := G.O_ne_X i
  simp only [isExchangeable_iff_of_adjacent G hij, Grid.Diagram.OnOneArc, Grid.InOpenArc,
    Fin.lt_def, Ne, Fin.ext_iff] at h0 ⊢
  constructor
  · rintro ⟨t, u, h⟩
    omega
  · rintro (h | h)
    · exact ⟨G.X i, G.O i + 1, by omega⟩
    · exact ⟨G.O i, G.X i + 1, by omega⟩

/-- **Commutations** of two columns are generalised exchange moves. -/
theorem isGeneralisedExchange_of_onOneArc (G : Grid.Diagram n) {i j : Fin n}
    (hij : (j : ℕ) = i + 1) (h : Grid.Diagram.OnOneArc (G.O i) (G.X i) (G.O j) (G.X j)) :
    IsGeneralisedExchange G (swapColumns G i j) := by
  obtain ⟨t, u, h⟩ := (exists_isExchangeable_iff G hij).mpr h
  exact isGeneralisedExchange_swapColumns hij h

/-- A permutation that reverses the order of two columns exactly when the left one is in the first
block and the right one in the second is the exchange of the two blocks. -/
theorem eq_blockSwap {a b c : ℕ} (h : a ≤ b ∧ b ≤ c ∧ c ≤ n) {τ : Equiv.Perm (Fin n)}
    (hτ : ∀ i j, i < j → (τ j < τ i ↔ (i : ℕ) ∈ Set.Ico a b ∧ (j : ℕ) ∈ Set.Ico b c)) :
    τ = blockSwap a b c h := by
  have h1 : ∀ i j, i < j → (blockSwap a b c h j < blockSwap a b c h i ↔
      (i : ℕ) ∈ Set.Ico a b ∧ (j : ℕ) ∈ Set.Ico b c) := fun i j hij => by
    rw [Fin.lt_def] at hij
    simp only [blockSwap, InBlock, Equiv.coe_fn_mk, Fin.lt_def, Set.mem_Ico]
    split_ifs <;> omega
  refine mul_inv_eq_one.mp (eq_one_of_lt_succ (ρ := τ * (blockSwap a b c h)⁻¹) fun k l hkl => ?_)
  obtain ⟨i, rfl⟩ := (blockSwap a b c h).surjective k
  obtain ⟨j, rfl⟩ := (blockSwap a b c h).surjective l
  have hlt : blockSwap a b c h i < blockSwap a b c h j := by rw [Fin.lt_def]; omega
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact lt_of_le_of_ne (not_lt.mp (mt (hτ i j hij).mp (mt (h1 i j hij).mpr hlt.not_gt)))
      (τ.injective.ne hij.ne)
  · exact absurd hlt (lt_irrefl _)
  · exact (hτ j i hij).mpr ((h1 j i hij).mp hlt)

/-- **The inverse** of a generalised exchange move is one: the blocks change places again, because
of the rows outside the band. -/
theorem isGeneralisedExchange_symm {G G' : Grid.Diagram n} (h : IsGeneralisedExchange G G') :
    IsGeneralisedExchange G' G := by
  obtain ⟨a, b, c, t, u, ⟨hab, hbc, hrow⟩, τ, hτ, hG⟩ := h
  have hn : min a n ≤ min b n ∧ min b n ≤ min c n ∧ min c n ≤ n := by omega
  have h1 : τ = blockSwap _ _ _ hn := eq_blockSwap hn fun i j hij => by
    rw [hτ i j hij]
    simp only [Set.mem_Ico]
    omega
  have hO (r : Fin n) : G'.O.symm r = τ (G.O.symm r) := by
    rw [Equiv.symm_apply_eq, (hG _).1, Equiv.apply_symm_apply]
  have hX (r : Fin n) : G'.X.symm r = τ (G.X.symm r) := by
    rw [Equiv.symm_apply_eq, (hG _).2, Equiv.apply_symm_apply]
  have h2 (i : Fin n) : ((τ i : ℕ) ∈ Set.Ico (min a n) (min a n + (min c n - min b n)) ↔
      (i : ℕ) ∈ Set.Ico b c) ∧ ((τ i : ℕ) ∈ Set.Ico (min a n + (min c n - min b n)) (min c n) ↔
      (i : ℕ) ∈ Set.Ico a b) := by
    rw [h1]
    simp only [blockSwap, InBlock, Equiv.coe_fn_mk, Set.mem_Ico]
    split_ifs <;> omega
  refine ⟨min a n, min a n + (min c n - min b n), min c n, if t = u then 0 else u,
    if t = u then n else t, ⟨by omega, by omega, fun r => ?_⟩, τ.symm, fun k l hkl => ?_,
    fun i => ⟨?_, ?_⟩⟩
  · have h3 := hrow r
    rw [hO, hX, (h2 _).1, (h2 _).1, (h2 _).2, (h2 _).2]
    by_cases hr : InBand t u r
    · rw [if_pos hr] at h3
      rwa [if_neg (by split_ifs <;> omega)]
    · rw [if_neg hr] at h3
      rwa [if_pos (by split_ifs <;> omega)]
  · obtain ⟨i, rfl⟩ := τ.surjective k
    obtain ⟨j, rfl⟩ := τ.surjective l
    rw [(h2 i).1, (h2 j).2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    refine ⟨fun hij => ((hτ j i hij).mp hkl).symm, fun hij => ?_⟩
    simp only [Set.mem_Ico] at hij
    rw [Fin.lt_def]
    omega
  · rw [← (hG _).1, Equiv.apply_symm_apply]
  · rw [← (hG _).2, Equiv.apply_symm_apply]

/-- A cyclic renumbering of the rows takes bands to bands. -/
theorem exists_inBand_finCycle (t u : ℕ) (k : Fin n) :
    ∃ t' u' : ℕ, ∀ r : Fin n, InBand t' u' (finCycle k r : Fin n) ↔ InBand t u r := by
  have : NeZero n := ⟨k.pos.ne'⟩
  by_cases h1 : ∀ r : Fin n, InBand t u r
  · exact ⟨0, n, fun r => iff_of_true (Or.inl ⟨Nat.zero_le _, Fin.is_lt _⟩) (h1 r)⟩
  by_cases h2 : ∀ r : Fin n, ¬ InBand t u r
  · exact ⟨0, 0, fun r => iff_of_false (by omega) (h2 r)⟩
  push Not at h1 h2
  obtain ⟨r₁, h1⟩ := h1
  obtain ⟨r₂, h2⟩ := h2
  refine ⟨if t + k < n then t + k else min t n + k - n,
    if u + k < n then u + k else min u n + k - n, fun r => ?_⟩
  rw [finCycle_apply, Fin.val_add_eq_ite]
  split_ifs <;> omega

/-- **Cyclic renumbering** of the rows, that is, another choice of the first page, changes nothing:
the moves of the renumbered diagrams are the same. -/
theorem isGeneralisedExchange_finCycle {G G' H H' : Grid.Diagram n} (k : Fin n)
    (hO : H.O = finCycle k * G.O) (hX : H.X = finCycle k * G.X) (hO' : H'.O = finCycle k * G'.O)
    (hX' : H'.X = finCycle k * G'.X) (h : IsGeneralisedExchange G G') :
    IsGeneralisedExchange H H' := by
  obtain ⟨a, b, c, t, u, ⟨hab, hbc, hrow⟩, τ, hτ, hG⟩ := h
  obtain ⟨t', u', h1⟩ := exists_inBand_finCycle t u k
  refine ⟨a, b, c, t', u', ⟨hab, hbc, fun r => ?_⟩, τ, hτ, fun i => ⟨?_, ?_⟩⟩
  · obtain ⟨s, rfl⟩ := (finCycle k).surjective r
    have h2 : H.O.symm (finCycle k s) = G.O.symm s := by
      rw [Equiv.symm_apply_eq, hO, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
    have h3 : H.X.symm (finCycle k s) = G.X.symm s := by
      rw [Equiv.symm_apply_eq, hX, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
    rw [h2, h3, if_congr (h1 s) rfl rfl]
    exact hrow s
  · rw [hO, hO', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, (hG i).1]
  · rw [hX, hX', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, (hG i).2]

/-- A generalised exchange move is a sequence of commutations and cyclic permutations, so it does
not change the link. -/
theorem reflTransGen_of_isGeneralisedExchange {G G' : Grid.Diagram n}
    (h : IsGeneralisedExchange G G') :
    Relation.ReflTransGen
      (fun A B : Grid.Diagram n => A.IsCommutation B ∨ A.IsCyclicPermutation B) G G' :=
  h.reflTransGen

/-- The Hopf link, as a grid diagram of grid number 4. -/
def hopf : Grid.Diagram 4 where
  O := 1
  X := finRotate 4 ^ 2
  O_ne_X := by decide

/-- The second and the third column of the Hopf link may not change places. -/
theorem not_isGeneralisedExchange_hopf : ¬ IsGeneralisedExchange hopf (swapColumns hopf 1 2) := by
  rintro ⟨a, b, c, t, u, h, τ, hτ, hG⟩
  have h1 : ∀ k, τ k = Equiv.swap 1 2 k := fun k => by
    simpa [swapColumns, hopf, Equiv.swap_apply_eq_iff] using (hG k).1
  have h2 := (hτ 1 2 (by decide)).mp (by rw [h1, h1]; decide)
  have h3 := mt (hτ 0 2 (by decide)).mpr (by rw [h1, h1]; decide)
  have h4 := mt (hτ 1 3 (by decide)).mpr (by rw [h1, h1]; decide)
  simp only [Set.mem_Ico, Fin.isValue, Fin.coe_ofNat_eq_mod] at h2 h3 h4
  obtain ⟨rfl, rfl, rfl⟩ : a = 1 ∧ b = 2 ∧ c = 3 := by omega
  exact absurd ((exists_isExchangeable_iff hopf (i := 1) (j := 2) rfl).mp ⟨t, u, h⟩) (by decide)

end Published3.GeneralisedExchangeSanity
