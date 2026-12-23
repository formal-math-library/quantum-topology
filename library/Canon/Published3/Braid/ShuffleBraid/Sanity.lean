import Batteries.Data.List.Lemmas
import Canon.Lemmas.Braid.BlockCrossing
import Canon.Published3.Braid.ShuffleBraid
import Canon.TorusLinkHomology.HogancampMellit

/-!
# Tests for shuffle braids

* small words, and the rules for a one or a zero at the end of the sequence;
* the number of crossings is the number of inversions of the sequence, and the permutation is the
  shuffle, so that the word is the positive lift of the shuffle permutation;
* without ones the braid of a pair is the crossing of two cables, whose closure is a torus link;
* for `10` and `10` it is Markov equivalent to the torus braid of the Hopf link.
-/

namespace Published3.ShuffleBraidSanity

open _root_.Braid

/-- The indices of the letters of a braid word. -/
def indices {n : ℕ} (w : Published3.Braid.Word n) : List ℕ :=
  w.map fun a => a.1.val

/-- The descending run of the indices from `j + k - 1` to `j`. -/
abbrev run (j k : ℕ) : List ℕ :=
  (List.range' j k).reverse

/-- The numbers from `j` to `i - 1`. -/
theorem map_filter_finRange (N i j : ℕ) (hi : i ≤ N) :
    ((List.finRange N).filter fun s => j ≤ s.val ∧ s.val < i).map Fin.val =
      List.range' j (i - j) := by
  have h : ((List.finRange N).filter fun s => j ≤ s.val ∧ s.val < i).map Fin.val =
      (List.range N).filter fun s => j ≤ s ∧ s < i := by
    rw [← List.map_coe_finRange_eq_range, List.filter_map]
    rfl
  rw [h]
  refine List.Perm.eq_of_pairwise' (r := (· < ·)) ?_ ?_ ?_
  · exact List.pairwise_lt_range.filter _
  · exact List.pairwise_lt_range'
  · refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
      List.nodup_range').mpr fun s => ?_
    simp
    lia

/-- The runs of a shuffle braid. -/
theorem indices_shuffleWord (v : List Bool) :
    indices (shuffleWord v) =
      (v.findIdxs not).zipIdx.flatMap fun p => run p.2 (p.1 - p.2) := by
  unfold indices shuffleWord positiveBraidWord
  rw [List.map_map, List.map_flatMap]
  refine List.flatMap_congr fun p hp => ?_
  have h : p.1 < v.length := by
    obtain ⟨h1, h2⟩ := List.mem_zipIdx' hp
    rw [h2]
    simpa using List.getElem_findIdxs_lt (s := 0) h1
  rw [List.map_reverse, run, ← map_filter_finRange (v.length - 1) p.1 p.2 (by lia)]
  rfl

/-- Attaching a one adds a straight strand on the right. -/
theorem indices_shuffleWord_append_true (v : List Bool) :
    indices (shuffleWord (v ++ [true])) = indices (shuffleWord v) := by
  rw [indices_shuffleWord, indices_shuffleWord, List.findIdxs_append, List.findIdxs_singleton]
  simp

/-- Attaching a zero adds a strand that crosses the ones. -/
theorem indices_shuffleWord_append_false (v : List Bool) :
    indices (shuffleWord (v ++ [false])) =
      indices (shuffleWord v) ++ run (v.count false) (v.count true) := by
  have h : v.countP not = v.count false := List.countP_congr fun b _ => by cases b <;> rfl
  have h' : v.length - v.count false = v.count true := by
    have := v.count_true_add_count_false
    lia
  rw [indices_shuffleWord, indices_shuffleWord, List.findIdxs_append, List.findIdxs_singleton]
  simp [List.zipIdx_append, h, h']

/-- Small words. -/
theorem indices_shuffleWord_small :
    indices (shuffleWord [true, false]) = [0] ∧ indices (shuffleWord [false, true]) = [] ∧
      indices (shuffleWord [true, false, true, false]) = [0, 2, 1] ∧
      indices (shuffleWord [true, true, false, false, false]) = [1, 0, 2, 1, 3, 2] := by
  decide

/-- The number of crossings is the number of inversions of the sequence. -/
theorem length_shuffleWord (v : List Bool) :
    (shuffleWord v).length = HogancampMellit.inversions v := by
  have h : ∀ u : List Bool, (shuffleWord u).length = (indices (shuffleWord u)).length :=
    fun u => (List.length_map _).symm
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v b ih =>
    rw [h] at ih ⊢
    cases b
    · rw [indices_shuffleWord_append_false, List.length_append, ih, List.length_reverse,
        List.length_range', HogancampMellit.inversions_append_false]
    · rw [indices_shuffleWord_append_true, ih, HogancampMellit.inversions_append_true]

/-- The product of the transpositions of neighbours with the given indices. -/
def swaps (l : List ℕ) : Equiv.Perm ℕ :=
  (l.map fun i => Equiv.swap i (i + 1)).prod

/-- The product for two lists. -/
theorem swaps_append (l l' : List ℕ) : swaps (l ++ l') = swaps l * swaps l' := by
  rw [swaps, List.map_append, List.prod_append]
  rfl

/-- The permutation of a braid word is a product of transpositions of neighbours. -/
theorem toPerm_apply {n : ℕ} (w : Published3.Braid.Word n) (x : Fin n) :
    (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)) x).val = swaps (indices w) x.val := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    have h1 : FreeGroup.mk (a :: w) = FreeGroup.mk [a] * FreeGroup.mk w := rfl
    have h2 : BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk [a])) =
        Equiv.swap ⟨a.1.val, by lia⟩ ⟨a.1.val + 1, by lia⟩ := by
      obtain ⟨i, b⟩ := a
      cases b
      · exact BraidGroup.toPerm_σ_inv i
      · exact BraidGroup.toPerm_σ i
    rw [h1, map_mul, map_mul, Equiv.Perm.mul_apply, h2, ← Fin.val_injective.swap_apply, ih]
    rfl

/-- A point beyond the strands is fixed. -/
theorem swaps_indices_of_le {n : ℕ} (w : Published3.Braid.Word n) {x : ℕ} (hx : n ≤ x) :
    swaps (indices w) x = x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h : swaps (indices (a :: w)) x =
      Equiv.swap a.1.val (a.1.val + 1) (swaps (indices w) x) := rfl
    rw [h, ih, Equiv.swap_apply_of_ne_of_ne (by lia) (by lia)]

/-- A descending run carries its first point across the others. -/
theorem swaps_run (j k x : ℕ) :
    swaps (run j k) x = if x = j then j + k else if j < x ∧ x ≤ j + k then x - 1 else x := by
  induction k with
  | zero =>
    change x = _
    split_ifs <;> lia
  | succ k ih =>
    have h : swaps (run j (k + 1)) x = Equiv.swap (j + k) (j + k + 1) (swaps (run j k) x) := by
      rw [run, List.range'_concat, List.reverse_append]
      simp [swaps]
    rw [h, ih, Equiv.swap_apply_def]
    split_ifs <;> lia

/-- The values of the permutation of a shuffle braid. -/
theorem map_swaps_shuffleWord (v : List Bool) :
    (List.range v.length).map (swaps (indices (shuffleWord v))) =
      v.findIdxs not ++ v.findIdxs id := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v b ih =>
    have hr := swaps_indices_of_le (shuffleWord v) le_rfl
    rw [List.findIdxs_append, List.findIdxs_append, List.findIdxs_singleton,
      List.findIdxs_singleton]
    cases b
    · have hc := v.count_false_add_count_true
      have h1 : (List.range (v.length + 1)).map (swaps (run (v.count false) (v.count true))) =
          List.range (v.count false) ++ v.length :: List.range' (v.count false) (v.count true) := by
        refine List.ext_getElem (by simp; lia) fun i h h' => ?_
        rw [List.getElem_map, List.getElem_range, swaps_run]
        grind
      have h2 : List.range v.length =
          List.range (v.count false) ++ List.range' (v.count false) (v.count true) := by
        rw [← hc, List.range_eq_range', List.range_eq_range', ← List.range'_append_1, zero_add]
      have h3 : v.countP not = v.count false := List.countP_congr fun b _ => by cases b <;> rfl
      rw [h2, List.map_append] at ih
      obtain ⟨h4, h5⟩ := List.append_inj ih (by simp [h3])
      rw [indices_shuffleWord_append_false, swaps_append, List.length_append, List.length_singleton,
        Equiv.Perm.coe_mul, ← List.map_map, h1, List.map_append, List.map_cons, h4, h5, hr]
      simp
    · rw [indices_shuffleWord_append_true, List.length_append, List.length_singleton,
        List.range_succ, List.map_append, ih]
      simp [hr]

/-- The permutation of a shuffle braid puts the places of the zeros first and then those of the
ones. -/
theorem toPerm_shuffleWord (v : List Bool) :
    (List.finRange v.length).map (fun x => (BraidGroup.toPerm v.length
        (BraidGroup.mk v.length (FreeGroup.mk (shuffleWord v))) x).val) =
      v.findIdxs not ++ v.findIdxs id := by
  rw [← map_swaps_shuffleWord, ← List.map_coe_finRange_eq_range, List.map_map]
  exact List.map_congr_left fun x _ => toPerm_apply _ x

/-- The letters of the braid of two small sequences. -/
theorem indices_shufflePairWord_small :
    indices (shufflePairWord [true, false] [true, false, false] rfl) = [2, 1, 0, 2, 1] ∧
      indices (shufflePairWord [true, true, false] [false, true, true] rfl) = [2, 1, 0] ∧
      indices (shufflePairWord [true] [true] rfl) = [] := by
  decide

/-- The three factors of the braid of two sequences. -/
theorem indices_shufflePairWord (v w : List Bool) (h : v.count true = w.count true) :
    indices (shufflePairWord v w h) =
      (indices (shuffleWord v)).map (w.count false + ·) ++
        indices (shuffleWord
          (.replicate (w.count false) true ++ .replicate (v.count false) false)) ++
          (indices (shuffleWord w)).reverse.map (v.count false + ·) := by
  simp [indices, shufflePairWord, shiftWord, Function.comp_def]

/-- The braids of sequences are positive. -/
theorem eq_true_of_mem (v w : List Bool) (h : v.count true = w.count true) :
    (∀ a ∈ shuffleWord v, a.2 = true) ∧ ∀ a ∈ shufflePairWord v w h, a.2 = true := by
  have h1 : ∀ v, ∀ a ∈ shuffleWord v, a.2 = true := fun v a ha => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    rfl
  have h2 : ∀ {m n k : ℕ} (h : k + m ≤ n) (w : Published3.Braid.Word m), (∀ a ∈ w, a.2 = true) →
      ∀ a ∈ shiftWord k h w, a.2 = true := fun _ _ hw a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact hw b hb
  refine ⟨h1 v, fun a ha => ?_⟩
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · exact h2 _ _ (h1 _) a ha
    · exact h2 _ _ (h1 _) a ha
  · exact h2 _ _ (fun b hb => h1 _ b (List.mem_reverse.mp hb)) a ha

/-- A one at the end of both sequences adds a straight strand. -/
theorem indices_shufflePairWord_append_true (v w : List Bool) (h : v.count true = w.count true)
    (h' : (v ++ [true]).count true = (w ++ [true]).count true) :
    indices (shufflePairWord (v ++ [true]) (w ++ [true]) h') = indices (shufflePairWord v w h) := by
  have hc : ∀ u : List Bool, (u ++ [true]).count false = u.count false := fun u => by simp
  rw [indices_shufflePairWord, indices_shufflePairWord, hc, hc, indices_shuffleWord_append_true,
    indices_shuffleWord_append_true]

/-- The shuffle braid of `n` ones and `m` zeros crosses two cables. -/
theorem indices_shuffleWord_replicate (m n : ℕ) :
    indices (shuffleWord (.replicate n true ++ .replicate m false)) =
      (List.range m).flatMap fun j => run j n := by
  induction m with
  | zero =>
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_zero, List.append_nil] at ih ⊢
      rw [List.replicate_succ', indices_shuffleWord_append_true, ih]
      rfl
  | succ m ih =>
    rw [List.replicate_succ', ← List.append_assoc, indices_shuffleWord_append_false, ih,
      List.range_succ, List.flatMap_append]
    simp [List.count_replicate]

/-- The braid of a word in the generators is the product of the generators. -/
theorem mk_eq_prod {n : ℕ} (w : Published3.Braid.Word n) (hw : ∀ a ∈ w, a.2 = true) :
    BraidGroup.mk n (FreeGroup.mk w) = ((indices w).map (BraidGroup.σNat n)).prod := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h1 : FreeGroup.mk (a :: w) = FreeGroup.mk [a] * FreeGroup.mk w := rfl
    have h2 : FreeGroup.mk [a] = FreeGroup.of a.1 := by
      rw [FreeGroup.of, ← hw a List.mem_cons_self]
    rw [h1, map_mul, h2, BraidGroup.mk_of, ← BraidGroup.σNat_val,
      ih fun b hb => hw b (List.mem_cons_of_mem a hb)]
    rfl

/-- Without ones the braid of two sequences is the crossing of two cables. -/
theorem shufflePairWord_replicate (m n : ℕ)
    (h : (List.replicate m false).count true = (List.replicate n false).count true) :
    (⟨_, BraidGroup.mk _ (FreeGroup.mk
      (shufflePairWord (.replicate m false) (.replicate n false) h))⟩ : Σ n, BraidGroup n) =
        ⟨m + n, blockCrossing m n⟩ := by
  have h0 : ∀ k, indices (shuffleWord (.replicate k false)) = [] := fun k =>
    (indices_shuffleWord_replicate k 0).trans (List.flatMap_eq_nil_iff.mpr fun _ _ => rfl)
  have hN : (List.replicate n false).count false + (List.replicate m false).length = m + n := by
    simp [add_comm]
  rw [mk_eq_prod _ (eq_true_of_mem _ _ h).2, indices_shufflePairWord, h0, h0,
    blockCrossing_eq_blockProd, hN, List.count_replicate_self, List.count_replicate_self,
    indices_shuffleWord_replicate, ArtinFamily.blockProd]
  simp only [List.map_nil, List.nil_append, List.reverse_nil, List.append_nil, List.flatMap_def,
    List.map_flatten, List.prod_flatten, List.map_map, ArtinFamily.descProd_shift_eq_prod]
  rfl

/-- Its closure is the torus link of type `(m, n)`. -/
theorem markovEquiv_shufflePairWord_replicate {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    (h : (List.replicate m false).count true = (List.replicate n false).count true) :
    MarkovEquiv ⟨_, BraidGroup.mk _ (FreeGroup.mk
      (shufflePairWord (.replicate m false) (.replicate n false) h))⟩
        ⟨m, torusBraid m (n : ℤ)⟩ := by
  rw [shufflePairWord_replicate]
  exact markovEquiv_blockCrossing_torusBraid hm n

/-- For `10` and `10` the closure is the Hopf link. -/
theorem markovEquiv_shufflePairWord_hopf :
    MarkovEquiv
      ⟨3, BraidGroup.mk 3 (FreeGroup.mk (shufflePairWord [true, false] [true, false] rfl))⟩
      ⟨2, torusBraid 2 2⟩ := by
  have h1 : BraidGroup.mk 3 (FreeGroup.mk (shufflePairWord [true, false] [true, false] rfl)) =
      BraidGroup.σ (n := 3) 0 * BraidGroup.σ (n := 3) 1 * BraidGroup.σ (n := 3) 0 :=
    (mk_eq_prod _ (eq_true_of_mem _ _ _).2).trans ((mul_assoc _ _ _).symm.trans
      (BraidGroup.σ_braid (n := 3) (i := 0) (j := 1) rfl).symm)
  have h2 : BraidGroup.σ (n := 3) 0 * (BraidGroup.σ (n := 3) 0 * BraidGroup.σ (n := 3) 1) =
      BraidGroup.inclSucc 2 (torusBraid 2 2) * BraidGroup.σ (n := 3) (Fin.last 1) := by
    rw [torusBraid_two, map_zpow, BraidGroup.inclSucc_σ, zpow_two, mul_assoc]
    rfl
  rw [h1]
  refine (MarkovEquiv.of_move (.mul_comm _ _)).trans ?_
  rw [h2]
  exact MarkovEquiv.of_move (.destab _)

end Published3.ShuffleBraidSanity
