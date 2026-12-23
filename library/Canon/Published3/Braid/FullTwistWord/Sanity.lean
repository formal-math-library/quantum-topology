import Canon.Lemmas.Braid.PositiveSubmonoid
import Canon.Published3.Braid.FullTwistWord
import Canon.Published3.Braid.HalfTwistWord.Sanity
import Canon.Published3.Braid.JucysMurphy.Sanity
import Canon.Published3.Braid.PrefixTwist
import Canon.Published3.Braid.ShiftWord

/-!
# Tests for the word of the full twist

The words are written out for few strands. They represent the Young–Jucys–Murphy braids and the
square of the Garside element, and the word of the full twist has two letters for each pair of
strands, so that it is as long as two half twists.
-/

namespace Published3.FullTwistWordSanity

open _root_.Braid _root_.Braid.BraidGroup

/-- The last of four strands crosses the three others and comes back. -/
theorem jucysMurphyWord_three : jucysMurphyWord (3 : Fin 4) =
    [(2, true), (1, true), (0, true), (0, true), (1, true), (2, true)] := by
  decide

/-- The second of four strands runs around the first one. -/
theorem jucysMurphyWord_one : jucysMurphyWord (1 : Fin 4) = [(0, true), (0, true)] := by
  decide

/-- On three strands the word is `σ 0 σ 0 σ 1 σ 0 σ 0 σ 1`. -/
theorem three : fullTwistWord 3 =
    [(0, true), (0, true), (1, true), (0, true), (0, true), (1, true)] := by
  decide

/-- With at most one strand the word is empty. -/
theorem zero_one : fullTwistWord 0 = [] ∧ fullTwistWord 1 = [] := by
  decide

variable {n : ℕ}

/-- The word of the strand `k` represents its Young–Jucys–Murphy braid. -/
theorem mk_jucysMurphyWord (k : Fin n) :
    BraidGroup.mk n (FreeGroup.mk (jucysMurphyWord k)) = Braid.jucysMurphy k := by
  have h (m : ℕ) (hm : m ≤ n - 1) :
      ((List.ofFn fun i : Fin m => (⟨i, by omega⟩ : Fin (n - 1))).map σ).prod =
        Garside.ascRun (σNat n) 0 m ∧
      ((List.ofFn fun i : Fin m => (⟨i, by omega⟩ : Fin (n - 1))).reverse.map σ).prod =
        Garside.descRun (σNat n) 0 m := by
    induction m with
    | zero => exact ⟨rfl, rfl⟩
    | succ m ih =>
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.map_append,
        List.map_append, List.prod_append, List.prod_append, Garside.ascRun_succ,
        Garside.descRun_succ, zero_add, σNat_of_lt (by omega)]
      have := ih (by omega)
      exact ⟨congrArg₂ _ this.1 (by simp), congrArg₂ _ (by simp) this.2⟩
  rw [jucysMurphyWord, positiveBraidWord, mk_map_true_eq_prod, List.map_append, List.prod_append,
    (h k (by omega)).1, (h k (by omega)).2]
  rfl

/-- The word represents the full twist, the square of the Garside element. -/
theorem mk_fullTwistWord (n : ℕ) :
    BraidGroup.mk n (FreeGroup.mk (fullTwistWord n)) = garside n ^ 2 := by
  have h (l : List (Fin n)) : BraidGroup.mk n (FreeGroup.mk (l.flatMap jucysMurphyWord)) =
      (l.map Braid.jucysMurphy).prod := by
    induction l with
    | nil => exact map_one _
    | cons k l ih =>
      rw [List.flatMap_cons, ← FreeGroup.mul_mk, map_mul, ih, mk_jucysMurphyWord, List.map_cons,
        List.prod_cons]
  rw [fullTwistWord, h, BraidSanity.garside_sq_eq_prod, List.ofFn_eq_map]

/-- The full twist is two half twists, one after the other. -/
theorem mk_halfTwistWord_append (n : ℕ) :
    BraidGroup.mk n (FreeGroup.mk (halfTwistWord n ++ halfTwistWord n)) =
      BraidGroup.mk n (FreeGroup.mk (fullTwistWord n)) := by
  rw [← FreeGroup.mul_mk, map_mul, HalfTwistWordSanity.mk_halfTwistWord, mk_fullTwistWord, sq]

/-- The word of the strand `k` has two letters for each strand before it. -/
theorem length_jucysMurphyWord (k : Fin n) : (jucysMurphyWord k).length = 2 * k := by
  simp [jucysMurphyWord, positiveBraidWord, two_mul]

/-- The word has two letters for each pair of strands. -/
theorem length_fullTwistWord (n : ℕ) : (fullTwistWord n).length = n * (n - 1) := by
  have h : (fullTwistWord n).length = ∑ k : Fin n, 2 * k.val := by
    simp [fullTwistWord, List.length_flatMap, length_jucysMurphyWord, ← List.ofFn_eq_map,
      List.sum_ofFn]
  rw [h, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range fun i => i, mul_comm,
    Finset.sum_range_id_mul_two]

/-- The first strands run around each other in the same way when more strands are added behind
them. -/
theorem shiftWord_jucysMurphyWord {m : ℕ} (h : m ≤ n) (k : Fin m) :
    shiftWord 0 (by omega) (jucysMurphyWord k) = jucysMurphyWord (k.castLE h) := by
  simp [shiftWord, jucysMurphyWord, positiveBraidWord, Function.comp_def]

/-- Read on more strands, the word represents the full twist of the first strands. -/
theorem mk_shiftWord_fullTwistWord {m : ℕ} (h : m ≤ n) :
    BraidGroup.mk n (FreeGroup.mk (shiftWord 0 (by omega) (fullTwistWord m))) =
      Braid.prefixTwist n m := by
  have h1 (l : List (Fin m)) :
      BraidGroup.mk n (FreeGroup.mk (shiftWord 0 (by omega) (l.flatMap jucysMurphyWord))) =
        ((l.map (Fin.castLE h)).map Braid.jucysMurphy).prod := by
    induction l with
    | nil => exact map_one _
    | cons k l ih =>
      rw [List.flatMap_cons, shiftWord, List.map_append, ← FreeGroup.mul_mk, map_mul, List.map_cons,
        List.map_cons, List.prod_cons]
      exact congrArg₂ (· * ·) ((congrArg (fun w => BraidGroup.mk n (FreeGroup.mk w))
        (shiftWord_jucysMurphyWord h k)).trans (mk_jucysMurphyWord _)) ih
  rw [fullTwistWord, h1, Braid.prefixTwist]
  congr 2
  refine List.ext_getElem (by simp [h]) fun i _ _ => ?_
  simp

end Published3.FullTwistWordSanity
