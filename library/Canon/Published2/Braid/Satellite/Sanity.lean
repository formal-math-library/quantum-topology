/-
Tests for the braid word of a satellite.
-/
import Canon.Braid.BlockCrossing
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Links3.Braid.SatelliteWord
import Canon.Published2.Braid.Satellite
import Canon.Published3.Braid.Shift

/-!
# Tests for the braid word of a satellite

* the words of a cable of the trefoil, of a pattern at the second of three strands and of a
  decorated Hopf link, letter by letter;
* the satellite of the round unknot is the pattern, and the core as pattern gives the companion;
* the braid is the product of the patterns, each in its bundle, and of the cable, and depends only
  on the braids of the patterns and of the companion;
* the closure does not change if a pattern is inserted at the next place of its strand, or if it is
  replaced by a conjugate one;
* the satellite is a knot exactly if the pattern and the companion are; a cable of the trefoil that
  is a knot, and a parallel of the trefoil that is not;
* the writhe is the sum of those of the patterns and `m²` times that of the companion;
* the double of the unknot drawn with one positive curl is the Hopf link, as the framing is that of
  the plane.
-/

namespace Published2.Braid.SatelliteSanity

open Finset Function _root_.Braid

variable {n m : ℕ}

/-- The letters of a word, with the places as natural numbers. -/
def letters {k : ℕ} (w : List (Fin k × Bool)) : List (ℕ × Bool) :=
  w.map fun x => (x.1.val, x.2)

/-- The right-handed trefoil as a closed braid on two strands. -/
def trefoil : List (Fin (2 - 1) × Bool) := [(0, true), (0, true), (0, true)]

/-- A cable of the trefoil: first the crossing of the pattern, between the first two strands, then
three crossings of two bands of two strands. -/
theorem letters_trefoil :
    letters (satelliteWord (fun _ => 2) ![[(0, false)], []] trefoil) =
      [(0, false), (1, true), (0, true), (2, true), (1, true), (1, true), (0, true), (2, true),
        (1, true), (1, true), (0, true), (2, true), (1, true)] := by
  decide

/-- A pattern on three strands, inserted at the second place of a braid on three strands. -/
theorem letters_three :
    letters (satelliteWord (fun _ => 3) ![[], [(0, true), (1, false)], []]
      [(0, true), (1, false)]) =
      [(3, true), (4, false), (2, true), (1, true), (0, true), (3, true), (2, true), (1, true),
        (4, true), (3, true), (2, true), (5, false), (6, false), (7, false), (4, false),
        (5, false), (6, false), (3, false), (4, false), (5, false)] := by
  decide

/-- The Hopf link with one strand along the first component and two strands, joined to one curve by
the pattern, along the second one. -/
theorem letters_hopf :
    letters (satelliteWord ![1, 2] (fun | 0 => [] | 1 => [((0 : Fin 1), true)])
      [((0 : Fin (2 - 1)), true), (0, true)]) =
        [(1, true), (0, true), (1, true), (1, true), (0, true)] := by
  decide

/-- The satellite of the round unknot, the closure of one straight strand, is the pattern. -/
theorem satellite_round_unknot (p : List (Fin (m - 1) × Bool)) :
    letters (satelliteWord (fun _ : Fin 1 => m) (fun _ => p) []) = letters p := by
  simp [letters, satelliteWord, sideBySide, KnotsQuivers.labelledCableWord, List.finRange_succ]

/-- With the core of the solid torus as pattern the satellite is the companion. -/
theorem satellite_core (w : List (Fin (n - 1) × Bool)) :
    letters (satelliteWord (fun _ => 1) (fun _ => []) w) = letters w := by
  have h : ∀ w, satelliteWord (fun _ : Fin n => 1) (fun _ => []) w =
      KnotsQuivers.labelledCableWord (fun _ => 1) w := by
    simp [satelliteWord, sideBySide]
  induction w with
  | nil => rw [h]; rfl
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    rw [h] at ih ⊢
    rw [KnotsQuivers.labelledCableWord, letters, List.map_append, List.map_map]
    refine (congrArg₂ (· ++ ·) ?_ ih : _ = [(i.val, b)] ++ letters w)
    cases b <;> simp [KnotsQuivers.labelledLetter, List.finRange_succ]

/-- The braid: the patterns are performed on consecutive bundles of strands, before the cable. -/
theorem mk_satellite (c : Fin n → ℕ) (u : ∀ i, List (Fin (c i - 1) × Bool))
    (w : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk _ (FreeGroup.mk (satelliteWord c u w)) =
      ((List.finRange n).map fun i =>
        Published3.Braid.shift (∑ j ∈ Iio i, c j) (sum_Iio_add_le_sum c i)
          (BraidGroup.mk (c i) (FreeGroup.mk (u i)))).prod *
          BraidGroup.mk _ (FreeGroup.mk (KnotsQuivers.labelledCableWord c w)) := by
  rw [satelliteWord, ← FreeGroup.mul_mk, map_mul, mk_sideBySide, onBundles_eq_prod]
  rfl

/-- The braid of the satellite depends only on the braids of the patterns and of the companion. -/
theorem satellite_respects_braids {c : Fin n → ℕ} {u u' : ∀ i, List (Fin (c i - 1) × Bool)}
    {w w' : List (Fin (n - 1) × Bool)}
    (hu : ∀ i, BraidGroup.mk (c i) (FreeGroup.mk (u i)) =
      BraidGroup.mk (c i) (FreeGroup.mk (u' i)))
    (hw : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    BraidGroup.mk _ (FreeGroup.mk (satelliteWord c u w)) =
      BraidGroup.mk _ (FreeGroup.mk (satelliteWord c u' w')) := by
  rw [mk_satelliteWord, mk_satelliteWord, funext hu, cableBraid_eq_of_mk_eq c rfl hw]

/-- A pattern may be inserted at the next place of its strand, in front of the pattern there: the
braid of the satellite changes by a conjugation, so its closure does not change. -/
theorem isConj_move (u : Fin n → List (Fin (m - 1) × Bool)) (w : List (Fin (n - 1) × Bool))
    (k : Fin n) (p : List (Fin (m - 1) × Bool)) :
    IsConj (BraidGroup.mk _ (FreeGroup.mk (satelliteWord (fun _ => m) (update u k (u k ++ p)) w)))
      (BraidGroup.mk _ (FreeGroup.mk (satelliteWord (fun _ => m)
        (update u (strandPerm w k) (p ++ u (strandPerm w k))) w))) :=
  isConj_satelliteWord_move u w k p

/-- Conjugate patterns, which have the same closure in the solid torus, give conjugate braids,
which have the same closure. -/
theorem isConj_satellite {p p' : List (Fin (m - 1) × Bool)}
    (h : IsConj (BraidGroup.mk m (FreeGroup.mk p)) (BraidGroup.mk m (FreeGroup.mk p')))
    (k : Fin n) (w : List (Fin (n - 1) × Bool)) :
    IsConj
      (BraidGroup.mk _ (FreeGroup.mk (satelliteWord (fun _ => m) (update (fun _ => []) k p) w)))
      (BraidGroup.mk _ (FreeGroup.mk
        (satelliteWord (fun _ => m) (update (fun _ => []) k p') w))) :=
  isConj_satelliteWord h k w

/-- The closure of a braid word is a knot when its permutation has one cycle.  A satellite is a knot
exactly when the pattern and the companion are knots. -/
theorem isKnot_satellite_iff (hm : 0 < m) (p : List (Fin (m - 1) × Bool)) (k : Fin n)
    (w : List (Fin (n - 1) × Bool)) :
    (∀ i j, (strandPerm (satelliteWord (fun _ => m) (update (fun _ => []) k p) w)).SameCycle i j) ↔
      (∀ a b, (strandPerm p).SameCycle a b) ∧ ∀ i j, (strandPerm w).SameCycle i j :=
  sameCycle_satelliteWord_iff p k hm w

/-- The cable of the trefoil with one crossing in the pattern is a knot. -/
theorem isKnot_cable_trefoil (i j : Fin (∑ _ : Fin 2, 2)) :
    (strandPerm (satelliteWord (fun _ => 2) (update (fun _ => []) 0 [(0, false)])
      trefoil)).SameCycle i j := by
  revert i j
  rw [isKnot_satellite_iff (by norm_num)]
  decide

/-- The double of the trefoil, with the trivial pattern on two strands, is not a knot. -/
theorem not_isKnot_double_trefoil : ¬ ∀ i j, (strandPerm (satelliteWord (fun _ => 2)
    (update (fun _ => []) 0 []) trefoil)).SameCycle i j := by
  rw [isKnot_satellite_iff (by norm_num)]
  decide

/-- The writhe: the sum of those of the patterns and `m²` times that of the companion. -/
theorem exponentSum_satellite (u : Fin n → List (Fin (m - 1) × Bool))
    (w : List (Fin (n - 1) × Bool)) :
    (BraidGroup.exponentSum _
        (BraidGroup.mk _ (FreeGroup.mk (satelliteWord (fun _ => m) u w)))).toAdd =
      ∑ i, (BraidGroup.exponentSum m (BraidGroup.mk m (FreeGroup.mk (u i)))).toAdd +
        m ^ 2 * (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w))).toAdd := by
  rw [satelliteWord, ← FreeGroup.mul_mk, map_mul, BraidGroup.toAdd_exponentSum_mul]
  congr 1
  · simp only [BraidGroup.toAdd_exponentSum_mk, sum_sub_distrib, sideBySide, List.countP_flatMap,
      List.countP_map, comp_def]
    rw [← List.ofFn_eq_map, List.sum_ofFn, ← List.ofFn_eq_map, List.sum_ofFn]
    push_cast
    rfl
  · induction w with
    | nil => simp [KnotsQuivers.labelledCableWord, ← FreeGroup.one_eq_mk]
    | cons x w ih =>
      obtain ⟨i, b⟩ := x
      simp only [BraidGroup.toAdd_exponentSum_mk] at ih ⊢
      let v := KnotsQuivers.labelledLetter (fun _ : Fin n => m) i
      have h1 : v.countP (fun x => x.2) = m ^ 2 := by
        simp [v, KnotsQuivers.labelledLetter, List.countP_flatMap, comp_def, sq]
      have h2 : v.countP (fun x => !x.2) = 0 := by
        simp [v, KnotsQuivers.labelledLetter, List.countP_flatMap, comp_def]
      have h3 : v.length = m ^ 2 := by
        simp [v, KnotsQuivers.labelledLetter, List.length_flatMap, sq]
      rw [KnotsQuivers.labelledCableWord, List.countP_append, List.countP_append, List.countP_map,
        List.countP_map]
      change ((_ + (KnotsQuivers.labelledCableWord (fun _ : Fin n => m) w).countP _ : ℕ) : ℤ) -
        ((_ + (KnotsQuivers.labelledCableWord (fun _ : Fin n => m) w).countP _ : ℕ) : ℤ) = _
      push_cast
      rw [add_sub_add_comm]
      refine (congrArg _ ih).trans ?_
      cases b
      · simp [h3, comp_def, v]
        ring
      · simp [h1, h2, v]
        ring

/-- The closure of one crossing on two strands is the unknot with a positive curl. Its double, with
the framing of the plane, is the Hopf link, the closure of `σ₀²`. -/
theorem double_curl_markovEquiv :
    MarkovEquiv ⟨_, BraidGroup.mk _ (FreeGroup.mk
        (satelliteWord (fun _ => 2) (fun _ => []) [((0 : Fin (2 - 1)), true)]))⟩
      ⟨2, BraidGroup.σ (n := 2) 0 ^ 2⟩ := by
  have hb : BraidGroup.mk 4 (FreeGroup.mk [(1, true), (0, true), (2, true), (1, true)]) =
      blockCrossing 2 2 := by
    change BraidGroup.σ (n := 4) 1 * (BraidGroup.σ 0 * (BraidGroup.σ 2 * BraidGroup.σ 1)) = _
    simp [blockCrossing, List.finRange_succ, mul_assoc]
  have hl : satelliteWord (fun _ => 2) (fun _ => []) [((0 : Fin (2 - 1)), true)] =
      ([(1, true), (0, true), (2, true), (1, true)] : List (Fin (4 - 1) × Bool)) :=
    List.map_injective_iff.2 (Fin.val_injective.prodMap injective_id) (by decide)
  have h := markovEquiv_blockCrossing_torusBraid (m := 2) (by norm_num) 2
  rw [torusBraid_two, ← hb] at h
  rw [hl]
  exact_mod_cast h

end Published2.Braid.SatelliteSanity
