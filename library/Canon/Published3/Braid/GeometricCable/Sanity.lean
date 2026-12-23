/-
Tests for cables of geometric braids.
-/
import Canon.KnotsQuivers.CabledWord
import Canon.Published3.Braid.GeometricCable

/-!
# Tests for cables of geometric braids

* The braid of every word in the generators has room for bands; two strands that come closer side by
  side do not.
* The copies of a strand run side by side at distance one.  The cable of a trivial braid is trivial,
  and the cable with one copy of every strand is the braid itself.
* In the cable of a crossing one band passes in front of the other, and the cable permutes the end
  points as the cabled word `KnotsQuivers.cableWord` does.
-/

namespace Published3.GeometricCableSanity

open GeometricBraid unitInterval

variable {n : ℕ}

/-! ### Room for bands -/

/-- Two points with different integral coordinates are at distance one at least. -/
theorem one_le_abs_of_int {x : ℝ} (h : x ≠ 0) (hx : ∃ m : ℤ, x = m) : 1 ≤ |x| := by
  obtain ⟨m, rfl⟩ := hx
  have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs (by exact_mod_cast h)
  exact_mod_cast h1

theorem hasDisjointBands_refl (n : ℕ) : HasDisjointBands (refl n) := by
  intro t j k hjk _
  exact one_le_abs_of_int (x := ((j : ℕ) : ℝ) - ((k : ℕ) : ℝ))
    (sub_ne_zero.2 fun h => hjk (Fin.ext (by exact_mod_cast h))) ⟨(j : ℤ) - k, by push_cast; rfl⟩

theorem hasDisjointBands_generator (i : Fin (n - 1)) (b : Bool) :
    HasDisjointBands (generator i b) := by
  intro t j k hjk h
  refine one_le_abs_of_int (sub_ne_zero.2 fun h' => hjk ((generator i b).injective t
    (Prod.ext h' h))) ?_
  have hs : ∀ j : ℕ, ∃ m : ℤ, generatorShift i j = m := fun j => by
    unfold generatorShift
    exact ⟨(if j = i then 1 else 0) - if j = i + 1 then 1 else 0, by push_cast; rfl⟩
  obtain ⟨a, ha⟩ := hs j
  obtain ⟨c, hc⟩ := hs k
  change (if b then -1 else 1) * ((t : ℝ) * (1 - t)) * generatorShift i j =
    (if b then -1 else 1) * ((t : ℝ) * (1 - t)) * generatorShift i k at h
  change ∃ m : ℤ, ((j : ℕ) + (t : ℝ) * generatorShift i j) -
    ((k : ℕ) + (t : ℝ) * generatorShift i k) = m
  rcases eq_or_ne (t : ℝ) 0 with h0 | h0
  · exact ⟨(j : ℤ) - k, by rw [h0]; push_cast; ring⟩
  rcases eq_or_ne (t : ℝ) 1 with h1 | h1
  · exact ⟨(j : ℤ) + a - (k + c), by rw [h1, ha, hc]; push_cast; ring⟩
  · have h2 : generatorShift i j = generatorShift i k := by
      refine mul_left_cancel₀ (mul_ne_zero (by split_ifs <;> norm_num) (mul_ne_zero h0 ?_)) h
      exact sub_ne_zero.2 h1.symm
    exact ⟨(j : ℤ) - k, by rw [h2]; push_cast; ring⟩

theorem hasDisjointBands_trans {β γ : GeometricBraid n} (hβ : HasDisjointBands β)
    (hγ : HasDisjointBands γ) : HasDisjointBands (β.trans γ) := by
  intro t j k hjk h
  change ((β.strand j).trans (γ.strand (β.perm j)) t).2 =
    ((β.strand k).trans (γ.strand (β.perm k)) t).2 at h
  change 1 ≤ |((β.strand j).trans (γ.strand (β.perm j)) t).1 -
    ((β.strand k).trans (γ.strand (β.perm k)) t).1|
  rw [Path.trans_apply, Path.trans_apply] at h ⊢
  split_ifs at h ⊢
  · exact hβ _ j k hjk h
  · exact hγ _ _ _ (β.perm.injective.ne hjk) h

/-- The braid of every word in the generators and their inverses has room for bands, so every braid
has a representative with cables. -/
theorem hasDisjointBands_ofWord (w : List (Fin (n - 1) × Bool)) : HasDisjointBands (ofWord w) := by
  induction w with
  | nil => exact hasDisjointBands_refl n
  | cons l w ih => exact hasDisjointBands_trans (hasDisjointBands_generator l.1 l.2) ih

/-- Two strands without a crossing; the right one comes to the distance `1 / 2` of the left one and
goes back. -/
def approach : GeometricBraid 2 where
  perm := Equiv.refl _
  strand j :=
    { toFun := fun t => ((j : ℝ) * (1 - 2 * (t * (1 - t))), 0)
      continuous_toFun := by fun_prop
      source' := by simp [basePoint]
      target' := by simp [basePoint] }
  injective t j k h := by
    have h1 : (j : ℝ) * (1 - 2 * (t * (1 - t))) = k * (1 - 2 * (t * (1 - t))) :=
      congrArg Prod.fst h
    have h2 : (1 - 2 * ((t : ℝ) * (1 - t))) ≠ 0 := by nlinarith [sq_nonneg (2 * (t : ℝ) - 1)]
    exact Fin.ext (by exact_mod_cast mul_right_cancel₀ h2 h1)

/-- Strands that come closer to each other than at the ends, side by side, have no room for bands.
-/
theorem not_hasDisjointBands_approach : ¬ HasDisjointBands approach := by
  intro h
  have h1 : 1 ≤ |((0 : Fin 2) : ℝ) * (1 - 2 * ((1 / 2 : ℝ) * (1 - 1 / 2))) -
      ((1 : Fin 2) : ℝ) * (1 - 2 * ((1 / 2 : ℝ) * (1 - 1 / 2)))| :=
    h ⟨1 / 2, by norm_num, by norm_num⟩ 0 1 (by decide) rfl
  norm_num at h1

/-! ### Cables -/

/-- The copy `r` of the strand `j`. -/
theorem strand_copy (β : GeometricBraid n) (h : HasDisjointBands β) (q : ℕ) (j : Fin n) (r : Fin q)
    (t : I) : (cableBraid β h q).strand (finProdFinEquiv (j, r)) t =
      (q * (β.strand j t).1 + r, q * (β.strand j t).2) :=
  congrArg (fun x : Fin n × Fin q =>
    ((q * (β.strand x.1 t).1 + x.2, q * (β.strand x.1 t).2) : ℝ × ℝ))
    (finProdFinEquiv.symm_apply_apply (j, r))

/-- Neighbouring copies of a strand run side by side at distance one. -/
theorem strand_sub_strand (β : GeometricBraid n) (h : HasDisjointBands β) (q : ℕ) (j : Fin n)
    {r s : Fin q} (hrs : (s : ℕ) = r + 1) (t : I) :
    (cableBraid β h q).strand (finProdFinEquiv (j, s)) t -
      (cableBraid β h q).strand (finProdFinEquiv (j, r)) t = (1, 0) := by
  rw [strand_copy, strand_copy, hrs]
  ext <;> simp

/-- The cable of a trivial braid is a trivial braid. -/
theorem cableBraid_refl (q : ℕ) (x : Fin (n * q)) (t : I) :
    (cableBraid (refl n) (hasDisjointBands_refl n) q).strand x t = basePoint x :=
  ((cableBraid (refl n) (hasDisjointBands_refl n) q).strand x).source

/-- The cable with one copy of every strand is the braid itself. -/
theorem cableBraid_one (β : GeometricBraid n) (h : HasDisjointBands β) (j : Fin n) (t : I) :
    (cableBraid β h 1).strand (finProdFinEquiv (j, 0)) t = β.strand j t := by
  rw [strand_copy]
  ext <;> simp

/-- In the cable of a crossing the whole band of the strand in front passes in front of the other
band. -/
theorem cableBraid_generator (q : ℕ) (r s : Fin q) {t : I} (h0 : (0 : ℝ) < t) (h1 : (t : ℝ) < 1) :
    ((cableBraid (generator (n := 2) 0 true) (hasDisjointBands_generator 0 true) q).strand
        (finProdFinEquiv (0, r)) t).2 < 0 ∧
      0 < ((cableBraid (generator (n := 2) 0 true) (hasDisjointBands_generator 0 true) q).strand
        (finProdFinEquiv (1, s)) t).2 := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (Fin.pos r)
  have ht : 0 < (t : ℝ) * (1 - t) := mul_pos h0 (sub_pos.2 h1)
  rw [strand_copy, strand_copy]
  constructor
  · change (q : ℝ) * ((if true then -1 else 1) * ((t : ℝ) * (1 - t)) * generatorShift 0 0) < 0
    simp only [generatorShift, if_true]
    norm_num
    positivity
  · change 0 < (q : ℝ) * ((if true then -1 else 1) * ((t : ℝ) * (1 - t)) * generatorShift 0 1)
    simp only [generatorShift, if_true]
    norm_num
    positivity

/-- The two-cable of a braid has the permutation of the braid of the cabled word. -/
theorem perm_cableBraid_ofWord :
    (cableBraid (ofWord ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool)))
        (hasDisjointBands_ofWord _) 2).perm =
      (ofWord (KnotsQuivers.cableWord 2
        ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool)))).perm := by
  decide +kernel

end Published3.GeometricCableSanity
