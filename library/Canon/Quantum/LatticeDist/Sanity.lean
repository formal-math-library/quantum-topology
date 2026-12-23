import Canon.Quantum.LatticeDist
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Tests for the `ℓ∞` distances on finite lattices
-/

namespace Quantum.LatticeDistTest

variable {D L : ℕ}

/-- On a cycle of length `5` the sites `0` and `4` are neighbours. -/
theorem torusDist_wrap : torusDist (D := 1) (L := 5) ![0] ![4] = 1 := by decide

/-- On a cycle of length `5` the sites `0` and `2` are at distance `2`. -/
theorem torusDist_two : torusDist (D := 1) (L := 5) ![0] ![2] = 2 := by decide

/-- On a cycle of length `6` the antipodal sites are at distance `3`. -/
theorem torusDist_antipode : torusDist (D := 1) (L := 6) ![0] ![3] = 3 := by decide

/-- On the `7 × 7` torus the largest coordinate distance counts, not their sum and not the
first one. -/
theorem torusDist_max :
    torusDist (D := 2) (L := 7) ![1, 1] ![6, 4] = 3 ∧
      torusDist (D := 2) (L := 7) ![4, 1] ![1, 6] = 3 := by decide

/-- A site is at distance `0` from itself. -/
theorem torusDist_self (a : Fin D → ZMod L) : torusDist a a = 0 := by
  simp [torusDist]

/-- The cyclic distance is symmetric. -/
theorem torusDist_comm (a b : Fin D → ZMod L) : torusDist a b = torusDist b a := by
  unfold torusDist
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [← neg_sub (b i) (a i), ZMod.natAbs_valMinAbs_neg]

/-- The cyclic distance satisfies the triangle inequality. -/
theorem torusDist_triangle (a b c : Fin D → ZMod L) :
    torusDist a c ≤ torusDist a b + torusDist b c := by
  refine Finset.sup_le fun i _ => ?_
  calc (a i - c i).valMinAbs.natAbs = ((a i - b i) + (b i - c i)).valMinAbs.natAbs := by
        rw [sub_add_sub_cancel]
    _ ≤ ((a i - b i).valMinAbs + (b i - c i).valMinAbs).natAbs :=
        ZMod.natAbs_valMinAbs_add_le _ _
    _ ≤ (a i - b i).valMinAbs.natAbs + (b i - c i).valMinAbs.natAbs := Int.natAbs_add_le _ _
    _ ≤ torusDist a b + torusDist b c :=
        Nat.add_le_add (Finset.le_sup (f := fun j => (a j - b j).valMinAbs.natAbs)
          (Finset.mem_univ i))
          (Finset.le_sup (f := fun j => (b j - c j).valMinAbs.natAbs) (Finset.mem_univ i))

/-- Only equal sites are at cyclic distance `0`. -/
theorem torusDist_eq_zero (a b : Fin D → ZMod L) : torusDist a b = 0 ↔ a = b := by
  simp [torusDist, sub_eq_zero, funext_iff]

/-- On the grid the sites `0` and `4` of a line of five sites are at distance `4`: the boundary is
open. -/
theorem gridDist_open : gridDist (D := 1) (L := 5) ![0] ![4] = 4 := by decide

/-- On the `7 × 7` grid the largest coordinate distance counts, not their sum. -/
theorem gridDist_max :
    gridDist (D := 2) (L := 7) ![1, 1] ![6, 4] = 5 ∧
      gridDist (D := 2) (L := 7) ![4, 1] ![1, 6] = 5 := by decide

/-- A site of the grid is at distance `0` from itself. -/
theorem gridDist_self (a : Fin D → Fin L) : gridDist a a = 0 := by
  simp [gridDist]

/-- The grid distance is symmetric. -/
theorem gridDist_comm (a b : Fin D → Fin L) : gridDist a b = gridDist b a := by
  unfold gridDist
  exact Finset.sup_congr rfl fun i _ => Nat.dist_comm _ _

/-- The grid distance is at most `r` exactly when every coordinate differs by at most `r`. -/
theorem gridDist_le_iff (a b : Fin D → Fin L) (r : ℕ) :
    gridDist a b ≤ r ↔ ∀ i, (a i : ℕ) ≤ b i + r ∧ (b i : ℕ) ≤ a i + r := by
  simp only [gridDist, Finset.sup_le_iff, Finset.mem_univ, true_implies, Nat.dist]
  exact forall_congr' fun i => by omega


/-- A sharp triangle of the cyclic distance: on a cycle of length `7` going `2` steps and then `2`
steps more ends `3` steps away, the shorter way round. -/
theorem torusDist_seven :
    torusDist (D := 1) (L := 7) ![0] ![2] = 2 ∧ torusDist (D := 1) (L := 7) ![2] ![4] = 2 ∧
      torusDist (D := 1) (L := 7) ![0] ![4] = 3 := by decide

/-- The grid distance is the supremum metric of Mathlib on tuples of real numbers. -/
theorem gridDist_eq_dist (a b : Fin D → Fin L) :
    (gridDist a b : ℝ) = dist (fun i => ((a i : ℕ) : ℝ)) (fun i => ((b i : ℕ) : ℝ)) := by
  have hd : ∀ m n : ℕ, ((Nat.dist m n : ℕ) : ℝ) = dist (m : ℝ) n := fun m n => by
    rw [Real.dist_eq]
    rcases le_total m n with h | h
    · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (by simpa using h)]; ring
    · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_of_nonneg (by simpa using h)]
  apply le_antisymm
  · rcases (Finset.univ : Finset (Fin D)).eq_empty_or_nonempty with h | h
    · simp [gridDist, h]
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup _ h (fun i => Nat.dist (a i) (b i))
      rw [gridDist, hi, hd]
      exact dist_le_pi_dist (fun i => ((a i : ℕ) : ℝ)) (fun i => ((b i : ℕ) : ℝ)) i
  · refine (dist_pi_le_iff (Nat.cast_nonneg _)).2 fun i => ?_
    rw [← hd]
    exact_mod_cast Finset.le_sup (f := fun i => Nat.dist (a i) (b i)) (Finset.mem_univ i)

/-- For `L = 0` the cyclic distance is the supremum metric of the lattice of integer tuples. -/
theorem torusDist_zero (a b : Fin D → ℤ) (r : ℕ) :
    torusDist (L := 0) a b ≤ r ↔ ∀ i, |a i - b i| ≤ r := by
  simp only [torusDist, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  refine forall_congr' fun i => ?_
  show (a i - b i).natAbs ≤ r ↔ _
  rw [abs_le]
  omega

/-- The cyclic distance is at most `r` exactly when some vector of integers of absolute value at
most `r` leads from one site to the other. -/
theorem torusDist_le_iff (a b : Fin D → ZMod L) (r : ℕ) :
    torusDist a b ≤ r ↔ ∃ n : Fin D → ℤ, (∀ i, |n i| ≤ r) ∧ ∀ i, a i = b i + n i := by
  simp only [torusDist, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  refine ⟨fun h => ⟨fun i => (a i - b i).valMinAbs, fun i => ?_, fun i => ?_⟩,
    fun ⟨n, hn, hab⟩ i => ?_⟩
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast h i
  · rw [ZMod.coe_valMinAbs, add_sub_cancel]
  · have hi : (((a i - b i).valMinAbs : ℤ) : ZMod L) = n i := by
      rw [ZMod.coe_valMinAbs, hab i, add_sub_cancel_left]
    have hr : (n i).natAbs ≤ r := by
      have := hn i
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this
    refine le_trans ?_ hr
    rcases L.eq_zero_or_pos with rfl | hL
    · exact (congrArg Int.natAbs hi).le
    · have : NeZero L := ⟨hL.ne'⟩
      exact ZMod.natAbs_min_of_le_div_two L _ _ hi (ZMod.natAbs_valMinAbs_le _)

end Quantum.LatticeDistTest
