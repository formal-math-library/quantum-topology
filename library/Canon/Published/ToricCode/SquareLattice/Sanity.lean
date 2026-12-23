import Canon.Published.ToricCode.Chain.Sanity
import Canon.Published.ToricCode.SquareLattice
import Canon.ToricCode.RandomBond

/-!
# Tests for loops, cuts and dual edges of the square lattice on the torus

* The dual edge of an edge joins the two faces on either side of the edge, so the boundary of the
  dual chain of a chain is the coboundary of the chain. Passing twice to the dual edge moves an edge
  by one step in both directions.
* The straight loops are the chains of closed paths of the lattice; they are cycles. The straight
  cuts are cocycles, and their dual edges form the straight loops of the dual lattice.
* A loop meets the cut of the same number in one edge and the other cut in none. So the loops do not
  bound and the cuts are no coboundaries.
* The loops through the origin are the horizontal and the vertical cycle of the random-bond Ising
  model.
-/

namespace Published.ToricCode

namespace SquareLatticeSanity

open CombinatorialMapB ChainSanity

section DualEdge

/-- Value. On the `3 × 3` torus the edge from `(0, 0)` to `(1, 0)` is crossed by the dual edge from
the face `(0, 2)` to the face `(0, 0)`. -/
theorem dualEdge_three : dualEdge 3 (0, 0, 0) = (0, 2, 1) ∧ dualEdge 3 (0, 0, 1) = (2, 0, 0) := by
  decide

/-- Property. Passing twice to the dual edge moves an edge by one step to the left and down. -/
theorem dualEdge_dualEdge (L : ℕ) (x y : ZMod L) (i : Fin 2) :
    dualEdge L (dualEdge L (x, y, i)) = (x - 1, y - 1, i) := by
  fin_cases i <;> rfl

variable (L : ℕ) [NeZero L]

/-- Property. The ends of the dual edge of an edge are the faces on the two sides of the edge. -/
theorem star_dualEdge (p : ZMod L × ZMod L) (e : ZMod L × ZMod L × Fin 2) :
    (squareTorus L).star p (dualEdge L e) = (squareTorus L).dual.star p e := by
  obtain ⟨x, y, i⟩ := e
  fin_cases i
  · refine (star_edge (squareTorus L) p (x, y - 1, 1)).trans
      (.trans ?_ (dual_star_edge (squareTorus L) p (x, y, 0)).symm)
    change (if (x, y - 1) = p then 1 else 0) + (if (x, y - 1 + 1) = p then 1 else 0) =
      (if (x, y) = p then 1 else 0) + (if (x + 1 - 1, y - 1) = p then 1 else 0)
    rw [sub_add_cancel, add_sub_cancel_right, add_comm]
  · refine (star_edge (squareTorus L) p (x - 1, y, 0)).trans
      (.trans ?_ (dual_star_edge (squareTorus L) p (x, y, 1)).symm)
    change (if (x - 1, y) = p then 1 else 0) + (if (x - 1 + 1, y) = p then 1 else 0) =
      (if (x - 1, y) = p then 1 else 0) + (if (x, y + 1 - 1) = p then 1 else 0)
    rw [sub_add_cancel, add_sub_cancel_right]

omit [NeZero L] in
/-- Value. The dual chain of a single edge is the dual edge. -/
theorem dualChain_single (e : ZMod L × ZMod L × Fin 2) :
    dualChain L (Pi.single e 1) = Pi.single (dualEdge L e) 1 := by
  funext e'
  change Pi.single e 1 ((dualEdge L).symm e') = _
  simp only [Pi.single_apply, Equiv.symm_apply_eq]

/-- Property. The boundary of the dual chain of a chain is the coboundary of the chain. -/
theorem boundary_dualChain (z : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    (squareTorus L).boundary (dualChain L z) = (squareTorus L).dual.boundary z := by
  funext p
  rw [boundary, boundary, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  change ∑ e, (squareTorus L).star p e * z ((dualEdge L).symm e) =
    ∑ e, (squareTorus L).dual.star p e * z e
  rw [← (dualEdge L).sum_comp]
  simp only [star_dualEdge, Equiv.symm_apply_apply]

end DualEdge

section Loops

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
/-- Value. The four kinds of straight loops and cuts written out. -/
theorem straightLoop_apply (c x y : ZMod L) :
    straightLoop 0 c (x, y, 0) = (if y = c then 1 else 0) ∧ straightLoop 0 c (x, y, 1) = 0 ∧
      straightLoop 1 c (x, y, 0) = 0 ∧ straightLoop 1 c (x, y, 1) = if x = c then 1 else 0 := by
  simp [straightLoop]

omit [NeZero L] in
/-- Property. The dual edges of the edges of a cut are the edges of a straight loop of the dual
lattice. -/
theorem dualChain_straightCut (i : Fin 2) (c : ZMod L) :
    dualChain L (straightCut i c) = straightLoop i.rev c := by
  funext ⟨x, y, j⟩
  change straightCut i c ((dualEdge L).symm (x, y, j)) = _
  fin_cases i <;> fin_cases j <;> simp [straightCut, straightLoop, dualEdge]

/-- A straight path of `n` steps to the right or upwards. -/
theorem isPath_straight (n : ℕ) (x y : ZMod L) :
    (squareTorus L).IsPath ((List.range n).map fun k : ℕ => (x + k, y, 0)) (x, y) (x + n, y) ∧
      (squareTorus L).IsPath ((List.range n).map fun k : ℕ => (x, y + k, 1)) (x, y) (x, y + n) := by
  induction n generalizing x y with
  | zero => exact ⟨Prod.ext (by simp) rfl, Prod.ext rfl (by simp)⟩
  | succ n ih =>
    have h (a : ZMod L) (k : ℕ) : a + ((k + 1 : ℕ) : ZMod L) = a + 1 + k := by
      push_cast
      ring
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
      Nat.succ_eq_add_one, h, Nat.cast_zero, add_zero]
    exact ⟨⟨rfl, (ih (x + 1) y).1⟩, ⟨rfl, (ih x (y + 1)).2⟩⟩

/-- The list of the values of an injective function on the residue classes modulo `L` contains
each value once. -/
theorem count_map_range {α : Type*} [DecidableEq α] {f : ZMod L → α} (hf : Function.Injective f)
    (e : α) [Decidable (∃ x, f x = e)] :
    ((List.range L).map fun k : ℕ => f k).count e = if ∃ x, f x = e then 1 else 0 := by
  have hn : ((List.range L).map fun k : ℕ => f k).Nodup := by
    refine (List.nodup_map_iff_inj_on List.nodup_range).2 fun a ha b hb h => ?_
    rw [← ZMod.val_cast_of_lt (List.mem_range.1 ha), ← ZMod.val_cast_of_lt (List.mem_range.1 hb)]
    exact congrArg ZMod.val (hf h)
  split_ifs with h
  · obtain ⟨x, rfl⟩ := h
    exact List.count_eq_one_of_mem hn (List.mem_map.2
      ⟨x.val, List.mem_range.2 x.val_lt, congrArg f (ZMod.natCast_zmod_val x)⟩)
  · refine List.count_eq_zero.2 fun he => h ?_
    obtain ⟨k, -, hk⟩ := List.mem_map.1 he
    exact ⟨k, hk⟩

/-- Example. Each straight loop is the chain of a closed path with `L` steps. -/
theorem exists_isPath_straightLoop (i : Fin 2) (c : ZMod L) :
    ∃ γ v, γ.length = L ∧ (squareTorus L).IsPath γ v v ∧
      (squareTorus L).pathChain γ = straightLoop i c := by
  obtain ⟨h0, -⟩ := isPath_straight L (0 : ZMod L) c
  obtain ⟨-, h1⟩ := isPath_straight L c (0 : ZMod L)
  simp only [zero_add, ZMod.natCast_self] at h0 h1
  fin_cases i
  · refine ⟨_, _, by simp, h0, funext fun ⟨x, y, j⟩ => ?_⟩
    rw [pathChain, List.map_map]
    refine (congrArg (Nat.cast : ℕ → ZMod 2) (count_map_range (f := fun x => (x, c, 0))
      (fun a b h => (Prod.ext_iff.1 h).1) (x, y, j))).trans ?_
    simp [straightLoop, eq_comm, and_comm]
  · refine ⟨_, _, by simp, h1, funext fun ⟨x, y, j⟩ => ?_⟩
    rw [pathChain, List.map_map]
    refine (congrArg (Nat.cast : ℕ → ZMod 2) (count_map_range (f := fun y => (c, y, 1))
      (fun a b h => (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1) (x, y, j))).trans ?_
    simp [straightLoop, eq_comm, and_comm]

/-- Property. The straight loops are cycles. -/
theorem boundary_straightLoop (i : Fin 2) (c : ZMod L) :
    (squareTorus L).boundary (straightLoop i c) = 0 := by
  obtain ⟨γ, v, -, hγ, hc⟩ := exists_isPath_straightLoop i c
  funext w
  rw [← hc, boundary, Matrix.mulVecLin_apply]
  refine (star_dotProduct_pathChain (squareTorus L) w γ v v hγ).trans ?_
  exact CharTwo.add_self_eq_zero _

/-- Property. The straight cuts are cocycles. -/
theorem straightCut_mem_cocycles (i : Fin 2) (c : ZMod L) :
    straightCut i c ∈ cocycles (squareTorus L) := by
  rw [cocycles, LinearMap.mem_ker, ← boundary_dualChain, dualChain_straightCut,
    boundary_straightLoop]

/-- Value. A straight loop meets the cut of the same number in one edge and the other cut in
none. -/
theorem straightLoop_dotProduct_straightCut (i j : Fin 2) (c c' : ZMod L) :
    straightLoop i c ⬝ᵥ straightCut j c' = if i = j then 1 else 0 := by
  rw [dotProduct, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [straightLoop, straightCut]

/-- Non-example. The straight loops do not bound. -/
theorem straightLoop_notMem_boundaries (i : Fin 2) (c : ZMod L) :
    straightLoop i c ∉ (squareTorus L).boundaries := by
  rw [← range_faceBoundary, LinearMap.mem_range]
  rintro ⟨f, hf⟩
  have h := straightLoop_dotProduct_straightCut i i c c
  rw [← hf, faceBoundary_dotProduct, LinearMap.mem_ker.1 (straightCut_mem_cocycles i c),
    dotProduct_zero, if_pos rfl] at h
  exact zero_ne_one h

/-- Non-example. The straight cuts are no coboundaries. -/
theorem coboundary_ne_straightCut (i : Fin 2) (c : ZMod L) (f : ZMod L × ZMod L → ZMod 2) :
    coboundary (squareTorus L) f ≠ straightCut i c := by
  intro hf
  have h := straightLoop_dotProduct_straightCut i i c c
  rw [dotProduct_comm, ← hf, coboundary_dotProduct, boundary_straightLoop, dotProduct_zero,
    if_pos rfl] at h
  exact zero_ne_one h

omit [NeZero L] in
/-- Link. The loops through the origin are the horizontal and the vertical cycle along which the
domain walls of the random-bond Ising model run. -/
theorem straightLoop_eq_cycle :
    straightLoop 0 0 = ToricCode.horizontalCycle L ∧
      straightLoop 1 0 = ToricCode.verticalCycle L := by
  constructor <;> funext ⟨x, y, j⟩ <;>
    simp [straightLoop, ToricCode.horizontalCycle, ToricCode.verticalCycle, and_comm]

end Loops

end SquareLatticeSanity

end Published.ToricCode
