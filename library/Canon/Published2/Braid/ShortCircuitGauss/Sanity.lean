/-
Tests for the Gauss diagram of the short-circuit closure of a braid word.
-/
import Canon.GaussDiagram.RibbonGraph
import Canon.GaussDiagram.StateNumbers.Sanity
import Canon.Lemmas.RibbonGraph.ConnectedGenus
import Canon.Published2.Braid.ShortCircuitGauss
import Canon.Published2.Braid.Widen

/-!
# Tests for the Gauss diagram of the short-circuit closure

Straight strands on the right do not change the diagram.  The product of two clasps of three strands
has a planar diagram with the Jones polynomial of the left trefoil.
-/

namespace Published2.Braid.ShortCircuitGaussSanity

open _root_.Braid

/-! ### Straight strands on the right -/

section Widen

variable {k m : ℕ} (h : k ≤ m)

/-- A word on more strands permutes the first strands in the same way. -/
theorem strandPerm_widen (w : List (Fin (k - 1) × Bool)) (i : Fin k) :
    strandPerm (widen h w) (Fin.castLE h i) = Fin.castLE h (strandPerm w i) := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    have ha : BraidGroup.adjSwap m (Fin.castLE (Nat.sub_le_sub_right h 1) a.1) (Fin.castLE h i) =
        Fin.castLE h (BraidGroup.adjSwap k a.1 i) := by
      simp only [BraidGroup.adjSwap, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castLE]
      split_ifs <;> rfl
    show strandPerm (widen h w) (BraidGroup.adjSwap m _ (Fin.castLE h i)) = _
    rw [ha, ih]
    rfl

/-- The letters of a word on more strands. -/
theorem get_widen (w : List (Fin (k - 1) × Bool)) (hl : (widen h w).length = w.length)
    (j : Fin (widen h w).length) : (widen h w).get j =
      (Fin.castLE (Nat.sub_le_sub_right h 1) (w.get (j.cast hl)).1, (w.get (j.cast hl)).2) := by
  have hj : j.val < (w.map fun a => (Fin.castLE (Nat.sub_le_sub_right h 1) a.1, a.2)).length := j.2
  exact List.getElem_map (h := hj) _

/-- The strands at a crossing of a word on more strands. -/
theorem crossingStrand_widen (w : List (Fin (k - 1) × Bool)) (hl : (widen h w).length = w.length)
    (e : Fin (widen h w).length × Bool) :
    crossingStrand (widen h w) e = Fin.castLE h (crossingStrand w (Fin.cast hl e.1, e.2)) := by
  rw [crossingStrand, Equiv.symm_apply_eq]
  have h1 : (widen h w).take e.1 = widen h (w.take e.1) := by simp [widen, List.map_take]
  rw [h1, strandPerm_widen, crossingStrand]
  simp only [Fin.val_cast, Equiv.apply_symm_apply]
  ext
  rw [Fin.val_castLE, apply_ite Fin.val, apply_ite Fin.val]
  simp only [get_widen h w hl, Fin.val_castLE]

/-- The crossings along a strand of a word on more strands. -/
theorem passages_widen (w : List (Fin (k - 1) × Bool)) (hl : (widen h w).length = w.length)
    (i : Fin k) :
    (passages (widen h w) (Fin.castLE h i)).map (Prod.map (Fin.cast hl) id) = passages w i := by
  have h1 : ((List.finRange (widen h w).length).product [false, true]).map
      (Prod.map (Fin.cast hl) id) = (List.finRange w.length).product [false, true] := by
    have h2 : ∀ {a b : ℕ} (hab : a = b), ((List.finRange a).product [false, true]).map
        (Prod.map (Fin.cast hab) id) = (List.finRange b).product [false, true] := by
      rintro a _ rfl
      simp
    exact h2 hl
  rw [passages, passages, ← h1, List.filter_map]
  congr 2
  funext e
  simp [crossingStrand_widen h w hl, Prod.map]

/-- The new strands have no crossings. -/
theorem passages_widen_eq_nil (w : List (Fin (k - 1) × Bool)) {i : Fin m} (hi : k ≤ i.val) :
    passages (widen h w) i = [] := by
  refine List.filter_eq_nil_iff.2 fun e _ he => ?_
  have hl : (widen h w).length = w.length := by simp [widen]
  have := congrArg Fin.val ((crossingStrand_widen h w hl e).symm.trans (of_decide_eq_true he))
  rw [Fin.val_castLE] at this
  omega

end Widen

/-- Property. Two more straight strands on the right do not change the Gauss diagram. -/
theorem shortCircuitGauss_widen {m : ℕ} (w : List (Fin (2 * m + 1 - 1) × Bool)) :
    let w' : List (Fin (2 * (m + 1) + 1 - 1) × Bool) := widen (by omega) w
    ∃ h : w'.length = w.length,
      ((shortCircuitGauss w').circle 0).map (Prod.map (Fin.cast h) id) =
        (shortCircuitGauss w).circle 0 ∧
      ∀ j : Fin w'.length, (shortCircuitGauss w').sign j =
        (shortCircuitGauss w).sign (Fin.cast h j) := by
  intro w'
  have hl : w'.length = w.length := by simp [w', widen]
  have h : 2 * m + 1 ≤ 2 * (m + 1) + 1 := by omega
  have hr : List.finRange (2 * (m + 1) + 1) = (List.finRange (2 * m + 1)).map (Fin.castLE h) ++
      [⟨2 * m + 1, by omega⟩, ⟨2 * m + 2, by omega⟩] := by
    show List.finRange (2 * m + 1 + 1 + 1) = _
    rw [List.finRange_succ_last, List.finRange_succ_last, List.map_append, List.map_map,
      List.append_assoc]
    rfl
  refine ⟨hl, ?_, fun j => ?_⟩
  · have hn : ∀ i : Fin (2 * (m + 1) + 1), 2 * m + 1 ≤ i.val → passages w' i = [] := fun i hi =>
      passages_widen_eq_nil h w hi
    have hp : ∀ i : Fin (2 * m + 1), (if Even (Fin.castLE h i).val then passages w' (Fin.castLE h i)
        else (passages w' (Fin.castLE h i)).reverse).map (Prod.map (Fin.cast hl) id) =
          if Even i.val then passages w i else (passages w i).reverse := fun i => by
      rw [apply_ite (List.map _), List.map_reverse, passages_widen h w hl i]
      rfl
    refine congrArg (fun l : List (Fin w.length × Bool) => (l : Cycle (Fin w.length × Bool)))
      (?_ : List.map _ (List.flatMap _ _) = List.flatMap _ _)
    rw [hr, List.flatMap_append, List.flatMap_map, List.map_append, List.map_flatMap]
    simp only [hp]
    simp [hn]
  · have h1 := fun b => congrArg Fin.val (crossingStrand_widen h w hl (j, b))
    have h2 : (w'.get j).2 = (w.get (j.cast hl)).2 := congrArg Prod.snd (get_widen h w hl j)
    show (if (w'.get j).2 then 1 else -1) *
      (-1) ^ ((crossingStrand w' (j, false)).val + (crossingStrand w' (j, true)).val) = _
    rw [h2, h1, h1]
    rfl

/-! ### Two clasps -/

/-- Value. The Gauss code of the product of the clasps of the first two and of the last two of three
strands. -/
theorem circle_clasps :
    (shortCircuitGauss (m := 1) [(0, true), (0, true), (1, true), (1, true)]).circle 0 =
      (([(0, true), (1, false), (3, false), (2, true), (1, true), (0, false), (2, false),
        (3, true)] : List (Fin 4 × Bool)) : Cycle (Fin 4 × Bool)) :=
  rfl

/-- Value. All crossings of this diagram are negative, because neighbouring strands run in opposite
directions. -/
theorem sign_clasps :
    ∀ j, (shortCircuitGauss (m := 1) [(0, true), (0, true), (1, true), (1, true)]).sign j = -1 := by
  decide

/-- The Gauss diagram of the product of the two clasps. -/
abbrev fourArrows : GaussDiagramB 1 where
  arrows := 4
  circle _ := ([(0, true), (1, false), (3, false), (2, true), (1, true), (0, false), (2, false),
    (3, true)] : List (Fin 4 × Bool))
  nodup := by decide
  mem_iff := by decide
  sign _ := -1

theorem clasps_eq :
    shortCircuitGauss (m := 1) [(0, true), (0, true), (1, true), (1, true)] = fourArrows := by
  show GaussDiagramB.mk _ _ _ _ _ = GaussDiagramB.mk _ _ _ _ _
  congr 1
  exact funext sign_clasps

/-- Value. The diagram of the product of the two clasps lies in the plane. -/
theorem genus_clasps :
    (shortCircuitGauss (m := 1)
      [(0, true), (0, true), (1, true), (1, true)]).ribbonGraph.genus = 0 := by
  have h : ∀ a : Fin 4, a = 0 ∨ ∃ x : (Fin 4 × Bool) × Bool,
      x.1.1 = 0 ∧ (fourArrows.arcPerm x).1.1 = a := by
    decide
  rw [clasps_eq, fourArrows.ribbonGraph.genus_eq_of_connected (fun a => ⟨((a, false), false), rfl⟩)
    fourArrows.arcPerm (fun _ => rfl) (0 : Fin 4) h, Nat.card_eq_fintype_card]
  decide

open LaurentPolynomial in
/-- Value. The state sum of this diagram of writhe `-4` gives the Jones polynomial `t⁻¹ + t⁻³ - t⁻⁴`
of the left trefoil, where `t = T ^ 4`. -/
theorem stateSum_clasps :
    (T (-12) * ∑ s, T (-((shortCircuitGauss (m := 1)
        [(0, true), (0, true), (1, true), (1, true)]).stateNumbers s).2) *
      (-T (-2) - T 2) ^ (((shortCircuitGauss (m := 1)
        [(0, true), (0, true), (1, true), (1, true)]).stateNumbers s).1 - 1) :
          LaurentPolynomial ℤ) = T (-4) + T (-12) - T (-16) := by
  have h : (Finset.univ : Finset fourArrows.State).val.map
      (fun s => (fourArrows.stateCircles s, fourArrows.stateWeight s)) =
      Multiset.replicate 1 (3, -4) + Multiset.replicate 4 (2, -2) + Multiset.replicate 2 (3, 0) +
        Multiset.replicate 4 (1, 0) + Multiset.replicate 4 (2, 2) + Multiset.replicate 1 (1, 4) := by
    decide +kernel
  have h' : ∑ s, T (-(fourArrows.stateNumbers s).2) *
      (-T (-2) - T 2) ^ ((fourArrows.stateNumbers s).1 - 1) =
        (((Finset.univ : Finset fourArrows.State).val.map
          (fun s => (fourArrows.stateCircles s, fourArrows.stateWeight s))).map fun p : ℕ × ℤ =>
            (T (-p.2) * (-T (-2) - T 2) ^ (p.1 - 1) : LaurentPolynomial ℤ)).sum := by
    simp only [GaussDiagramB.stateNumbers_eq, Multiset.map_map]
    rfl
  rw [clasps_eq, h', h]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate]
  norm_num
  simp only [sq, neg_mul, mul_neg, sub_mul, mul_sub, add_mul, mul_assoc, ← T_add]
  norm_num
  ring

end Published2.Braid.ShortCircuitGaussSanity
