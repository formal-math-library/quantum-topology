import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.CornerBand
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.ModelEnds
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Triangle.SquareImage
import Canon.Other.Proofs.Lemmas.Skein.StripModel.StraightArc

/-!
# The functional of the model triangle into the tensor square

With the weights of the square the model value of a stated tangle, at `1 ⊗ 1`, lies in the
filtration of the tensor square at the numbers of ends on the two sides on the top, and the values
of straight arcs from the bottom are the entries of the two copies. So an algebra map with these
values reaches every tensor of monomials within the bounds on the ends.

## Main definitions and results

* `Canon.Skein.StripModel.sidePoint`: a point on each side of the model triangle.
* `Canon.QuantumTrace.modelValue_squareWeights_mem`
* `Canon.QuantumTrace.squareMonomial_mem_map_modelValue`
-/

noncomputable section

open Set Finset MulOpposite TensorProduct
open scoped Manifold

namespace Canon

namespace Skein.StripModel

open Bigon (Spot)

/-- The coordinates of a point on each side: the bottom, then the top with `y > 0`, then with
`y < 0`. -/
def sideSpot : Fin 3 → Spot := ![(0, 0, 1 / 2), (1, 1, 1 / 2), (1, -1, 1 / 2)]

/-- A point on each side of the model triangle. -/
def sidePoint (j : Fin 3) : (surface false).punctured := (pointAt false (sideSpot j)).1

lemma sideSpot_mem (j : Fin 3) : sideSpot j ∈ stripSet false := by
  fin_cases j <;> refine ⟨?_, ?_, ?_⟩ <;> norm_num [sideSpot, Bigon.slab]

/-- The edge of a side point and of a boundary point compare as their coordinates. -/
lemma sameBoundaryEdge_sidePoint_iff {q : (surface false).punctured × ℝ} (j : Fin 3) :
    SameBoundaryEdge (sidePoint j) q.1 ↔ SameEdge false (sideSpot j) (coordAt false q) := by
  have h := coordAt_pointAt (sideSpot_mem j)
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := sameEdge_of_sameBoundaryEdge (b := false) (q := pointAt false (sideSpot j)) (q' := q) e
    rwa [h] at this
  · refine sameBoundaryEdge_of_sameEdge (q := pointAt false (sideSpot j)) ?_ (by rwa [h])
    rw [h]
    fin_cases j <;> simp [sideSpot]

/-- The three points form an edge system. -/
theorem isEdgeSystem_sidePoint : IsEdgeSystem sidePoint where
  cover x hx := by
    have hb : (coordAt false (x, (1 / 2 : ℝ))).1 = 0 ∨ (coordAt false (x, (1 / 2 : ℝ))).1 = 1 :=
      isBoundaryPoint_iff.1 hx
    have key : ∀ j, SameEdge false (sideSpot j) (coordAt false (x, (1 / 2 : ℝ))) →
        SameBoundaryEdge (sidePoint j) x := fun j h =>
      (sameBoundaryEdge_sidePoint_iff (q := (x, (1 / 2 : ℝ))) j).2 h
    rcases hb with h | h
    · exact ⟨0, key 0 ⟨h.symm, fun hp => by simp [IsPuncturedLevel, sideSpot] at hp⟩⟩
    · rcases lt_or_gt_of_ne ((coordAt_mem (x, (1 / 2 : ℝ))).2.1 h) with hy | hy
      · exact ⟨2, key 2 ⟨h.symm, fun _ => mul_pos_of_neg_of_neg (show (-1 : ℝ) < 0 by norm_num) hy⟩⟩
      · exact ⟨1, key 1 ⟨h.symm, fun _ => mul_pos (by norm_num [sideSpot]) hy⟩⟩
  eq_of_sameBoundaryEdge i j h := by
    have h' := (sameBoundaryEdge_sidePoint_iff (q := pointAt false (sideSpot j)) i).1 h
    rw [coordAt_pointAt (sideSpot_mem j)] at h'
    obtain ⟨hx, hy⟩ := h'
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (revert hx hy; norm_num [sideSpot, IsPuncturedLevel])

end Skein.StripModel

namespace QuantumTrace

open Skein StripModel
open Skein.BigonSkeinAlgebra (standardEntry)

variable (T : Skein.Tangle (surface false).punctured)

/-- An end lies on the side with flag `b` exactly when it is on the top with this flag. -/
theorem sameBoundaryEdge_sidePoint_end (b : Bool) (p : Fin T.numArcs × Fin 2) :
    SameBoundaryEdge (sidePoint (if b then 2 else 1))
        (T.endPoint (p.1, finTwoEquiv p.2)).proj.1 ↔
      slabTop (bandOf T) p = true ∧ slabFlag (bandOf T) p = b := by
  obtain ⟨ht, hf, -⟩ := slabKey_eq_ite T p
  rw [ht, hf, sameBoundaryEdge_sidePoint_iff]
  show SameEdge false _ (endCoord T p) ↔ _
  have hne : (endCoord T p).1 = 1 → (endCoord T p).2.1 ≠ 0 := (coordAt_mem _).2.1
  constructor
  · rintro ⟨hx, hy⟩
    cases b <;> simp [sideSpot, IsPuncturedLevel] at hx hy <;> simp [← hx] <;> linarith
  · rintro ⟨hx, hy⟩
    simp only [decide_eq_true_eq] at hx
    cases b <;> simp at hy <;> refine ⟨by simp [sideSpot, hx], fun _ => ?_⟩ <;> simp [sideSpot]
    · exact lt_of_le_of_ne hy (hne hx).symm
    · exact hy

/-- The ends on a side on the top are the ends on the top with its flag. -/
theorem endsOn_sidePoint (b : Bool) :
    T.endsOn (sidePoint (if b then 2 else 1)) =
      #{p : Fin T.numArcs × Fin 2 | slabTop (bandOf T) p = true ∧ slabFlag (bandOf T) p = b} := by
  classical
  rw [Skein.Tangle.endsOn, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr ?_).symm
  exact (Equiv.subtypeEquiv ((Equiv.refl _).prodCongr finTwoEquiv) fun p =>
    (sameBoundaryEdge_sidePoint_end T b p).symm)

variable {R : Type*} [CommRing R] {ω : Rˣ}

/-- The value at `1 ⊗ 1` with the weights of the square lies in the filtration at the numbers of
ends on the two sides on the top. -/
theorem modelValue_squareWeights_mem (α : StatedTangle (surface false).punctured) :
    modelValue (squareWeights ω) α (1 ⊗ₜ 1) ∈
      squareSpan ω (α.endsOn (sidePoint 1), α.endsOn (sidePoint 2)) := by
  classical
  obtain ⟨n, m, e, he⟩ := exists_isTangleNumbering α.toTangle
  rw [modelValue_eq he, faceValue]
  have hcount : ∀ (b : Bool) {k : ℕ} (f : Fin k → Bool × ℤˣ),
      (List.ofFn f).countP (fun x => x.1 = b) = ∑ j, if (f j).1 = b then 1 else 0 := by
    intro b k f
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.ofFn_succ, List.countP_cons, Fin.sum_univ_succ, ih, add_comm]
      simp
  have key : ∀ b : Bool, α.endsOn (sidePoint (if b then 2 else 1)) =
      (List.ofFn (rowEnds e (slabFlag (bandOf α.toTangle)) (endSigns α))).countP
        fun x => x.1 = b := by
    intro b
    rw [endsOn_sidePoint, Finset.card_filter, ← e.symm.sum_comp, Fintype.sum_sum_type,
      hcount]
    simp [← he.isRight_eq, rowEnds, -Finset.sum_boole]
    exact Finset.sum_congr rfl fun j _ => by congr
  have h1 := key false
  have h2 := key true
  simp only [Bool.false_eq_true, if_false, if_true] at h1 h2
  rw [h1, h2]
  convert rowValue_mem_squareSpan ω _ _ using 4 <;> simp

/-- A straight arc has one of the entries of the two copies as its value. -/
theorem modelValue_straightArc {y : ℝ} (hy : y ≠ 0) (ν μ : ℤˣ) :
    modelValue (squareWeights ω) (straightArc hy ν μ) =
      if y < 0 then squareRight ω (standardEntry (ω ^ 4) ν μ)
      else squareLeft ω (standardEntry (ω ^ 4) μ ν) := by
  have hc : ∀ s : Fin 2, endCoord (straightArc hy ν μ).toTangle ((0 : Fin 1), s) =
      (endTime (finTwoEquiv s), y, 1 / 3 + endTime (finTwoEquiv s) / 3) := fun s =>
    coordAt_endPoint_straightArc hy ν μ _
  have hP := slabKey_eq_ite (straightArc hy ν μ).toTangle ((0 : Fin 1), 0)
  have hQ := slabKey_eq_ite (straightArc hy ν μ).toTangle ((0 : Fin 1), 1)
  rw [hc] at hP hQ
  rw [modelValue_eq_mat (isVerticalArc_straightArc hy ν μ) (p := ((0 : Fin 1), 0))
    (q := ((0 : Fin 1), 1)) (by rw [hP.1]; simp [endTime, finTwoEquiv])
    (by rw [hQ.1]; simp [endTime, finTwoEquiv])]
  simp only [squareWeights]
  rw [hQ.2.1]
  simp [endSigns, straightArc, finTwoEquiv]

/-- A straight arc has one end on the side on the top it reaches, and none on the other. -/
theorem endsOn_straightArc {y : ℝ} (hy : y ≠ 0) (ν μ : ℤˣ) (b : Bool) :
    (straightArc hy ν μ).endsOn (sidePoint (if b then 2 else 1)) =
      if decide (y < 0) = b then 1 else 0 := by
  rw [endsOn_sidePoint, Finset.card_filter, Fintype.sum_prod_type]
  have hc : ∀ s : Fin 2, endCoord (straightArc hy ν μ).toTangle ((0 : Fin 1), s) =
      (endTime (finTwoEquiv s), y, 1 / 3 + endTime (finTwoEquiv s) / 3) := fun s =>
    coordAt_endPoint_straightArc hy ν μ _
  have key := fun s => slabKey_eq_ite (straightArc hy ν μ).toTangle ((0 : Fin 1), s)
  refine (Fin.sum_univ_one _).trans ?_
  rw [Fin.sum_univ_two]
  show (if _ then 1 else 0) + (if _ then 1 else 0) = _
  simp only [(key 0).1, (key 0).2.1, (key 1).1, (key 1).2.1, hc]
  simp [endTime, finTwoEquiv]

/-- An algebra map with the values of the square gives every tensor of monomials within the bounds
on the ends. -/
theorem squareMonomial_mem_map_modelValue {o : ManifoldOrientation (𝓡∂ 2) (surface false).punctured}
    {u : Rˣ} (φ : StatedSkeinAlgebra o u →ₐ[R]
      (Module.End R (CoordinateSL2 (ω ^ 4) ⊗[R] CoordinateSL2 (ω ^ 4)))ᵐᵒᵖ)
    (hφ : ∀ α, unop (φ (StatedSkeinAlgebra.mk o u α)) = modelValue (squareWeights ω) α)
    (i : (ℤ × ℕ × ℕ) × (ℤ × ℕ × ℕ)) :
    squareMonomial ω i ∈ (Submodule.span R {x | ∃ γ : StatedTangle (surface false).punctured,
      (γ.endsOn (sidePoint 1), γ.endsOn (sidePoint 2)) ≤ squareDegree i ∧
        x = StatedSkeinAlgebra.mk o u γ}).map (squareValue φ) := by
  have h1 := fun (y : ℝ) (hy : y ≠ 0) (ν μ : ℤˣ) => endsOn_straightArc hy ν μ false
  have h2 := fun (y : ℝ) (hy : y ≠ 0) (ν μ : ℤˣ) => endsOn_straightArc hy ν μ true
  simp only [Bool.false_eq_true, if_false, if_true] at h1 h2
  refine squareMonomial_mem_map φ (fun p t => ?_) (fun p t => ?_) i
  · refine ⟨straightArc one_ne_zero t p, ?_, ?_⟩
    · rw [h1, h2]
      norm_num
    · rw [hφ, modelValue_straightArc, if_neg (by norm_num)]
  · refine ⟨straightArc (neg_ne_zero.2 (one_ne_zero (α := ℝ))) p t, ?_, ?_⟩
    · rw [h1, h2]
      norm_num
    · rw [hφ, modelValue_straightArc, if_pos (by norm_num)]

end QuantumTrace

end Canon

end
