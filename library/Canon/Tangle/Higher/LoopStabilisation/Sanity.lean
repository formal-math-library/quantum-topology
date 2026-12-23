import Canon.Tangle.Higher.LoopStabilisation
import Canon.Tangle.Higher.BordColimit.Sanity
import Canon.Tangle.Higher.Stabilisation.Sanity
import Canon.Lemmas.Tangle.Higher.Configuration
import Canon.Lemmas.Tangle.Higher.EmptyLevel

/-!
# Tests for the stabilisation functors of the looped tangle categories

* A tangle goes to the tangle in the hyperplane of the old coordinates, and every framing plane
  is the old one plus the new coordinate line.
* The framed point goes to the framed point, which is not empty.
* A sheet off the hyperplane is in no image, so the functors are no equivalences on the nose.
* The terms are loops at the empty tangle: where one of the first directions has a single
  interval, the space is contractible and every tangle is empty.
* Two steps make the map of the diagram from `k` to `k + 2`.
* With the coordinates in cyclic order the new line stands first, as the source writes it.
-/

namespace HigherTangle

namespace LoopStabilisationSanity

open CategoryTheory Simplicial Opposite HigherBord HigherCat

variable (n k : ℕ) (b : Fin n → SimplexCategory) (l : ℕ)

/-- An `l`-simplex of the term of codimension `k` at the multi-index `b`. -/
abbrev LoopTangle : Type :=
  TangSimplex 0 k n (fun i => ((prependIndexFunctor (fun _ : Fin k => ⦋1⦌) n).obj b i).len) l

variable {n k b l}

/-- The functor on simplices. -/
noncomputable abbrev push (σ : LoopTangle n k b l) : LoopTangle n (k + 1) b l :=
  ((Tang.loopStabilisation n k).app (op b)).app (op ⦋l⦌) σ

/-- The simplex is that of the delooped stabilisation, read at the new multi-index. -/
theorem push_heq (σ : LoopTangle n k b l) :
    HEq (push σ)
      (TangSimplex.insertCoord
        (K := (prependIndexFunctor (fun _ : Fin k => ⦋1⦌) n).obj b) σ) := by
  unfold push Tang.loopStabilisation
  have key : ∀ (P : (Fin n → SimplexCategory) ⥤ (Fin (k + 1 + n) → SimplexCategory))
      (e : P = prependIndexFunctor (fun _ : Fin k => ⦋1⦌) n ⋙ insertIndex k n),
      HEq (show TangSimplex 0 (k + 1) n (fun i => (P.obj b i).len) l from
        ((Functor.whiskerLeft (prependIndexFunctor (fun _ : Fin k => ⦋1⦌) n).op
            (Tang.stabilisationDelooped k n) ≫
          eqToHom (Y := P.op ⋙ Tang 0 (k + 1) n)
            (congrArg (fun Q => Functor.op Q ⋙ Tang 0 (k + 1) n) e.symm)).app (op b)).app
          (op ⦋l⦌) σ)
        (TangSimplex.insertCoord
          (K := (prependIndexFunctor (fun _ : Fin k => ⦋1⦌) n).obj b) σ) := by
    rintro _ rfl
    rw [eqToHom_refl, Category.comp_id]
    rfl
  exact key _ (prependIndexFunctor_one_succ k n)

/-- The new multi-index is the old one with the entry `⦋1⦌` put in. -/
theorem index_eq :
    (fun i => ((prependIndexFunctor (fun _ : Fin (k + 1) => ⦋1⦌) n).obj b i).len) =
      fun i => (((insertIndex k n).obj
        ((prependIndexFunctor (fun _ : Fin k => ⦋1⦌) n).obj b)) i).len := by
  rw [prependIndexFunctor_one_succ k n]
  rfl

/-- A point is on the stabilised tangle when its new coordinate vanishes and, without it, it is
on the tangle: this is `W ↦ W × {0}`. -/
theorem mem_push (σ : LoopTangle n k b l) (x : Total 0 (k + 1 + n) l) :
    x ∈ (push σ).M ↔ dropNew x ∈ σ.M ∧ x.2.1 (newCoord k n) = 0 :=
  Tang.mem_loopStabilisation_iff σ x

/-- A vector is in a plane of the stabilised framing exactly when, without its new coordinate, it
is in the plane of the tangle: each plane gains the new line. -/
theorem mem_push_plane (σ : LoopTangle n k b l) (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1 + n))) (hv : v ∈ fibre (push σ).M s)
    (hv' : dropNewVec 0 k n v ∈ fibre σ.M s) (t : unitInterval)
    (w : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1 + n))) :
    w ∈ (((push σ).framing s).toFun ⟨v, hv⟩ t).toSubmodule ↔
      dropNewVec 0 k n w ∈
        ((σ.framing s).toFun ⟨dropNewVec 0 k n v, hv'⟩ t).toSubmodule := by
  have key : ∀ (q : Fin (k + 1 + n) → ℕ)
      (_ : q = fun i => (((insertIndex k n).obj
        ((prependIndexFunctor (fun _ : Fin k => ⦋1⦌) n).obj b)) i).len)
      (τ : TangSimplex 0 (k + 1) n q l) (_ : HEq τ (TangSimplex.insertCoord
        (K := (prependIndexFunctor (fun _ : Fin k => ⦋1⦌) n).obj b) σ))
      (hτ : v ∈ fibre τ.M s),
      (w ∈ ((τ.framing s).toFun ⟨v, hτ⟩ t).toSubmodule ↔
        dropNewVec 0 k n w ∈
          ((σ.framing s).toFun ⟨dropNewVec 0 k n v, hv'⟩ t).toSubmodule) := by
    rintro _ rfl τ hτσ hτ
    cases hτσ
    exact StabilisationSanity.deloopStab_mem_plane_iff
      (K := (prependIndexFunctor (fun _ : Fin k => ⦋1⦌) n).obj b) σ s v hτ hv' t w
  exact key _ index_eq _ (push_heq σ) hv

/-- The coordinates of `ℝ^(k+1)` in cyclic order: the first one is moved to the place of the new
coordinate. -/
def firstToNew (k n : ℕ) (t : Fin (k + 1 + n) → ℝ) (i : Fin (k + 1 + n)) : ℝ :=
  (insertSlot k n i).elim (t (Fin.castAdd n 0)) fun j =>
    t (Fin.addCases (fun i : Fin k => Fin.castAdd n i.succ) (Fin.natAdd (k + 1)) j)

/-- The cyclic order is a change of coordinates: no coordinate is lost. -/
theorem firstToNew_injective : Function.Injective (firstToNew k n) := by
  intro t t' h
  funext i
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.cases with
    | zero => simpa [firstToNew] using congrFun h (newCoord k n)
    | succ i => simpa [firstToNew] using congrFun h (skipNew k n (Fin.castAdd n i))
  | right i => simpa [firstToNew] using congrFun h (skipNew k n (Fin.natAdd k i))

/-- The source writes the new line first, as in `ℝ × D`.  In the cyclic order of the coordinates the
stabilised tangle is `{0} × W`, with the new coordinate in the first place. -/
theorem mem_push_firstToNew (σ : LoopTangle n k b l) (x : Total 0 (k + 1 + n) l) :
    (x.1, firstToNew k n x.2.1, x.2.2) ∈ (push σ).M ↔
      (x.1, fun j => x.2.1 (Fin.addCases (fun i : Fin k => Fin.castAdd n i.succ)
        (Fin.natAdd (k + 1)) j), x.2.2) ∈ σ.M ∧ x.2.1 (Fin.castAdd n 0) = 0 := by
  rw [mem_push]
  simp [dropNew, firstToNew]

/-- The framed point, an object when every entry of `b` is `⦋0⦌`, goes to the framed point. -/
theorem push_point :
    push (TangSimplex.point 0 k n
        (fun i => ((prependIndexFunctor (fun _ : Fin k => ⦋1⦌) n).obj b i).len) 0) =
      TangSimplex.point 0 (k + 1) n
        (fun i => ((prependIndexFunctor (fun _ : Fin (k + 1) => ⦋1⦌) n).obj b i).len) 0 :=
  by
  have h := BordColimitSanity.sequence_map_point k n b
  rw [BordColimitSanity.sequence_map k n] at h
  exact h

/-- The image of the framed point is not empty: for `n = 0` it is the origin of the line. -/
theorem push_point_nonempty :
    (push (n := 0) (k := 0) (b := fun _ => ⦋0⦌)
      (TangSimplex.point 0 0 0 (fun i => ((prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) 0).obj
        (fun _ => ⦋0⦌) i).len) 0)).M.Nonempty := by
  refine ⟨(0, fun _ => 0, ExtSimplex.vertex 0), (mem_push _ _).2 ⟨?_, rfl⟩⟩
  exact ⟨rfl, fun i => i.elim0, fun i => i.elim0⟩

/-- The base point is kept: an empty tangle goes to an empty tangle, and only those do. -/
theorem push_empty_iff (σ : LoopTangle n k b l) : (push σ).M = ∅ ↔ σ.M = ∅ := by
  constructor
  · intro h
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    let y : Total 0 (k + 1 + n) l :=
      (x.1, fun i => (insertSlot k n i).elim 0 x.2.1, x.2.2)
    have hd : dropNew y = x := Prod.ext rfl (Prod.ext (funext fun j => by simp [y, dropNew]) rfl)
    exact (Set.eq_empty_iff_forall_notMem.1 h) y
      ((mem_push σ y).2 ⟨hd.symm ▸ hx, by simp [y]⟩)
  · intro h
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have := ((mem_push σ x).1 hx).1
    rw [h] at this
    exact this

/-- The sheet at a height `1/2` in a new direction is in no image. -/
theorem sheet_not_in_image (σ : LoopTangle 0 k (fun _ => ⦋0⦌) 0) :
    push σ ≠ TangSimplex.sheets {((0 : Fin 0 → ℝ), fun _ : Fin (k + 1) => (1 / 2 : ℝ))}
      (Set.finite_singleton _) (by rintro _ rfl _; norm_num) 0 _ 0 := by
  intro h
  let x : Total 0 (k + 1 + 0) 0 := (0, fun _ => 1 / 2, ExtSimplex.vertex 0)
  have hx : x ∈ (push σ).M := by
    rw [h]
    refine ⟨rfl, fun i => ?_⟩
    have hi : (((prependIndexFunctor (fun _ : Fin (k + 1) => ⦋1⦌) 0).obj
        (fun _ => ⦋0⦌) i).len) = 1 := by
      induction i using Fin.addCases with
      | left i =>
        simp only [prependIndexFunctor, Functor.pi'_obj, Fin.addCases_left]
        rfl
      | right j => exact j.elim0
    constructor
    · change (4 : ℝ) * ((0 : ℕ) : ℝ) - 3 < 1 / 2
      norm_num
    · change (1 / 2 : ℝ) < 4 * ((Fin.last _ : Fin _) : ℕ) - 1
      simp only [Fin.val_last, hi]
      norm_num
  have := ((mem_push σ x).1 hx).2
  norm_num [x] at this

/-- Where one of the first `k` directions has a single interval there is, up to homotopy, only
the empty tangle, so the levels with `⦋1⦌` there are its loops. -/
theorem contractible_below (K : (Fin (k + n) → SimplexCategory)ᵒᵖ) (i : Fin (k + n))
    (hi : (i : ℕ) < k) (hK : (K.unop i).len = 0) :
    IsWeakEquivalence (CartesianMonoidalCategory.toUnit ((Tang 0 k n).obj K)) :=
  Tang.isWeakEquivalence_toUnit_of_len_eq_zero K i hi hK

/-- The functors are the steps of the diagram on the poset `ℕ`, so that two of them compose to
the map from `k` to `k + 2`. -/
theorem two_steps :
    Tang.loopStabilisation n k ≫ Tang.loopStabilisation n (k + 1) =
      (Tang.stabilisationSequence n).map (homOfLE (Nat.le_add_right k 2)) := by
  unfold Tang.loopStabilisation
  rw [← BordColimitSanity.sequence_map k n, ← BordColimitSanity.sequence_map (k + 1) n]
  exact ((Tang.stabilisationSequence n).map_comp _ _).symm

end LoopStabilisationSanity

end HigherTangle
