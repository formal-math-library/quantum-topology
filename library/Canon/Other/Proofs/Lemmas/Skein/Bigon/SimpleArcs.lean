import Canon.Other.Proofs.Skein.Stated.Bigon
import Canon.Other.Proofs.Lemmas.Skein.DiscTangle.Opposite

/-!
# Horizontal arcs of the bigon

Parallel horizontal arcs form simple diagrams, positively ordered when the heights rise along the
induced orientation of both edges.
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.Skein.DiscTangle

open Canon.Skein SmoothDisc discSurface

lemma val_horizontal {n : ℕ} (σ : Equiv.Perm (Fin n)) (η μ : Fin n → ℤˣ) (i : Fin n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    SmoothDisc.val ((Bigon.horizontalArcs σ η μ).arc i t).proj.1.1 =
      Bigon.chordCoord (Bigon.arcPos n i) t :=
  Bigon.val_chordPoint (Bigon.sq_arcPos_lt n i) ht

lemma height_horizontal {n : ℕ} (σ : Equiv.Perm (Fin n)) (η μ : Fin n → ℤˣ) (i : Fin n)
    (b : Bool) :
    ((Bigon.horizontalArcs σ η μ).toTangle.endPoint (i, b)).height =
      Bigon.endHeight n (cond b i (σ i)) b := by
  show Bigon.endHeight n (σ i) false +
    endTime b * (Bigon.endHeight n i true - Bigon.endHeight n (σ i) false) = _
  cases b <;> simp [endTime]

lemma endHeight_rev_lt {n : ℕ} {i j : Fin n} (h : j < i) :
    Bigon.endHeight n (Fin.rev i) false < Bigon.endHeight n (Fin.rev j) false := by
  simp only [Bigon.endHeight, cond_false, Fin.val_rev]
  exact (div_lt_div_iff_of_pos_right (by positivity)).2 (Nat.cast_lt.2 (by omega))

lemma bigon_poles :
    point 0 1 ∈ bigon.marked ∧ point 0 (-1) ∈ bigon.marked := by
  classical
  constructor
  · show point 0 1 ∈ ({clamp (Canon.planePoint 0 1), clamp (Canon.planePoint 0 (-1))} :
      Finset SmoothDisc)
    simp [point]
  · show point 0 (-1) ∈ ({clamp (Canon.planePoint 0 1), clamp (Canon.planePoint 0 (-1))} :
      Finset SmoothDisc)
    simp [point]

/-- Parallel horizontal arcs of the bigon form a simple diagram, whatever the heights. -/
lemma isSimple_horizontalArcs {n : ℕ} (σ : Equiv.Perm (Fin n)) (η μ : Fin n → ℤˣ) :
    (Bigon.horizontalArcs σ η μ).toTangle.IsSimple := by
  refine ⟨⟨fun i => i.elim0, fun i t _ => ⟨1, one_pos, rfl⟩, fun i => i.elim0, fun i => i.elim0,
    fun i j s hs t ht e => ?_⟩, fun i => i.elim0, fun i => ?_⟩
  · have h := congrArg (fun z : bigon.punctured => SmoothDisc.val z.1) e
    simp only [val_horizontal σ η μ i hs, val_horizontal σ η μ j ht] at h
    obtain rfl := Bigon.arcPos_injective n (congrArg (fun v => v 1) h)
    refine ⟨rfl, ?_⟩
    have h0 := congrArg (fun v => v 0) h
    simp [Bigon.chordCoord, (Bigon.halfWidth_pos (Bigon.sq_arcPos_lt n i)).ne'] at h0
    exact h0
  · refine not_isTrivialArc_of_opposite (P := bigon.marked) bigon_poles.1 bigon_poles.2 i ?_ ?_
    · erw [val_horizontal σ η μ i (by simp)]
      simp [Bigon.chordCoord, Bigon.halfWidth_pos (Bigon.sq_arcPos_lt n i)]
    · erw [val_horizontal σ η μ i (by simp)]
      norm_num [Bigon.chordCoord, Bigon.halfWidth_pos (Bigon.sq_arcPos_lt n i)]

/-- Heights rising along the induced orientation of both edges give positive order. -/
lemma isPositivelyOrdered_orientedTangle {n : ℕ} (η μ : Fin n → ℤˣ) :
    (Bigon.orientedTangle η μ).toTangle.IsPositivelyOrdered := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have hv : ∀ (k : Fin n) (d : Bool), SmoothDisc.val
      ((Bigon.orientedTangle η μ).toTangle.endPoint (k, d)).proj.1.1 =
        Canon.planePoint (cond d (Bigon.halfWidth (Bigon.arcPos n k))
          (-Bigon.halfWidth (Bigon.arcPos n k))) (Bigon.arcPos n k) := fun k d => by
    refine (val_horizontal _ η μ k (Bigon.endTime_mem d)).trans ?_
    cases d <;> simp [Bigon.chordCoord, endTime]
    norm_num
  have hpos : ∀ k : Fin n, 0 < Bigon.halfWidth (Bigon.arcPos n k) := fun k =>
    Bigon.halfWidth_pos (Bigon.sq_arcPos_lt n k)
  have hmono : ∀ {k l : Fin n}, Bigon.arcPos n k < Bigon.arcPos n l → k < l := fun {k l} hkl => by
    rw [Bigon.arcPos, Bigon.arcPos, sub_lt_sub_iff_right,
      div_lt_div_iff_of_pos_right (by positivity), add_lt_add_iff_right] at hkl
    exact Fin.lt_def.2 (by exact_mod_cast (by linarith : (k : ℝ) < l))
  have key := precedes_sides (P := bigon.marked) bigon_poles.1 bigon_poles.2
    (x := ((Bigon.orientedTangle η μ).toTangle.endPoint (i, b)).proj.1.1)
    (y := ((Bigon.orientedTangle η μ).toTangle.endPoint (j, c)).proj.1.1) h
  erw [hv i b, hv j c] at key
  simp only [planePoint_zero, planePoint_one] at key
  cases b <;> cases c <;>
    simp [hpos i, hpos j, not_lt.2 (hpos i).le, not_lt.2 (hpos j).le] at key
  · have hlt := hmono key
    erw [height_horizontal, height_horizontal]
    exact endHeight_rev_lt hlt
  · have hlt := hmono key
    erw [height_horizontal, height_horizontal]
    show Bigon.endHeight n i true < Bigon.endHeight n j true
    simp only [Bigon.endHeight, cond_true]
    exact (div_lt_div_iff_of_pos_right (by positivity)).2 (Nat.cast_lt.2 (by omega))

end Canon.Skein.DiscTangle

end
