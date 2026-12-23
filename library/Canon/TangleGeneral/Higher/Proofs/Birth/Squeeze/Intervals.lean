import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.TangleGeneral.Higher.Proofs.Birth.FoldCurve
import Canon.TangleGeneral.Higher.Proofs.Birth.Squeeze.Levels

/-!
# The intervals of a squeeze onto a fold

Let smooth intervals over an extended simplex have a star profile in the two last directions.  The
moving intervals of its squeeze, read at an instant which goes smoothly from zero to one with the
values at the vertices, are again smooth intervals.  They lie in the given spans, depend on the fold
alone and commute with maps of vertices.

## Main definitions

* `TangleGeneral.Higher.squeezeInstant`: the instants.
* `TangleGeneral.Higher.foldIntervals`: the squeezed intervals.

## Main results

* `TangleGeneral.Higher.boxFamily_foldIntervals_subset`: the boxes shrink.
* `TangleGeneral.Higher.foldIntervals_eq`: they depend on the fold alone.
* `TangleGeneral.Higher.foldIntervals_zero`, `foldIntervals_one`: the ends.
-/

open Set HigherBord
open CobordismLow
open CobordismLow.Sites (squeezeTime)
open CobordismGeneral.Generation (StarProfile)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {K : Fin (k + (n + 1)) → ℕ}

/-- The instant of the squeeze: its two halves follow the values at the vertices smoothly. -/
def squeezeInstant (w : Fin (l + 1) → ℝ) (s : ExtSimplex l) : unitInterval :=
  ⟨(Real.smoothTransition (2 * ExtSimplex.affine w s) +
      Real.smoothTransition (2 * ExtSimplex.affine w s - 1)) / 2, by
    have h := Real.smoothTransition.nonneg (2 * ExtSimplex.affine w s)
    have h' := Real.smoothTransition.nonneg (2 * ExtSimplex.affine w s - 1)
    have g := Real.smoothTransition.le_one (2 * ExtSimplex.affine w s)
    have g' := Real.smoothTransition.le_one (2 * ExtSimplex.affine w s - 1)
    constructor <;> linarith⟩

/-- The halves of the squeeze at an instant. -/
theorem squeezeTime_squeezeInstant (w : Fin (l + 1) → ℝ) (s : ExtSimplex l) :
    (squeezeTime 0 (squeezeInstant w s) : ℝ) =
        Real.smoothTransition (2 * ExtSimplex.affine w s - 1) ∧
      (squeezeTime 1 (squeezeInstant w s) : ℝ) =
        Real.smoothTransition (2 * ExtSimplex.affine w s) := by
  set a := ExtSimplex.affine w s
  have h := Real.smoothTransition.nonneg (2 * a)
  have h' := Real.smoothTransition.nonneg (2 * a - 1)
  have g := Real.smoothTransition.le_one (2 * a)
  have g' := Real.smoothTransition.le_one (2 * a - 1)
  have e : (squeezeInstant w s : ℝ) =
      (Real.smoothTransition (2 * a) + Real.smoothTransition (2 * a - 1)) / 2 := rfl
  rcases le_or_gt (2 * a) 1 with ha | ha
  · have z : Real.smoothTransition (2 * a - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [z] at e ⊢
    constructor
    · simp only [squeezeTime, Matrix.cons_val_zero, ContinuousMap.coe_mk, coe_projIcc, e]
      rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]
    · simp only [squeezeTime, Matrix.cons_val_one, Matrix.cons_val_zero, ContinuousMap.coe_mk,
        coe_projIcc, e]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
  · have o : Real.smoothTransition (2 * a) = 1 := Real.smoothTransition.one_of_one_le ha.le
    rw [o] at e ⊢
    constructor
    · simp only [squeezeTime, Matrix.cons_val_zero, ContinuousMap.coe_mk, coe_projIcc, e]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · simp only [squeezeTime, Matrix.cons_val_one, Matrix.cons_val_zero, ContinuousMap.coe_mk,
        coe_projIcc, e]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- Each half runs smoothly. -/
theorem isSmooth_squeezeTime (w : Fin (l + 1) → ℝ) (r : Fin 2) :
    ExtSimplex.IsSmooth fun s ↦ (squeezeTime r (squeezeInstant w s) : ℝ) := by
  have hT := Real.smoothTransition.contDiff (n := ⊤)
  fin_cases r
  · simp only [Fin.zero_eta, (squeezeTime_squeezeInstant w _).1]
    exact (ExtSimplex.isSmooth_affine w).comp_contDiff
      (φ := fun x ↦ Real.smoothTransition (2 * x - 1)) (by fun_prop)
  · simp only [Fin.mk_one, (squeezeTime_squeezeInstant w _).2]
    exact (ExtSimplex.isSmooth_affine w).comp_contDiff
      (φ := fun x ↦ Real.smoothTransition (2 * x)) (by fun_prop)

/-- The instant commutes with maps of vertices. -/
theorem squeezeInstant_map (f : Fin (m + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ)
    (s : ExtSimplex m) :
    squeezeInstant w (ExtSimplex.map f s) = squeezeInstant (w ∘ f) s := by
  refine Subtype.ext ?_
  simp only [squeezeInstant, ExtSimplex.affine_map]

/-- With the values zero the instant is zero. -/
theorem squeezeInstant_zero (s : ExtSimplex l) : squeezeInstant (fun _ ↦ 0) s = 0 := by
  refine Subtype.ext ?_
  simp [squeezeInstant, ExtSimplex.affine_zero, Real.smoothTransition.zero_of_nonpos]

/-- With the values one it is one. -/
theorem squeezeInstant_one (s : ExtSimplex l) : squeezeInstant (fun _ ↦ 1) s = 1 := by
  refine Subtype.ext ?_
  norm_num [squeezeInstant, ExtSimplex.affine_one, Real.smoothTransition.one_of_one_le]

variable {I₀ : ∀ i, IntSimplex (K i) l} (C : StarProfile (lastTwoIntervals I₀))
  (hC : IsSmoothProfile C.profile) (w : Fin (l + 1) → ℝ)

include hC in
/-- The squeezed ends are smooth. -/
theorem isSmooth_squeezed (r : Fin 2) (j : Fin (K (lastTwoDir k n r) + 1)) :
    ExtSimplex.IsSmooth (C.squeezedGrid.lo r j) ∧ ExtSimplex.IsSmooth (C.squeezedGrid.hi r j) := by
  have hlo : ∀ i, ExtSimplex.IsSmooth ((lastTwoIntervals I₀).lo 1 i) :=
    (I₀ (Fin.last (k + n))).smooth_a
  have hhi : ∀ i, ExtSimplex.IsSmooth ((lastTwoIntervals I₀).hi 1 i) :=
    (I₀ (Fin.last (k + n))).smooth_b
  fin_cases r
  · exact ⟨isSmooth_sideTime C (isSmooth_lowerPoint C hC hlo hhi _ _)
        (isSmooth_upperPoint C hC hlo hhi _ _) j,
      isSmooth_sideTime C (isSmooth_lowerPoint C hC hlo hhi _ _)
        (isSmooth_upperPoint C hC hlo hhi _ _) j⟩
  · exact ⟨(hlo j).add ((ExtSimplex.isSmooth_const _).mul ((hhi j).sub (hlo j))),
      (hhi j).sub ((ExtSimplex.isSmooth_const _).mul ((hhi j).sub (hlo j)))⟩

/-- The moving intervals of the squeeze in one of the two directions. -/
def movedTimes (r : Fin 2) : IntSimplex (K (lastTwoDir k n r)) l where
  a j s := C.squeezeGrid.lo r j (s, squeezeInstant w s)
  b j s := C.squeezeGrid.hi r j (s, squeezeInstant w s)
  smooth_a j := (((ExtSimplex.isSmooth_const 1).sub (isSmooth_squeezeTime w r)).mul
    ((I₀ (lastTwoDir k n r)).smooth_a j)).add
      ((isSmooth_squeezeTime w r).mul (isSmooth_squeezed C hC r j).1)
  smooth_b j := (((ExtSimplex.isSmooth_const 1).sub (isSmooth_squeezeTime w r)).mul
    ((I₀ (lastTwoDir k n r)).smooth_b j)).add
      ((isSmooth_squeezeTime w r).mul (isSmooth_squeezed C hC r j).2)
  lt j _ := C.squeezeGrid.lo_lt_hi r j _
  a_mono _ _ h s := C.squeezeGrid.monotone_lo r (s, squeezeInstant w s) h
  b_mono _ _ h s := C.squeezeGrid.monotone_hi r (s, squeezeInstant w s) h

/-- **The squeezed intervals**: those of the two directions move, the others stay. -/
def foldIntervals : ∀ i, IntSimplex (K i) l :=
  Function.update (Function.update I₀ (lastTwoDir k n 0) (movedTimes C hC w 0))
    (lastTwoDir k n 1) (movedTimes C hC w 1)

/-- In the two directions they are the moving ones. -/
theorem foldIntervals_lastTwoDir (hn : 0 < n) (r : Fin 2) :
    foldIntervals C hC w (lastTwoDir k n r) = movedTimes C hC w r := by
  fin_cases r
  · exact (Function.update_of_ne (axisDir_ne_last hn) _ _).trans (Function.update_self _ _ _)
  · exact Function.update_self _ _ _

/-- In the other directions they are the given ones. -/
theorem foldIntervals_of_ne {i : Fin (k + (n + 1))} (h₀ : i ≠ axisDir k n)
    (h₁ : i ≠ Fin.last (k + n)) :
    foldIntervals C hC w i = I₀ i :=
  (Function.update_of_ne h₁ _ _).trans (Function.update_of_ne h₀ _ _)

/-- Their boxes lie in the given ones. -/
theorem boxFamily_foldIntervals_subset (hn : 0 < n) :
    boxFamily (foldIntervals C hC w) ⊆ boxFamily I₀ := by
  intro q hq i
  have key : ∀ r, q.1 (lastTwoDir k n r) ∈ Ioo ((I₀ (lastTwoDir k n r)).a 0 q.2)
      ((I₀ (lastTwoDir k n r)).b (Fin.last _) q.2) := fun r ↦ by
    have h := hq (lastTwoDir k n r)
    rw [foldIntervals_lastTwoDir C hC w hn] at h
    obtain ⟨g, g'⟩ :=
      StarProfile.squeezeGrid_span (C := C) (z := (q.2, squeezeInstant w q.2)) r
    exact ⟨g.trans_lt h.1, h.2.trans_le g'⟩
  by_cases h₀ : i = axisDir k n
  · subst h₀
    exact key 0
  by_cases h₁ : i = Fin.last (k + n)
  · subst h₁
    exact key 1
  have h := hq i
  rwa [foldIntervals_of_ne C hC w h₀ h₁] at h

/-- **They depend on the fold alone**, and commute with maps of vertices. -/
theorem foldIntervals_eq (hn : 0 < n) {J : ∀ i, IntSimplex (K i) m}
    (C' : StarProfile (lastTwoIntervals J))
    (hC' : IsSmoothProfile C'.profile) (f : Fin (m + 1) → Fin (l + 1))
    (hJ : J = fun i ↦ (I₀ i).spatial f)
    (hset : ∀ t, C'.foldSet t = C.foldSet (ExtSimplex.map f t))
    (hprofile : ∀ t, ∀ X ∈ C.foldSet (ExtSimplex.map f t),
      C'.profile (X, t) = C.profile (X, ExtSimplex.map f t)) :
    foldIntervals C' hC' (w ∘ f) = fun i ↦ (foldIntervals C hC w i).spatial f := by
  subst hJ
  have key : ∀ r, movedTimes C' hC' (w ∘ f) r = (movedTimes C hC w r).spatial f := fun r ↦ by
    ext j s
    · have e := (C.squeezeGrid_eq C' (hset s) (hprofile s) (fun _ _ ↦ ⟨rfl, rfl⟩)
        (squeezeInstant (w ∘ f) s) r j).1
      exact e.trans (by rw [← squeezeInstant_map]; rfl)
    · have e := (C.squeezeGrid_eq C' (hset s) (hprofile s) (fun _ _ ↦ ⟨rfl, rfl⟩)
        (squeezeInstant (w ∘ f) s) r j).2
      exact e.trans (by rw [← squeezeInstant_map]; rfl)
  funext i
  by_cases h₀ : i = axisDir k n
  · subst h₀
    show foldIntervals C' hC' _ (lastTwoDir k n 0) =
      (foldIntervals C hC w (lastTwoDir k n 0)).spatial f
    rw [foldIntervals_lastTwoDir C' hC' _ hn, foldIntervals_lastTwoDir C hC w hn, key]
  by_cases h₁ : i = Fin.last (k + n)
  · subst h₁
    show foldIntervals C' hC' _ (lastTwoDir k n 1) =
      (foldIntervals C hC w (lastTwoDir k n 1)).spatial f
    rw [foldIntervals_lastTwoDir C' hC' _ hn, foldIntervals_lastTwoDir C hC w hn, key]
  rw [foldIntervals_of_ne C' hC' _ h₀ h₁, foldIntervals_of_ne C hC w h₀ h₁]

/-- With the values zero nothing moves. -/
theorem foldIntervals_zero (hn : 0 < n) : foldIntervals C hC (fun _ ↦ 0) = I₀ := by
  have key : ∀ r, movedTimes C hC (fun _ ↦ 0) r = I₀ (lastTwoDir k n r) := fun r ↦ by
    ext j s
    · simp only [movedTimes, squeezeInstant_zero, (StarProfile.squeezeGrid_zero (C := C) r j s).1]
      rfl
    · simp only [movedTimes, squeezeInstant_zero, (StarProfile.squeezeGrid_zero (C := C) r j s).2]
      rfl
  funext i
  by_cases h₀ : i = axisDir k n
  · subst h₀
    exact (foldIntervals_lastTwoDir C hC _ hn 0).trans (key 0)
  by_cases h₁ : i = Fin.last (k + n)
  · subst h₁
    exact (foldIntervals_lastTwoDir C hC _ hn 1).trans (key 1)
  exact foldIntervals_of_ne C hC _ h₀ h₁

/-- **With the values one the two directions are those at the end of the squeeze**, over which
the fold is straight. -/
theorem foldIntervals_one (hn : 0 < n) (r : Fin 2) (j : Fin (K (lastTwoDir k n r) + 1))
    (s : ExtSimplex l) :
    (foldIntervals C hC (fun _ ↦ 1) (lastTwoDir k n r)).a j s = C.squeezedGrid.lo r j s ∧
      (foldIntervals C hC (fun _ ↦ 1) (lastTwoDir k n r)).b j s = C.squeezedGrid.hi r j s := by
  rw [foldIntervals_lastTwoDir C hC _ hn]
  simp only [movedTimes, squeezeInstant_one]
  exact StarProfile.squeezeGrid_one (C := C) r j s

end TangleGeneral.Higher
