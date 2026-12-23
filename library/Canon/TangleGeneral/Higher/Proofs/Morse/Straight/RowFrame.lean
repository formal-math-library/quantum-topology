import Canon.TangleGeneral.Higher.Proofs.Cap.Window.Proj
import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Cut
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.RowPlane
import Canon.TangleGeneral.Smoothing.Proofs.SmoothMargins

/-!
# Frames of the planes through the axes of the rows at the centres

At the centres of centred families whose rows take all values on the tangent planes let frames of
these planes move continuously and naturally.  A map near such a frame, projected onto the
companion plane through the axes of the rows, is a frame of the companion, and these maps form an
open convex set; so smooth frames are chosen by a weak equivalence.  Their coordinates are
injective on the tangent planes.

## Main definitions

* `TangleGeneral.Higher.SaddleSource`: the families with the frames of their planes.
* `TangleGeneral.Higher.SaddleSource.frameMargins`: the choices.
* `TangleGeneral.Higher.SaddleSource.rowFrame`: the chosen frames.

## Main results

* `TangleGeneral.Higher.SaddleSource.isSmooth_rowFrame`, `rowFrame_map`: smooth and natural.
* `TangleGeneral.Higher.SaddleSource.exists_rowFrame_eq_axis`: the planes hold the axes.
* `TangleGeneral.Higher.SaddleSource.eq_zero_of_coord_eq_zero`: coordinates on the tangent planes.
-/

open CategoryTheory Opposite Set Function HigherBord
open scoped ContDiff InnerProductSpace

noncomputable section

namespace TangleGeneral.Higher

/-- The pairing of box coordinates is that of their Euclidean vectors. -/
theorem sum_mul_eq_inner {N : ℕ} (u w : Fin N → ℝ) :
    ∑ i, u i * w i = ⟪euclidVectorL N u, euclidVectorL N w⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  simp [euclidVectorL_inr, mul_comm]

/-- The projections at the centres are symmetrical. -/
theorem sum_centreProj_mul {n d l : ℕ} {K : Fin (d + 1) → ℕ}
    (σ : PBordSimplex 0 n (d + 1) K l) (c : ExtSimplex l → Fin (d + 1) → ℝ) (s : ExtSimplex l)
    (u w : Fin (d + 1) → ℝ) :
    ∑ i, centreProj σ c s u i * w i = ∑ i, u i * centreProj σ c s w i := by
  simp only [sum_mul_eq_inner, euclidVectorL_centreProj]
  exact Submodule.inner_starProjection_left_eq_right _ _ _

variable (X : SSet.{0}) (k n j : ℕ) (K : Fin (k + (n + 1)) → ℕ)

/-- **The families from which small saddles are cut**: centred families on whose tangent planes at
the centres the rows take all values, with frames of these planes, all natural. -/
structure SaddleSource where
  /-- The families. -/
  family : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L →
    PBordSimplex 0 (n + 1) (k + (n + 1)) K L.unop.len
  /-- Their centres. -/
  centre : ∀ ⦃L : SimplexCategoryᵒᵖ⦄,
    X.obj L → ExtSimplex L.unop.len → Fin (k + (n + 1)) → ℝ
  /-- They are centred. -/
  isCentred : ∀ ⦃L⦄ (x : X.obj L), IsCentredFamily (d := k + n) (family x) (centre x)
  /-- The rows take all values on the tangent planes at the centres. -/
  exists_row : ∀ ⦃L⦄ (x : X.obj L) (s : ExtSimplex L.unop.len) (w : Fin (k + (n + 1)) → ℝ),
    ∃ v ∈ verticalSpace (family x).M ((0 : Fin 0 → ℝ), centre x s, s),
      rowProj k n j v.2 = rowProj k n j w
  /-- Frames of the tangent planes at the centres. -/
  frame : ∀ ⦃L : SimplexCategoryᵒᵖ⦄,
    X.obj L → ExtSimplex L.unop.len → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)
  /-- They move continuously. -/
  continuous_frame : ∀ ⦃L⦄ (x : X.obj L), Continuous (frame x)
  /-- They are injective. -/
  injective_frame : ∀ ⦃L⦄ (x : X.obj L) (s), Injective (frame x s)
  /-- Their values are tangent. -/
  frame_mem : ∀ ⦃L⦄ (x : X.obj L) (s) (v : Fin (n + 1) → ℝ),
    ((0 : Fin 0 → ℝ), frame x s v) ∈ verticalSpace (family x).M ((0 : Fin 0 → ℝ), centre x s, s)
  /-- The families pull back. -/
  family_map : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : X.obj L),
    family (X.map f x) = (family x).spatial f.unop.toOrderHom
  /-- The centres pull back. -/
  centre_map : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : X.obj L),
    centre (X.map f x) = centre x ∘ ExtSimplex.map f.unop.toOrderHom
  /-- The frames pull back. -/
  frame_map : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : X.obj L),
    frame (X.map f x) = frame x ∘ ExtSimplex.map f.unop.toOrderHom

namespace SaddleSource

variable {X k n j K} (D : SaddleSource X k n j K) {L : SimplexCategoryᵒᵖ} (x : X.obj L)
  (s : ExtSimplex L.unop.len)

/-- The projection onto the tangent plane at the centre. -/
def tangentProj : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  centreProj (d := k + n) (D.family x) (D.centre x) s

/-- It fixes the tangent vectors. -/
theorem tangentProj_of_mem {v : (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ)}
    (hv : v ∈ verticalSpace (D.family x).M ((0 : Fin 0 → ℝ), D.centre x s, s)) :
    D.tangentProj x s v.2 = v.2 :=
  centreProj_of_mem (d := k + n) hv

/-- The tangent planes carry all values of the rows. -/
theorem isRowPlane : IsRowPlane j (D.tangentProj x s) where
  idempotent := centreProj_centreProj (d := k + n) s
  symmetric := sum_centreProj_mul (d := k + n) (D.family x) (D.centre x) s
  last := centreProj_apply_last (d := k + n) ((D.isCentred x).horizontal s)
  exists_row w := by
    obtain ⟨v, hv, hvw⟩ := D.exists_row x s w
    exact ⟨v.2, D.tangentProj_of_mem x s hv, hvw⟩

/-- The frames are fixed. -/
theorem tangentProj_frame (v : Fin (n + 1) → ℝ) :
    D.tangentProj x s (D.frame x s v) = D.frame x s v :=
  D.tangentProj_of_mem x s (v := ((0 : Fin 0 → ℝ), D.frame x s v)) (D.frame_mem x s v)

/-- The frames span the tangent planes. -/
theorem exists_frame_eq {u : Fin (k + (n + 1)) → ℝ} (hu : D.tangentProj x s u = u) :
    ∃ v, D.frame x s v = u := by
  let T := verticalSpace (D.family x).M ((0 : Fin 0 → ℝ), D.centre x s, s)
  let e : (Fin (n + 1) → ℝ) →ₗ[ℝ] T :=
    LinearMap.codRestrict T ((LinearMap.inr ℝ (Fin 0 → ℝ) _).comp (D.frame x s).toLinearMap)
      (D.frame_mem x s)
  have he : Injective e := fun v w h ↦ D.injective_frame x s (congrArg (fun a ↦ a.1.2) h)
  have hdim : Module.finrank ℝ (Fin (n + 1) → ℝ) = Module.finrank ℝ T :=
    (Module.finrank_fin_fun ℝ).trans
      ((D.family x).finrank_verticalSpace ((D.isCentred x).mem s)).symm
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 he
    ⟨((0 : Fin 0 → ℝ), D.tangentProj x s u), centreProj_mem (d := k + n) s u⟩
  exact ⟨v, (congrArg (fun a ↦ a.1.2) hv).trans hu⟩

/-- The tangent projections move smoothly. -/
theorem isSmooth_tangentProj : ExtSimplex.IsSmooth (D.tangentProj x) :=
  isSmooth_centreProj_of_mem (d := k + n) (D.isCentred x).smooth (D.isCentred x).mem

/-- The tangent projections pull back. -/
theorem tangentProj_map {L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (t : ExtSimplex L'.unop.len) :
    D.tangentProj (X.map f x) t = D.tangentProj x (ExtSimplex.map f.unop.toOrderHom t) := by
  refine centreProj_congr (d := k + n) ?_
  rw [D.family_map, D.centre_map]
  exact (D.family x).verticalSpace_spatial f.unop.toOrderHom
    ((0 : Fin 0 → ℝ), D.centre x (ExtSimplex.map f.unop.toOrderHom t), t)
    ((D.isCentred x).mem (ExtSimplex.map f.unop.toOrderHom t))

/-- The companions move continuously. -/
theorem continuous_rowPlaneProj : Continuous fun t ↦ rowPlaneProj j (D.tangentProj x t) :=
  continuous_iff_continuousAt.2 fun t ↦ (D.isRowPlane x t).contDiffAt_rowPlaneProj.continuousAt.comp
    (ExtSimplex.IsSmooth.continuous (D.isSmooth_tangentProj x)).continuousAt

/-- The change from the projected frame to a projected map. -/
def frameChange (G : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  (leftInverse ((rowPlaneProj j (D.tangentProj x s)).comp (D.frame x s))).comp
    ((rowPlaneProj j (D.tangentProj x s)).comp G)

/-- **The maps whose projections are near the projected frames.** -/
def frameMargins : SmoothMargins X ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) where
  Allows _ x s G := ‖D.frameChange x s G - 1‖ < 1
  map_iff _ _ f x s G := by
    simp only [frameChange, D.tangentProj_map, D.frame_map, comp_apply]
  isOpen L x := by
    refine isOpen_lt (Continuous.norm (Continuous.sub ?_ continuous_const)) continuous_const
    have he : Continuous fun t ↦ (rowPlaneProj j (D.tangentProj x t)).comp (D.frame x t) :=
      (D.continuous_rowPlaneProj x).clm_comp (D.continuous_frame x)
    have hi : Continuous fun t ↦
        leftInverse ((rowPlaneProj j (D.tangentProj x t)).comp (D.frame x t)) :=
      continuous_iff_continuousAt.2 fun t ↦ ContinuousAt.comp (g := leftInverse)
        (f := fun t ↦ (rowPlaneProj j (D.tangentProj x t)).comp (D.frame x t))
        (contDiffAt_leftInverse ((D.isRowPlane x t).injective_rowPlaneProj_comp
          (D.injective_frame x t) (D.tangentProj_frame x t))).continuousAt he.continuousAt
    exact (hi.comp continuous_fst).clm_comp
      (((D.continuous_rowPlaneProj x).comp continuous_fst).clm_comp continuous_snd)
  convex _ x s := fun G hG G' hG' a b ha hb hab ↦ by
    show ‖D.frameChange x s (a • G + b • G') - 1‖ < 1
    have e : D.frameChange x s (a • G + b • G') - 1 =
        a • (D.frameChange x s G - 1) + b • (D.frameChange x s G' - 1) := by
      obtain rfl : b = 1 - a := by linarith
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [frameChange, ContinuousLinearMap.comp_apply, add_apply, smul_apply, sub_apply,
        map_add, map_smul]
      module
    rw [e]
    exact mem_ball_zero_iff.1 (convex_ball _ _ (mem_ball_zero_iff.2 hG) (mem_ball_zero_iff.2 hG')
      ha hb hab)
  exists_allows _ x s := ⟨D.frame x s, by
    have h : D.frameChange x s (D.frame x s) = 1 := ContinuousLinearMap.ext fun v ↦
      leftInverse_apply ((D.isRowPlane x s).injective_rowPlaneProj_comp (D.injective_frame x s)
        (D.tangentProj_frame x s)) v
    simp [h]⟩

variable {x} (w : D.frameMargins.marked.obj L)

/-- **The chosen frames of the companions.** -/
def rowFrame : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  (rowPlaneProj j (D.tangentProj w.1.1 s)).comp (w.1.2 s)

/-- They are frames. -/
theorem injective_rowFrame : Injective (D.rowFrame s w) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ norm_le_zero_iff.1 ?_
  have h0 : D.frameChange w.1.1 s (w.1.2 s) v = 0 := by
    show leftInverse ((rowPlaneProj j (D.tangentProj w.1.1 s)).comp (D.frame w.1.1 s))
      (D.rowFrame s w v) = 0
    rw [hv, map_zero]
  have h := (D.frameChange w.1.1 s (w.1.2 s) - 1).le_opNorm v
  rw [sub_apply, h0, one_apply_eq_self, zero_sub, norm_neg] at h
  nlinarith [norm_nonneg v,
    show ‖D.frameChange w.1.1 s (w.1.2 s) - 1‖ < 1 from w.2.2 s]

/-- Their values are horizontal. -/
theorem rowFrame_last (v : Fin (n + 1) → ℝ) : D.rowFrame s w v (Fin.last (k + n)) = 0 :=
  (D.isRowPlane w.1.1 s).rowPlaneProj_last _

/-- They span the companions. -/
theorem exists_rowFrame_eq (u : Fin (k + (n + 1)) → ℝ) :
    ∃ v, D.rowFrame s w v = rowPlaneProj j (D.tangentProj w.1.1 s) u :=
  (D.isRowPlane w.1.1 s).exists_comp_eq (D.injective_frame w.1.1 s)
    (D.tangentProj_frame w.1.1 s) (D.injective_rowFrame s w)
    (fun _ hu ↦ D.exists_frame_eq w.1.1 s hu) u

/-- **They hold the axes of the rows.** -/
theorem exists_rowFrame_eq_axis {i : Fin (k + (n + 1))} (hi : IsRowCoord k n j i) :
    ∃ v, D.rowFrame s w v = Pi.single i 1 := by
  obtain ⟨u, -, hu⟩ := (D.isRowPlane w.1.1 s).exists_axis hi
  exact hu ▸ D.exists_rowFrame_eq s w u

/-- **Their coordinates are injective on the tangent planes.** -/
theorem eq_zero_of_coord_eq_zero {u : (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ)}
    (hu : u ∈ verticalSpace (D.family w.1.1).M ((0 : Fin 0 → ℝ), D.centre w.1.1 s, s))
    (h0 : leftInverse (D.rowFrame s w) u.2 = 0) : u = 0 :=
  Prod.ext (Subsingleton.elim _ _)
    ((D.isRowPlane w.1.1 s).eq_zero_of_leftInverse_eq_zero (D.injective_rowFrame s w)
      (D.exists_rowFrame_eq s w) (D.tangentProj_of_mem w.1.1 s hu) h0)

/-- **They move smoothly.** -/
theorem isSmooth_rowFrame : ExtSimplex.IsSmooth fun t ↦ D.rowFrame t w := by
  obtain ⟨G, hG, hG'⟩ := w.2.1
  refine ⟨fun y ↦ (rowPlaneProj j (D.tangentProj w.1.1 (toSimplex y))).comp (G (toSimplex y).1),
    contDiff_iff_contDiffAt.2 fun y ↦ ContDiffAt.clm_comp ?_
      (hG.comp contDiff_toSimplex).contDiffAt, fun t ↦ ?_⟩
  · exact ContDiffAt.comp (g := rowPlaneProj j)
      (f := fun y ↦ D.tangentProj w.1.1 (toSimplex y)) y
      ((D.isRowPlane w.1.1 (toSimplex y)).contDiffAt_rowPlaneProj)
      (contDiff_toSimplex_of_isSmooth (D.isSmooth_tangentProj w.1.1)).contDiffAt
  · simp only [rowFrame, toSimplex_val, hG' t]

/-- **They are natural.** -/
theorem rowFrame_map {L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (t : ExtSimplex L'.unop.len) :
    D.rowFrame t (D.frameMargins.marked.map f w) =
      D.rowFrame (ExtSimplex.map f.unop.toOrderHom t) w :=
  congrArg (fun P ↦ (rowPlaneProj j P).comp (w.1.2 (ExtSimplex.map f.unop.toOrderHom t)))
    (D.tangentProj_map w.1.1 f t)

end SaddleSource

end TangleGeneral.Higher
