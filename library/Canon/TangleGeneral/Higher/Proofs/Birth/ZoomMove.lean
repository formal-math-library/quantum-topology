import Canon.TangleGeneral.Generation.Proofs.BoxmoveFamily
import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenBoxed
import Canon.TangleGeneral.Higher.Proofs.Birth.MoveOfCoordinates
import Canon.TangleGeneral.Higher.Proofs.Birth.MovedStart
import Canon.TangleGeneral.Higher.Proofs.Birth.TriangularCut

/-!
# Zooms as isotopies

A smooth choice of a shift and a positive size for each coordinate moves the positions
affinely, coordinate by coordinate, from the identity at the stage zero to the zoom at the stage
one.  Boxes go along exactly, so the intervals pulled back cut wherever the old ones do.

## Main definitions

* `TangleGeneral.Higher.stageScale`: a scale at each stage, one at the first.
* `TangleGeneral.Higher.zoomMove`: the isotopy.
* `TangleGeneral.Higher.zoomIntervals`: the intervals pulled back.
* `TangleGeneral.Higher.zoomValued`, `TangleGeneral.Higher.zoomLabelled`: a family with labels
  zoomed, its values following by a given map or by an action.

## Main results

* `TangleGeneral.Higher.mem_boxFamily_zoomIntervals`: boxes go into boxes.
* `TangleGeneral.Higher.isCutInto_zoomMove`: cuts come back.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open TangleGeneral.Generation (AmbientMove BoxMove positionCoords)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous (Plane markProj)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {d l : ℕ}

/-- The scale at each stage, one at the first. -/
def stageScale (T : (Fin (l + 1) → ℝ) → ℝ) (w : (Fin (l + 1) → ℝ) × ℝ) : ℝ :=
  1 + Real.smoothTransition w.2 * (T w.1 - 1)

/-- It is positive where the scales are. -/
theorem stageScale_pos {T : (Fin (l + 1) → ℝ) → ℝ} (hT : ∀ w, 0 < T w)
    (w : (Fin (l + 1) → ℝ) × ℝ) : 0 < stageScale T w := by
  have h₀ := Real.smoothTransition.nonneg w.2
  have h₁ := Real.smoothTransition.le_one w.2
  simp only [stageScale]
  rcases h₀.eq_or_lt with h | h
  · simp [← h]
  · linarith [mul_pos h (hT w.1)]

/-- It is smooth. -/
theorem contDiff_stageScale {T : (Fin (l + 1) → ℝ) → ℝ} (hT : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (stageScale T) :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_snd).mul
    ((hT.comp contDiff_fst).sub contDiff_const))

variable (b a : (Fin (l + 1) → ℝ) → Fin d → ℝ)

/-- The zoom by the shifts `b` and the sizes `a` at each stage, the identity at the first. -/
def zoomStage (q : (Fin d → ℝ) × ((Fin (l + 1) → ℝ) × ℝ)) (i : Fin d) : ℝ :=
  Real.smoothTransition q.2.2 * b q.2.1 i + stageScale (fun w ↦ a w i) q.2 * q.1 i

/-- Its inverse. -/
def unzoomStage (q : (Fin d → ℝ) × ((Fin (l + 1) → ℝ) × ℝ)) (i : Fin d) : ℝ :=
  (q.1 i - Real.smoothTransition q.2.2 * b q.2.1 i) / stageScale (fun w ↦ a w i) q.2

variable {b a} (hb : ContDiff ℝ ∞ b) (ha : ContDiff ℝ ∞ a) (hpos : ∀ w i, 0 < a w i)

/-- **The zoom as an isotopy**, pulling back by `zoomStage`. -/
def zoomMove : AmbientMove 0 d l :=
  have hs : ∀ i, ContDiff ℝ ∞ fun q : (Fin d → ℝ) × ((Fin (l + 1) → ℝ) × ℝ) ↦
      stageScale (fun w ↦ a w i) q.2 := fun i ↦
    (contDiff_stageScale (contDiff_pi.1 ha i)).comp contDiff_snd
  have hbq : ∀ i, ContDiff ℝ ∞ fun q : (Fin d → ℝ) × ((Fin (l + 1) → ℝ) × ℝ) ↦
      Real.smoothTransition q.2.2 * b q.2.1 i := fun i ↦
    (Real.smoothTransition.contDiff.comp (contDiff_snd.comp contDiff_snd)).mul
      ((contDiff_pi.1 hb i).comp (contDiff_fst.comp contDiff_snd))
  have hy : ∀ i, ContDiff ℝ ∞ fun q : (Fin d → ℝ) × ((Fin (l + 1) → ℝ) × ℝ) ↦ q.1 i :=
    fun i ↦ (contDiff_apply ℝ ℝ i).comp contDiff_fst
  AmbientMove.ofCoordinates (unzoomStage b a) (zoomStage b a)
    (contDiff_pi.2 fun i ↦ ((hy i).sub (hbq i)).div (hs i)
      fun q ↦ (stageScale_pos (fun w ↦ hpos w i) q.2).ne')
    (contDiff_pi.2 fun i ↦ (hbq i).add ((hs i).mul (hy i)))
    (fun y w ↦ funext fun i ↦ by
      have h := (stageScale_pos (fun w ↦ hpos w i) w).ne'
      simp only [zoomStage, unzoomStage]
      field_simp
      ring)
    (fun y w ↦ funext fun i ↦ by
      have h := (stageScale_pos (fun w ↦ hpos w i) w).ne'
      simp only [zoomStage, unzoomStage]
      field_simp
      ring)
    fun y w ↦ funext fun i ↦ by simp [zoomStage, stageScale, Real.smoothTransition.zero]

/-- The zoom of the boxes with these shifts and sizes. -/
def boxZoom : BoxMove d l :=
  BoxMove.zoom (fun i s ↦ b s.1 i) (fun i s ↦ a s.1 i)
    (fun i ↦ ⟨fun w ↦ b w i, contDiff_pi.1 hb i, fun _ ↦ rfl⟩)
    (fun i ↦ ⟨fun w ↦ a w i, contDiff_pi.1 ha i, fun _ ↦ rfl⟩) fun i s ↦ hpos s.1 i

/-- **It pulls back by the zoom of the boxes.** -/
theorem pullback_zoomMove (x : Total 0 d l) :
    (zoomMove hb ha hpos).pullback x = (boxZoom hb ha hpos).pullback x := by
  rw [zoomMove, AmbientMove.pullback_ofCoordinates]
  refine Prod.ext rfl (Prod.ext (funext fun i ↦ ?_) rfl)
  simp [boxZoom, BoxMove.pullback, BoxMove.zoom, zoomStage, stageScale,
    Real.smoothTransition.one]

variable {K : Fin d → ℕ}

/-- The intervals pulled back by the zoom. -/
def zoomIntervals (I : ∀ i, IntSimplex (K i) l) (i : Fin d) : IntSimplex (K i) l :=
  (boxZoom hb ha hpos).intervals I i

/-- **Boxes go into boxes.** -/
theorem mem_boxFamily_zoomIntervals (I : ∀ i, IntSimplex (K i) l) (x : Total 0 d l) :
    x.2 ∈ boxFamily (zoomIntervals hb ha hpos I) ↔
      ((zoomMove hb ha hpos).pullback x).2 ∈ boxFamily I := by
  rw [pullback_zoomMove]
  exact (boxZoom hb ha hpos).mem_boxFamily_intervals I x

/-- **Cuts come back** along a zoom. -/
theorem isCutInto_zoomMove {n : ℕ} (ρ : PBordSimplex 0 n d K l) :
    (zoomMove hb ha hpos).IsCutInto ρ (zoomIntervals hb ha hpos ρ.I) := by
  intro i j x hx _ h₁ h₂
  refine AmbientMove.isSubmersiveOnAt_cutProj_pullback _ ρ (fun y y' hy ↦ ?_) ?_
  · have hy' : y.2.2.1 = y'.2.2.1 := congrArg Subtype.val hy
    simp only [pullback_zoomMove, boxZoom, BoxMove.pullback, BoxMove.zoom, hy']
    refine forall₂_congr fun r _ ↦ ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
    exact mul_left_cancel₀ (hpos y'.2.2.1 r).ne' (add_left_cancel h)
  · have hm := (boxZoom hb ha hpos).strictMono i x.2.2
    refine ρ.cut_submersive i j _ hx ?_ ?_
    · rw [pullback_zoomMove]
      exact ((boxZoom hb ha hpos).toFun_inv i x.2.2 _).ge.trans (hm.monotone h₁)
    · rw [pullback_zoomMove]
      exact (hm.monotone h₂).trans ((boxZoom hb ha hpos).toFun_inv i x.2.2 _).le

/-- **No shift and no rescaling move nothing.** -/
theorem zoomMove_toFun_of_eq {s : ExtSimplex l} (hb₀ : b s.1 = 0) (ha₁ : a s.1 = 1) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin d)) : (zoomMove hb ha hpos).toFun s t v = v :=
  (positionCoords 0 d).injective (Prod.ext (Subsingleton.elim _ _) (funext fun i ↦ by
    simp [zoomMove, AmbientMove.ofCoordinates, zoomStage, stageScale, hb₀, ha₁]))

/-- **It restricts along maps of vertices** to the zoom of the restricted shifts and sizes. -/
theorem zoomMove_spatial {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) :
    (zoomMove hb ha hpos).spatial f =
      zoomMove (hb.comp (ExtSimplex.pushforward f).contDiff)
        (ha.comp (ExtSimplex.pushforward f).contDiff) fun _ ↦ hpos _ :=
  AmbientMove.ext rfl rfl

/-- Shifts and sizes equal over the simplex give one zoom and one family of intervals. -/
theorem zoomMove_congr {b' a' : (Fin (l + 1) → ℝ) → Fin d → ℝ} (hb' : ContDiff ℝ ∞ b')
    (ha' : ContDiff ℝ ∞ a') (hpos' : ∀ w i, 0 < a' w i) (eb : ∀ s : ExtSimplex l, b s.1 = b' s.1)
    (ea : ∀ s : ExtSimplex l, a s.1 = a' s.1) {I I' : ∀ i, IntSimplex (K i) l} (eI : I = I') :
    zoomMove hb ha hpos = zoomMove hb' ha' hpos' ∧
      zoomIntervals hb ha hpos I = zoomIntervals hb' ha' hpos' I' := by
  subst eI
  refine ⟨AmbientMove.ext (funext₃ fun s t v ↦ ?_) (funext₃ fun s t v ↦ ?_), ?_⟩
  · exact congrArg (fun y ↦ (positionCoords 0 d).symm (0, y))
      (funext fun i ↦ by simp [zoomStage, stageScale, eb s, ea s])
  · exact congrArg (fun y ↦ (positionCoords 0 d).symm (0, y))
      (funext fun i ↦ by simp [unzoomStage, stageScale, eb s, ea s])
  · have e : boxZoom hb ha hpos = boxZoom hb' ha' hpos' := BoxMove.ext (funext₃ fun i s t ↦ by
      simp [boxZoom, BoxMove.zoom, eb s, ea s])
    exact funext fun i ↦ congrArg (fun φ : BoxMove d l ↦ φ.intervals I i) e

section Choice

variable {k n : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X] {π : C(X, Plane k n)}

/-- A family with labels zoomed into the intervals pulled back, the values following by a given
map. -/
def zoomValued {l : ℕ} {b a : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ} (hb : ContDiff ℝ ∞ b)
    (ha : ContDiff ℝ ∞ a) (hpos : ∀ w i, 0 < a w i)
    (act : C((EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) × ExtSimplex l) × V, V))
    {K : Fin (k + n) → ℕ}
    (ρ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l) :
    LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l :=
  (zoomMove hb ha hpos).moveLabelled ρ (zoomIntervals hb ha hpos ρ.I)
    (fun x ↦ (mem_boxFamily_zoomIntervals hb ha hpos ρ.I x).1)
    (isCutInto_zoomMove hb ha hpos ρ.toPBordSimplex) act

/-- **A family with labels zoomed**, into the intervals pulled back. -/
def zoomLabelled {l : ℕ} {b a : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ} (hb : ContDiff ℝ ∞ b)
    (ha : ContDiff ℝ ∞ a) (hpos : ∀ w i, 0 < a w i) (α : TwistAction k n V)
    {K : Fin (k + n) → ℕ}
    (ρ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l) :
    LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l :=
  zoomValued hb ha hpos ((zoomMove hb ha hpos).followValue α) ρ

end Choice

end TangleGeneral.Higher
