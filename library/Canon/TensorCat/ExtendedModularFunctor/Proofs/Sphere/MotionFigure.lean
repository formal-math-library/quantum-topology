/-
Figures of ribbons carried along paths of blocks as images of vertical ribbons under motions.
-/
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Lemmas.RibbonGraph.TubeCalculus
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.BallMotion

/-!
# Figures of motions

A figure made of ribbons carried along paths of blocks is the image of vertical ribbons under a
motion as soon as the motion takes each point along its path and its derivative keeps the
direction of the framing.

## Main definitions

* `BordismPresentation.ModularFunctor.pathFigure`: ribbons carried along paths of blocks.

## Main results

* `BordismPresentation.ModularFunctor.cylinder_map_congr`.
* `BordismPresentation.ModularFunctor.pathFigure_eq_map_motionMap`.
-/

open scoped ContDiff Topology
open Set Filter CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C]

/-- Two maps of space give vertical ribbons one image when they agree on them and the images of
the framings differ by positive factors and tangent vectors. -/
theorem cylinder_map_congr (A : Boundary C) {f g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hpt : ∀ a ∈ A.pts, ∀ t ∈ Icc (0 : ℝ) 1, f (a.1.1, a.1.2, t) = g (a.1.1, a.1.2, t))
    (hv : ∀ a ∈ A.pts, ∀ t ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), ∃ e : ℝ,
      fderiv ℝ f (a.1.1, a.1.2, t) (a.2.1.1, a.2.1.2, 0) =
        c • fderiv ℝ g (a.1.1, a.1.2, t) (a.2.1.1, a.2.1.2, 0) +
          e • fderiv ℝ g (a.1.1, a.1.2, t) (0, 0, 1)) :
    A.cylinder.map f = A.cylinder.map g := by
  -- the velocities agree
  have hT : ∀ a ∈ A.pts, ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ f (a.1.1, a.1.2, t) (0, 0, 1) =
      fderiv ℝ g (a.1.1, a.1.2, t) (0, 0, 1) := by
    intro a ha t ht
    have hγ : HasDerivAt (fun τ : ℝ => ((a.1.1, a.1.2, τ) : ℝ × ℝ × ℝ)) (0, 0, 1) t :=
      (hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk (hasDerivAt_id t))
    have h1 := ((hf _).hasFDerivAt.comp_hasDerivAt t hγ).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    have h2 := ((hg _).hasFDerivAt.comp_hasDerivAt t hγ).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ h1
      (h2.congr (fun τ hτ => hpt a ha τ hτ) (hpt a ha t ht))
  have hlin : ∀ (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (v : ℝ × ℝ) (y w : ℝ),
      L (y * v.1, y * v.2, w) = y • L (v.1, v.2, 0) + w • L (0, 0, 1) := fun L v y w => by
    rw [← L.map_smul, ← L.map_smul, ← L.map_add]
    simp
  have htan : ∀ (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (x : ℝ),
      L (0, 0, x) = x • L (0, 0, 1) := fun L x => by
    rw [← L.map_smul]
    simp
  refine Prod.ext (Subset.antisymm ?_ ?_) ?_
  · rintro _ ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    obtain ⟨c, hc, e, he⟩ := hv a ha t ht
    refine ⟨_, ⟨a, ha, t, ht, x, hx, y * c, mul_pos hy hc, y * e + w, rfl⟩, ?_⟩
    simp only [hlin _ a.2.1, htan _ (x * outward a.2.2.2), hT a ha t ht, he, hpt a ha t ht,
      Prod.mk.injEq, true_and]
    exact ⟨by module, trivial⟩
  · rintro _ ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    obtain ⟨c, hc, e, he⟩ := hv a ha t ht
    refine ⟨_, ⟨a, ha, t, ht, x, hx, y / c, div_pos hy hc, w - y / c * e, rfl⟩, ?_⟩
    simp only [hlin _ a.2.1, htan _ (x * outward a.2.2.2), hT a ha t ht, he, hpt a ha t ht,
      Prod.mk.injEq, true_and]
    refine ⟨?_, trivial⟩
    match_scalars <;> field_simp
    ring
  · show _ '' (∅ : Set _) = _ '' (∅ : Set _)
    simp

/-- A derivative in a direction is that along the line. -/
theorem fderiv_apply_of_hasDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p u : E} (hf : DifferentiableAt ℝ f p)
    {d : F} (h : HasDerivAt (fun s : ℝ => f (p + s • u)) d 0) : fderiv ℝ f p u = d := by
  have hl : HasDerivAt (fun s : ℝ => p + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add p
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).unique h

theorem contDiff_motionMap {φ : ℝ → ℂ → ℂ}
    (h : ContDiff ℝ ∞ fun p : ℝ × ℂ => φ p.1 p.2) : ContDiff ℝ ∞ (motionMap φ) := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => facePlane (φ p.2.2 (faceCoord (p.1, p.2.1))) :=
    contDiff_facePlane.comp (h.comp (contDiff_snd.snd.prodMk
      (contDiff_faceCoord.comp (contDiff_fst.prodMk contDiff_snd.fst))))
  exact hc.fst.prodMk (hc.snd.prodMk contDiff_snd.snd)

/-- The derivative of a motion in a horizontal direction. -/
theorem fderiv_motionMap_horizontal {φ : ℝ → ℂ → ℂ}
    (h : ContDiff ℝ ∞ fun p : ℝ × ℂ => φ p.1 p.2) (q v : ℝ × ℝ) (t : ℝ) :
    fderiv ℝ (motionMap φ) (q.1, q.2, t) (v.1, v.2, 0) =
      ((planeLin (fderiv ℝ (φ t) (faceCoord q) (faceLin v))).1,
        (planeLin (fderiv ℝ (φ t) (faceCoord q) (faceLin v))).2, 0) := by
  refine fderiv_apply_of_hasDerivAt ((contDiff_motionMap h).differentiable (by simp) _) ?_
  have hφ : ContDiff ℝ ∞ (φ t) := h.comp (contDiff_const.prodMk contDiff_id)
  have hl : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have hc : HasDerivAt (fun s : ℝ => facePlane (φ t (faceCoord (q + s • v))))
      (planeLin (fderiv ℝ (φ t) (faceCoord q) (faceLin v))) 0 :=
    (hasFDerivAt_facePlane _).comp_hasDerivAt 0 (((hφ.differentiable (by simp)
      (faceCoord q)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasFDerivAt_faceCoord q).comp_hasDerivAt_of_eq 0 hl (by simp)) (by simp)))
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hc
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hc
  refine (hfst.prodMk (hsnd.prodMk (hasDerivAt_const (0 : ℝ) t))).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_)
  have e : ((q.1 + s * v.1, q.2 + s * v.2) : ℝ × ℝ) = q + s • v := rfl
  simp [motionMap, e]

/-- The derivative of a path of blocks in a horizontal direction. -/
theorem fderiv_tube_horizontal {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) (q v : ℝ × ℝ) (t : ℝ) :
    fderiv ℝ (Block.tube P) (q.1, q.2, t) (v.1, v.2, 0) =
      (((P t).lin v).1, ((P t).lin v).2, 0) := by
  refine fderiv_apply_of_hasDerivAt ((Block.contDiff_tube hP).differentiable (by simp) _) ?_
  have hc : HasDerivAt (fun s : ℝ => (P t).app q + s • (P t).lin v) ((P t).lin v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((P t).lin v)).const_add ((P t).app q)
  have hfun : (fun s : ℝ => Block.tube P (((q.1, q.2, t) : ℝ × ℝ × ℝ) + s • (v.1, v.2, (0 : ℝ)))) =
      fun s => (((P t).app q + s • (P t).lin v).1, ((P t).app q + s • (P t).lin v).2, t) := by
    funext s
    simp only [Block.tube, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Block.app_fst, Block.app_snd, Block.lin_fst, Block.lin_snd, mul_zero, add_zero,
      Prod.mk.injEq, and_true]
    constructor <;> ring
  rw [hfun]
  exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hc).prodMk
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hc).prodMk
      (hasDerivAt_const (0 : ℝ) t))

/-- A ribbon carried along a path of blocks is the image of the vertical one under a motion which
takes its point along the path and keeps the direction of its framing. -/
theorem tubeFigure_eq_map_motionMap (a : C × Bool) {P : ℝ → Block} (hP : ContDiff ℝ ∞ P)
    {φ : ℝ → ℂ → ℂ} (hφ : ContDiff ℝ ∞ fun p : ℝ × ℂ => φ p.1 p.2)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, φ t (faceCoord ((P 0).app (1 / 2, 1 / 2))) =
      faceCoord ((P t).app (1 / 2, 1 / 2)))
    (hframe : ∀ t ∈ Icc (0 : ℝ) 1, ∃ r > (0 : ℝ),
      fderiv ℝ (φ t) (faceCoord ((P 0).app (1 / 2, 1 / 2))) (faceLin ((P 0).lin (1, 0))) =
        r • faceLin ((P t).lin (1, 0))) :
    (RibbonDiagramB.point a).tubeFigure P =
      ((RibbonDiagramB.point a).tubeFigure fun _ => P 0).map (motionMap φ) := by
  have d1 : Differentiable ℝ (Block.tube fun _ => P 0) :=
    (Block.contDiff_tube_const _).differentiable (by simp)
  have d2 : Differentiable ℝ (motionMap φ) :=
    (contDiff_motionMap hφ).differentiable (by simp)
  rw [Boundary.tubeFigure, Boundary.tubeFigure, Figure.map_map d1 d2]
  refine cylinder_map_congr _ ((Block.contDiff_tube hP).differentiable (by simp)) (d2.comp d1)
    ?_ ?_
  · rintro b (rfl : b = _) t ht
    simp only [Function.comp_apply, Block.tube, motionMap]
    rw [hpos t ht, facePlane_faceCoord]
  · rintro b (rfl : b = _) t ht
    obtain ⟨r, hr, he⟩ := hframe t ht
    refine ⟨r⁻¹, inv_pos.2 hr, 0, ?_⟩
    have hg : fderiv ℝ (motionMap φ ∘ Block.tube fun _ => P 0) (1 / 2, 1 / 2, t) (1, 0, 0) =
        ((r • (P t).lin (1, 0)).1, (r • (P t).lin (1, 0)).2, 0) := by
      rw [fderiv_comp _ (d2 _) (d1 _), ContinuousLinearMap.comp_apply,
        fderiv_tube_horizontal contDiff_const (1 / 2, 1 / 2) (1, 0) t]
      refine (fderiv_motionMap_horizontal hφ ((P 0).app (1 / 2, 1 / 2)) ((P 0).lin (1, 0))
        t).trans ?_
      rw [he, faceLin_apply]
      simp
    rw [zero_smul, add_zero, fderiv_tube_horizontal hP (1 / 2, 1 / 2) (1, 0) t, hg]
    simp [Prod.smul_def, inv_mul_cancel₀ hr.ne', ← mul_assoc]

/-- Ribbons carried along paths of blocks. -/
def pathFigure (L : List ((ℝ → Block) × C × Bool)) : Figure C :=
  ⨆ z ∈ L, (RibbonDiagramB.point z.2).tubeFigure z.1

theorem pathFigure_nil : pathFigure ([] : List ((ℝ → Block) × C × Bool)) = ⊥ := by
  simp [pathFigure]

theorem pathFigure_cons (z : (ℝ → Block) × C × Bool) (L : List ((ℝ → Block) × C × Bool)) :
    pathFigure (z :: L) = (RibbonDiagramB.point z.2).tubeFigure z.1 ⊔ pathFigure L := by
  simp [pathFigure, iSup_or, iSup_sup_eq]

/-- The vertical ribbons over a row. -/
theorem cylinder_boundary (X : FreeMonoidalCategory (C × Bool)) :
    (RibbonDiagramB.boundary X).cylinder =
      pathFigure (((RibbonDiagramB.places X).zip (RibbonDiagramB.ends X)).map
        fun z => ((fun _ => z.1), z.2)) := by
  rw [Boundary.cylinder_eq_iSup
    (κ := {z // z ∈ (RibbonDiagramB.places X).zip (RibbonDiagramB.ends X)})
    (fun z => RibbonDiagramB.point z.1.2) (fun z => z.1.1)
    (by rw [RibbonDiagramB.boundary_pts_eq, iUnion_subtype]), pathFigure]
  refine le_antisymm (iSup_le fun z => ?_) (iSup₂_le fun z hz => ?_)
  · exact le_iSup₂_of_le _ (List.mem_map_of_mem z.2) le_rfl
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    exact le_iSup_of_le ⟨y, hy⟩ le_rfl

/-- Moving by a fixed block. -/
theorem pathFigure_map_tube (m : Block) {L : List ((ℝ → Block) × C × Bool)}
    (hL : ∀ z ∈ L, ContDiff ℝ ∞ z.1) :
    (pathFigure L).map (Block.tube fun _ => m) =
      pathFigure (L.map fun z => ((fun t => m.comp (z.1 t)), z.2)) := by
  induction L with
  | nil => simp [pathFigure_nil, Figure.map]; rfl
  | cons z L ih =>
    rw [List.map_cons, pathFigure_cons, pathFigure_cons, Figure.map_sup,
      ih fun y hy => hL y (List.mem_cons_of_mem _ hy), Boundary.tubeFigure,
      Figure.map_tube_tube contDiff_const (hL z (List.mem_cons_self ..))]
    rfl

/-- **Ribbons along paths as a motion.** -/
theorem pathFigure_eq_map_motionMap (X : FreeMonoidalCategory (C × Bool))
    {L : List ((ℝ → Block) × C × Bool)} (hL : ∀ z ∈ L, ContDiff ℝ ∞ z.1)
    (h0 : L.map (fun z => (z.1 0, z.2)) =
      (RibbonDiagramB.places X).zip (RibbonDiagramB.ends X))
    {φ : ℝ → ℂ → ℂ} (hφ : ContDiff ℝ ∞ fun p : ℝ × ℂ => φ p.1 p.2)
    (hpos : ∀ z ∈ L, ∀ t ∈ Icc (0 : ℝ) 1, φ t (faceCoord ((z.1 0).app (1 / 2, 1 / 2))) =
      faceCoord ((z.1 t).app (1 / 2, 1 / 2)))
    (hframe : ∀ z ∈ L, ∀ t ∈ Icc (0 : ℝ) 1, ∃ r > (0 : ℝ),
      fderiv ℝ (φ t) (faceCoord ((z.1 0).app (1 / 2, 1 / 2))) (faceLin ((z.1 0).lin (1, 0))) =
        r • faceLin ((z.1 t).lin (1, 0))) :
    pathFigure L = (RibbonDiagramB.boundary X).cylinder.map (motionMap φ) := by
  rw [cylinder_boundary, ← h0, List.map_map]
  clear h0
  induction L with
  | nil => simp [pathFigure_nil, Figure.map]; rfl
  | cons z L ih =>
    rw [List.map_cons, pathFigure_cons, pathFigure_cons, Figure.map_sup,
      ← ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))
        (fun y hy => hpos y (List.mem_cons_of_mem _ hy))
        (fun y hy => hframe y (List.mem_cons_of_mem _ hy)),
      tubeFigure_eq_map_motionMap z.2 (hL z (List.mem_cons_self ..)) hφ
        (hpos z (List.mem_cons_self ..)) (hframe z (List.mem_cons_self ..))]
    rfl

end BordismPresentation.ModularFunctor

end
