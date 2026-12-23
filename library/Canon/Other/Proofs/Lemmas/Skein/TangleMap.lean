import Canon.Other.Proofs.Skein.Stated.Tangle
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Tangles under diffeomorphisms of surfaces

A diffeomorphism of surfaces with boundary carries tangles to tangles, its differential taking
tangents along the boundary to tangents along the boundary.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace (EuclideanHalfSpace 2) F']
  [IsManifold (𝓡∂ 2) ∞ F']

omit [IsManifold (𝓡∂ 2) ∞ F] in
lemma extChartAt_zero_of_isBoundaryPoint {x : F} (h : (𝓡∂ 2).IsBoundaryPoint x) :
    extChartAt (𝓡∂ 2) x x 0 = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace] at h
  exact h.symm

omit [IsManifold (𝓡∂ 2) ∞ F] [IsManifold (𝓡∂ 2) ∞ F'] in
/-- A smooth map that takes a boundary point to the boundary takes tangents along the boundary
there to tangents along the boundary. -/
lemma mfderiv_apply_zero_of_isBoundaryPoint {h : F → F'} {x : F}
    (hh : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) h x) (hx : (𝓡∂ 2).IsBoundaryPoint x)
    (hy : (𝓡∂ 2).IsBoundaryPoint (h x)) (w : EuclideanSpace ℝ (Fin 2)) (hw : w 0 = 0) :
    (show EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡∂ 2) (𝓡∂ 2) h x w) 0 = 0 := by
  set p := extChartAt (𝓡∂ 2) x x
  set f := writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) x h
  have hd : HasFDerivWithinAt f (mfderiv (𝓡∂ 2) (𝓡∂ 2) h x) (range (𝓡∂ 2)) p :=
    hh.hasMFDerivAt.2
  have hl : HasDerivAt (fun t : ℝ => p + t • w) w 0 := by
    simpa using HasDerivAt.const_add p ((hasDerivAt_id' (0 : ℝ)).smul_const w)
  have hm : MapsTo (fun t : ℝ => p + t • w) univ (range (𝓡∂ 2)) := fun t _ => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ p 0 + t * w 0
    rw [extChartAt_zero_of_isBoundaryPoint hx, hw, mul_zero, add_zero]
  have hc := (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivWithinAt_univ.1
      (hd.comp_hasDerivWithinAt_of_eq (0 : ℝ) hl.hasDerivWithinAt hm (by simp)))
  have hp : f p = extChartAt (𝓡∂ 2) (h x) (h x) :=
    congrArg (extChartAt (𝓡∂ 2) (h x) ∘ h) ((extChartAt (𝓡∂ 2) x).left_inv
      (mem_extChartAt_source x))
  have hmin : IsLocalMin (fun t : ℝ => f (p + t • w) 0) 0 := Filter.Eventually.of_forall fun t => by
    show f (p + (0 : ℝ) • w) 0 ≤ f (p + t • w) 0
    rw [zero_smul, add_zero, hp, extChartAt_zero_of_isBoundaryPoint hy]
    exact (chartAt (EuclideanHalfSpace 2) (h x) _).2
  exact hmin.hasDerivAt_eq_zero hc

/-- The map of thickened surfaces over a diffeomorphism. -/
def thickMap (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F') : F × ℝ → F' × ℝ := Prod.map ψ id

omit [IsManifold (𝓡∂ 2) ∞ F] [IsManifold (𝓡∂ 2) ∞ F'] in
lemma contMDiff_thickMap (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F') :
    ContMDiff thickeningModel thickeningModel ∞ (thickMap ψ) :=
  ψ.contMDiff.prodMap contMDiff_id

omit [IsManifold (𝓡∂ 2) ∞ F] [IsManifold (𝓡∂ 2) ∞ F'] in
lemma mfderiv_thickMap (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F') (z : F × ℝ)
    (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    mfderiv thickeningModel thickeningModel (thickMap ψ) z v =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ z.1 v.1, v.2) := by
  rw [thickMap, mfderiv_prodMap (ψ.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_id,
    mfderiv_id]
  rfl

omit [IsManifold (𝓡∂ 2) ∞ F] [IsManifold (𝓡∂ 2) ∞ F'] in
lemma injective_mfderiv_thickMap (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F') (z : F × ℝ) :
    Injective (mfderiv thickeningModel thickeningModel (thickMap ψ) z) := fun v w h => by
  replace h : (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ z.1 v.1, v.2) = (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ z.1 w.1, w.2) :=
    (mfderiv_thickMap ψ z v).symm.trans (h.trans (mfderiv_thickMap ψ z w))
  exact Prod.ext ((ψ.mfderivToContinuousLinearEquiv (by simp) z.1).injective
    (congrArg Prod.fst h)) (congrArg Prod.snd h :)

omit [IsManifold (𝓡∂ 2) ∞ F] [IsManifold (𝓡∂ 2) ∞ F'] in
lemma isInteriorPoint_diffeomorph (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F') (x : F) :
    (𝓡∂ 2).IsInteriorPoint (ψ x) ↔ (𝓡∂ 2).IsInteriorPoint x :=
  ((ψ.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)).symm

omit [IsManifold (𝓡∂ 2) ∞ F] [IsManifold (𝓡∂ 2) ∞ F'] in
lemma isBoundaryPoint_diffeomorph (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F') (x : F) :
    (𝓡∂ 2).IsBoundaryPoint (ψ x) ↔ (𝓡∂ 2).IsBoundaryPoint x :=
  ((ψ.isLocalDiffeomorph x).isBoundaryPoint_iff (by simp)).symm

omit [IsManifold (𝓡∂ 2) ∞ F] [IsManifold (𝓡∂ 2) ∞ F'] in
lemma SameBoundaryEdge.map (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F') {x y : F} (h : SameBoundaryEdge x y) :
    SameBoundaryEdge (ψ x) (ψ y) :=
  (isPreconnected_connectedComponentIn.image ψ
    ψ.continuous.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem ψ (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, h⟩)))
    (F := (𝓡∂ 2).boundary F') (image_subset_iff.2 fun z hz => (isBoundaryPoint_diffeomorph ψ z).2
      (connectedComponentIn_subset ((𝓡∂ 2).boundary F) x hz : z ∈ (𝓡∂ 2).boundary F))
    (mem_image_of_mem ψ h)

omit [IsManifold (𝓡∂ 2) ∞ F] [IsManifold (𝓡∂ 2) ∞ F'] in
lemma arcVelocity_thickMap (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F') {γ : ℝ → F × ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel γ (Icc 0 1) t)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    arcVelocity (thickMap ψ ∘ γ) t =
      mfderiv thickeningModel thickeningModel (thickMap ψ) (γ t) (arcVelocity γ t) := by
  show mfderivWithin 𝓘(ℝ) thickeningModel (thickMap ψ ∘ γ) (Icc 0 1) t (1 : ℝ) = _
  rw [mfderiv_comp_mfderivWithin t ((contMDiff_thickMap ψ).mdifferentiableAt (by simp)) hγ
    ((uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt)]
  rfl

/-- The image of a tangle under a diffeomorphism of surfaces. -/
def Tangle.map (T : Tangle F) (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F') : Tangle F' where
  numLoops := T.numLoops
  numArcs := T.numArcs
  loop i t := tangentMap thickeningModel thickeningModel (thickMap ψ) (T.loop i t)
  arc i t := tangentMap thickeningModel thickeningModel (thickMap ψ) (T.arc i t)
  isTangleBand := by
    have hb := T.isTangleBand
    have hinj : Injective (thickMap ψ) := ψ.injective.prodMap injective_id
    have hcurve : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
        MDifferentiableWithinAt 𝓘(ℝ) thickeningModel (fun u => (T.arc i u).proj) (Icc 0 1) t :=
      fun i t ht => (((Bundle.contMDiff_proj (IB := thickeningModel)
        (TangentSpace thickeningModel : F × ℝ → Type _)).comp_contMDiffOn (hb.smooth i))
          t ht).mdifferentiableWithinAt (by simp)
    have hend : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
    refine ⟨hb.loops.map (contMDiff_thickMap ψ) hinj (injective_mfderiv_thickMap ψ),
      fun i => ((contMDiff_thickMap ψ).contMDiff_tangentMap (by simp)).comp_contMDiffOn
          (hb.smooth i),
      fun i j s hs t ht h => hb.injective i j s hs t ht (hinj h),
      fun i j s t ht h => hb.disjoint i j s t ht (hinj h),
      hb.loop_height, hb.arc_height,
      fun i t => (isInteriorPoint_diffeomorph ψ _).2 (hb.loop_interior i t),
      fun i t ht => (isInteriorPoint_diffeomorph ψ _).2 (hb.arc_interior i t ht),
      fun i b => (isBoundaryPoint_diffeomorph ψ _).2 (hb.end_boundary i b),
      fun i b => ?_, fun i t ht => ?_, fun i b => ?_, fun p q hpq h => hb.heights_ne p q hpq ?_⟩
    · set x := (T.arc i (endTime b)).proj.1 with hx
      show (arcVelocity (thickMap ψ ∘ fun u => (T.arc i u).proj) (endTime b)).1 0 ≠ 0
      rw [arcVelocity_thickMap ψ (hcurve i _ (hend b)) (hend b), mfderiv_thickMap]
      intro h0
      refine hb.transverse i b ?_
      have h1 := mfderiv_apply_zero_of_isBoundaryPoint (h := ψ.symm) (x := ψ x)
        (ψ.symm.contMDiff.mdifferentiableAt (by simp))
        ((isBoundaryPoint_diffeomorph ψ x).2 (hb.end_boundary i b))
        (by rw [ψ.symm_apply_apply]; exact hb.end_boundary i b) _ h0
      have h2 := mfderiv_comp x (ψ.symm.contMDiff.mdifferentiableAt (by simp) (x := ψ x))
        (ψ.contMDiff.mdifferentiableAt (by simp))
      rw [show ψ.symm ∘ ψ = id from funext ψ.symm_apply_apply, mfderiv_id] at h2
      set v := arcVelocity (fun u => (T.arc i u).proj) (endTime b)
      refine Eq.trans ?_ h1
      exact congrArg (fun L => (L v.1 : EuclideanSpace ℝ (Fin 2)) 0) h2
    · have hv : FramedPoint.vector (tangentMap thickeningModel thickeningModel (thickMap ψ)
          (T.arc i t)) =
          mfderiv thickeningModel thickeningModel (thickMap ψ) (T.arc i t).proj
            (T.arc i t).vector := rfl
      show LinearIndependent ℝ ![arcVelocity (thickMap ψ ∘ fun u => (T.arc i u).proj) t,
        FramedPoint.vector (tangentMap thickeningModel thickeningModel (thickMap ψ) (T.arc i t))]
      rw [arcVelocity_thickMap ψ (hcurve i t ht) ht, hv]
      refine LinearIndependent.pair_iff.2 fun a b hab =>
        LinearIndependent.pair_iff.1 (hb.independent i t ht) a b
          (injective_mfderiv_thickMap ψ (T.arc i t).proj ?_)
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) (map_smul _ a _) (map_smul _ b _)).trans
        (hab.trans (map_zero _).symm))
    · obtain ⟨c, hc, e⟩ := hb.vertical i b
      refine ⟨c, hc, ?_⟩
      show mfderiv thickeningModel thickeningModel (thickMap ψ) (T.arc i (endTime b)).proj
        (T.arc i (endTime b)).vector = (0, c)
      rw [e, mfderiv_thickMap]
      exact Prod.ext (map_zero _) rfl
    · have h' := SameBoundaryEdge.map ψ.symm h
      have e : ∀ z : FramedPoint F, ψ.symm
          (tangentMap thickeningModel thickeningModel (thickMap ψ) z).proj.1 = z.proj.1 :=
        fun z => ψ.symm_apply_apply z.proj.1
      rwa [e, e] at h'

end Canon.Skein
