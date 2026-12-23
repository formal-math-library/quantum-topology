/-
Tests for frames at the outgoing end of a bordism.
-/
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.Links3.Bordism.DiscOutward
import Canon.Published3.Bordism.OutwardFrame

namespace Published3

namespace OutwardFrameSanity

open BordismB Manifold Set Module
open scoped Manifold ContDiff

noncomputable section

variable {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N)

/-- The dimension of a bordism is one more than that of its ends. -/
theorem dim_succ (m : ℕ) : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 =
    finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by simp

/-- The points of the outgoing end are boundary points. -/
theorem isBoundaryPoint_outEnd (y : N.carrier) : (𝓡∂ (m + 1)).IsBoundaryPoint (W.outEnd y) := by
  show W.outEnd y ∈ (𝓡∂ (m + 1)).boundary W.carrier
  rw [W.boundary_eq]
  exact Or.inr ⟨(halfLineMk 0, y), by simp [halfLineMk], rfl⟩

/-- The frame lies over the boundary point of the end. -/
theorem proj_outwardFrame (p : OrientedFrameBundle N.orientation) :
    (outwardFrame W p).proj = W.outEnd p.proj ∧
      (𝓡∂ (m + 1)).IsBoundaryPoint (outwardFrame W p).proj :=
  ⟨rfl, isBoundaryPoint_outEnd W p.1.1⟩

/-- The first vector points out of the bordism. -/
theorem isOutwardPointing_outwardFrame (p : OrientedFrameBundle N.orientation) :
    IsOutwardPointing (𝓡∂ (m + 1)) (outwardFrame W p).1.1
      ((outwardFrame W p).vec (Fin.cast (dim_succ m) 0)) := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let ℓ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (m + 1))
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) :=
    mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.outCollar (halfLineMk 0, p.1.1)
  have hd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.outCollar
      (halfLineMk 0, p.1.1) := (W.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp)
  have hj : MDifferentiableAt (𝓡 m) (𝓡∂ (m + 1)) (fun y => W.outCollar (halfLineMk 0, y)) p.1.1 :=
    hd.comp p.1.1 (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have h0 (w : EuclideanSpace ℝ (Fin m)) : ℓ (D (0, w)) = 0 :=
    (congrArg ℓ (Links.mfderiv_outCollar_slice W (halfLineMk 0) p.1.1 w)).symm.trans
      (mfderiv_apply_zero_eq_zero hj BoundarylessManifold.isInteriorPoint
        (isBoundaryPoint_outEnd W p.1.1) w)
  have h1 : 0 ≤ ℓ (D (e, 0)) := by
    refine mfderiv_apply_zero_nonneg hd (isBoundaryPoint_outEnd W p.1.1) (v := (e, 0)) ?_
    rw [extChartAt_prod, ModelWithCorners.range_prod]
    refine ⟨?_, by simp⟩
    show extChartAt (𝓡∂ 1) (halfLineMk 0) (halfLineMk 0) + e ∈ range (𝓡∂ 1)
    rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ (extChartAt (𝓡∂ 1) (halfLineMk 0) (halfLineMk 0) + e) 0
    have h := (chartAt (EuclideanHalfSpace 1) (halfLineMk 0) (halfLineMk 0)).2
    simp only [e, extChartAt, PiLp.add_apply]
    exact add_nonneg h (by simp)
  have h2 : ℓ (D (e, 0)) ≠ 0 := fun h => by
    have h3 (v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)) : ℓ (D v) = 0 := by
      have hv : v = v.1 0 • (e, (0 : EuclideanSpace ℝ (Fin m))) + (0, v.2) := by
        refine Prod.ext ?_ (by simp)
        ext i
        fin_cases i
        simp [e]
      rw [hv, map_add, map_smul, map_add, map_smul, h, h0]
      simp
    obtain ⟨v, hv⟩ := ((W.isLocalDiffeomorph_outCollar (halfLineMk 0, p.1.1)).bijective_mfderiv
      (by simp)).2 (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))
    have h4 := (congrArg ℓ hv).symm.trans (h3 v)
    simp [ℓ] at h4
  refine (isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨isBoundaryPoint_outEnd W p.1.1, ?_⟩
  show ℓ (D (-e, 0)) < 0
  have h5 : ((-e, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)) = -(e, 0) := by simp
  rw [h5, map_neg, map_neg]
  exact neg_neg_of_pos (lt_of_le_of_ne h1 h2.symm)

/-- The other vectors are those of the frame of the end. -/
theorem vec_outwardFrame_succ (p : OrientedFrameBundle N.orientation)
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) :
    (outwardFrame W p).vec (Fin.cast (dim_succ m) i.succ) =
      mfderiv (𝓡 m) (𝓡∂ (m + 1)) W.outEnd p.1.1 (p.vec i) := by
  obtain ⟨⟨y, v⟩, b, hb, hv⟩ := p
  show (tangentMap (𝓡 m) (𝓡∂ (m + 1)) W.outEnd (v i)).2 = mfderiv _ _ W.outEnd y (v i).2
  rw [show v i = _ from hv i]
  rfl

/-- In the disc the outward vector at the point `u` of the unit circle is `u / π`. -/
theorem mfderiv_discVal_outwardFrame (p : OrientedFrameBundle Surface.circleOrientation) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) Links.ClosedDisc.discVal (outwardFrame disc p).1.1
      ((outwardFrame disc p).vec (Fin.cast (dim_succ 1) 0)) = Real.pi⁻¹ • (p.1.1 : ℂ) :=
  Links.ClosedDisc.mfderiv_discVal_outCollar p.1.1

end

end OutwardFrameSanity

end Published3
