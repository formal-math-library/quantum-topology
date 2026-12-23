import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc.Curves
import Canon.Other.Proofs.Skein.Stated.Relations

/-!
# Positive charts of the half plane in the disc

Read in the plane, a positive half-plane chart of the disc sends the edge of the half plane into
the circle, and moves clockwise along it as the coordinate on the edge increases.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.DiscTangle

open SmoothDisc

variable {ψ : EuclideanHalfSpace 2 → SmoothDisc}

/-- A map from the half plane to the disc, read as a map of the plane. -/
def planeMapOf (ψ : EuclideanHalfSpace 2 → SmoothDisc) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (ψ (halfPoint u)).val

/-- A positive chart, read in the plane, has at every point a derivative within the half plane
that keeps the orientation of the plane. -/
lemma exists_hasFDerivWithinAt_planeMapOf (hψ : IsPositiveHalfPlaneChart orientation ψ)
    (w : EuclideanHalfSpace 2) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivWithinAt (planeMapOf ψ) D {u | 0 ≤ u 0} w.1 ∧
        0 < cross (D (Canon.planePoint 1 0)) (D (Canon.planePoint 0 1)) := by
  have hd := ((hψ.2.1 w).mdifferentiableAt (by simp)).hasMFDerivAt
  have hw : extChartAt (𝓡∂ 2) w w = w.1 := by
    simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, mfld_simps]
    rfl
  have hsymm : ∀ u : EuclideanSpace ℝ (Fin 2), 0 ≤ u 0 →
      (extChartAt (𝓡∂ 2) w).symm u = halfPoint u := fun u h0 => by
    refine Subtype.ext ?_
    rw [val_halfPoint h0]
    simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, mfld_simps]
    exact plane_ext (by simp [modelWithCornersEuclideanHalfSpace, max_eq_left h0])
      (by simp [modelWithCornersEuclideanHalfSpace])
  have hval : planeMapOf ψ w.1 = (ψ w).val := by
    rw [planeMapOf]
    exact congrArg (fun x => (ψ x).val) (Subtype.ext (val_halfPoint w.2))
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ w
  set i := chartIndex (ψ w) with hi
  have hF : HasFDerivWithinAt (writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) w ψ) L
      {u : EuclideanSpace ℝ (Fin 2) | 0 ≤ u 0} w.1 := by
    have h := hd.2
    rwa [hw, range_modelWithCornersEuclideanHalfSpace] at h
  have hF0 : writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) w ψ w.1 = chartFun i (ψ w).val := by
    simp only [writtenInExtChartAt, Function.comp_apply]
    rw [hsymm _ w.2, show halfPoint w.1 = w from Subtype.ext (val_halfPoint w.2)]
    exact coe_extChartAt (mem_chartDomain_chartIndex _)
  have hc : HasFDerivAt (chartInv i) (fderiv ℝ (chartInv i) (chartFun i (ψ w).val))
      (chartFun i (ψ w).val) :=
    (hasUnitJacobian_chartInv (chartFun_mem (mem_chartDomain_chartIndex _))).1.hasFDerivAt
  set D := (fderiv ℝ (chartInv i) (chartFun i (ψ w).val)).comp L
  have hD : HasFDerivWithinAt (planeMapOf ψ) D {u | 0 ≤ u 0} w.1 := by
    have hc' : HasFDerivAt (chartInv i) (fderiv ℝ (chartInv i) (chartFun i (ψ w).val))
        (writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) w ψ w.1) := by rw [hF0]; exact hc
    refine (hc'.comp_hasFDerivWithinAt w.1 hF).congr_of_eventuallyEq ?_ ?_
    · have hh : halfPoint w.1 = w := Subtype.ext (val_halfPoint w.2)
      have hcont : ContinuousAt (fun u => (ψ (halfPoint u)).val) w.1 :=
        (continuous_val.comp (hψ.1.continuous.comp continuous_halfPoint)).continuousAt
      filter_upwards [nhdsWithin_le_nhds (hcont.preimage_mem_nhds
          ((isOpen_chartDomain i).mem_nhds (by
            show (ψ (halfPoint w.1)).val ∈ _
            rw [hh]; exact mem_chartDomain_chartIndex _))), self_mem_nhdsWithin] with u hu hu'
      show _ = chartInv i (writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) w ψ u)
      simp only [writtenInExtChartAt, Function.comp_apply]
      rw [hsymm u hu', coe_extChartAt hu, chartInv_chartFun]
      rfl
    · show _ = chartInv i _
      rw [hF0, chartInv_chartFun, hval]
  refine ⟨D, hD, ?_⟩
  have hinv : ∀ v, chartJac (ψ w) (D v) = L v := fun v => by
    have h1 : HasFDerivAt (chartFun i ∘ chartInv i)
        ((chartJac (ψ w)).comp (fderiv ℝ (chartInv i) (chartFun i (ψ w).val)))
        (chartFun i (ψ w).val) := by
      refine HasFDerivAt.comp _ ?_ hc
      rw [chartInv_chartFun]
      exact (hasUnitJacobian_chartFun (mem_chartDomain_chartIndex _)).1.hasFDerivAt
    have h2 : chartFun i ∘ chartInv i = id := funext fun u => chartFun_chartInv i u
    rw [h2] at h1
    exact congrArg (fun f : _ →L[ℝ] _ => f (L v)) (h1.unique (hasFDerivAt_id _))
  rw [← cross_chartJac (ψ w), hinv, hinv]
  have hp := hψ.2.2 w
  have e : (fun j => differential (𝓡∂ 2) (𝓡∂ 2) ψ w
      (EuclideanSpace.single (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) j)
        (1 : ℝ))) = fun j => ![L (Canon.planePoint 1 0), L (Canon.planePoint 0 1)]
          (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) j) := by
    funext j
    generalize Fin.cast finrank_euclideanSpace_fin j = k
    fin_cases k <;> exact congrArg L (plane_ext (by simp) (by simp))
  rw [e] at hp
  exact (isPositiveFrame_euclideanOrientation _ _).1 hp

/-- A positive chart sends the edge of the half plane into the circle. -/
lemma norm_planeMapOf_edge (hψ : IsPositiveHalfPlaneChart orientation ψ) (s : ℝ) :
    ‖planeMapOf ψ (Canon.planePoint 0 s)‖ = 1 := by
  set w : EuclideanHalfSpace 2 := halfPoint (Canon.planePoint 0 s)
  have hw : w.1 = Canon.planePoint 0 s := val_halfPoint (by simp)
  obtain ⟨D, hD, hdet⟩ := exists_hasFDerivWithinAt_planeMapOf hψ w
  rw [hw] at hD
  set z := planeMapOf ψ (Canon.planePoint 0 s)
  by_contra hne
  have hlt : ‖z‖ < 1 := lt_of_le_of_ne (norm_val_le _) hne
  have hinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun u hu => ?_
    have he : u = u 0 • Canon.planePoint 1 0 + u 1 • Canon.planePoint 0 1 :=
      plane_ext (by simp) (by simp)
    rw [he, map_add, map_smul, map_smul] at hu
    obtain ⟨a, b⟩ := LinearIndependent.pair_iff.1 (linearIndependent_of_cross hdet.ne') _ _ hu
    exact plane_ext a b
  set D' : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofInjectiveEndo D.toLinearMap hinj).toContinuousLinearEquiv
  set e := hψ.1.toOpenPartialHomeomorph ψ
  set G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y => (e.symm (clamp y)).1
  have hG0 : G z = Canon.planePoint 0 s := by
    show (e.symm (clamp (ψ w).val)).1 = _
    rw [clamp_val, show e.symm (ψ w) = w from e.left_inv (mem_univ w), hw]
  have hmem : clamp z ∈ e.target := by
    show clamp (ψ w).val ∈ _
    rw [clamp_val]; exact e.map_source (mem_univ w)
  have hcont : ContinuousAt G z := continuous_subtype_val.continuousAt.comp
    ((e.continuousAt_symm hmem).comp continuous_clamp.continuousAt)
  have hfg : ∀ᶠ y in 𝓝 z, planeMapOf ψ (G y) = y := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt,
      continuous_clamp.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hmem)] with y hy hy'
    show (ψ (halfPoint (e.symm (clamp y)).1)).val = y
    rw [show halfPoint (e.symm (clamp y)).1 = e.symm (clamp y) from
      Subtype.ext (val_halfPoint (e.symm (clamp y)).2)]
    exact (congrArg val (e.right_inv hy')).trans (val_clamp (le_of_lt hy))
  have hD' : HasFDerivWithinAt (planeMapOf ψ)
      (D' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) {u | 0 ≤ u 0} (G z) := by
    rw [hG0]; exact hD
  have hGd := hasFDerivWithinAt_univ.1 (HasFDerivWithinAt.of_local_left_inverse (s := univ)
    (tendsto_nhdsWithin_iff.2 ⟨hcont.mono_left nhdsWithin_le_nhds,
      .of_forall fun y => (e.symm (clamp y)).2⟩) hD' (mem_univ z) (by rwa [nhdsWithin_univ]))
  have hmin : IsLocalMin (fun y => G y 0) z := .of_forall fun y => by
    show G z 0 ≤ G y 0
    rw [hG0]; simpa using (e.symm (clamp y)).2
  have h0 := hmin.hasFDerivAt_eq_zero
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp z hGd)
  have h1 := congrArg (fun f : _ →L[ℝ] ℝ => f (D' (Canon.planePoint 1 0))) h0
  simp at h1

/-- A positive chart moves clockwise along the circle as the coordinate on the edge of the half
plane increases. -/
lemma exists_hasDerivAt_edge (hψ : IsPositiveHalfPlaneChart orientation ψ) (s : ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin 2),
      HasDerivAt (fun r => planeMapOf ψ (Canon.planePoint 0 r)) v s ∧
      planeMapOf ψ (Canon.planePoint 0 s) 0 * v 0 + planeMapOf ψ (Canon.planePoint 0 s) 1
        * v 1 = 0 ∧
      cross (planeMapOf ψ (Canon.planePoint 0 s)) v < 0 := by
  have hw : (halfPoint (Canon.planePoint 0 s)).1 = Canon.planePoint 0 s := val_halfPoint (by simp)
  obtain ⟨D, hD, hdet⟩ := exists_hasFDerivWithinAt_planeMapOf hψ (halfPoint (Canon.planePoint 0 s))
  rw [hw] at hD
  set g := fun r => planeMapOf ψ (Canon.planePoint 0 r)
  set z := g s
  set A := D (Canon.planePoint 1 0)
  set v := D (Canon.planePoint 0 1)
  have hline : HasDerivAt g v s := by
    have hl : HasDerivAt (fun r : ℝ => Canon.planePoint 0 r) (Canon.planePoint 0 1) s :=
      hasDerivAt_planePoint (hasDerivAt_const s 0) (hasDerivAt_id s)
    exact hasDerivWithinAt_univ.1 (hD.comp_hasDerivWithinAt s hl.hasDerivWithinAt fun r _ =>
      show (0 : ℝ) ≤ 0 from le_rfl)
  have hsq : z 0 ^ 2 + z 1 ^ 2 = 1 := by
    rw [← norm_sq_plane, show ‖z‖ = 1 from norm_planeMapOf_edge hψ s, one_pow]
  have hco : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 2)} {a : EuclideanSpace ℝ (Fin 2)} {S : Set ℝ}
      {x : ℝ}, HasDerivWithinAt f a S x → ∀ j, HasDerivWithinAt (fun r => f r j) (a j) S x :=
    fun hf j => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivWithinAt _ hf
  have htan : z 0 * v 0 + z 1 * v 1 = 0 := by
    have h := (((hco (hline.hasDerivWithinAt (s := univ)) 0).fun_pow 2).fun_add
      ((hco (hline.hasDerivWithinAt (s := univ)) 1).fun_pow 2))
    have h1 : HasDerivAt (fun r => g r 0 ^ 2 + g r 1 ^ 2) 0 s := by
      refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq (.of_forall fun r => ?_)
      show g r 0 ^ 2 + g r 1 ^ 2 = 1
      rw [← norm_sq_plane, show ‖g r‖ = 1 from norm_planeMapOf_edge hψ r, one_pow]
    have := (hasDerivWithinAt_univ.1 h).unique h1
    simp at this
    linarith
  refine ⟨v, hline, htan, ?_⟩
  have hin : z 0 * A 0 + z 1 * A 1 ≤ 0 := by
    have hl : HasDerivWithinAt (fun r : ℝ => Canon.planePoint r s) (Canon.planePoint 1 0)
        (Ici 0) 0 :=
      (hasDerivAt_planePoint (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const _ s)).hasDerivWithinAt
    have hr : HasDerivWithinAt (fun r => planeMapOf ψ (Canon.planePoint r s)) A (Ici 0) 0 :=
      HasFDerivWithinAt.comp_hasDerivWithinAt (l := planeMapOf ψ) (l' := D)
        (t := {u | 0 ≤ u 0}) (0 : ℝ) hD hl fun r hr => by simpa using hr
    have h := ((hco hr 0).fun_pow 2).fun_add ((hco hr 1).fun_pow 2)
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at h
    have h2 := le_of_tendsto h (b := 0) (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have := sq_add_sq_le (ψ (halfPoint (Canon.planePoint r s)))
      simp only [slope_def_field, sub_zero]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (le_of_lt hr)
      show _ - (z 0 ^ 2 + z 1 ^ 2) ≤ 0
      rw [hsq]
      exact sub_nonpos.2 this)
    simp at h2
    change z 0 * A 0 + z 1 * A 1 ≤ 0
    linarith [h2, show planeMapOf ψ (Canon.planePoint 0 s) = z from rfl]
  have key : cross A v = (z 0 * A 0 + z 1 * A 1) * cross z v -
      cross z A * (z 0 * v 0 + z 1 * v 1) := by
    simp only [cross]
    linear_combination (-(A 0 * v 1 - A 1 * v 0)) * hsq
  rw [htan, mul_zero, sub_zero] at key
  rw [key] at hdet
  by_contra hn
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hin (not_lt.1 hn)]

end Canon.Skein.DiscTangle

end
