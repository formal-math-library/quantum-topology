import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedCollar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.CollarStretch

/-!
# Collars carried over from the cylinder

An incoming or outgoing collar which is that of the product of the surface with the interval, at
increasing
heights, carried by a local diffeomorphism which takes the vertical arcs to the strands that meet
it, is adapted. So the two collars of an identity cylinder are.

## Main results

* `Canon.Bordism.hasAdaptedEnds_of_tube`, `Canon.DecoratedCobordism.hasAdaptedInCollar_of_tube`
* `Canon.DecoratedSurface.hasAdaptedInCollar_identityCylinder`,
  `Canon.DecoratedSurface.hasAdaptedCollar_identityCylinder`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open Canon.Manifold CollarStretch

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r}

/-- Along the coordinates, a map of the half line into the interval multiplies by the derivative
of its profile. -/
private theorem mfderiv_val_profile {h : EuclideanHalfSpace 1 → Icc (0 : ℝ) 1}
    (hh : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ h) {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hhf : ∀ z, (h z : ℝ) = f (halfLineCoord z)) (z : EuclideanHalfSpace 1)
    (w : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (h z)
      (mfderiv (𝓡∂ 1) (𝓡∂ 1) h z w) = deriv f (halfLineCoord z) * w 0 := by
  have h1 := mfderiv_comp z (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero)
    (hh.mdifferentiable (by simp) z)
  rw [show (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ h = f ∘ halfLineCoord from funext hhf,
    mfderiv_comp z (hf _).mdifferentiableAt
      (hasMFDerivAt_halfLineCoord z).mdifferentiableAt,
    (hasMFDerivAt_halfLineCoord z).mfderiv, mfderiv_eq_fderiv] at h1
  refine (DFunLike.congr_fun h1 w).symm.trans ?_
  show fderiv ℝ f (halfLineCoord z) (w 0) = _
  rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

/-- The height of a vertical arc has unit speed, downwards at a positive point. -/
theorem mfderiv_val_segmentHeight (down : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (segmentHeight down t)
      (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (segmentHeight down) (Icc 0 1) t (1 : ℝ)) =
        if down then -1 else 1 := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
    (uniqueDiffOn_Icc one_pos t ht).uniqueMDiffWithinAt
  have hc := mfderiv_comp_mfderivWithin t
    (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero)
    ((DecoratedSurface.contMDiffOn_segmentHeight down t ht).mdifferentiableWithinAt (by simp)) hu
  rw [mfderivWithin_congr (f₁ := Subtype.val ∘ segmentHeight down)
    (f := fun u : ℝ ↦ if down then 1 - u else u) (fun u hu' ↦ coe_segmentHeight _ hu')
    (coe_segmentHeight _ ht)] at hc
  refine (DFunLike.congr_fun hc (1 : ℝ)).symm.trans ?_
  rw [mfderivWithin_eq_fderivWithin]
  show fderivWithin ℝ (fun u : ℝ ↦ if down then 1 - u else u) (Icc 0 1) t (1 : ℝ) = _
  cases down <;> simp only [if_true, Bool.false_eq_true, if_false] <;>
    rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc one_pos t ht) (by fun_prop)] <;>
    (simp [fderiv_eq_smul_deriv]; rfl)

namespace Bordism

variable {X : ClosedOrientedManifold 2} {B : Bordism X S.surface}
  {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (collarModel 2) B.carrier}

/-- An outgoing collar which is the product collar at the heights `h`, carried by `g`, is adapted
when the strands that meet it are the arcs carried by `g` and no coupon does. The arcs start at
the positive points if the heights decrease, as at the top of the product, and at the negative
ones if they increase. -/
theorem hasAdaptedEnds_of_tube (top : Bool) {g : S.Tube → B.carrier}
    {h : EuclideanHalfSpace 1 → Icc (0 : ℝ) 1} (hh : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ h)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : ∀ s, 0 < (if top then -1 else 1) * deriv f s)
    (hhf : ∀ z, (h z : ℝ) = f (halfLineCoord z))
    (hg : ∀ p ∈ range (Prod.map (id : S.surface.carrier → S.surface.carrier) h),
      MDifferentiableAt (collarModel 2) (collarModel 2) g p)
    (hcol : B.outCollar = g ∘ Prod.map id h)
    (eE : Fin S.numPoints → Fin G.numEdges)
    (hedge : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      G.edge (eE i) t = tangentMap (collarModel 2) (collarModel 2) g (S.strandBand i t))
    (hcolour : ∀ i, G.edgeColour (eE i) = S.colour i)
    (hrest : ∀ e, ∀ t ∈ G.domain e, G.curve e t ∈ range B.outCollar →
      ∃ i, e = Sum.inr (eE i) ∧ (S.strandBand i t).proj ∈
        range (Prod.map (id : S.surface.carrier → S.surface.carrier) h))
    (hcoupon : ∀ k, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, G.coupon k p ∉ range B.outCollar) :
    B.HasAdaptedEnds G
      { S.endPoints with starts := fun j => if top then S.sign j else !S.sign j } := by
  have hinj : ∀ p ∈ range (Prod.map (id : S.surface.carrier → S.surface.carrier) h),
      ∀ q ∈ range (Prod.map (id : S.surface.carrier → S.surface.carrier) h),
        g p = g q → p = q := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ e
    exact congrArg _ (B.isOpenEmbedding_outCollar.injective
      ((congrFun hcol a).trans (e.trans (congrFun hcol b).symm)))
  have hd : ∀ q (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)),
      differential (collarModel 2) (collarModel 2) B.outCollar q v =
        differential (collarModel 2) (collarModel 2) g (Prod.map id h q)
          (v.1, mfderiv (𝓡∂ 1) (𝓡∂ 1) h q.2 v.2) := fun q v => by
    have hp := ((hasMFDerivAt_id (I := 𝓡 2) q.1).prodMap
      (hh.mdifferentiable (by simp) q.2).hasMFDerivAt)
    have hc := (hg _ ⟨q, rfl⟩).hasMFDerivAt.comp q hp
    rw [hcol]
    refine (DFunLike.congr_fun hc.mfderiv v).trans ?_
    rw [mfderiv_id]
    rfl
  refine ⟨⟨B.isOpenEmbedding_outCollar, B.isLocalDiffeomorph_outCollar,
    B.isOrientationReversing_outCollar, fun _ => rfl, subset_rfl, fun j z => ?_,
    hcoupon, fun l t hr => ?_, fun e t ht hr => ?_⟩, fun e t ht j z he => ?_⟩
  · show B.outCollar ((S.point j).proj, z) ∈ G.image
    set s : ℝ := if S.sign j then 1 - (h z : ℝ) else h z with hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := by
      rw [hs]; cases S.sign j <;> simp; (try constructor) <;> linarith [(h z).2.1, (h z).2.2]
    have he : segmentHeight (S.sign j) s = h z := Subtype.ext (by
      rw [coe_segmentHeight _ hs', hs]; cases S.sign j <;> simp)
    refine .inl (mem_iUnion.2 ⟨Sum.inr (eE j), s, hs', ?_⟩)
    show (G.edge (eE j) s).proj = _
    rw [hedge j s hs', congrFun hcol]
    exact congrArg g (Prod.ext rfl he)
  · obtain ⟨i, hi, -⟩ := hrest (Sum.inl l) t (mem_univ _) hr
    exact Sum.inl_ne_inr hi
  · obtain ⟨i, rfl, q, hq⟩ := hrest e t ht hr
    obtain ⟨hq₁, hq₂⟩ := Prod.ext_iff.1 hq
    change q.1 = (S.point i).proj at hq₁
    change h q.2 = segmentHeight (S.sign i) t at hq₂
    obtain ⟨w, hw⟩ := (bijective_differential (hh q.2) (by simp)).2
      (show TangentSpace (𝓡∂ 1) (h q.2) from
        mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (segmentHeight (S.sign i)) (Icc 0 1) t (1 : ℝ))
    refine ⟨i, q.2, w, ?_, hcolour i, ?_, ?_⟩
    · show (G.edge (eE i) t).proj = B.outCollar ((S.point i).proj, q.2)
      rw [hedge i t ht, congrFun hcol]
      exact congrArg g (Prod.ext rfl hq₂.symm)
    · refine Eq.trans ?_ (hd ((S.point i).proj, q.2) (0, w)).symm
      show mfderivWithin 𝓘(ℝ) (collarModel 2) (fun u => (G.edge (eE i) u).proj)
        (Icc 0 1) t (1 : ℝ) = _
      have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
        (uniqueDiffOn_Icc one_pos t ht).uniqueMDiffWithinAt
      have hs := (DecoratedSurface.contMDiffOn_segmentHeight (S.sign i) t ht)
        |>.mdifferentiableWithinAt (by simp)
      have hp : MDifferentiableWithinAt 𝓘(ℝ) (collarModel 2)
          (fun u => (S.strandBand i u).proj) (Icc 0 1) t :=
        (mdifferentiableWithinAt_const (c := (S.point i).proj)).prodMk hs
      rw [mfderivWithin_congr (f₁ := fun u => (G.edge (eE i) u).proj)
        (f := g ∘ fun u => (S.strandBand i u).proj)
        (fun u hu' => congrArg Bundle.TotalSpace.proj (hedge i u hu'))
        (congrArg Bundle.TotalSpace.proj (hedge i t ht)),
        mfderiv_comp_mfderivWithin t (hg _ ⟨q, hq⟩) hp hu]
      show differential (collarModel 2) (collarModel 2) g (S.strandBand i t).proj
          (mfderivWithin 𝓘(ℝ) (collarModel 2)
            (fun u => ((S.point i).proj, segmentHeight (S.sign i) u)) (Icc 0 1) t (1 : ℝ)) = _
      rw [mfderivWithin_prodMk (f := fun _ : ℝ => (S.point i).proj) mdifferentiableWithinAt_const
        hs hu, mfderivWithin_const, S.strandBand_proj,
        show Prod.map id h ((S.point i).proj, q.2) =
          ((S.point i).proj, segmentHeight (S.sign i) t) from Prod.ext rfl hq₂]
      exact congrArg _ (Prod.ext rfl hw.symm)
    · have h0 := mfderiv_val_profile hh hf hhf q.2 w
      rw [show mfderiv (𝓡∂ 1) (𝓡∂ 1) h q.2 w = _ from hw, hq₂,
        mfderiv_val_segmentHeight _ ht] at h0
      have h1 : (if S.sign i then (-1 : ℝ) else 1) = deriv f (halfLineCoord q.2) * w 0 := h0
      show 0 < (if (if top then S.sign i else !S.sign i) then (1 : ℝ) else -1) * w 0
      have h2 := hf' (halfLineCoord q.2)
      cases top <;> cases hsi : S.sign i <;> simp [hsi] at h1 h2 ⊢ <;> by_contra hc <;>
        rw [not_lt] at hc <;> nlinarith
  · obtain ⟨i, rfl, q, hq⟩ := hrest e t ht (he ▸ mem_range_self _)
    have hmem : (S.strandBand i t).proj = Prod.map id h ((S.point j).proj, z) := by
      refine hinj _ ⟨q, hq⟩ _ (mem_range_self _) ?_
      refine Eq.trans ?_ (congrFun hcol _)
      exact (congrArg Bundle.TotalSpace.proj (hedge i t ht)).symm.trans he
    obtain rfl : i = j := S.injective_point (congrArg Prod.fst hmem)
    refine Eq.trans ?_ (hd ((S.point i).proj, z) (S.strandVector i, 0)).symm
    show ((G.edge (eE i) t).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = _
    rw [hedge i t ht]
    show differential (collarModel 2) (collarModel 2) g (S.strandBand i t).proj _ = _
    rw [hmem]
    exact congrArg _ (Prod.ext rfl (map_zero (mfderiv (𝓡∂ 1) (𝓡∂ 1) h z)).symm)

end Bordism

namespace DecoratedCobordism

variable {W : DecoratedCobordism S T}

/-- An incoming collar which is the product collar at the heights `h`, carried by `g`, is adapted
when the strands that meet it are the arcs carried by `g` and no coupon does. -/
theorem hasAdaptedInCollar_of_tube {g : S.Tube → W.Carrier}
    {h : EuclideanHalfSpace 1 → Icc (0 : ℝ) 1} (hh : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ h)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hf' : ∀ s, 0 < deriv f s)
    (hhf : ∀ z, (h z : ℝ) = f (halfLineCoord z))
    (hg : ∀ p ∈ range (Prod.map (id : S.surface.carrier → S.surface.carrier) h),
      MDifferentiableAt (collarModel 2) (collarModel 2) g p)
    (hcol : W.bordism.inCollar = g ∘ Prod.map id h)
    (eE : Fin S.numPoints → Fin W.graph.numEdges)
    (hedge : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      W.graph.edge (eE i) t = tangentMap (collarModel 2) (collarModel 2) g (S.strandBand i t))
    (hcolour : ∀ i, W.graph.edgeColour (eE i) = S.colour i)
    (hrest : ∀ e, ∀ t ∈ W.graph.domain e, W.graph.curve e t ∈ range W.bordism.inCollar →
      ∃ i, e = Sum.inr (eE i) ∧ (S.strandBand i t).proj ∈
        range (Prod.map (id : S.surface.carrier → S.surface.carrier) h))
    (hcoupon : ∀ k, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, W.graph.coupon k p ∉ range W.bordism.inCollar) :
    W.HasAdaptedInCollar :=
  Bordism.hasAdaptedEnds_of_tube (B := W.bordism.reverse) false hh hf
    (fun s => by simpa using hf' s) hhf hg hcol eE hedge hcolour hrest hcoupon

end DecoratedCobordism

/-- The incoming collar of an identity cylinder is adapted. -/
theorem DecoratedSurface.hasAdaptedInCollar_identityCylinder (S : DecoratedSurface r) :
    S.identityCylinder.HasAdaptedInCollar := by
  refine DecoratedCobordism.hasAdaptedInCollar_of_tube (g := id) isLocalDiffeomorph_intervalCollar
    differentiable_collarProfile deriv_collarProfile_pos (fun _ => rfl)
    (fun _ _ => mdifferentiableAt_id) rfl id (fun i t _ => (congrFun tangentMap_id _).symm)
    (fun _ => rfl) (fun e t _ hr => ?_) fun k => k.elim0
  rcases e with l | i
  · exact Fin.elim0 l
  · exact ⟨i, rfl, hr⟩

/-- The outgoing collar of an identity cylinder is adapted. -/
theorem DecoratedSurface.hasAdaptedCollar_identityCylinder (S : DecoratedSurface r) :
    S.identityCylinder.HasAdaptedCollar :=
  Bordism.hasAdaptedEnds_of_tube (B := S.identityBordism) (G := S.verticalGraph) true (g := id)
    (h := intervalFlip ∘ intervalCollar) (f := fun s => 1 - collarProfile s)
    (fun z => (isLocalDiffeomorph_intervalCollar z).comp (K := 𝓡∂ 1) (P := Icc (0 : ℝ) 1)
      (intervalFlip.isLocalDiffeomorph _))
    (differentiable_collarProfile.const_sub 1)
    (fun s => by
      rw [deriv_const_sub]
      simpa using deriv_collarProfile_pos s)
    (fun z => by simp) (fun _ _ => mdifferentiableAt_id) rfl id
    (fun i t _ => (congrFun tangentMap_id _).symm) (fun _ => rfl)
    (fun e t _ hr => match e with
      | .inl l => l.elim0
      | .inr i => ⟨i, rfl, hr⟩)
    fun k => k.elim0

end Canon

end
