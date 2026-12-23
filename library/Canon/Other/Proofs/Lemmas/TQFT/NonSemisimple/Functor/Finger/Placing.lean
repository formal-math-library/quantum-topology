import Canon.Other.Proofs.FiniteType.SurfaceCylinder
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Thickening
import Canon.Other.Proofs.Lemmas.Manifold.StrandPlacing
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedCollar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.Model

/-!
# Fingers pulled into the collar

Given planes of the outgoing surface and for each of them a strand of one colour in its component,
a diffeomorphism fixed near the boundary pulls a piece of each strand into the collar over the
centre of its plane: near that point the new graph is a horizontal segment along the second
direction of the plane, framed by the first one. The coupons stay out of the collar.

## Main results

* `Canon.DecoratedCobordism.exists_fingerPlacing`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open Canon.Manifold (halfLineMk halfLineCoord)

variable {r : ℕ} [r.AtLeastTwo]

namespace DecoratedCobordism

variable {R S : DecoratedSurface r} (W : DecoratedCobordism R S)

/-- Inner points of strands lie in the interior. -/
lemma curve_mem_interior {e : W.graph.Strand} {t : ℝ} (ht : t ∈ interior (W.graph.domain e)) :
    W.graph.curve e t ∈ (collarModel 2).interior W.Carrier := by
  rw [← (collarModel 2).compl_boundary, mem_compl_iff]
  intro hb
  have hd := interior_subset ht
  have himage : W.graph.curve e t ∈ W.graph.image := Or.inl (mem_iUnion.2 ⟨e, t, hd, rfl⟩)
  have key : ∀ (i : Fin W.graph.numEdges) (b : Fin 2),
      W.graph.curve e t ≠ (W.graph.edge i ((b : ℕ) : ℝ)).proj := fun i b h => by
    have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    obtain ⟨rfl, -⟩ := W.graph.band_velocity_eq_of_curve_eq (e' := .inr i) hd hbI h
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by
      rw [← interior_Icc]
      exact ht
    have := congrArg Prod.snd (W.graph.injOn_edge (x₁ := (i, t)) (x₂ := (i, ((b : ℕ) : ℝ)))
      hd hbI h)
    simp only at this
    fin_cases b <;> simp_all
  rcases (Set.ext_iff.1 W.image_inter_boundary _).1 ⟨himage, hb⟩ with ⟨_, ⟨j, rfl⟩, hj⟩ |
    ⟨_, ⟨j, rfl⟩, hj⟩
  · obtain ⟨i, b, -, -, -, hp, -⟩ := W.hasGraphEnds_reverse.marked j
    exact key i b (hj.symm.trans hp.symm)
  · obtain ⟨i, b, -, -, -, hp, -⟩ := W.hasGraphEnds.marked j
    exact key i b (hj.symm.trans hp.symm)

/-- For strands of colour `V` in the components of finitely many planes of the outgoing surface,
a diffeomorphism fixed near the boundary places a piece of each in the collar over the centre of
its plane, along the second direction of the plane and framed by the first, the coupons staying
out of the collar. -/
theorem exists_fingerPlacing {n : ℕ} {κ : Fin n → E2 → S.surface.carrier}
    (hκ : S.IsFingerPlanes κ) (V : UnrolledWeightModule r) (hW : W.HasAdaptedCollar)
    (hsite : ∀ i, ∃ e, W.graph.strandColour e = V ∧
      W.graph.curve e 0 ∈ connectedComponent (W.bordism.outFace (κ i 0))) :
    ∃ (ψ : W.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ W.Carrier) (δ z₀ η : ℝ),
      IsOrientationPreserving W.bordism.orientation W.bordism.orientation ψ ∧
      (∀ p ∈ (collarModel 2).boundary W.Carrier, ψ p = p) ∧ 0 < δ ∧ δ < z₀ ∧ 0 < η ∧
      (∀ (x : S.surface.carrier) (z : EuclideanHalfSpace 1), z.1 0 < δ →
        ψ (W.bordism.outCollar (x, z)) = W.bordism.outCollar (x, z)) ∧
      (∀ k, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ψ (W.graph.coupon k p) ∉ range W.bordism.outCollar) ∧
      (∀ i (a : E2) (z : EuclideanHalfSpace 1), ‖a‖ < η → |z.1 0 - z₀| < η →
        (W.bordism.outCollar (κ i a, z) ∈ ψ '' W.graph.image ↔ a 0 = 0 ∧ z.1 0 = z₀)) ∧
      ∀ i e, ∀ t ∈ W.graph.domain e, ∀ (a : E2) (z : EuclideanHalfSpace 1),
        ψ (W.graph.curve e t) = W.bordism.outCollar (κ i a, z) → ‖a‖ < η →
        |z.1 0 - z₀| < η → W.graph.strandColour e = V ∧
          differential (collarModel 2) (collarModel 2) ψ (W.graph.curve e t)
              (W.graph.band e t).2 =
            differential (collarModel 2) (collarModel 2) W.bordism.outCollar (κ i a, z)
              (differential (𝓡 2) (𝓡 2) (κ i) a (EuclideanSpace.single 0 1), 0) ∧
          ∃ l : ℝ, 0 < l ∧ differential (collarModel 2) (collarModel 2) ψ (W.graph.curve e t)
              (W.graph.velocity e t) =
            l • differential (collarModel 2) (collarModel 2) W.bordism.outCollar (κ i a, z)
              (differential (𝓡 2) (𝓡 2) (κ i) a (EuclideanSpace.single 1 1), 0) := by
  classical
  choose strand hcol hcc using hsite
  set c := W.bordism.outCollar
  have hc := W.bordism.isOpenEmbedding_outCollar
  let sp := DiscThickening.splitting
  let spD : E3 ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod 𝓘(ℝ)⟯ E2 × ℝ :=
    { toEquiv := sp.toLinearEquiv.toEquiv
      contMDiff_toFun := (contDiff_fst.comp sp.contDiff).contMDiff.prodMk
        (contDiff_snd.comp sp.contDiff).contMDiff
      contMDiff_invFun := sp.symm.contDiff.contMDiff.comp
        (contMDiff_fst.prodMk_space contMDiff_snd) }
  set G : Fin n → E2 × ℝ → S.surface.carrier × EuclideanHalfSpace 1 :=
    fun i => Prod.map (κ i) fun u => halfLineMk (1 + u)
  have hm : ∀ u : ℝ, 0 < 1 + u →
      IsLocalDiffeomorphAt 𝓘(ℝ) (𝓡∂ 1) ∞ (fun u => halfLineMk (1 + u)) u := fun u hu => by
    let shift : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
      { toEquiv := Equiv.addLeft 1
        contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
        contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
    exact (shift.isLocalDiffeomorph u).comp (g := halfLineMk)
      (hg := Manifold.isLocalDiffeomorphAt_halfLineMk hu)
  have hG : ∀ i (y : E2 × ℝ), 0 < 1 + y.2 →
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) ∞ (c ∘ G i) y := fun i y hy =>
    (IsLocalDiffeomorphAt.prodMap (hκ.isLocalDiffeomorph i _) (hm _ hy)).comp (g := c)
      (hg := W.bordism.isLocalDiffeomorph_outCollar _)
  set site : Fin n → E3 → W.Carrier := fun i => (c ∘ G i) ∘ spD
  have hsp : ∀ x, spD x = sp x := fun _ => rfl
  have hsp0 : spD 0 = (0 : E2 × ℝ) := map_zero sp
  have hs0 : ∀ i, site i 0 = c (κ i 0, halfLineMk 1) := fun i => by
    simp only [site, G, comp_apply, hsp0, Prod.map]
    simp
  have hint : ∀ i, site i 0 ∈ (collarModel 2).interior W.Carrier := fun i => by
    rw [← (collarModel 2).compl_boundary, mem_compl_iff, hs0]
    intro hb
    rcases W.bordism.boundary_eq ▸ hb with ⟨q, -, hq⟩ | ⟨q, hq0, hq⟩
    · exact disjoint_left.1 W.bordism.disjoint_collars ⟨q, rfl⟩ ⟨_, hq.symm⟩
    · obtain rfl := hc.injective hq
      have := congrArg halfLineCoord hq0
      simp [Manifold.halfLineCoord_zero, Manifold.halfLineCoord_mk] at this
  have hoff : ∀ i, site i 0 ∉ W.graph.image := fun i => by
    rw [hs0]
    rintro (h | h)
    · obtain ⟨e, t, ht, he⟩ := mem_iUnion.1 h
      obtain ⟨j, z, -, hj, -⟩ := hW.strand e t ht ⟨_, he.symm⟩
      have := congrArg Prod.fst (hc.injective (he.symm.trans hj))
      exact disjoint_left.1 (hκ.disjoint_points i) ⟨0, rfl⟩ ⟨j, this.symm⟩
    · obtain ⟨k, p, hp, hk⟩ := mem_iUnion.1 h
      exact hW.coupon_notMem k p hp ⟨_, hk.symm⟩
  obtain ⟨ψ, K, hK, hKi, hψK, hψo, hψc, hev⟩ := W.graph.exists_strandPlacement planeLineEquiv
    W.bordism.orientation
    (fun k p hp => by
      rw [← (collarModel 2).compl_boundary, mem_compl_iff]
      intro hb
      rcases (Set.ext_iff.1 W.image_inter_boundary _).1
        ⟨Or.inr (mem_iUnion.2 ⟨k, p, hp, rfl⟩), hb⟩ with ⟨_, ⟨j, rfl⟩, hj⟩ | ⟨q, -, hj⟩
      · obtain ⟨i, b, e, he, -, hq, -⟩ := W.hasGraphEnds_reverse.marked j
        exact W.graph.end_notMem_coupon i b e he k ⟨p, hp, hj.symm.trans hq.symm⟩
      · exact hW.coupon_notMem k p hp ⟨_, hj⟩)
    (fun e t => W.curve_mem_interior) site
    (fun i => (spD.isLocalDiffeomorph 0).comp (g := c ∘ G i)
      (hg := hG i _ (by rw [hsp0]; simp)))
    hint
    (fun i k h => by
      have h' := congrArg Prod.fst (hc.injective ((hs0 i).symm.trans (h.trans (hs0 k))))
      by_contra hne
      exact disjoint_left.1 (hκ.pairwise_disjoint hne) ⟨0, rfl⟩ ⟨0, h'.symm⟩)
    hoff strand
    (fun i => by
      have h0 : IsPreconnected ((fun z => c (κ i 0, z)) '' range halfLineMk) :=
        (isPreconnected_range Manifold.continuous_halfLineMk).image _
          (hc.continuous.comp (Continuous.prodMk continuous_const continuous_id)).continuousOn
      have h : site i 0 ∈ connectedComponent (W.bordism.outFace (κ i 0)) :=
        h0.subset_connectedComponent ⟨0, ⟨0, Manifold.halfLineMk_of_nonpos le_rfl⟩, rfl⟩
          ⟨halfLineMk 1, mem_range_self _, (hs0 i).symm⟩
      rw [← connectedComponent_eq h]
      exact hcc i)
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 0, ∀ u : ℝ, |u| < δ → ∀ x, c (x, halfLineMk u) ∉ K := by
    have h : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set S.surface.carrier), c (x, halfLineMk u) ∉ K := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
      refine (show Continuous fun q : ℝ × S.surface.carrier => c (q.2, halfLineMk q.1) from
        hc.continuous.comp (continuous_snd.prodMk (Manifold.continuous_halfLineMk.comp
          continuous_fst))).continuousAt.eventually_mem (hK.isClosed.isOpen_compl.mem_nhds ?_)
      intro hx
      have hb := W.bordism.outFace_mem_boundary x
      rw [← (collarModel 2).compl_interior] at hb
      exact hb (by simpa [Bordism.outFace, Manifold.halfLineMk_of_nonpos] using hKi hx)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 h
    exact ⟨δ, hδ, fun u hu x => hball (by simpa using hu) x trivial⟩
  have hsite_eq : ∀ i (a : E2) (z : EuclideanHalfSpace 1), 0 ≤ z.1 0 →
      site i (sp.symm (a, z.1 0 - 1)) = c (κ i a, z) := fun i a z _ => by
    have hz : halfLineMk (z.1 0) = z := Manifold.halfLineMk_coord z
    simp [site, G, hsp, hz]
  have hη : ∀ i, ∀ᶠ y in 𝓝 ((0 : E2), (1 : ℝ)), ∀ (z : EuclideanHalfSpace 1), z.1 0 = y.2 →
      (c (κ i y.1, z) ∈ ψ '' W.graph.image ↔ y.1 0 = 0 ∧ z.1 0 = 1) ∧
      ∀ e, ∀ t ∈ W.graph.domain e, ψ (W.graph.curve e t) = c (κ i y.1, z) →
        W.graph.strandColour e = V ∧
          differential (collarModel 2) (collarModel 2) ψ (W.graph.curve e t)
              (W.graph.band e t).2 =
            differential (collarModel 2) (collarModel 2) c (κ i y.1, z)
              (differential (𝓡 2) (𝓡 2) (κ i) y.1 (EuclideanSpace.single 0 1), 0) ∧
          ∃ l : ℝ, 0 < l ∧ differential (collarModel 2) (collarModel 2) ψ (W.graph.curve e t)
              (W.graph.velocity e t) =
            l • differential (collarModel 2) (collarModel 2) c (κ i y.1, z)
              (differential (𝓡 2) (𝓡 2) (κ i) y.1 (EuclideanSpace.single 1 1), 0) := fun i => by
    have ht : Tendsto (fun y : E2 × ℝ => sp.symm (y.1, y.2 - 1)) (𝓝 ((0 : E2), (1 : ℝ)))
        (𝓝 0) := by
      have h := (sp.symm.continuous.comp (continuous_fst.prodMk
        (continuous_snd.sub (continuous_const (y := (1 : ℝ)))))).tendsto ((0 : E2), (1 : ℝ))
      simpa [← Prod.zero_eq_mk, Function.comp_def] using h
    filter_upwards [ht.eventually (hev i), continuous_snd.continuousAt.eventually
      (eventually_gt_nhds (show (0 : ℝ) < 1 from one_pos))] with y hy hy2 z hz
    obtain ⟨a, u⟩ := y
    simp only at hy hy2 hz
    subst hz
    obtain ⟨h1, h2⟩ := hy
    rw [hsite_eq i a z hy2.le] at h1 h2
    set x : E3 := sp.symm (a, z.1 0 - 1)
    have hx0 : x 0 = a 0 := rfl
    have hx2 : x 2 = z.1 0 - 1 := rfl
    have hspx : spD x = (a, z.1 0 - 1) := sp.apply_symm_apply _
    have hd : ∀ v : E2, ∀ w : E3, sp w = (v, 0) → differential (𝓡 3) (collarModel 2) (site i) x w =
        differential (collarModel 2) (collarModel 2) c (κ i a, z)
          (differential (𝓡 2) (𝓡 2) (κ i) a v, 0) := fun v w hw => by
      have hpos : 0 < 1 + (z.1 0 - 1) := by linarith
      have hG' := ((hκ.isLocalDiffeomorph i a).mdifferentiableAt (by simp)).hasMFDerivAt.prodMap
        (p := (a, z.1 0 - 1))
        ((hm _ hpos).mdifferentiableAt (by simp)).hasMFDerivAt
      have hcd := (W.bordism.isLocalDiffeomorph_outCollar (G i (a, z.1 0 - 1))).mdifferentiableAt
        (show (∞ : ℕ∞ω) ≠ 0 by simp) |>.hasMFDerivAt
      have hspd : HasMFDerivAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) spD x (sp : E3 →L[ℝ] E2 × ℝ) := by
        have h1 : HasMFDerivAt (𝓡 3) (𝓡 2) (fun y => (sp y).1) x
            ((ContinuousLinearMap.fst ℝ E2 ℝ).comp (sp : E3 →L[ℝ] E2 × ℝ)) :=
          hasMFDerivAt_iff_hasFDerivAt.2 sp.hasFDerivAt.fst
        have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ) (fun y => (sp y).2) x
            ((ContinuousLinearMap.snd ℝ E2 ℝ).comp (sp : E3 →L[ℝ] E2 × ℝ)) :=
          hasMFDerivAt_iff_hasFDerivAt.2 sp.hasFDerivAt.snd
        exact h1.prodMk h2
      have h' := HasMFDerivAt.comp x (hspx.symm ▸ hcd.comp _ hG') hspd
      refine (DFunLike.congr_fun h'.mfderiv w).trans ?_
      have hGx : G i (a, z.1 0 - 1) = (κ i a, z) := by
        have hz : halfLineMk (z.1 0) = z := Manifold.halfLineMk_coord z
        simp [G, hz]
      rw [hspx, ← hGx]
      change differential (collarModel 2) (collarModel 2) c (G i (a, z.1 0 - 1))
        (differential (𝓡 2) (𝓡 2) (κ i) a (sp w).1,
          differential 𝓘(ℝ) (𝓡∂ 1) (fun u => halfLineMk (1 + u)) (z.1 0 - 1) (sp w).2) = _
      rw [hw, map_zero]
    have hw : ∀ k : Fin 2, sp (EuclideanSpace.single (Fin.castSucc k) 1) =
        (EuclideanSpace.single k 1, (0 : ℝ)) := fun k => by
      refine Prod.ext ?_ ?_
      · ext l
        fin_cases k <;> fin_cases l <;> simp [sp, DiscThickening.splitting]
      · fin_cases k <;> simp [sp, DiscThickening.splitting]
    refine ⟨?_, fun e t ht he => ?_⟩
    · rw [h1, hx0, hx2, sub_eq_zero]
    · obtain ⟨hcol', hb, l, hl, hv⟩ := h2 e t ht he
      exact ⟨hcol'.trans (hcol i), hb.trans (hd _ _ (hw 0)), l, hl,
        hv.trans (congrArg (l • ·) (hd _ _ (hw 1)))⟩
  obtain ⟨η, hη0, hball⟩ := Metric.mem_nhds_iff.1 (eventually_all.2 hη)
  have hnear : ∀ (a : E2) (z : EuclideanHalfSpace 1), ‖a‖ < η → |z.1 0 - 1| < η →
      (a, z.1 0) ∈ Metric.ball ((0 : E2), (1 : ℝ)) η := fun a z ha hz => by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.dist_eq]
    exact ⟨ha, hz⟩
  refine ⟨ψ, min δ (1 / 2), 1, η, hψo, fun p hp => hψK p fun h => ?_, lt_min hδ (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), hη0, fun x z hz => hψK _ ?_, fun k p hp => ?_,
    fun i a z ha hz => (hball (hnear a z ha hz) i z rfl).1,
    fun i e t ht a z he ha hz => (hball (hnear a z ha hz) i z rfl).2 e t ht he⟩
  · rw [← (collarModel 2).compl_interior] at hp
    exact hp (hKi h)
  · have := hδK (z.1 0) (by
      rw [abs_of_nonneg z.2]
      exact hz.trans_le (min_le_left _ _)) x
    rwa [show halfLineMk (z.1 0) = z from Manifold.halfLineMk_coord z] at this
  · rw [hψc k p hp]
    exact hW.coupon_notMem k p hp

end DecoratedCobordism

end Canon
