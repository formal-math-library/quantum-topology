import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.OpenFace
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Product
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.TrivialCircle
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.NormalMulticurves.BandPush
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.NormalMulticurves.SlabFamily
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies

/-!
# Circles inside faces

A component whose projection meets no edge runs in an open face, which is a disc, so it bounds a
disc there and is a scalar factor of the class of the link.

## Main results

* `Canon.IdealTriangulation.boundsDisc_of_mem_openFace`
* `Canon.IdealTriangulation.IsTransverseToEdges.exists_omit_component`
-/

noncomputable section

open Set Function Metric Bornology Module
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

open Skein

variable {S : MarkedSurface} {T : IdealTriangulation S}

/-- A simple closed curve in an open face bounds a disc. -/
theorem boundsDisc_of_mem_openFace (c : SimpleClosedCurve (𝓡∂ 2) S.punctured) {f : Fin T.numFaces}
    (h : ∀ t, (c t : S.carrier) ∈ T.openFace f) : c.BoundsDisc := by
  let L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  set V : Set ℂ := L ⁻¹' stdTriangleInterior
  have hVo : IsOpen V :=
    (interior_stdTriangle ▸ isOpen_interior : IsOpen stdTriangleInterior).preimage L.continuous
  have hVc : Convex ℝ V :=
    (interior_stdTriangle ▸ convex_stdTriangle.interior : Convex ℝ stdTriangleInterior
      ).linear_preimage L.toLinearEquiv.toLinearMap
  have hface : ∀ z, L z ∈ stdTriangleInterior → T.face f (L z) ∉ S.marked := fun z hz =>
    T.notMem_marked f _ hz
  let g : V → S.punctured := fun z => ⟨T.face f (L z), hface z.1 z.2⟩
  have hg : Continuous g := Continuous.subtype_mk
    (((T.face_continuousOn f).mono (interior_stdTriangle ▸ interior_subset)).comp_continuous
      (L.continuous.comp continuous_subtype_val) fun z => z.2) _
  have hgi : Injective g := fun z w e => Subtype.ext (L.injective
    (T.face_injOn f z.2 w.2 (congrArg Subtype.val e)))
  -- the curve read in the plane
  set K : Set S.punctured := c.range
  have hK : IsCompact K :=
    (show Periodic c.toFun 1 from c.periodic).compact_of_continuous one_ne_zero
      c.contMDiff_toFun.continuous
  set Z : Set ℂ := L ⁻¹' (stdTriangle ∩ T.face f ⁻¹' (Subtype.val '' K))
  have hZ : IsCompact Z := by
    rw [show Z = L.symm '' (stdTriangle ∩ T.face f ⁻¹' (Subtype.val '' K)) from
      (L.toHomeomorph.image_symm ▸ rfl)]
    exact (isCompact_stdTriangle.of_isClosed_subset
        ((T.face_continuousOn f).preimage_isClosed_of_isClosed
      isCompact_stdTriangle.isClosed (hK.image continuous_subtype_val).isClosed)
      inter_subset_left).image L.symm.continuous
  have hZV : Z ⊆ V := by
    rintro z ⟨hz, x, ⟨t, rfl⟩, hx⟩
    rcases mem_stdTriangle_cases hz with hi | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact hi
    · refine absurd ?_ ((T.disjoint_openFace_skeleton f).notMem_of_mem_left (h t))
      rw [hx]
      exact .inr (mem_iUnion.2 ⟨_, (T.face_side f k).mapsTo hk⟩)
    · refine absurd ?_ ((T.disjoint_openFace_skeleton f).notMem_of_mem_left (h t))
      rw [hx, hk]
      exact .inl (T.face_vertex_mem_marked f k)
  have hex : ∀ t, ∃ z : V, g z = c t ∧ (z : ℂ) ∈ Z := fun t => by
    obtain ⟨y, hy, e⟩ := h t
    refine ⟨⟨L.symm y, by simpa [V] using hy⟩, Subtype.ext (by simpa [g] using e), ?_⟩
    refine ⟨?_, c t, mem_range_self t, by simp [e]⟩
    rw [L.apply_symm_apply]
    exact (interior_stdTriangle ▸ interior_subset : stdTriangleInterior ⊆ stdTriangle) hy
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZ
  let j : Z → S.punctured := fun z => g ⟨z, hZV z.2⟩
  have hj : Topology.IsEmbedding j :=
    ((hg.comp ((continuous_subtype_val : Continuous fun z : Z => (z : ℂ)).subtype_mk
      fun z => hZV z.2)).isClosedEmbedding fun a b e =>
      Subtype.ext (congrArg Subtype.val (hgi e) :)).isEmbedding
  choose z hzg hzZ using hex
  set γ₀ : ℝ → Z := fun t => ⟨z t, hzZ t⟩
  have hjγ : j ∘ γ₀ = c.toFun := funext fun t => hzg t
  have hγ₀ : Continuous γ₀ := hj.continuous_iff.2 (hjγ ▸ c.contMDiff_toFun.continuous)
  have hper : Periodic γ₀ 1 := fun t => hj.injective
    ((congrFun hjγ _).trans ((c.periodic t).trans (congrFun hjγ t).symm))
  set e := (AddCircle.homeomorphCircle one_ne_zero : AddCircle (1 : ℝ) ≃ₜ Circle)
  set γ : Circle → ℂ := fun x => hper.lift (e.symm x)
  have hγc : Continuous γ := continuous_subtype_val.comp
    ((continuous_coinduced_dom.2 (by exact hγ₀)).comp e.symm.continuous)
  have hlift : Injective hper.lift := fun a b => by
    induction a using QuotientAddGroup.induction_on with
    | H s =>
      induction b using QuotientAddGroup.induction_on with
      | H t =>
        intro hst
        rw [hper.lift_coe, hper.lift_coe] at hst
        obtain ⟨k, rfl⟩ := c.injective_mod s t
          ((congrFun hjγ s).symm.trans ((congrArg j hst).trans (congrFun hjγ t)))
        exact QuotientAddGroup.eq_iff_sub_mem.2 ⟨-k, by simp⟩
  have hγi : Injective γ := Subtype.val_injective.comp (hlift.comp e.symm.injective)
  have hrange : range γ = range fun t => (z t : ℂ) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      show (hper.lift (e.symm x) : ℂ) ∈ _
      induction e.symm x using QuotientAddGroup.induction_on with
      | H s => exact ⟨s, (congrArg Subtype.val (hper.lift_coe s)).symm⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨e t, by simp [γ, γ₀]⟩
  -- the disc stays in the face
  obtain ⟨G, hGc, hGi, hGS, hGo, hGb, -, hfr⟩ := exists_jordan_disc hγc hγi
  have hrV : range γ ⊆ V := by
    rw [hrange]
    exact range_subset_iff.2 fun t => (z t).2
  have hball : G '' ball 0 1 ⊆ V := by
    intro w hw
    by_contra hwV
    obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hVc hVo hwV
    obtain ⟨v, hv⟩ : ∃ v : ℂ, 0 < φ v :=
      ⟨w - z 0, by rw [map_sub, sub_pos]; exact hφ _ (z 0).2⟩
    set ray := (fun s : ℝ => w + s • v) '' Ici 0
    have hray : IsPreconnected ray := isPreconnected_Ici.image _ (by fun_prop)
    have hout : ∀ y ∈ ray, y ∉ range γ := by
      rintro _ ⟨s, hs, rfl⟩ hy
      have := hφ _ (hrV hy)
      rw [map_add, map_smul, smul_eq_mul] at this
      nlinarith [mem_Ici.1 hs]
    have hsub : ray ⊆ G '' ball 0 1 :=
      hray.subset_left_of_subset_union hGo isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure)
        (fun y hy => or_iff_not_imp_left.2 fun hyG hyc => hout y hy (by
          rw [← hfr, hGo.frontier_eq]
          exact ⟨hyc, hyG⟩))
        ⟨w, ⟨0, self_mem_Ici, by simp⟩, hw⟩
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hGb.subset hsub)
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 fun e => by simp [e] at hv
    set s := (|C| + ‖w‖ + 1) / ‖v‖
    have hs : 0 ≤ s := by positivity
    have := hC _ ⟨s, hs, rfl⟩
    have h2 : ‖s • v‖ ≤ ‖w + s • v‖ + ‖w‖ := by
      simpa using norm_sub_le (w + s • v) w
    rw [norm_smul, Real.norm_of_nonneg hs, div_mul_cancel₀ _ hv0.ne'] at h2
    linarith [le_abs_self C]
  have hGV : ∀ p ∈ closedBall (0 : ℂ) 1, G p ∈ V := fun p hp => by
    rw [← ball_union_sphere] at hp
    rcases hp with hp | hp
    · exact hball (mem_image_of_mem G hp)
    · exact hrV (hGS ▸ mem_image_of_mem G hp)
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨fun p => g ⟨G p, hGV p p.2⟩, ((hg.comp (Continuous.subtype_mk hGc.domRestrict _)
    ).isClosedEmbedding fun a b hab => hGi.injective (congrArg Subtype.val (hgi hab) :)
      ).isEmbedding, ?_⟩
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨t, ht⟩ := (hGS.trans hrange).subset ⟨p.1, mem_sphere_zero_iff_norm.2 hp, rfl⟩
    exact ⟨t, (hzg t).symm.trans (congrArg g (Subtype.ext ht))⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨p, hp, hpt⟩ := (hGS.trans hrange).superset ⟨t, rfl⟩
    exact ⟨⟨p, sphere_subset_closedBall hp⟩, mem_sphere_zero_iff_norm.1 hp,
      (congrArg g (Subtype.ext hpt)).trans (hzg t)⟩

variable {L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (S.punctured × openUnitInterval)}

/-- **A circle in a face is a scalar factor.** A component of a transverse link whose projection
meets no edge may be omitted at the cost of a scalar; the crossing numbers stay. -/
theorem IsTransverseToEdges.exists_omit_component (h : T.IsTransverseToEdges L) (R : Type*)
    [CommRing R] (A : Rˣ) {i : Fin L.numComponents}
    (hi : ∀ t e, surfaceCurve L i t ∉ (T.edge e).inner) :
    ∃ (L' : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (S.punctured × openUnitInterval)) (k : R),
      T.IsTransverseToEdges L' ∧ L'.numComponents + 1 = L.numComponents ∧
      T.edgeCount L' = T.edgeCount L ∧
      SkeinAlgebra.mk S.puncturedOrientation R A L =
        k • SkeinAlgebra.mk S.puncturedOrientation R A L' := by
  classical
  obtain ⟨f, hf⟩ := T.exists_subset_openFace
    (isPreconnected_range (contMDiff_surfaceCurve (L := L) i).continuous) (range_nonempty _)
    (disjoint_union_right.2 ⟨disjoint_left.2 fun x ⟨t, ht⟩ hm =>
        surfaceCurve_notMem_marked i t (ht ▸ hm),
      disjoint_iUnion_right.2 fun e => disjoint_left.2 fun x ⟨t, ht⟩ hx => hi t e (ht ▸ hx)⟩)
  have himm : ∀ j t, curveVelocity (𝓡∂ 2) (fun u => (L.curve j u).1) t ≠ 0 := fun j t =>
    curveVelocity_fst_ne_zero (h.immersed j t)
  have hinj : ∀ j j' t u, (L.curve j t).1 = (L.curve j' u).1 → j = j' ∧ ∃ k : ℤ, u = t + k :=
    fun j j' t u hjt => h.embedded j j' t u (congrArg Subtype.val hjt)
  let g : Fin L.numComponents → ℝ × ℝ → S.punctured := fun j p => (L.curve j p.2).1
  have hc : ∀ j, ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ fun t => (L.curve j t).1 := fun j =>
    contMDiff_fst.comp (FramedLink.contMDiff_curve L j)
  have hcp : ∀ j, Periodic (fun t => (L.curve j t).1) 1 := fun j t =>
    congrArg Prod.fst (FramedLink.periodic_curve L j t)
  have hflat : ∀ j, ContMDiff 𝓘(ℝ) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞
      fun t => ((L.curve j t).1, middleHeight) := fun j => (hc j).prodMk contMDiff_const
  obtain ⟨L₁, e, he⟩ := exists_framedLink_curve (I := (𝓡∂ 2).prod 𝓘(ℝ)) (by simp) hflat
    (fun j t => Prod.ext (hcp j t) rfl)
    (fun j t => curveVelocity_ne_zero_of_fst ((hflat j).mdifferentiableAt (by simp)) (himm j t))
    (fun j j' s t hst => hinj j j' s t (congrArg Prod.fst hst :))
  obtain ⟨k₁, hk₁⟩ := mk_isFramingMultiple_of_slabFamily (o := S.puncturedOrientation) (R := R)
    (A := A) (by simp) (Equiv.refl _) e (g := g) (h := fun _ _ => (middleHeight : ℝ))
    (fun j => (hc j).comp contDiff_snd.contMDiff) (fun j _ => hcp j) (fun _ => contDiff_const)
    (fun _ _ => rfl) (fun _ _ => middleHeight.2) (fun _ _ => rfl) himm hinj
    (fun _ _ j t => .inl (himm j t)) (fun _ _ j j' t u hjt _ => hinj j j' t u hjt)
    (L' := L₁) fun j t => ⟨(congrArg Prod.fst (he j t) :),
      congrArg (fun x : S.punctured × openUnitInterval => (x.2 : ℝ)) (he j t)⟩
  let c : SimpleClosedCurve (𝓡∂ 2) S.punctured :=
    { toFun := fun t => (L.curve i t).1
      contMDiff_toFun := hc i
      periodic := hcp i
      injective_mod := fun s t hst => (hinj i i s t hst).2
      immersion := himm i }
  have hcd : c.BoundsDisc := boundsDisc_of_mem_openFace c (f := f) fun t => hf ⟨t, rfl⟩
  obtain ⟨k₂, hk₂⟩ := mk_boundsDisc_isFramingMultiple
    (o := thickeningOrientation S.puncturedOrientation) (A := A) (L := L₁) (i := e.symm i)
    (isIntervalBundleWithZeroSection_prod (𝓡∂ 2) S.punctured) (by simp) (by simp)
    (fun j _ t => by rw [he]) c hcd fun t => by rw [he, e.apply_symm_apply]
  let L' := L₁.omitComponent (e.symm i)
  let σ : Fin L'.numComponents → Fin L.numComponents := fun j =>
    e ((Fintype.equivFin {j // j ≠ e.symm i}).symm j).1
  have hσ : ∀ j, surfaceCurve L' j = surfaceCurve L (σ j) := fun j => funext fun t =>
    (congrArg (fun x : S.punctured × openUnitInterval => (x.1 : S.carrier))
      (he ((Fintype.equivFin {j // j ≠ e.symm i}).symm j).1 t) :)
  have hσi : Injective σ := fun a b hab =>
    (Fintype.equivFin _).symm.injective (Subtype.ext (e.injective hab))
  have hn : L₁.numComponents = L.numComponents := by
    simpa using Fintype.card_congr e
  refine ⟨L', _, ⟨⟨fun a b t u hab => ?_, fun a t => ?_, fun a t => ?_⟩, fun a t e' ha => ?_⟩,
    ?_, ?_, hk₁.trans ((congrArg _ (hk₂.trans (smul_smul _ _ _))).trans (smul_smul _ _ _))⟩
  · rw [hσ, hσ] at hab
    exact ⟨hσi (h.embedded _ _ t u hab).1, (h.embedded _ _ t u hab).2⟩
  · rw [hσ]; exact h.immersed _ t
  · rw [hσ]; exact h.mem_interior _ t
  · rw [hσ] at ha ⊢; exact h.transverse _ t e' ha
  · show Fintype.card {j // j ≠ e.symm i} + 1 = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin, hn]
    exact Nat.sub_add_cancel (Fin.pos i)
  · funext e'
    refine congrArg Set.ncard (Set.ext fun x => ⟨?_, ?_⟩) <;> rintro ⟨hx, hxe⟩ <;>
      refine ⟨?_, hxe⟩ <;> obtain ⟨a, t, rfl⟩ := mem_iUnion.1 hx
    · exact mem_iUnion.2 ⟨σ a, t, (congrFun (hσ a) t).symm⟩
    · have ha : a ≠ i := fun ha => hi t e' (ha ▸ hxe)
      refine mem_iUnion.2 ⟨Fintype.equivFin {j // j ≠ e.symm i}
        ⟨e.symm a, e.symm.injective.ne ha⟩, t, ?_⟩
      refine (congrFun (hσ _) t).trans ?_
      simp [σ]

end Canon.IdealTriangulation

end
