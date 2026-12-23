import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.FaceEdges
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.FaceRotation
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.LiftExtension
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FaceGluing
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Colour
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Realisation.Tangle
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LocalRelations.Column
import Canon.Other.Proofs.Skein.MarkedSkeinAlgebra

/-!
# Every colouring is realised in normal position

In the piece over a face the diagram of a colouring is one arc for each strand of the face,
between two different sides, so it is in normal position and has this colouring. With the
heights increasing along the boundary edges it is a positively ordered link.

## Main results

* `Canon.IdealTriangulation.exists_isLink_isNormalWithColour`
-/

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace Canon.IdealTriangulation

open Skein TriangleGluing

variable {S : MarkedSurface} {T : IdealTriangulation S} {c : Fin T.numFaces × Fin 3 → ℕ}

namespace StrandChords

variable (C : T.StrandChords c)

/-- Both ends of a strand are on sides of its face. -/
lemma strandEnd_fst_fst (k : Strand c) (b : Bool) : (strandEnd c (k, b)).1.1 = k.1.1 := by
  cases b <;> rfl

/-- The path of a strand ends on the sides of its spots. -/
lemma path_endTime_mem_side (k : Strand c) (b : Bool) :
    C.path k (endTime b) ∈ stdTriangleSide (strandEnd c (k, b)).1.2 := by
  cases b
  · exact C.start_mem k
  · exact C.stop_mem k

/-- Near an end the path of a strand runs along the fibre at its spot. -/
lemma eventually_path_endTime (k : Strand c) (b : Bool) :
    ∀ᶠ u in 𝓝[Icc 0 1] endTime b, C.path k u = (C.band (strandEnd c (k, b)).1).lift
      (spotPos c (strandEnd c (k, b)), cond b (-C.speed) C.speed * (u - endTime b)) := by
  cases b
  · filter_upwards [nhdsWithin_mono (0 : ℝ) (fun x (hx : x ∈ Icc (0 : ℝ) 1) => hx.1)
      (C.eventually_start k)] with u hu
    simp only [cond_false, endTime, sub_zero]
    exact hu
  · filter_upwards [nhdsWithin_mono (1 : ℝ) (fun x (hx : x ∈ Icc (0 : ℝ) 1) => hx.2)
      (C.eventually_stop k)] with u hu
    refine hu.trans ?_
    simp only [cond_true, endTime, neg_mul, ← mul_neg, neg_sub]
    rfl

variable {G : SurfaceGluing S} {Tp : ∀ k, IdealTriangulation (G.piece k)}
  {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- The piece over a face meets the diagram of the strands in vertical arcs between different
edges, with as many ends over each edge as there are spots on the side under it. -/
theorem exists_pieceTangle (hc : T.gluing.IsCornerData fun k => (c k : ℤ))
    (htri : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
    {K : Fin T.numFaces ≃ Fin G.numPieces}
    {ψ : ∀ f, EuclideanSpace ℝ (Fin 2) → (G.piece (K f)).punctured}
    (hψc : ∀ f, ContinuousOn (ψ f) truncatedTriangle)
    (hψ : ∀ f, ∀ z ∈ truncatedTriangle, (G.proj (K f) (ψ f z) : S.carrier) = T.face f z)
    {E : ∀ f, Fin 3 ≃ Fin (Tp (K f)).numEdges} (hEπ : ∀ f m, π (K f) (E f m) = T.side f m)
    (hE : ∀ f m, ∀ z ∈ stdTriangleSide m,
      (ψ f z : (G.piece (K f)).carrier) ∈ ((Tp (K f)).edge (E f m)).inner)
    {lev : Spot c → ℝ} (hlev : ∀ q, lev q ∈ Ioo (0 : ℝ) 1)
    (hglue : ∀ q, lev (glueSpot hc q) = lev q)
    (hside : ∀ q q', q.1 = q'.1 → lev q = lev q' → q = q')
    {α : Tangle S.punctured} (hα : α.support = ⋃ k : Strand c,
      (fun u => vertPoint (C.point k u) (strandHeight lev k u) 1) '' Icc 0 1)
    (f : Fin T.numFaces) :
    ∃ β : Tangle (G.piece (K f)).punctured, β.numLoops = 0 ∧
      β.support = G.framedProj (K f) ⁻¹' α.support ∧
      (∀ a, (Tp (K f)).endEdge β (a, false) ≠ (Tp (K f)).endEdge β (a, true)) ∧
      ∀ m, (Finset.univ.filter fun p => (Tp (K f)).endEdge β p = E f m).card =
        c (f, m) + c (prevSide (f, m)) := by
  classical
  have hψi : InjOn (ψ f) truncatedTriangle :=
    SurfaceGluing.injOn_lift_face (hψ f) (E f).injective (hE f)
  have hb : ∀ k e, ((Tp k).edge e).IsBoundary := fun k e => SurfaceGluing.edge_isBoundary htri k e
  let e := (Fintype.equivFin {k : Strand c // k.1.1 = f}).symm
  let ι : Fin (Fintype.card {k : Strand c // k.1.1 = f}) → Strand c := fun a => (e a).1
  have hι : ∀ a, (ι a).1.1 = f := fun a => (e a).2
  have hιi : Injective ι := Subtype.val_injective.comp e.injective
  have hιsurj : ∀ k, k.1.1 = f → ∃ a, ι a = k := fun k hk => ⟨e.symm ⟨k, hk⟩, by simp [ι]⟩
  have hιf : ∀ a b, (strandEnd c (ι a, b)).1.1 = f := fun a b =>
    (strandEnd_fst_fst (ι a) b).trans (hι a)
  -- the lifted strands
  let L : Strand c → ℝ → (G.piece (K f)).punctured := fun k u =>
    ψ f (C.path k (projIcc (0 : ℝ) 1 zero_le_one u))
  have hLval : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, L k u = ψ f (C.path k u) := fun k u hu => by
    simp [L, projIcc_of_mem zero_le_one hu]
  have hproj : ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, G.proj (K f) (L (ι a) u) = C.point (ι a) u :=
    fun a u hu => Subtype.ext (by
      rw [hLval _ u hu, C.coe_point _ hu, hψ f _ (C.path_mem _ hu), hι a])
  have hLc : ∀ k, ContinuousOn (L k) (Icc 0 1) := fun k =>
    ((hψc f).comp (C.continuousOn k) fun u hu => C.path_mem k hu).congr fun u hu => hLval k u hu
  have hLs : ∀ a, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (L (ι a)) (Icc 0 1) := fun a =>
    G.contMDiffOn_lift (uniqueDiffOn_Icc zero_lt_one) (C.contMDiffOn_point (ι a)) (hLc _)
      fun u hu => hproj a u hu
  have hLd : ∀ a, ∀ u ∈ Icc (0 : ℝ) 1,
      MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) (L (ι a)) (Icc 0 1) u := fun a u hu =>
    ((hLs a) u hu).mdifferentiableWithinAt (by simp)
  have hLv : ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, shadowVelocity (L (ι a)) u ≠ 0 := fun a u hu h0 => by
    refine C.shadowVelocity_point_ne_zero (ι a) hu ?_
    have hc' := (((G.proj_contMDiff (K f)).mdifferentiableAt (by simp)
      (x := L (ι a) u)).hasMFDerivAt.comp_hasMFDerivWithinAt u
        (hLd a u hu).hasMFDerivWithinAt).congr_of_eventuallyEq (f₁ := C.point (ι a))
      (eventually_nhdsWithin_of_forall fun t ht => (hproj a t ht).symm) (hproj a u hu).symm
    rw [shadowVelocity, hc'.mfderivWithin
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one u hu))]
    exact Eq.trans (congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) (G.proj (K f)) (L (ι a) u)) h0) (map_zero _)
  have hLi : ∀ a b, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, L (ι a) u = L (ι b) v →
      a = b ∧ u = v := fun a b u hu v hv h => by
    obtain ⟨h₁, h₂⟩ := C.eq_of_path_eq _ _ ((hι a).trans (hι b).symm) u hu v hv
      (hψi (C.path_mem _ hu) (C.path_mem _ hv) (by rw [← hLval _ u hu, ← hLval _ v hv, h]))
    exact ⟨hιi h₁, h₂⟩
  have hmemE : ∀ a b, (L (ι a) (endTime b) : (G.piece (K f)).carrier) ∈
      ((Tp (K f)).edge (E f (strandEnd c (ι a, b)).1.2)).inner := fun a b => by
    rw [hLval _ _ (endTime_mem b)]
    exact hE f _ _ (C.path_endTime_mem_side _ b)
  have hbd : ∀ a b, (𝓡∂ 2).IsBoundaryPoint (L (ι a) (endTime b)) := fun a b =>
    (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (hb _ _ (hmemE a b))
  have hHe : ∀ k b, strandHeight lev k (endTime b) = lev (strandEnd c (k, b)) := fun k b =>
    (eventually_strandHeight lev k b).self_of_nhds
  have hHd : ∀ k, ∀ u, MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ) (strandHeight lev k) (Icc 0 1) u :=
    fun k u => ((contDiff_strandHeight lev k).contMDiff.mdifferentiableAt
      (by simp)).mdifferentiableWithinAt
  let arc : Fin (Fintype.card {k : Strand c // k.1.1 = f}) → ℝ →
      FramedPoint (G.piece (K f)).punctured :=
    fun a u => vertPoint (L (ι a) u) (strandHeight lev (ι a) u) 1
  have hband : IsTangleBand (fun i : Fin 0 => i.elim0) arc :=
    { loops := (FramedLink.emptyLink thickeningModel _).isFramedLinkBand
      smooth := fun a => contMDiffOn_vertPoint (hLs a)
        (contDiff_strandHeight lev _).contMDiff.contMDiffOn contMDiffOn_const
      injective := fun a b u hu v hv h => hLi a b u hu v hv (congrArg Prod.fst h :)
      disjoint := fun i => i.elim0
      loop_height := fun i => i.elim0
      arc_height := fun a u _ => strandHeight_mem hlev _ u
      loop_interior := fun i => i.elim0
      arc_interior := fun a u hu => by
        refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hbu => ?_
        obtain ⟨x, hx⟩ := SurfaceGluing.exists_edge_of_isBoundaryPoint (Tp := Tp) hbu
        have h1 : (G.proj (K f) (L (ι a) u) : S.carrier) ∈ _ := SurfaceGluing.proj_mem_inner hG hx
        rw [hproj a u (Ioo_subset_Icc_self hu)] at h1
        exact (T.edge_face_disjoint _ _).notMem_of_mem_left h1 (C.point_mem_openFace _ hu)
      end_boundary := fun a b => hbd a b
      transverse := fun a b => by
        have hu := endTime_mem b
        show (arcVelocity (fun u => (L (ι a) u, strandHeight lev (ι a) u)) (endTime b)).1 0 ≠ 0
        rw [arcVelocity_prodMk_fst hu (hLd a _ hu) (hHd _ _)]
        set q := strandEnd c (ι a, b)
        set H : Set (ℝ × ℝ) := {z | 0 ≤ z.2}
        have hqf : q.1.1 = f := hιf a b
        have hmem : ∀ z ∈ H, (C.band q.1).lift z ∈ truncatedTriangle := fun z hz => by
          obtain ⟨s, t⟩ := z
          rcases (show (0 : ℝ) ≤ t from hz).eq_or_lt with rfl | h
          · exact stdTriangleSide_subset_truncatedTriangle _ ((C.band q.1).lift_mem_side s)
          · exact stdTriangleInterior_subset_truncatedTriangle
              ((C.band q.1).lift_mem_sector (z := (s, t)) h).1
        let bq : ℝ × ℝ → (G.piece (K f)).punctured := fun z => ψ f ((C.band q.1).lift z)
        have hbp : ∀ z ∈ H, G.proj (K f) (bq z) = C.bandPt q z := fun z hz => Subtype.ext (by
          rw [hψ f _ (hmem z hz), C.coe_bandPt q hz, ← (C.band q.1).face_lift hz, hqf])
        have hH : UniqueDiffOn ℝ H := by
          rw [show H = univ ×ˢ Ici (0 : ℝ) by ext; simp [H]]
          exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
        have hbs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ bq H :=
          G.contMDiffOn_lift hH (C.contMDiffOn_bandPt q)
            ((hψc f).comp (C.band q.1).continuousOn_lift hmem) hbp
        have hz0 : ((spotPos c q, 0) : ℝ × ℝ) ∈ H := (le_refl (0 : ℝ) :)
        refine shadowVelocity_ne_zero_of_fibre (b := bq) (s := spotPos c q)
          (d := cond b (-C.speed) C.speed) ((hbs _ hz0).mdifferentiableWithinAt (by simp))
          (fun v w hvw => C.injective_mfderivWithin_bandPt q le_rfl ?_) (fun x => ?_) hu ?_
          (fun u hu' => ?_) ?_
        · have hc' := (((G.proj_contMDiff (K f)).mdifferentiableAt (by simp)
            (x := bq (spotPos c q, 0))).hasMFDerivAt.comp_hasMFDerivWithinAt _
              ((hbs _ hz0).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
            ).congr_of_eventuallyEq (f₁ := C.bandPt q)
            (eventually_nhdsWithin_of_forall fun z hz => (hbp z hz).symm) (hbp _ hz0).symm
          rw [hc'.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hH _ hz0))]
          exact congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) (G.proj (K f)) (bq (spotPos c q, 0))) hvw
        · exact (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2
            (hb _ _ (hE f _ _ ((C.band q.1).lift_mem_side x)))
        · cases b <;> simp only [cond_false, cond_true, ne_eq, neg_eq_zero] <;>
            exact C.speed_pos.ne'
        · obtain ⟨h0, h1⟩ := hu'
          have := C.speed_pos
          cases b <;> simp only [cond_false, cond_true, endTime] <;> nlinarith
        · filter_upwards [C.eventually_path_endTime (ι a) b, self_mem_nhdsWithin] with u hu' huI
          rw [hLval _ u huI, hu']
      independent := fun a u hu => by
        refine linearIndependent_vertical ?_ one_ne_zero
        show (arcVelocity (fun v => (L (ι a) v, strandHeight lev (ι a) v)) u).1 ≠ 0
        rw [arcVelocity_prodMk_fst hu (hLd a u hu) (hHd _ _)]
        exact hLv a u hu
      vertical := fun a b => ⟨1, one_pos, rfl⟩
      heights_ne := fun p q hpq hs he => by
        obtain ⟨a, b⟩ := p
        obtain ⟨a', b'⟩ := q
        have hm := (E f).injective
          (SurfaceGluing.eq_of_sameBoundaryEdge hs (hmemE a b) (hmemE a' b'))
        have hsp := hside _ _ (Prod.ext ((hιf a b).trans (hιf a' b').symm) hm)
          ((hHe _ b).symm.trans (he.trans (hHe _ b')))
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((bijective_strandEnd c).1 hsp)
        exact hpq (Prod.ext (hιi h1) h2) }
  let β : Tangle (G.piece (K f)).punctured := ⟨0, _, fun i => i.elim0, arc, hband⟩
  have hedge : ∀ p : β.End, (Tp (K f)).endEdge β p = E f (strandEnd c (ι p.1, p.2)).1.2 :=
    fun p => (Tp (K f)).endEdge_eq_iff.2 (hmemE p.1 p.2)
  refine ⟨β, rfl, ?_, fun a h => ?_, fun m => ?_⟩
  · -- the inverse image
    ext x
    constructor
    · rintro (hx | hx)
      · obtain ⟨i, -⟩ := mem_iUnion.1 hx
        exact i.elim0
      · obtain ⟨a, u, hu, rfl⟩ := mem_iUnion.1 hx
        rw [mem_preimage, hα]
        refine mem_iUnion.2 ⟨ι a, u, hu, ?_⟩
        show vertPoint (C.point (ι a) u) _ _ = _
        rw [← hproj a u hu]
        exact (G.framedProj_vertical (K f) (L (ι a) u) _ 1).symm
    · intro hx
      rw [mem_preimage, hα] at hx
      obtain ⟨k, u, hu, hxe⟩ := mem_iUnion.1 hx
      have hxp : G.proj (K f) x.proj.1 = C.point k u :=
        (congrArg (fun q : FramedPoint S.punctured => q.proj.1) hxe).symm
      suffices hlift : ∃ a v, v ∈ Icc (0 : ℝ) 1 ∧ x.proj.1 = L (ι a) v ∧
          C.point (ι a) v = C.point k u ∧
          strandHeight lev (ι a) v = strandHeight lev k u by
        obtain ⟨a, v, hv, hxv, hpv, hhv⟩ := hlift
        have hev : vertPoint (C.point (ι a) v) (strandHeight lev (ι a) v) 1 =
            vertPoint (C.point k u) (strandHeight lev k u) 1 := by rw [hpv, hhv]
        refine .inr (mem_iUnion.2 ⟨a, v, hv, ?_⟩)
        refine (G.framedProj_injective_at (Prod.ext ?_ ?_) ?_).symm
        · exact hxv
        · exact (congrArg (fun q : FramedPoint S.punctured => q.proj.2) (hev.trans hxe)).symm
        · refine hxe.symm.trans (hev.symm.trans ?_)
          rw [← hproj a v hv]
          exact (G.framedProj_vertical (K f) (L (ι a) v) _ 1).symm
      have hcase : u ∈ Ioo (0 : ℝ) 1 ∨ ∃ b, u = endTime b := by
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | h
        exacts [.inr ⟨false, rfl⟩, .inr ⟨true, rfl⟩, .inl h]
      rcases hcase with huI | ⟨b, rfl⟩
      · have hz : C.path k u ∈ truncatedTriangle := C.path_mem k hu
        have hval : (G.proj (K k.1.1) (ψ k.1.1 (C.path k u)) : S.carrier) = C.point k u := by
          rw [hψ _ _ hz, C.coe_point k hu]
        have hsig := G.eq_of_proj_eq (x := ⟨K f, x.proj.1⟩)
          (y := ⟨K k.1.1, ψ k.1.1 (C.path k u)⟩) (hxp.trans (Subtype.ext hval).symm)
          (SurfaceGluing.mem_offCut_of_notMem_skeleton hG (by
            rw [hxp]
            exact (T.disjoint_openFace_skeleton _).notMem_of_mem_left
              (C.point_mem_openFace k huI)))
        obtain ⟨hK, hz'⟩ := Sigma.mk.inj_iff.1 hsig
        have hf : f = k.1.1 := K.injective hK
        subst hf
        obtain ⟨a, ha⟩ := hιsurj k rfl
        exact ⟨a, u, hu, by rw [ha, eq_of_heq hz', hLval _ u hu], by rw [ha], by rw [ha]⟩
      · rw [C.point_endTime] at hxp ⊢
        rw [hHe]
        set q := strandEnd c (k, b)
        obtain ⟨e', he', hxe'⟩ := SurfaceGluing.exists_edge_over hb hG
          (show (G.proj (K f) x.proj.1 : S.carrier) ∈ _ from hxp ▸ C.spotPt_mem q)
        obtain ⟨m, rfl⟩ := (E f).surjective e'
        rw [hEπ] at he'
        obtain ⟨q', hq', hp', hl'⟩ : ∃ q' : Spot c, q'.1 = (f, m) ∧
            C.spotPt q' = C.spotPt q ∧ lev q' = lev q := by
          by_cases h : (f, m) = q.1
          · exact ⟨q, h.symm, rfl, rfl⟩
          · exact ⟨glueSpot hc q, (glueSpot_fst hc q).trans
              (glueSide_eq_of_side_eq (G := T.gluing) h he'),
              ((C.spotPt_eq_iff hc).2 (.inr rfl)).symm, hglue q⟩
        obtain ⟨⟨k', b'⟩, rfl⟩ := (bijective_strandEnd c).2 q'
        obtain ⟨a, rfl⟩ := hιsurj k'
          ((strandEnd_fst_fst k' b').symm.trans (congrArg Prod.fst hq'))
        refine ⟨a, endTime b', endTime_mem b', ?_, by rw [C.point_endTime, hp'],
          by rw [hHe, hl']⟩
        have hmem' := hmemE a b'
        rw [hq'] at hmem'
        refine SurfaceGluing.injOn_proj_edge hb hG (E f m) hxe' hmem' ?_
        show (G.proj (K f) x.proj.1 : S.carrier) = G.proj (K f) (L (ι a) (endTime b'))
        rw [hxp, hproj a _ (endTime_mem b'), C.point_endTime, hp']
  · rw [hedge, hedge] at h
    simpa [strandEnd, nextSide] using (E f).injective h
  · -- the ends over an edge
    have hdata : ∀ i : Fin (c (f, m) + c (prevSide (f, m))), ∃ p : β.End,
        strandEnd c (ι p.1, p.2) = ⟨(f, m), i⟩ := fun i => by
      obtain ⟨⟨k, b⟩, hk⟩ := (bijective_strandEnd c).2 ⟨(f, m), i⟩
      obtain ⟨a, rfl⟩ := hιsurj k ((strandEnd_fst_fst k b).symm.trans
        (congrArg (fun q : Spot c => q.1.1) hk))
      exact ⟨(a, b), hk⟩
    choose P hP using hdata
    refine ((Finset.card_bij (s := (Finset.univ : Finset (Fin _))) (fun i _ => P i)
      (fun i _ => ?_) (fun i _ j _ h => ?_) fun p hp => ?_).symm).trans (Finset.card_fin _)
    · rw [Finset.mem_filter, hedge, hP]
      exact ⟨Finset.mem_univ _, rfl⟩
    · have h' : (⟨(f, m), i⟩ : Spot c) = ⟨(f, m), j⟩ := by rw [← hP i, ← hP j, h]
      exact eq_of_heq (Sigma.mk.inj_iff.1 h').2
    · rw [Finset.mem_filter, hedge] at hp
      obtain ⟨⟨h, i⟩, hq⟩ : ∃ q : Spot c, strandEnd c (ι p.1, p.2) = q := ⟨_, rfl⟩
      obtain rfl : h = (f, m) := by
        refine (congrArg Sigma.fst hq).symm.trans (Prod.ext (hιf _ _) ((E f).injective hp.2))
      refine ⟨i, Finset.mem_univ _, ?_⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((bijective_strandEnd c).1 ((hP i).trans hq.symm))
      exact Prod.ext (hιi h1) h2

end StrandChords

variable (T c) in
/-- Every colouring is the colouring of a positively ordered link in normal position. -/
theorem exists_isLink_isNormalWithColour (hc : T.gluing.IsCornerData fun k => (c k : ℤ)) :
    ∃ α : StatedTangle S.punctured, S.IsLink α ∧ α.toTangle.IsPositivelyOrdered ∧
      T.IsNormalWithColour α.toTangle c := by
  classical
  obtain ⟨C⟩ := nonempty_strandChords T c
  obtain ⟨lev, hlev, hglue, hside, hord⟩ := C.exists_spotHeight hc
  obtain ⟨α, hemb, hend, hsup⟩ := C.exists_tangle hc hlev hglue hside
  refine ⟨⟨α, fun _ => 1⟩, ⟨fun _ => rfl, fun p => ?_⟩, fun p q hpre => ?_, ?_⟩
  · obtain ⟨q, hq, e⟩ := hend p
    show HasMarkedCircle (α.endPoint p).proj.1
    rw [e]
    exact (C.band q.1).hasMarkedCircle_linePoint
      ((T.gluing_isBoundaryEdge_iff _).1 (glueSide_eq_self_iff.1 hq)) _
  · obtain ⟨p', hp', ep⟩ := hend p
    obtain ⟨q', hq', eq'⟩ := hend q
    show (α.endPoint p).proj.2 < (α.endPoint q).proj.2
    rw [ep, eq']
    exact hord p' q' hp' hq' (by rwa [ep, eq'] at hpre)
  -- normal position over the faces
  obtain ⟨K, ψ, E, hKψ⟩ := SurfaceGluing.exists_pieces_over_faces
    T.isIdealTriangle_faceGluing T.isCompatible_faceGluing
  choose β hβ0 hβs hβe hβc using fun k => show ∃ β : Tangle (T.faceGluing.piece k).punctured,
      β.numLoops = 0 ∧ β.support = T.faceGluing.framedProj k ⁻¹' α.support ∧
      (∀ a, triangleTriangulation.endEdge β (a, false) ≠
        triangleTriangulation.endEdge β (a, true)) ∧
      ∀ m, (Finset.univ.filter fun p => triangleTriangulation.endEdge β p =
          E (K.symm k) m).card =
        c (K.symm k, m) + c (prevSide (K.symm k, m)) by
    obtain ⟨t, rfl⟩ := K.surjective k
    rw [K.symm_apply_apply]
    exact C.exists_pieceTangle hc T.isIdealTriangle_faceGluing T.isCompatible_faceGluing
      (K := K) (ψ := ψ) (E := E) (fun f => (hKψ f).1) (fun f => (hKψ f).2.1)
      (fun f m => ((hKψ f).2.2.1 m).1) (fun f m => ((hKψ f).2.2.1 m).2) hlev hglue hside hsup t
  have hn : T.faceGluing.IsNormal (fun _ => triangleTriangulation) α β := ⟨hβs, hemb, hβ0, hβe⟩
  refine ⟨⟨T.faceGluing, _, T.faceGluingEdge, β, T.isIdealTriangle_faceGluing,
    T.isCompatible_faceGluing, hn⟩, ?_⟩
  rintro ⟨f, m⟩
  have h := hn.crossingCount_eq_card (fun k e => SurfaceGluing.edge_isBoundary
    (Tp := fun _ => triangleTriangulation) T.isIdealTriangle_faceGluing k e)
    T.isCompatible_faceGluing (K f) (E f m)
  rw [((hKψ f).2.2.1 m).1] at h
  have h' := hβc (K f) m
  rw [K.symm_apply_apply] at h'
  have hsum : T.crossingCount α (T.side f m) = c (f, m) + c (prevSide (f, m)) :=
    h.trans h'
  show (T.crossingCount α (T.side f m) : ℤ) = _
  rw [hsum, sideTotal]
  push_cast
  rfl

end Canon.IdealTriangulation

end
