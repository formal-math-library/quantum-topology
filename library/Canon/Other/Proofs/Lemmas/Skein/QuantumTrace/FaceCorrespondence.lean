import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.EdgeCount
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.OpenFace
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleInverse
import Canon.Other.Proofs.Lemmas.Manifold.Isotopy.Orientation
import Canon.Other.Proofs.Manifold.Surface.Cutting

/-!
# The faces of a triangulated surface and of its pieces

When triangulations of the pieces of a cut surface assemble to one of the surface, the projections
carry the open faces of the pieces bijectively onto the open faces of the surface, and the sides of
each face go to those of its image in the same cyclic order. This holds also for faces with two
sides glued to one another.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.SurfaceGluing

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  (k : Fin G.numPieces) (f : Fin (Tp k).numFaces)

variable (Tp) in
open Classical in
/-- The map of a face of a piece into the punctured piece, constant at the corners. -/
def faceLift (z : EuclideanPlane) : (G.piece k).punctured :=
  if h : (Tp k).face f z ∈ (G.piece k).punctured then ⟨(Tp k).face f z, h⟩
  else ⟨_, (Tp k).notMem_marked f
    (EuclideanSpace.single (0 : Fin 2) (1 / 4) + EuclideanSpace.single (1 : Fin 2) (1 / 4))
    (by norm_num [stdTriangleInterior])⟩

variable (Tp) in
/-- The map of a face of a piece into the surface. -/
def pieceFace (z : EuclideanPlane) : S.carrier := (G.proj k (faceLift Tp k f z) : S.carrier)

/-- Off the corners a face of a piece misses the marked points. -/
lemma face_mem_punctured {z : EuclideanPlane}
    (hz : z ∈ stdTriangle \ range stdTriangleVertex) :
    (Tp k).face f z ∈ (G.piece k).punctured :=
  fun h => hz.2 (((Tp k).face_mem_marked_iff hz.1).1 h)

/-- Off the corners the lift is the face map. -/
lemma coe_faceLift {z : EuclideanPlane} (hz : z ∈ stdTriangle \ range stdTriangleVertex) :
    ((faceLift Tp k f z : (G.piece k).punctured) : (G.piece k).carrier) = (Tp k).face f z := by
  rw [faceLift, dif_pos (face_mem_punctured k f hz)]

/-- A face of a piece is continuous in the surface off the corners. -/
lemma continuousOn_pieceFace :
    ContinuousOn (pieceFace Tp k f) (stdTriangle \ range stdTriangleVertex) := by
  refine (continuous_subtype_val.comp (G.proj_contMDiff k).continuous).comp_continuousOn ?_
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
  exact (((Tp k).face_continuousOn f).mono sdiff_subset).congr fun z hz => coe_faceLift k f hz

/-- Over a point only finitely many points of a face of a piece lie. -/
lemma finite_pieceFace_fibre (y : S.carrier) :
    ((stdTriangle \ range stdTriangleVertex) ∩ pieceFace Tp k f ⁻¹' {y}).Finite := by
  have hfib : {x : (G.piece k).punctured | (G.proj k x : S.carrier) = y}.Finite := by
    by_cases hy : ∃ x, (G.proj k x : S.carrier) = y
    · obtain ⟨x, rfl⟩ := hy
      by_cases hc : ∃ c, (G.proj k x : S.carrier) ∈ (G.cutArc c).inner
      · have h2 : {x' : Σ j, (G.piece j).punctured | G.proj x'.1 x'.2 = G.proj k x}.Finite :=
          finite_of_ncard_ne_zero (by rw [(G.fibre_cut _ hc).1]; decide)
        exact (h2.preimage sigma_mk_injective.injOn).subset fun x' hx' => Subtype.ext hx'
      · push Not at hc
        exact (finite_singleton x).subset fun x' hx' => (eq_of_heq (Sigma.mk.inj
          (G.injective_off_cut ⟨k, x⟩ ⟨k, x'⟩ (Subtype.ext hx'.symm) hc)).2).symm
    · exact finite_empty.subset fun x hx => hy ⟨x, hx⟩
  refine (hfib.biUnion fun x _ => (Tp k).finite_face_fibre f (x : (G.piece k).carrier)).subset ?_
  rintro z ⟨hz, e⟩
  exact mem_biUnion (x := faceLift Tp k f z) e ⟨hz.1, (coe_faceLift k f hz).symm⟩

/-- Inside a face of a piece its map into the surface is positive. -/
lemma positivelyEmbeds_pieceFace {z : EuclideanPlane} (hz : z ∈ stdTriangleInterior) :
    PositivelyEmbeds S.orientation (pieceFace Tp k f) z := by
  have hopen : IsOpen stdTriangleInterior := interior_stdTriangle ▸ isOpen_interior
  set P : (G.piece k).punctured → S.carrier := fun x => (G.proj k x : S.carrier)
  have hev : (fun w => ((faceLift Tp k f w : (G.piece k).punctured) : (G.piece k).carrier))
      =ᶠ[𝓝 z] (Tp k).face f := eventually_of_mem (hopen.mem_nhds hz) fun w hw =>
    coe_faceLift k f (interior_subset_sdiff_vertex hw)
  have hs : ContMDiffAt 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) ∞ (faceLift Tp k f) z :=
    (ContMDiffAt.subtypeVal_comp_iff _ _ _).1
      ((((Tp k).face_contMDiffOn f).contMDiffAt (hopen.mem_nhds hz)).congr_of_eventuallyEq hev)
  have hd := hs.mdifferentiableAt (by simp)
  have hPd : MDifferentiable (𝓡∂ 2) (𝓡∂ 2) P :=
    (contMDiff_subtype_val.comp (G.proj_contMDiff k)).mdifferentiable (by simp)
  have hP : IsOrientationPreserving (G.piece k).puncturedOrientation S.orientation P :=
    (S.orientation.isOrientationPreserving_restrict S.punctured).comp (G.proj_orientation k)
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))
      ((G.proj_contMDiff k).mdifferentiable (by simp))
  refine positivelyEmbeds_of_mfderiv hopen hz
    ((continuousOn_pieceFace k f).mono interior_subset_sdiff_vertex)
    ((hPd _).comp z hd) ?_
  obtain ⟨_, hiff⟩ := hP (faceLift Tp k f z)
  obtain ⟨_, hiff'⟩ :=
    (G.piece k).orientation.isOrientationPreserving_restrict (G.piece k).punctured
      (faceLift Tp k f z)
  set A := mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (faceLift Tp k f) z
  have hA : (differential (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : (G.piece k).punctured → _)
      (faceLift Tp k f z)).comp A =
        mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) ((Tp k).face f) z :=
    ((mfderiv_comp z (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)) hd).symm.trans
      hev.mfderiv_eq)
  have hB : mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (pieceFace Tp k f) z =
      (differential (𝓡∂ 2) (𝓡∂ 2) P (faceLift Tp k f z)).comp A :=
    mfderiv_comp z (hPd _) hd
  have hv : Canon.IsPositiveFrame ((G.piece k).puncturedOrientation.orient (faceLift Tp k f z))
      fun i => ![A (EuclideanSpace.single 0 (1 : ℝ)), A (EuclideanSpace.single 1 (1 : ℝ))]
        (Fin.cast finrank_euclideanSpace_fin i) := by
    refine (hiff' _).2 ?_
    have hthis : Canon.IsPositiveFrame ((G.piece k).orientation.orient ((Tp k).face f z))
        fun i => ![mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) ((Tp k).face f) z
            (EuclideanSpace.single 0 (1 : ℝ)),
          mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) ((Tp k).face f) z
            (EuclideanSpace.single 1 (1 : ℝ))] (Fin.cast finrank_euclideanSpace_fin i) :=
      (Tp k).face_positive f z hz
    rw [← coe_faceLift k f (interior_subset_sdiff_vertex hz)] at hthis
    refine (congrArg _ (funext fun i => ?_)).mp hthis
    simp only [frameMap, Fin.cast_eq_self]
    generalize Fin.cast finrank_euclideanSpace_fin i = j
    fin_cases j <;> exact (DFunLike.congr_fun hA _).symm
  refine (congrArg _ (funext fun i => ?_)).mp ((hiff _).1 hv)
  simp only [frameMap, Fin.cast_eq_self]
  generalize Fin.cast finrank_euclideanSpace_fin i = j
  fin_cases j <;> exact (DFunLike.congr_fun hB _).symm

variable (h : G.IsCompatible T Tp π)
include h

/-- The open faces of the pieces go off the edges of the surface. -/
lemma pieceFace_notMem_inner {z : EuclideanPlane} (hz : z ∈ stdTriangleInterior)
    (i : Fin T.numEdges) : pieceFace Tp k f z ∉ (T.edge i).inner := by
  intro hi
  obtain ⟨j, e, rfl⟩ := h.2.1 i
  obtain ⟨x, hx, ex⟩ := (h.1 j e).symm.subset hi
  have hface : (faceLift Tp k f z : (G.piece k).carrier) ∈ (Tp k).openFace f :=
    ⟨z, hz, (coe_faceLift k f (interior_subset_sdiff_vertex hz)).symm⟩
  by_cases hc : ∃ c, pieceFace Tp k f z ∈ (G.cutArc c).inner
  · refine disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary ((Tp k).face_mem_interior f hz) ?_
    rw [← coe_faceLift k f (interior_subset_sdiff_vertex hz)]
    exact (G.fibre_cut _ hc).2 ⟨k, faceLift Tp k f z⟩ rfl
  · push Not at hc
    obtain ⟨rfl, he⟩ := Sigma.mk.inj
      (G.injective_off_cut ⟨k, faceLift Tp k f z⟩ ⟨j, x⟩ (Subtype.ext ex.symm) hc)
    exact disjoint_left.1 ((Tp k).edge_face_disjoint e f) (eq_of_heq he ▸ hx) hface

/-- Over a point of the open faces of the pieces there is only one point. -/
lemma eq_of_proj_eq_pieceFace {z : EuclideanPlane} (hz : z ∈ stdTriangleInterior)
    {j : Fin G.numPieces} {x : (G.piece j).punctured}
    (e : (G.proj j x : S.carrier) = pieceFace Tp k f z) :
    (⟨k, faceLift Tp k f z⟩ : Σ j, (G.piece j).punctured) = ⟨j, x⟩ :=
  G.injective_off_cut ⟨k, faceLift Tp k f z⟩ ⟨j, x⟩ (Subtype.ext e.symm) fun c hc => by
    obtain ⟨i, hi⟩ := h.2.2 c
    exact pieceFace_notMem_inner k f h hz i (hi ▸ hc)

/-- A point of the surface over which a point of an open face of a piece lies determines both. -/
lemma eq_of_pieceFace_eq {z : EuclideanPlane} (hz : z ∈ stdTriangleInterior) {j : Fin G.numPieces}
    {g : Fin (Tp j).numFaces} {w : EuclideanPlane} (hw : w ∈ stdTriangle \ range stdTriangleVertex)
    (e : pieceFace Tp j g w = pieceFace Tp k f z) :
    (⟨j, g⟩ : Σ j, Fin (Tp j).numFaces) = ⟨k, f⟩ ∧ w = z := by
  obtain ⟨rfl, he⟩ := Sigma.mk.inj (eq_of_proj_eq_pieceFace k f h hz e)
  have := congrArg Subtype.val (eq_of_heq he)
  rw [coe_faceLift k f (interior_subset_sdiff_vertex hz), coe_faceLift k g hw] at this
  obtain ⟨rfl, rfl⟩ := (Tp k).eq_of_face_eq_interior hw.1 hz this.symm
  exact ⟨rfl, rfl⟩

/-- An open face of a piece is embedded in the surface. -/
lemma injOn_pieceFace : InjOn (pieceFace Tp k f) stdTriangleInterior := fun _ hw _ hz e =>
  (eq_of_pieceFace_eq k f h hz (interior_subset_sdiff_vertex hw) e).2

/-- The image of an open face of a piece is open. -/
lemma isOpen_image_pieceFace : IsOpen (pieceFace Tp k f '' stdTriangleInterior) :=
  isOpen_image_of_plane_injOn (interior_stdTriangle ▸ isOpen_interior)
    ((continuousOn_pieceFace k f).mono interior_subset_sdiff_vertex) (injOn_pieceFace k f h)

omit k f in
/-- Each point of an open face of the surface lies under an open face of a piece. -/
lemma exists_pieceFace_eq {F : Fin T.numFaces} {y : S.carrier} (hy : y ∈ T.openFace F) :
    ∃ p : Σ j, Fin (Tp j).numFaces, y ∈ pieceFace Tp p.1 p.2 '' stdTriangleInterior := by
  have hm : y ∈ S.punctured := by
    obtain ⟨z, hz, rfl⟩ := hy
    exact T.notMem_marked F z hz
  obtain ⟨⟨j, x⟩, hx⟩ := G.isQuotientMap.surjective (⟨y, hm⟩ : S.punctured)
  rcases (Tp j).cover x.1 with hxm | ⟨e, he⟩ | ⟨g, z, hz, ez⟩
  · exact absurd hxm x.2
  · exact absurd ((h.1 j e).subset ⟨x, he, congrArg Subtype.val hx⟩)
      ((T.edge_face_disjoint (π j e) F).notMem_of_mem_right hy)
  · refine ⟨⟨j, g⟩, z, hz, ?_⟩
    have e : faceLift Tp j g z = x :=
      Subtype.ext ((coe_faceLift j g (interior_subset_sdiff_vertex hz)).trans ez)
    rw [pieceFace, e]
    exact congrArg Subtype.val hx

/-- The coordinates of a face of a piece and of the face of the surface over which it lies differ
by a map of the closed triangle that turns the corners round and the sides with them, sides going
to sides over the same edges. -/
theorem exists_face_transition {F : Fin T.numFaces}
    (himg : pieceFace Tp k f '' stdTriangleInterior = T.openFace F) :
    ∃ Φ : EuclideanPlane → EuclideanPlane, ∃ d : Fin 3, ContinuousOn Φ stdTriangle ∧
      MapsTo Φ stdTriangleInterior stdTriangleInterior ∧
      (∀ w ∈ stdTriangleInterior, pieceFace Tp k f (Φ w) = T.face F w) ∧
      (∀ l, Φ (stdTriangleVertex l) = stdTriangleVertex (l + d)) ∧
      (∀ l, π k ((Tp k).side f (l + d)) = T.side F l) ∧
      ∀ l, MapsTo Φ (stdTriangleSide l) (stdTriangleSide (l + d)) := by
  classical
  have : CompactSpace stdTriangle := isCompact_iff_compactSpace.1 isCompact_stdTriangle
  have hopen : IsOpen stdTriangleInterior := interior_stdTriangle ▸ isOpen_interior
  set K := stdTriangle \ range stdTriangleVertex with hK
  have hg := continuousOn_pieceFace (Tp := Tp) k f
  obtain ⟨χ, hχ, hχe⟩ := exists_continuous_lift_of_finite_fibres
    (f := fun a : stdTriangle => T.face F a) (g := fun z : K => pieceFace Tp k f z)
    (D := Subtype.val ⁻¹' stdTriangleInterior) (E := Subtype.val ⁻¹' stdTriangleInterior)
    (T.face_continuousOn F).domRestrict hg.domRestrict
    (fun y => ((T.finite_face_fibre F y).preimage Subtype.val_injective.injOn).subset
      fun a ha => ⟨a.2, ha⟩)
    (fun a ha b e => Subtype.ext (T.eq_of_face_eq_interior b.2 ha e).2)
    (by
      rw [Subtype.dense_iff, Subtype.image_preimage_coe,
        inter_eq_right.2 interior_subset_sdiff_vertex]
      exact sdiff_subset.trans stdTriangle_subset_closure_interior)
    (fun z hz => by
      obtain ⟨w, hw, e⟩ := himg.subset (mem_image_of_mem (pieceFace Tp k f) hz)
      exact ⟨⟨w, stdTriangleInterior_subset hw⟩, hw, e⟩)
    fun z N hN => by
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hN
      refine ⟨Metric.ball z r, hsub, Metric.ball_mem_nhds z hr,
        Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
      convert ((convex_ball (z : EuclideanPlane) r).inter
        convex_stdTriangle.interior).isPreconnected using 1
      rw [interior_stdTriangle]
      exact Set.ext fun x => ⟨fun ⟨y, hy, e⟩ => e ▸ hy,
        fun hx => ⟨⟨x, interior_subset_sdiff_vertex hx.2⟩, hx, rfl⟩⟩
  set ψ : EuclideanPlane → EuclideanPlane := fun z =>
    if hz : z ∈ K then (χ ⟨z, hz⟩ : EuclideanPlane) else z with hψ
  have hψe : ∀ z ∈ K, T.face F (ψ z) = pieceFace Tp k f z := fun z hz => by
    simp only [hψ, dif_pos hz]
    exact hχe ⟨z, hz⟩
  have hψt : ∀ z ∈ K, ψ z ∈ stdTriangle := fun z hz => by
    simp only [hψ, dif_pos hz]
    exact (χ ⟨z, hz⟩).2
  have hψc : ContinuousOn ψ K := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    rw [show K.domRestrict ψ = fun z => (χ z : EuclideanPlane) from funext fun z => dif_pos z.2]
    fun_prop
  have hψint : MapsTo ψ stdTriangleInterior stdTriangleInterior := fun z hz => by
    have hzK := interior_subset_sdiff_vertex hz
    obtain ⟨w, hw, e⟩ := himg.subset (mem_image_of_mem (pieceFace Tp k f) hz)
    rwa [(T.eq_of_face_eq_interior (hψt z hzK) hw ((hψe z hzK).trans e.symm)).2]
  have hi : InjOn ψ stdTriangleInterior := fun z hz z' hz' e => injOn_pieceFace k f h hz hz' <| by
    rw [← hψe z (interior_subset_sdiff_vertex hz), e, hψe z' (interior_subset_sdiff_vertex hz')]
  have him : ψ '' stdTriangleInterior = stdTriangleInterior := hψint.image_subset.antisymm
    fun w hw => by
      obtain ⟨z, hz, e⟩ := himg.symm.subset (mem_image_of_mem (T.face F) hw)
      exact ⟨z, hz, (T.eq_of_face_eq_interior (hψt z (interior_subset_sdiff_vertex hz)) hw
        ((hψe z (interior_subset_sdiff_vertex hz)).trans e)).2⟩
  -- the edge over which a side lies
  have hedge : ∀ l, pieceFace Tp k f '' stdTriangleSide l =
      (T.edge (π k ((Tp k).side f l))).inner := fun l => by
    rw [← h.1 k ((Tp k).side f l)]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨faceLift Tp k f z, ?_, rfl⟩
      show ((faceLift Tp k f z : (G.piece k).punctured) : (G.piece k).carrier) ∈
        ((Tp k).edge ((Tp k).side f l)).inner
      rw [coe_faceLift k f (side_subset_sdiff_vertex l hz)]
      exact ((Tp k).face_side f l).mapsTo hz
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz, e⟩ := ((Tp k).face_side f l).surjOn hx
      refine ⟨z, hz, ?_⟩
      rw [pieceFace, show faceLift Tp k f z = x from
        Subtype.ext ((coe_faceLift k f (side_subset_sdiff_vertex l hz)).trans e)]
  have hside : ∀ l, ∃ j, ψ '' stdTriangleSide l = stdTriangleSide j ∧
      T.side F j = π k ((Tp k).side f l) := by
    intro l
    set i := π k ((Tp k).side f l)
    have hK' := side_subset_sdiff_vertex l
    have hin : ∀ z ∈ stdTriangleSide l, ∃ j, ψ z ∈ stdTriangleSide j ∧ T.side F j = i :=
      fun z hz => T.exists_side_of_face_mem_inner (hψt z (hK' hz))
        ((hψe z (hK' hz)).symm ▸ (hedge l).subset (mem_image_of_mem _ hz))
    obtain ⟨z₀, hz₀⟩ : (stdTriangleSide l).Nonempty :=
      ⟨_, midpoint_mem_openSegment (stdTriangleVertex l) (stdTriangleVertex (l + 1))⟩
    obtain ⟨j, hj, hjT⟩ := hin z₀ hz₀
    have hconn : IsPreconnected (ψ '' stdTriangleSide l) :=
      (convex_openSegment _ _).isPreconnected.image _ (hψc.mono hK')
    have hsub : ψ '' stdTriangleSide l ⊆ stdTriangleSide j := by
      rintro _ ⟨z, hz, rfl⟩
      by_contra hne
      set seg : Fin 3 → Set EuclideanPlane :=
        fun a => segment ℝ (stdTriangleVertex a) (stdTriangleVertex (a + 1))
      have hseg : ∀ a, IsClosed (seg a) := fun a => by
        simp only [seg, ← convexHull_pair]
        exact (Set.toFinite _).isClosed_convexHull (𝕜 := ℝ)
      have hside' : ∀ a, stdTriangleSide a ⊆ seg a := fun a => openSegment_subset_segment ℝ _ _
      have hmem : ∀ a z', z' ∈ stdTriangleSide l → ψ z' ∈ seg a → ψ z' ∈ stdTriangleSide a := by
        intro a z' hz' ha
        obtain ⟨b, hb, -⟩ := hin z' hz'
        simp only [seg, ← insert_endpoints_openSegment] at ha
        rcases ha with e | e | ha
        exacts [absurd ⟨a, e.symm⟩ (side_subset_sdiff_vertex b hb).2,
          absurd ⟨a + 1, e.symm⟩ (side_subset_sdiff_vertex b hb).2, ha]
      obtain ⟨b, hb, -⟩ := hin z hz
      have hbj : b ≠ j := fun e => hne (e ▸ hb)
      obtain ⟨_, ⟨z', hz', rfl⟩, h₁, h₂⟩ := isPreconnected_closed_iff.1 hconn (seg j)
        (⋃ a ∈ ({j}ᶜ : Set (Fin 3)), seg a) (hseg j)
        (Set.Finite.isClosed_biUnion (Set.toFinite _) fun a _ => hseg a)
        (by
          rintro _ ⟨z', hz', rfl⟩
          obtain ⟨a, ha, -⟩ := hin z' hz'
          rcases eq_or_ne a j with rfl | hne'
          exacts [.inl (hside' a ha), .inr (mem_biUnion hne' (hside' a ha))])
        ⟨ψ z₀, mem_image_of_mem ψ hz₀, hside' j hj⟩
        ⟨ψ z, mem_image_of_mem ψ hz, mem_biUnion hbj (hside' b hb)⟩
      simp only [mem_iUnion₂] at h₂
      obtain ⟨a, ha, h₂⟩ := h₂
      exact (disjoint_stdTriangleSide ha).notMem_of_mem_left (hmem a z' hz' h₂) (hmem j z' hz' h₁)
    refine ⟨j, hsub.antisymm fun w hw => ?_, hjT⟩
    obtain ⟨z, hz, e⟩ := (hedge l).symm.subset (hjT ▸ (T.face_side F j).mapsTo hw)
    exact ⟨z, hz, (T.face_side F j).injOn (hsub (mem_image_of_mem ψ hz)) hw
      ((hψe z (hK' hz)).trans e)⟩
  obtain ⟨Φ, hΦc, hΦi, hΦint, hΦfr, hΦv, hΦψ⟩ := exists_triangle_inverse hψc hi him
    (fun l => (hside l).imp fun _ hj => hj.1)
    fun w => (finite_pieceFace_fibre k f (T.face F w)).subset fun z hz =>
      ⟨hz.1, (hψe z hz.1).symm.trans (congrArg (T.face F) hz.2)⟩
  obtain ⟨c, hc⟩ : stdTriangleInterior.Nonempty := ⟨EuclideanSpace.single (0 : Fin 2) (1 / 4) +
    EuclideanSpace.single (1 : Fin 2) (1 / 4), by norm_num [stdTriangleInterior]⟩
  have hpos : PositivelyEmbeds S.orientation (T.face F) c :=
    positivelyEmbeds_of_mfderiv hopen hc ((T.face_continuousOn F).mono stdTriangleInterior_subset)
      (((T.face_contMDiffOn F).contMDiffAt (hopen.mem_nhds hc)).mdifferentiableAt (by simp))
      (T.face_positive F c hc)
  have hcomp : ∀ w ∈ stdTriangleInterior, pieceFace Tp k f (Φ w) = T.face F w := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := him.symm.subset hw
    rw [hΦψ z (interior_subset_sdiff_vertex hz), hψe z (interior_subset_sdiff_vertex hz)]
  have ho : IsOrientationPreservingAt Φ c := by
    refine (positivelyEmbeds_pieceFace k f (hΦint hc)).isOrientationPreservingAt hopen hc
      (hΦc.mono stdTriangleInterior_subset) (hΦi.mono stdTriangleInterior_subset) hopen
      (hΦint hc) (hg.mono interior_subset_sdiff_vertex) (injOn_pieceFace k f h) ?_
    obtain ⟨L, hL, hcl⟩ := hpos
    have e := hcomp c hc
    refine ⟨L, (congrArg S.orientation.orient e).symm ▸ hL, hcl.congr ?_⟩
    filter_upwards [hopen.mem_nhds hc] with v hv
    show L.symm _ = L.symm _
    simp only [Function.comp_apply, hcomp v hv, hcomp c hc]
  obtain ⟨d, hd⟩ := exists_rotation_of_isOrientationPreservingAt hΦc hΦi hΦint hΦfr hΦv hc ho
  have hvtx : ∀ l, Φ (stdTriangleVertex l) = stdTriangleVertex (l + d) := fun l => by
    have hfrv : stdTriangleVertex l ∈ frontier stdTriangle := by
      rw [isCompact_stdTriangle.isClosed.frontier_eq, interior_stdTriangle]
      exact ⟨stdTriangleVertex_mem l, fun h => (interior_subset_sdiff_vertex h).2 ⟨l, rfl⟩⟩
    obtain ⟨m, hm⟩ := (hΦv _ hfrv).2 ⟨l, rfl⟩
    have hclose : ∀ a, stdTriangleVertex l ∈ segment ℝ (stdTriangleVertex a)
        (stdTriangleVertex (a + 1)) → m = a + d ∨ m = a + d + 1 := by
      intro a ha
      have hseg : IsClosed (segment ℝ (stdTriangleVertex (a + d))
          (stdTriangleVertex (a + d + 1))) := by
        simp only [← convexHull_pair]
        exact (Set.toFinite _).isClosed_convexHull (𝕜 := ℝ)
      have hmem := closure_minimal (openSegment_subset_segment ℝ _ _) hseg
        (((hΦc _ (stdTriangleVertex_mem l)).mono fun z hz =>
          (side_subset_sdiff_vertex a hz).1).mem_closure (segment_subset_closure_openSegment ha)
            (hd a))
      rw [← hm, ← insert_endpoints_openSegment] at hmem
      rcases hmem with e | e | e
      exacts [.inl (injective_stdTriangleVertex e), .inr (injective_stdTriangleVertex e),
        absurd e (stdTriangleVertex_notMem_side _ _)]
    have h₁ := hclose l (left_mem_segment ℝ _ _)
    have h₂ := hclose (l + 2) (by
      rw [show l + 2 + 1 = l from (show ∀ l : Fin 3, l + 2 + 1 = l by decide) l]
      exact right_mem_segment ℝ _ _)
    rw [← hm, (show ∀ a b c : Fin 3, (a = b + c ∨ a = b + c + 1) →
      (a = b + 2 + c ∨ a = b + 2 + c + 1) → a = b + c by decide) m l d h₁ h₂]
  refine ⟨Φ, d, hΦc, hΦint, hcomp, hvtx, fun l => ?_, hd⟩
  suffices hmain : ∀ l, T.side F (l + -d) = π k ((Tp k).side f l) by
    have := hmain (l + d)
    rw [add_neg_cancel_right] at this
    exact this.symm
  intro l
  obtain ⟨j, hj, hjT⟩ := hside l
  obtain ⟨z, hz⟩ : (stdTriangleSide l).Nonempty :=
    ⟨_, midpoint_mem_openSegment (stdTriangleVertex l) (stdTriangleVertex (l + 1))⟩
  have hzj : z ∈ stdTriangleSide (j + d) :=
    hΦψ z (side_subset_sdiff_vertex l hz) ▸ hd j (hj.subset (mem_image_of_mem ψ hz))
  have hl : l = j + d := by_contra fun hne =>
    (disjoint_stdTriangleSide hne).notMem_of_mem_left hz hzj
  rw [← hjT, hl, add_neg_cancel_right]

/-- A face of a piece and the face of the surface over which it lies have their sides in the same
cyclic order. -/
theorem isRotation_side_of_image_eq {F : Fin T.numFaces}
    (himg : pieceFace Tp k f '' stdTriangleInterior = T.openFace F) :
    IsRotation (π k ∘ (Tp k).gluing.side f) (T.gluing.side F) := by
  obtain ⟨-, d, -, -, -, -, hd, -⟩ := exists_face_transition k f h himg
  refine ⟨-d, fun l => ?_⟩
  show π k ((Tp k).side f l) = T.side F (l + -d)
  rw [← hd, neg_add_cancel_right]

omit k f in
/-- The open faces of the pieces correspond bijectively to those of the surface by the projections,
with the sides of each face in the same cyclic order. -/
theorem IsCompatible.exists_face_equiv :
    ∃ φ : (Σ j, Fin (Tp j).numFaces) ≃ Fin T.numFaces, ∀ j g,
      G.projImage j ((Tp j).openFace g) = T.openFace (φ ⟨j, g⟩) ∧
        IsRotation (π j ∘ (Tp j).gluing.side g) (T.gluing.side (φ ⟨j, g⟩)) := by
  classical
  set P : (Σ j, Fin (Tp j).numFaces) → Set S.carrier :=
    fun p => pieceFace Tp p.1 p.2 '' stdTriangleInterior with hP
  have hne : ∀ p, (P p).Nonempty := fun p => ⟨_, mem_image_of_mem _
    (show EuclideanSpace.single (0 : Fin 2) (1 / 4) + EuclideanSpace.single (1 : Fin 2) (1 / 4) ∈
      stdTriangleInterior by norm_num [stdTriangleInterior])⟩
  have hpre : ∀ p, IsPreconnected (P p) := fun p =>
    ((interior_stdTriangle ▸ convex_stdTriangle.interior.isPreconnected :
      IsPreconnected stdTriangleInterior)).image _
      ((continuousOn_pieceFace p.1 p.2).mono interior_subset_sdiff_vertex)
  have hdisj : ∀ p q, p ≠ q → Disjoint (P p) (P q) := fun p q hpq => disjoint_left.2 <| by
    rintro _ ⟨w, hw, rfl⟩ ⟨z, hz, e⟩
    exact hpq (eq_of_pieceFace_eq q.1 q.2 h hz (interior_subset_sdiff_vertex hw) e.symm).1
  have hsub : ∀ p, ∃ F, P p ⊆ T.openFace F := fun p =>
    T.exists_subset_openFace (hpre p) (hne p) <| disjoint_left.2 <| by
      rintro _ ⟨z, hz, rfl⟩ (hm | hi)
      · exact (G.proj p.1 (faceLift Tp p.1 p.2 z)).2 hm
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hi
        exact pieceFace_notMem_inner p.1 p.2 h hz i hi
  choose φ hφ using hsub
  have hmem : ∀ F, ∀ y ∈ T.openFace F, ∃ p, y ∈ P p ∧ φ p = F := fun F y hy => by
    obtain ⟨p, hp⟩ := exists_pieceFace_eq h hy
    exact ⟨p, hp, by_contra fun hne' =>
      (T.face_disjoint hne').notMem_of_mem_left (hφ p hp) hy⟩
  have heq : ∀ p, P p = T.openFace (φ p) := fun p => (hφ p).antisymm <| by
    refine (T.isPreconnected_openFace (φ p)).subset_left_of_subset_union
      (isOpen_image_pieceFace p.1 p.2 h) (isOpen_biUnion fun q (_ : q ∈ ({p}ᶜ : Set _)) =>
        isOpen_image_pieceFace q.1 q.2 h)
      (disjoint_iUnion₂_right.2 fun q hq => hdisj p q (Ne.symm hq)) (fun y hy => ?_) ?_
    · obtain ⟨q, hq, -⟩ := hmem _ y hy
      rcases eq_or_ne q p with rfl | hqp
      exacts [.inl hq, .inr (mem_biUnion hqp hq)]
    · obtain ⟨y, hy⟩ := hne p
      exact ⟨y, hφ p hy, hy⟩
  have hbij : Bijective φ := by
    refine ⟨fun p q e => by_contra fun hpq => ?_, fun F => ?_⟩
    · obtain ⟨y, hy⟩ := hne p
      exact (hdisj p q hpq).notMem_of_mem_left hy (heq q ▸ e ▸ hφ p hy)
    · obtain ⟨y, hy⟩ := T.openFace_nonempty F
      obtain ⟨p, -, hp⟩ := hmem F y hy
      exact ⟨p, hp⟩
  refine ⟨Equiv.ofBijective φ hbij, fun j g => ⟨?_, isRotation_side_of_image_eq j g h (heq ⟨j, g⟩)⟩⟩
  rw [Equiv.ofBijective_apply, ← heq ⟨j, g⟩]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, ⟨z, hz, e⟩, rfl⟩
    exact ⟨z, hz, congrArg (fun x => (G.proj j x : S.carrier))
      (Subtype.ext ((coe_faceLift j g (interior_subset_sdiff_vertex hz)).trans e))⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨faceLift Tp j g z,
      ⟨z, hz, (coe_faceLift j g (interior_subset_sdiff_vertex hz)).symm⟩, rfl⟩

end Canon.SurfaceGluing
