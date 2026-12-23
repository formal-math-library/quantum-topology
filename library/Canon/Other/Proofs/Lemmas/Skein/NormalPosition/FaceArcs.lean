import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.FaceEdges
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.FaceRotation
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.RimLoop
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Colour

/-!
# The arcs of a normal diagram in the faces

In the coordinates of each face the shadow of a normal diagram consists of disjoint arcs, each
between two different sides. The numbers of arcs at the three corners give the colouring, so every
normal diagram has one.

## Main results

* `Canon.SurfaceGluing.IsNormal.exists_liftedFaceArcs`: the arcs in one face, with their ends.
* `Canon.SurfaceGluing.IsNormal.exists_faceArcs`: the arcs in one face.
* `Canon.SurfaceGluing.IsNormal.exists_isNormalWithColour`: the colouring.
* `Canon.IdealTriangulation.IsNormalWithColour.exists_faceArcs`: the arcs counted by it.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open Skein TriangleGluing

variable {S : MarkedSurface}

/-- The projection of a tangle to the surface. -/
def Skein.Tangle.surfaceShadow (α : Tangle S.punctured) : Set S.carrier :=
  (fun z : S.punctured × ℝ => (z.1 : S.carrier)) '' α.image

/-- The shadow misses the marked points. -/
lemma Skein.Tangle.surfaceShadow_notMem_marked (α : Tangle S.punctured) {x : S.carrier}
    (hx : x ∈ α.surfaceShadow) : x ∉ S.marked := by
  obtain ⟨z, -, rfl⟩ := hx
  exact z.1.2

/-- The shadow is compact. -/
lemma Skein.Tangle.isCompact_surfaceShadow (α : Tangle S.punctured) :
    IsCompact α.surfaceShadow := by
  have hc : Continuous fun z : S.punctured × ℝ => (z.1 : S.carrier) := by fun_prop
  refine IsCompact.image ?_ hc
  have e : α.image = (⋃ i, range (α.closedPart.curve i)) ∪ ⋃ i, α.arcCurve i '' Icc 0 1 := by
    rw [Tangle.image, Tangle.support, image_union, image_iUnion, image_iUnion]
    simp only [← range_comp, image_image]
    rfl
  rw [e]
  exact (isCompact_iUnion fun i => ((FramedLink.periodic_curve α.closedPart i).compact_of_continuous
      one_ne_zero (FramedLink.contMDiff_curve α.closedPart i).continuous)).union
    (isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn
      (α.contMDiffOn_arcCurve i).continuousOn)

/-- The number of arcs of a family in a triangle at a corner, between the side `n` and the next. -/
def cornerArcCount {N : ℕ} (u : Fin N → ℝ → EuclideanPlane) (n : Fin 3) : ℕ :=
  {i | (u i 0 ∈ stdTriangleSide n ∧ u i 1 ∈ stdTriangleSide (n + 1)) ∨
    (u i 0 ∈ stdTriangleSide (n + 1) ∧ u i 1 ∈ stdTriangleSide n)}.ncard

namespace SurfaceGluing.IsNormal

variable {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {α : Tangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}

/-- Lifted to the piece over a face, the arcs of a normal diagram there are disjoint arcs between
different sides whose ends lie on the sides of the edges of the ends. -/
theorem exists_liftedFaceArcs (h : G.IsNormal Tp α β) (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) {f : Fin T.numFaces} {k : Fin G.numPieces}
    {ψ : EuclideanPlane → (G.piece k).punctured} {E : Fin 3 ≃ Fin (Tp k).numEdges}
    (hψc : ContinuousOn ψ truncatedTriangle)
    (hψ : ∀ z ∈ truncatedTriangle, (G.proj k (ψ z) : S.carrier) = T.face f z)
    (hE : ∀ m, π k (E m) = T.side f m ∧ ∀ z ∈ stdTriangleSide m,
      (ψ z : (G.piece k).carrier) ∈ ((Tp k).edge (E m)).inner) :
    ∃ u : Fin (β k).numArcs → ℝ → EuclideanPlane, (∀ i, IsFaceArc (u i)) ∧
      Pairwise (Disjoint on fun i => u i '' Icc 0 1) ∧
      stdTriangle ∩ T.face f ⁻¹' α.surfaceShadow = ⋃ i, u i '' Icc 0 1 ∧
      ∀ i b, ∃ m, ∃ s ∈ Ioo (0 : ℝ) 1, (Tp k).endEdge (β k) (i, b) = E m ∧
        u i (endTime b) = sidePath m s ∧
        T.face f (sidePath m s) = (G.proj k ((β k).endPoint (i, b)).proj.1 : S.carrier) := by
  classical
  have hside : ∀ m, ∀ z ∈ stdTriangleSide m,
      (ψ z : (G.piece k).carrier) ∈ ((Tp k).edge (E m)).inner := fun m => (hE m).2
  have hψi : InjOn ψ truncatedTriangle := injOn_lift_face hψ E.injective hside
  have hint : ψ '' stdTriangleInterior ⊆ {x | (G.proj k x : S.carrier) ∈ T.openFace f} := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, (hψ z (stdTriangleInterior_subset_truncatedTriangle hz)).symm⟩
  obtain ⟨z₀, hz₀⟩ : stdTriangleInterior.Nonempty :=
    ⟨EuclideanSpace.single (0 : Fin 2) (1 / 4) + EuclideanSpace.single (1 : Fin 2) (1 / 4), by
      norm_num [stdTriangleInterior]⟩
  have hover := mem_openFace_of_piece_over_face htri hG (hint (mem_image_of_mem _ hz₀))
  -- the part of the triangle over the shadow, and its lift
  set Z := stdTriangle ∩ T.face f ⁻¹' α.surfaceShadow
  have hZ : Z ⊆ truncatedTriangle := fun z hz => ⟨hz.1, fun ⟨n, hn⟩ =>
    α.surfaceShadow_notMem_marked hz.2 (hn ▸ T.face_vertex_mem_marked f n)⟩
  have hZc : IsCompact Z := isCompact_stdTriangle.of_isClosed_subset
    ((T.face_continuousOn f).preimage_isClosed_of_isClosed isCompact_stdTriangle.isClosed
      α.isCompact_surfaceShadow.isClosed) inter_subset_left
  set P : Set (G.piece k).punctured := (fun x => x.proj.1) '' (β k).support
  have hlift : ψ '' Z ⊆ P := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨_, ⟨w, hw, rfl⟩, hwz⟩ := hz.2
    obtain ⟨q, hq, hqw⟩ := exists_framedProj_eq_over w k (ψ z)
      (Subtype.ext ((hψ z (hZ hz)).trans hwz.symm))
    refine ⟨q, ?_, congrArg Prod.fst hq⟩
    rw [h.isPreimage k, mem_preimage, hqw]
    exact hw
  have hsurj : P ⊆ ψ '' Z := by
    rintro _ ⟨q, hq, rfl⟩
    have hy : (G.proj k q.proj.1 : S.carrier) ∈ α.surfaceShadow :=
      ⟨_, ⟨_, (h.isPreimage k).subset hq, rfl⟩, rfl⟩
    suffices ∃ z ∈ truncatedTriangle, ψ z = q.proj.1 by
      obtain ⟨z, hz, e⟩ := this
      refine ⟨z, ⟨hz.1, ?_⟩, e⟩
      rw [mem_preimage, ← hψ z hz, e]
      exact hy
    rcases exists_edge_or_offCut (Tp := Tp) k q.proj.1 with ⟨e, he⟩ | ⟨hoff, g, hg⟩
    · obtain ⟨m, rfl⟩ := E.surjective e
      have he' := proj_mem_inner hG he
      rw [(hE m).1] at he'
      obtain ⟨z, hz, hzy⟩ := (T.face_side f m).surjOn he'
      have hzt : z ∈ truncatedTriangle :=
        ⟨stdTriangleSide_subset m hz, fun ⟨n, hn⟩ => stdTriangleVertex_notMem_side m n
            (by rw [hn]; exact hz)⟩
      refine ⟨z, hzt, injOn_proj_edge (fun k e => edge_isBoundary htri k e) hG (E m)
        (hside m z hz) he ?_⟩
      exact (hψ z hzt).trans hzy
    · obtain ⟨z, hz, hzy⟩ := hover q.proj.1 (notMem_skeleton_of_openFace htri hG hg hoff)
      have hzt := stdTriangleInterior_subset_truncatedTriangle hz
      exact ⟨z, hzt, eq_of_proj_eq_same (Subtype.ext ((hψ z hzt).trans hzy)) (by
        rw [show G.proj k (ψ z) = G.proj k q.proj.1 from
          Subtype.ext ((hψ z hzt).trans hzy)]
        exact hoff)⟩
  have hinv : ContinuousOn (invFunOn ψ Z) (ψ '' Z) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨ψ '' (Z ∩ C),
      ((hZc.inter_right hC).image_of_continuousOn
        ((hψc.mono hZ).mono inter_subset_left)).isClosed, ?_⟩
    ext x
    constructor
    · rintro ⟨hx, z, hz, rfl⟩
      rw [mem_preimage, (hψi.mono hZ).leftInvOn_invFunOn hz] at hx
      exact ⟨⟨z, ⟨hz, hx⟩, rfl⟩, z, hz, rfl⟩
    · rintro ⟨⟨z, ⟨hz, hzC⟩, rfl⟩, hx⟩
      exact ⟨by rwa [mem_preimage, (hψi.mono hZ).leftInvOn_invFunOn hz], hx⟩
  -- the lifted arcs
  have hmem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((β k).arc i t).proj.1 ∈ ψ '' Z := fun i t ht =>
    hsurj ⟨_, .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩), rfl⟩
  set u : Fin (β k).numArcs → ℝ → EuclideanPlane := fun i t =>
    invFunOn ψ Z ((β k).arc i t).proj.1
  have hu : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, u i t ∈ Z ∧ ψ (u i t) = ((β k).arc i t).proj.1 :=
    fun i t ht => ⟨invFunOn_mem (hmem i t ht), invFunOn_eq (hmem i t ht)⟩
  have hinj : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, u i s = u j t → i = j ∧ s = t :=
    fun i j s hs t ht e => by
      have e' : ((β k).arc i s).proj.1 = ((β k).arc j t).proj.1 := by
        rw [← (hu i s hs).2, e, (hu j t ht).2]
      have hm : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, G.thickProj k ((β k).arc i t).proj ∈ α.image :=
        fun i t ht => ⟨_, (h.isPreimage k).subset
          (.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)), rfl⟩
      have he := h.isEmbeddedDiagram.injOn_fst (hm i s hs) (hm j t ht)
        (show G.proj k ((β k).arc i s).proj.1 = G.proj k ((β k).arc j t).proj.1 by rw [e'])
      exact (β k).isTangleBand.injective i j s hs t ht (Prod.ext e' (congrArg Prod.snd he :))
  have hinterior : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, u i t ∈ stdTriangleInterior := fun i t ht => by
    have ht' := Ioo_subset_Icc_self ht
    rcases mem_stdTriangle_cases (hu i t ht').1.1 with hc | ⟨m, hm⟩ | ⟨n, hn⟩
    · exact hc
    · have hb := hside m _ hm
      rw [(hu i t ht').2] at hb
      exact absurd ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2
        (edge_isBoundary htri k _ hb))
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          ((β k).isTangleBand.arc_interior i t ht))
    · exact absurd ⟨n, hn.symm⟩ (hZ (hu i t ht').1).2
  have hend : ∀ i b, ∃ m, u i (endTime b) ∈ stdTriangleSide m ∧
      (Tp k).endEdge (β k) (i, b) = E m := fun i b => by
    have hb := (Tp k).endOnEdge_endEdge (β k) (i, b)
    obtain ⟨m, hm⟩ := E.surjective ((Tp k).endEdge (β k) (i, b))
    refine ⟨m, ?_, hm.symm⟩
    rcases mem_stdTriangle_cases (hu i _ (endTime_mem b)).1.1 with hc | ⟨m', hm'⟩ | ⟨n, hn⟩
    · have hs := (T.disjoint_openFace_skeleton f).notMem_of_mem_left
        (mem_image_of_mem (T.face f) hc)
      rw [← hψ _ (hZ (hu i _ (endTime_mem b)).1), (hu i _ (endTime_mem b)).2] at hs
      exact absurd (show _ ∈ T.skeleton from Or.inr (mem_iUnion.2 ⟨_, proj_mem_inner hG hb⟩)) hs
    · have hb' := hside m' _ hm'
      rw [(hu i _ (endTime_mem b)).2] at hb'
      rwa [E.injective (hm.trans ((Tp k).endEdge_eq_iff.2 hb'))]
    · exact absurd ⟨n, hn.symm⟩ (hZ (hu i _ (endTime_mem b)).1).2
  refine ⟨u, fun i => ⟨?_, fun s hs t ht e => (hinj i i s hs t ht e).2,
    fun t ht => hinterior i t ht, ?_⟩, fun i j hij => ?_, ?_, fun i b => ?_⟩
  · exact hinv.comp (continuous_fst.comp_continuousOn ((β k).contMDiffOn_arcCurve i).continuousOn)
      fun t ht => hmem i t ht
  · obtain ⟨m, hm, hme⟩ := hend i false
    obtain ⟨l, hl, hle⟩ := hend i true
    exact ⟨m, l, fun e => h.endEdge_ne k i (by rw [hme, hle, e]), hm, hl⟩
  · rw [onFun, disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
    exact hij (hinj i j s hs t ht e.symm).1
  · refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun i => ?_)
    · obtain ⟨q, hq, e⟩ := hlift (mem_image_of_mem _ hz)
      rcases hq with hq | hq
      · obtain ⟨j, -⟩ := mem_iUnion.1 hq
        exact (Fin.cast (h.numLoops_eq k) j).elim0
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq
        refine mem_iUnion.2 ⟨i, t, ht, ?_⟩
        exact (hψi.mono hZ).eq_iff (hu i t ht).1 hz |>.1 ((hu i t ht).2.trans e)
    · rintro _ ⟨t, ht, rfl⟩
      exact (hu i t ht).1
  · obtain ⟨m, hm, hme⟩ := hend i b
    obtain ⟨s, hs, hsu⟩ := (sidePath_image m).symm.subset hm
    refine ⟨m, s, hs, hme, hsu.symm, ?_⟩
    rw [hsu, ← hψ _ (hZ (hu i _ (endTime_mem b)).1), (hu i _ (endTime_mem b)).2]
    rfl

/-- In each face the shadow of a normal diagram consists of disjoint arcs between different
sides. -/
theorem exists_faceArcs (h : G.IsNormal Tp α β) (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) (f : Fin T.numFaces) :
    ∃ (N : ℕ) (u : Fin N → ℝ → EuclideanPlane), (∀ i, IsFaceArc (u i)) ∧
      Pairwise (Disjoint on fun i => u i '' Icc 0 1) ∧
      stdTriangle ∩ T.face f ⁻¹' α.surfaceShadow = ⋃ i, u i '' Icc 0 1 := by
  obtain ⟨K, ψ, E, hK⟩ := exists_pieces_over_faces htri hG
  obtain ⟨hψc, hψ, hE, -⟩ := hK f
  obtain ⟨u, hu, hd, hcov, -⟩ := h.exists_liftedFaceArcs htri hG hψc hψ hE
  exact ⟨_, u, hu, hd, hcov⟩

end SurfaceGluing.IsNormal

namespace IdealTriangulation

variable {T : IdealTriangulation S}

/-- The arcs of a face with an end on a side are those at the two corners beside it, and they
are the crossings with its edge. -/
lemma crossingCount_eq_cornerArcCount {α : Tangle S.punctured} {f : Fin T.numFaces} {N : ℕ}
    {u : Fin N → ℝ → EuclideanPlane} (hu : ∀ i, IsFaceArc (u i))
    (hd : Pairwise (Disjoint on fun i => u i '' Icc 0 1))
    (hcov : stdTriangle ∩ T.face f ⁻¹' α.surfaceShadow = ⋃ i, u i '' Icc 0 1) (n : Fin 3) :
    T.crossingCount α (T.side f n) = cornerArcCount u n + cornerArcCount u (n + 2) := by
  classical
  have hX : {z | z ∈ stdTriangleSide n ∧ T.face f z ∈ α.surfaceShadow}.ncard =
      T.crossingCount α (T.side f n) := by
    refine ncard_congr (fun z _ => T.face f z) (fun z hz => ⟨hz.2, (T.face_side f n).mapsTo hz.1⟩)
      (fun z w hz hw e => (T.face_side f n).injOn hz.1 hw.1 e) fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := (T.face_side f n).surjOn hy.2
    exact ⟨z, ⟨hz, hy.1⟩, rfl⟩
  have huniq : ∀ {z : EuclideanPlane} {k l : Fin 3}, z ∈ stdTriangleSide k →
      z ∈ stdTriangleSide l → k = l := fun hk hl => by_contra fun hne =>
      (disjoint_stdTriangleSide hne).notMem_of_mem_left hk hl
  set A : Fin 3 → Set (Fin N) := fun m =>
    {i | (u i 0 ∈ stdTriangleSide m ∧ u i 1 ∈ stdTriangleSide (m + 1)) ∨
      (u i 0 ∈ stdTriangleSide (m + 1) ∧ u i 1 ∈ stdTriangleSide m)}
  set W : Set (Fin N) := {i | u i 0 ∈ stdTriangleSide n ∨ u i 1 ∈ stdTriangleSide n}
  have hW : W = A n ∪ A (n + 2) := by
    ext i
    obtain ⟨k, l, hkl, h0, h1⟩ := (hu i).exists_sides
    simp only [W, A, mem_union, mem_ofPred_eq]
    have key : ∀ m, (u i 0 ∈ stdTriangleSide m ↔ m = k) ∧ (u i 1 ∈ stdTriangleSide m ↔ m = l) :=
      fun m => ⟨⟨fun h => huniq h h0, fun e => e ▸ h0⟩, fun h => huniq h h1, fun e => e ▸ h1⟩
    simp only [(key _).1, (key _).2]
    have key' : ∀ n k l : Fin 3, k ≠ l → (n = k ∨ n = l ↔
        (n = k ∧ n + 1 = l ∨ n + 1 = k ∧ n = l) ∨
          n + 2 = k ∧ n + 2 + 1 = l ∨ n + 2 + 1 = k ∧ n + 2 = l) := by decide
    exact key' n k l hkl
  have hdA : Disjoint (A n) (A (n + 2)) := by
    refine Set.disjoint_left.2 fun i hi hi' => ?_
    obtain ⟨k, l, hkl, h0, h1⟩ := (hu i).exists_sides
    have h' : ∀ n k l : Fin 3, k ≠ l → (n = k ∧ n + 1 = l ∨ n + 1 = k ∧ n = l) →
        (n + 2 = k ∧ n + 2 + 1 = l ∨ n + 2 + 1 = k ∧ n + 2 = l) → False := by decide
    exact h' n k l hkl (hi.imp (And.imp (huniq · h0) (huniq · h1))
      (And.imp (huniq · h0) (huniq · h1))) (hi'.imp (And.imp (huniq · h0) (huniq · h1))
      (And.imp (huniq · h0) (huniq · h1)))
  have hWcard : W.ncard = cornerArcCount u n + cornerArcCount u (n + 2) := by
    rw [hW, ncard_union_eq hdA]
    rfl
  rw [← hX, ← hWcard]
  refine (ncard_congr (fun i _ => if u i 0 ∈ stdTriangleSide n then u i 0 else u i 1)
    (fun i hi => ?_) (fun i j hi hj e => ?_) fun z hz => ?_).symm
  · have hsub : ∀ t ∈ Icc (0 : ℝ) 1, T.face f (u i t) ∈ α.surfaceShadow := fun t ht =>
      (hcov.superset (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)).2
    split_ifs with h
    exacts [⟨h, hsub 0 (by simp)⟩, ⟨hi.resolve_left h, hsub 1 (by simp)⟩]
  · by_contra hne
    have hmem : ∀ i, (if u i 0 ∈ stdTriangleSide n then u i 0 else u i 1) ∈ u i '' Icc 0 1 :=
      fun i => by
        split_ifs <;> exact mem_image_of_mem _ (by simp)
    exact (hd hne).notMem_of_mem_left (hmem i) (e ▸ hmem j)
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1
      (hcov.subset ⟨stdTriangleSide_subset n hz.1, hz.2⟩)
    have hne : t ∉ Ioo (0 : ℝ) 1 := fun h =>
      (stdTriangleSide_subset_boundary n hz.1).2 ((hu i).mapsTo h)
    obtain ⟨k, l, hkl, h0, h1⟩ := (hu i).exists_sides
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · exact ⟨i, .inl hz.1, if_pos hz.1⟩
    · exact ⟨i, .inr hz.1, if_neg fun h => hkl ((huniq h0 h).trans (huniq hz.1 h1))⟩
    · exact absurd h hne

end IdealTriangulation

namespace SurfaceGluing.IsNormal

variable {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {α : Tangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}

/-- A normal diagram has a colouring. -/
theorem exists_isNormalWithColour (h : G.IsNormal Tp α β)
    (htri : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π) :
    ∃ c, T.IsNormalWithColour α c := by
  choose N u hu hd hcov using h.exists_faceArcs htri hG
  refine ⟨fun k => cornerArcCount (u k.1) k.2, ⟨G, Tp, π, β, htri, hG, h⟩, fun k => ?_⟩
  rw [sideTotal]
  exact_mod_cast IdealTriangulation.crossingCount_eq_cornerArcCount (hu k.1) (hd k.1) (hcov k.1) k.2

end SurfaceGluing.IsNormal

/-- In each face a normal diagram with a colouring consists of disjoint arcs between different
sides, as many at each corner as the colouring says. -/
theorem IdealTriangulation.IsNormalWithColour.exists_faceArcs {T : IdealTriangulation S}
    {α : Tangle S.punctured} {c : Fin T.numFaces × Fin 3 → ℕ}
    (h : T.IsNormalWithColour α c) (f : Fin T.numFaces) :
    ∃ (N : ℕ) (u : Fin N → ℝ → EuclideanPlane), (∀ i, IsFaceArc (u i)) ∧
      Pairwise (Disjoint on fun i => u i '' Icc 0 1) ∧
      stdTriangle ∩ T.face f ⁻¹' α.surfaceShadow = ⋃ i, u i '' Icc 0 1 ∧
      ∀ n, c (f, n) = cornerArcCount u n := by
  obtain ⟨G, Tp, π, β, htri, hG, hn⟩ := h.exists_isNormal
  choose N u hu hd hcov using hn.exists_faceArcs htri hG
  refine ⟨N f, u f, hu f, hd f, hcov f, fun n => ?_⟩
  have hc : T.IsNormalWithColour α fun k => cornerArcCount (u k.1) k.2 :=
    ⟨h.exists_isNormal, fun k => by
      rw [sideTotal]
      exact_mod_cast T.crossingCount_eq_cornerArcCount (hu k.1) (hd k.1) (hcov k.1) k.2⟩
  exact congrFun (h.unique hc) (f, n)

end Canon

end
