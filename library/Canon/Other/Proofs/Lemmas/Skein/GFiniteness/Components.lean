import Canon.Other.Proofs.Lemmas.Manifold.ConnectedComponents
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Criterion
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Clopen

/-!
# Finiteness of skein modules of ribbon categories reduces to connected manifolds

If a manifold is cut into finitely many disjoint open pieces whose skein modules, extended to a
field, have finite dimension, then so does that of the manifold: a closed graph is the union of
its parts in the pieces, and each part may be replaced by a combination of finitely many graphs of
its piece. A compact manifold has finitely many components, all compact and connected.

## Main statements

* `RibbonSkeinModule.finite_of_finite_pieces`, `RibbonSkeinModule.finite_of_connected`.
-/

noncomputable section

open Set Function TensorProduct TopologicalSpace
open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A graph that covers nothing has the pieces of the empty graph. -/
lemma ClosedEmbeddedRibbonGraph.hasPieces_of_image_eq_empty {κ : Type u}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    (T : ClosedEmbeddedRibbonGraph κ Coupon I M) (h : T.1.image = ∅) :
    (ClosedEmbeddedRibbonGraph.empty κ Coupon I M).1.HasPieces T.1 T.1.loop T.1.edge
      T.1.coupon := by
  have hl : IsEmpty (Fin T.1.numLoops) :=
    ⟨fun i => (eq_empty_iff_forall_notMem.1 h) _ (T.1.loop_mem_image i 0)⟩
  have he : IsEmpty (Fin T.1.numEdges) :=
    ⟨fun i => (eq_empty_iff_forall_notMem.1 h) _
        (T.1.edge_mem_image i (left_mem_Icc.2 zero_le_one))⟩
  have hc : IsEmpty (Fin T.1.numCoupons) :=
    ⟨fun i => (eq_empty_iff_forall_notMem.1 h) _
      (T.1.coupon_mem_image i (left_mem_Icc.2 zero_le_one))⟩
  exact ⟨Equiv.equivOfIsEmpty _ (Fin 0), Equiv.equivOfIsEmpty _ (Fin 0),
    Equiv.equivOfIsEmpty _ (Fin 0), isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
    isEmptyElim, isEmptyElim⟩

namespace RibbonSkeinModule

open EmbeddedRibbonGraph (hasPieces_self)

variable [FiniteDimensional ℝ E] {o : ManifoldOrientation I M} {R : Type w} [CommRing R]
  {K : Type*} [Field K] [Algebra R K]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [RibbonCategory V] [Preadditive V] [Linear R V]

/-- The class of a union does not depend on the order. -/
lemma classOver_union_comm (A B : ClosedEmbeddedRibbonGraph V (CouponColour V) I M)
    (h : Disjoint A.1.image B.1.image) :
    classOver o R K (A.union B h) = classOver o R K (B.union A h.symm) :=
  classOver_eq_of_hasPieces (EmbeddedRibbonGraph.hasPieces_union_comm A.1 B.1 h)

/-- The class of a union does not depend on the brackets. -/
lemma classOver_union_assoc (A B C : ClosedEmbeddedRibbonGraph V (CouponColour V) I M)
    (hAB : Disjoint A.1.image B.1.image) (h : Disjoint (A.union B hAB).1.image C.1.image)
    (hBC : Disjoint B.1.image C.1.image) (h' : Disjoint A.1.image (B.union C hBC).1.image) :
    classOver o R K ((A.union B hAB).union C h) = classOver o R K (A.union (B.union C hBC) h') :=
  classOver_eq_of_hasPieces (EmbeddedRibbonGraph.hasPieces_union_assoc A.1 B.1 C.1 hAB h hBC h')

/-- A part of a union may be replaced by a graph with the same pieces. -/
lemma classOver_union_congr {A A' C : ClosedEmbeddedRibbonGraph V (CouponColour V) I M}
    (hA : A'.1.HasPieces A.1 A.1.loop A.1.edge A.1.coupon) (h : Disjoint A.1.image C.1.image) :
    classOver o R K (A.union C h) =
      classOver o R K (A'.union C (hA.image_eq_image ▸ h)) :=
  classOver_eq_of_hasPieces (hA.union (hasPieces_self C.1) (hA.image_eq_image ▸ h) h)

/-- The first two of three graphs may be exchanged in a union. -/
lemma classOver_union_comm_left (A B C : ClosedEmbeddedRibbonGraph V (CouponColour V) I M)
    (hAB : Disjoint A.1.image B.1.image) (h : Disjoint (A.union B hAB).1.image C.1.image)
    (h' : Disjoint (B.union A hAB.symm).1.image C.1.image) :
    classOver o R K ((A.union B hAB).union C h) =
      classOver o R K ((B.union A hAB.symm).union C h') :=
  classOver_union_congr (A := A.union B hAB) (A' := B.union A hAB.symm)
    (EmbeddedRibbonGraph.hasPieces_union_comm A.1 B.1 hAB) h

/-- A skein module of finite dimension over the field is spanned by the classes of finitely many
graphs. -/
lemma exists_finite_span_classOver [Module.Finite K (K ⊗[R] RibbonSkeinModule o R V)] :
    ∃ S : Set (ClosedEmbeddedRibbonGraph V (CouponColour V) I M),
      S.Finite ∧ Submodule.span K (classOver o R K '' S) = ⊤ := by
  classical
  have htop : Submodule.span K (classOver o R K '' univ) =
      (⊤ : Submodule K (K ⊗[R] RibbonSkeinModule o R V)) :=
    span_classOver_eq_top (by rw [image_univ]; exact span_range_mk)
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1
    (htop ▸ Module.Finite.fg_top : (Submodule.span K (classOver o R K (V := V) '' univ)).FG)
  obtain ⟨S, -, hS⟩ := Finset.subset_set_image_iff.1 hs
  exact ⟨(S : Set _), S.finite_toSet, by rw [← Finset.coe_image, hS, ← hspan, htop]⟩

/-- A manifold cut into finitely many disjoint open pieces whose skein modules have finite
dimension over the field has one of finite dimension. -/
theorem finite_of_finite_pieces {ι : Type*} [Finite ι] (U : ι → Opens M)
    (hcover : ∀ x, ∃ i, x ∈ U i) (hdisj : Pairwise fun i j => Disjoint (U i : Set M) (U j))
    (hfin : ∀ i, Module.Finite K (K ⊗[R] RibbonSkeinModule (o.restrict (U i)) R V)) :
    Module.Finite K (K ⊗[R] RibbonSkeinModule o R V) := by
  classical
  have := Fintype.ofFinite ι
  have hclopen : ∀ i, IsClopen (U i : Set M) := fun i => by
    refine ⟨⟨?_⟩, (U i).2⟩
    have hc : (U i : Set M)ᶜ = ⋃ j ∈ ({i}ᶜ : Set ι), (U j : Set M) := by
      refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun j hj => ?_)
      · obtain ⟨j, hj⟩ := hcover x
        exact mem_iUnion₂.2 ⟨j, fun hji : j = i => hx (hji ▸ hj), hj⟩
      · exact (hdisj hj).subset_compl_right
    rw [hc]
    exact isOpen_biUnion fun j _ => (U j).2
  let W : Finset ι → Set M := fun T => ⋃ i ∈ T, (U i : Set M)
  suffices key : ∀ T : Finset ι, ∃ F : Set (ClosedEmbeddedRibbonGraph V (CouponColour V) I M),
      F.Finite ∧ (∀ G ∈ F, G.1.image ⊆ W T) ∧
      ∀ (X C : ClosedEmbeddedRibbonGraph V (CouponColour V) I M) (h : Disjoint X.1.image C.1.image),
        X.1.image ⊆ W T → Disjoint C.1.image (W T) →
          classOver o R K (X.union C h) ∈ Submodule.span K
            {x | ∃ G ∈ F, ∃ hG, x = classOver o R K (G.union C hG)} by
    obtain ⟨F, hF, -, hspan⟩ := key Finset.univ
    have hW : W Finset.univ = univ := eq_univ_of_forall fun x => by
      obtain ⟨i, hi⟩ := hcover x
      exact mem_iUnion₂.2 ⟨i, Finset.mem_univ i, hi⟩
    set O := ClosedEmbeddedRibbonGraph.empty V (CouponColour V) I M
    have hO : O.1.image = ∅ :=
        by simp [O, EmbeddedRibbonGraph.image, ClosedEmbeddedRibbonGraph.empty]
    have hd : ∀ G : ClosedEmbeddedRibbonGraph V (CouponColour V) I M,
        Disjoint G.1.image O.1.image := fun G => hO ▸ disjoint_empty _
    have he : ∀ G, classOver o R K (G.union O (hd G)) = classOver o R K G := fun G =>
      (classOver_union_comm G O (hd G)).trans
        (classOver_eq_of_hasPieces (T' := O.union G (hd G).symm)
          (EmbeddedRibbonGraph.hasPieces_empty_union G.1 (hd G).symm)).symm
    refine ⟨⟨(hF.image (classOver o R K)).toFinset, eq_top_iff.2 ?_⟩⟩
    rw [Finite.coe_toFinset, ← span_classOver_eq_top (o := o) (K := K)
      (show Submodule.span R (mk o R (V := V) '' univ) = ⊤ by rw [image_univ]; exact span_range_mk)]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨X, -, rfl⟩
    rw [SetLike.mem_coe, ← he X]
    refine Submodule.span_mono ?_
      (hspan X O (hd X) (hW ▸ subset_univ _) (hO ▸ empty_disjoint _))
    rintro _ ⟨G, hG, hdG, rfl⟩
    exact ⟨G, hG, (he G).symm⟩
  intro T
  induction T using Finset.induction with
  | empty =>
    set O := ClosedEmbeddedRibbonGraph.empty V (CouponColour V) I M
    have hO : O.1.image = ∅ :=
        by simp [O, EmbeddedRibbonGraph.image, ClosedEmbeddedRibbonGraph.empty]
    refine ⟨{O}, finite_singleton _, fun G hG => hG ▸ hO ▸ empty_subset _,
      fun X C h hX _ => Submodule.subset_span ⟨O, rfl, hO ▸ empty_disjoint _, ?_⟩⟩
    exact classOver_union_congr
      (X.hasPieces_of_image_eq_empty (subset_empty_iff.1 (hX.trans (by simp [W])))) h
  | insert i T hiT ih =>
    obtain ⟨F, hF, hFW, hspan⟩ := ih
    have hWi : W (insert i T) = (U i : Set M) ∪ W T := Finset.set_biUnion_insert i T _
    have hUW : Disjoint (U i : Set M) (W T) :=
      disjoint_iUnion₂_right.2 fun j hj => hdisj fun h : i = j => hiT (h ▸ hj)
    have := hfin i
    obtain ⟨S, hS, hspanS⟩ := exists_finite_span_classOver (o := o.restrict (U i)) (R := R) (K := K)
      (V := V)
    refine ⟨{Z | ∃ s ∈ S, ∃ G ∈ F, ∃ h, (pieceGraph s).union G h = Z}, ?_, ?_, ?_⟩
    · refine (hS.image2 (fun s G => if h : Disjoint (pieceGraph s).1.image G.1.image
        then (pieceGraph s).union G h else G) hF).subset ?_
      rintro _ ⟨s, hs, G, hG, h, rfl⟩
      exact ⟨s, hs, G, hG, dif_pos h⟩
    · rintro _ ⟨s, -, G, hG, h, rfl⟩
      show ((pieceGraph s).1.union G.1 h).image ⊆ _
      rw [EmbeddedRibbonGraph.image_union, hWi]
      exact union_subset_union (image_pieceGraph_subset s) (hFW G hG)
    intro X C h hX hC
    rw [hWi, disjoint_union_right] at hC
    obtain ⟨P, Q, hPQ, hP, hQ, hXPQ⟩ := X.exists_hasPieces_union (hclopen i)
    obtain ⟨P', hP'⟩ := P.exists_map_val (U i) hP
    have hQX : Q.1.image ⊆ W T := fun x hx => by
      have hxX : x ∈ X.1.image := by
        rw [← hXPQ.image_eq_image]
        show x ∈ (P.1.union Q.1 hPQ).image
        rw [EmbeddedRibbonGraph.image_union]
        exact .inr hx
      exact ((hWi ▸ hX) hxX).resolve_left (hQ hx)
    have hQC : Disjoint Q.1.image C.1.image := hC.2.symm.mono_left hQX
    have hD : Disjoint (Q.union C hQC).1.image (U i) := by
      show Disjoint (Q.1.union C.1 hQC).image _
      rw [EmbeddedRibbonGraph.image_union, disjoint_union_left]
      exact ⟨hUW.symm.mono_left hQX, hC.1⟩
    -- the part in the piece becomes a combination of the chosen graphs
    have hX' : classOver o R K (X.union C h) = Skein.pairOver (U i) (Q.union C hQC) hD
        (classOver (o.restrict (U i)) R K P') := by
      rw [Skein.pairOver_classOver, classOver_union_congr hXPQ h,
        classOver_union_assoc P Q C hPQ _ hQC (hD.symm.mono_left hP)]
      exact classOver_union_congr hP' _
    have hmem : Skein.pairOver (U i) (Q.union C hQC) hD (classOver (o.restrict (U i)) R K P') ∈
        Submodule.span K (Skein.pairOver (U i) (Q.union C hQC) hD ''
          (classOver (o.restrict (U i)) R K '' S)) := by
      rw [← Submodule.map_span, hspanS]
      exact Submodule.mem_map_of_mem Submodule.mem_top
    rw [hX']
    refine Submodule.span_le.2 ?_ hmem
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    -- the rest is treated as before, the chosen graph being held fixed
    have hsU := image_pieceGraph_subset s
    have hsQ : Disjoint (pieceGraph s).1.image Q.1.image :=
      (hUW.mono hsU hQX)
    have hsC : Disjoint (pieceGraph s).1.image C.1.image := hC.1.symm.mono_left hsU
    have hQsC : Disjoint Q.1.image ((pieceGraph s).union C hsC).1.image := by
      show Disjoint _ ((pieceGraph s).1.union C.1 hsC).image
      rw [EmbeddedRibbonGraph.image_union, disjoint_union_right]
      exact ⟨hsQ.symm, hQC⟩
    have hsCW : Disjoint ((pieceGraph s).union C hsC).1.image (W T) := by
      show Disjoint ((pieceGraph s).1.union C.1 hsC).image _
      rw [EmbeddedRibbonGraph.image_union, disjoint_union_left]
      exact ⟨hUW.mono_left hsU, hC.2⟩
    have hQs : Disjoint (Q.union (pieceGraph s) hsQ.symm).1.image C.1.image := by
      show Disjoint (Q.1.union (pieceGraph s).1 hsQ.symm).image _
      rw [EmbeddedRibbonGraph.image_union, disjoint_union_left]
      exact ⟨hQC, hsC⟩
    rw [SetLike.mem_coe, Skein.pairOver_classOver,
      ← classOver_union_assoc _ Q C hsQ (by
        show Disjoint ((pieceGraph s).1.union Q.1 hsQ).image _
        rw [EmbeddedRibbonGraph.image_union, disjoint_union_left]
        exact ⟨hsC, hQC⟩) hQC _,
      classOver_union_comm_left _ Q C hsQ _ hQs,
      classOver_union_assoc Q _ C hsQ.symm hQs hsC hQsC]
    refine Submodule.span_mono ?_ (hspan Q _ hQsC hQX hsCW)
    rintro _ ⟨G, hG, hG', rfl⟩
    have hGs : Disjoint (pieceGraph s).1.image G.1.image := hUW.mono hsU (hFW G hG)
    have hGC : Disjoint G.1.image C.1.image := hC.2.symm.mono_left (hFW G hG)
    have hsG : Disjoint ((pieceGraph s).union G hGs).1.image C.1.image := by
      show Disjoint ((pieceGraph s).1.union G.1 hGs).image _
      rw [EmbeddedRibbonGraph.image_union, disjoint_union_left]
      exact ⟨hsC, hGC⟩
    have hGs' : Disjoint (G.union (pieceGraph s) hGs.symm).1.image C.1.image := by
      show Disjoint (G.1.union (pieceGraph s).1 hGs.symm).image _
      rw [EmbeddedRibbonGraph.image_union, disjoint_union_left]
      exact ⟨hGC, hsC⟩
    refine ⟨(pieceGraph s).union G hGs, ⟨s, hs, G, hG, hGs, rfl⟩, hsG, ?_⟩
    rw [← classOver_union_assoc G _ C hGs.symm hGs' hsC hG']
    exact classOver_union_comm_left G _ C hGs.symm hGs' hsG

/-- The skein module of a compact manifold has finite dimension over the field if those of compact
connected manifolds of the same model have. -/
theorem finite_of_connected [LocallyConnectedSpace H] [CompactSpace M]
    (h : ∀ U : Opens M, CompactSpace U → ConnectedSpace U →
      Module.Finite K (K ⊗[R] RibbonSkeinModule (o.restrict U) R V)) :
    Module.Finite K (K ⊗[R] RibbonSkeinModule o R V) := by
  have := ChartedSpace.locallyConnectedSpace H M
  obtain ⟨ι, _, U, hcover, hdisj, hU⟩ := exists_connected_opens M
  exact finite_of_finite_pieces U hcover hdisj fun i => h _ (hU i).1 (hU i).2

end RibbonSkeinModule

end Canon

end
