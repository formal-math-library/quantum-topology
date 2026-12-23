import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.EdgeCoords
import Canon.Other.Proofs.Lemmas.Manifold.DiscProductRegion
import Canon.Other.Proofs.Skein.Marked.ClassicalAlgebra
import Mathlib.Analysis.Convex.Topology

/-!
# The sides of the edge of a disc

In coordinates in which the edge of a disc is the real axis, one half plane lies in the disc and
the other outside it. So two different discs with the same edge make up a sphere: if no component
is a once punctured sphere, then a loop does not bound a disc without marked points and also one
with a single marked point.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- The closed disc of the complex plane is the closed disc of the Euclidean plane. -/
private lemma exists_planeDisc_homeomorph : ∃ e : planeDisc ≃ₜ closedBall (0 : ℂ) 1,
    ∀ p, ‖(e p : ℂ)‖ = ‖(p : EuclideanSpace ℝ (Fin 2))‖ := by
  set J := Complex.orthonormalBasisOneI.repr
  exact ⟨(J.symm.toHomeomorph.subtype fun p => by
    simp), fun p => J.symm.norm_map p⟩

namespace MarkedSurface

variable {S : MarkedSurface}

namespace IsPlaneParam

variable {P : ℂ → S.carrier} {f : closedBall (0 : ℂ) 1 → S.carrier}

/-- In coordinates in which the edge of a disc is the real axis, one half plane lies in the open
disc and the other outside the closed disc. -/
lemma side_subset (h : IsPlaneParam P) (hf : IsEmbedding f)
    (hline : ∀ z, P z ∈ f '' {z | ‖(z : ℂ)‖ = 1} ↔ z.im = 0) :
    (P '' {z | 0 < z.im} ⊆ f '' {z | ‖(z : ℂ)‖ < 1} ∧
        Disjoint (P '' {z | z.im < 0}) (range f)) ∨
      (P '' {z | z.im < 0} ⊆ f '' {z | ‖(z : ℂ)‖ < 1} ∧
        Disjoint (P '' {z | 0 < z.im}) (range f)) := by
  set A := f '' {z | ‖(z : ℂ)‖ < 1}
  have hO : IsOpen (range f)ᶜ := (isCompact_range hf.continuous).isClosed.isOpen_compl
  have hdisj : Disjoint A (range f)ᶜ :=
    disjoint_compl_right_iff_subset.2 (image_subset_range _ _)
  have key : ∀ H : Set ℂ, Convex ℝ H → (∀ z ∈ H, z.im ≠ 0) →
      P '' H ⊆ A ∨ Disjoint (P '' H) (range f) := fun H hH h0 => by
    have hpre : IsPreconnected (P '' H) :=
      hH.isPreconnected.image _ h.contMDiff.continuous.continuousOn
    refine (hpre.subset_or_subset (isOpen_openDisc hf) hO hdisj ?_).imp_right
      subset_compl_iff_disjoint_right.1
    rintro _ ⟨z, hz, rfl⟩
    refine (em (P z ∈ range f)).imp_left fun hmem => ?_
    rw [range_disc_eq] at hmem
    exact hmem.resolve_right fun hc => h0 z hz ((hline z).1 hc)
  obtain ⟨z₀, hz₀, he₀⟩ := (hline 0).2 Complex.zero_im
  rcases key _ (convex_halfSpace_gt Complex.imLm.isLinear 0) (fun z hz => (ne_of_lt hz).symm)
    with hu | hu <;>
  rcases key _ (convex_halfSpace_lt Complex.imLm.isLinear 0) (fun z hz => ne_of_lt hz)
    with hl | hl
  · refine absurd ?_ (range_notMem_nhds hf hz₀ (he₀ ▸ h.isInteriorPoint 0))
    rw [he₀]
    refine mem_of_superset (h.range_mem_nhds 0) (range_subset_iff.2 fun z => ?_)
    rcases lt_trichotomy z.im 0 with hz | hz | hz
    · exact image_subset_range _ _ (hl ⟨z, hz, rfl⟩)
    · exact image_subset_range _ _ ((hline z).2 hz)
    · exact image_subset_range _ _ (hu ⟨z, hz, rfl⟩)
  · exact Or.inl ⟨hu, hl⟩
  · exact Or.inr ⟨hl, hu⟩
  · obtain ⟨_, ⟨z, rfl⟩, hz⟩ := mem_closure_iff_nhds.1
      (edge_subset_closure hf ((hline 0).2 Complex.zero_im)) _ (h.range_mem_nhds 0)
    rcases lt_trichotomy z.im 0 with hi | hi | hi
    · exact absurd (image_subset_range _ _ hz) (Set.disjoint_left.1 hl ⟨z, hi, rfl⟩)
    · exact absurd ((hline z).2 hi) (Set.disjoint_left.1 (disjoint_openDisc_edge hf) hz)
    · exact absurd (image_subset_range _ _ hz) (Set.disjoint_left.1 hu ⟨z, hi, rfl⟩)

end IsPlaneParam

namespace CurveDiagram

variable {D : CurveDiagram S} {i : Fin D.numCurves}

/-- If no component is a once punctured sphere, then a loop does not bound a disc without marked
points and also one with a single marked point. -/
theorem not_boundsDisc_zero_and_one (hS : ¬S.HasOncePuncturedSphereComponent)
    (hi : D.isArc i = false) : ¬(D.BoundsDisc i 0 ∧ D.BoundsDisc i 1) := by
  rintro ⟨⟨f, hf, hfe, hf0⟩, g, hg, hge, hg1⟩
  set A := f '' {z | ‖(z : ℂ)‖ < 1}
  set B := g '' {z | ‖(z : ℂ)‖ < 1}
  have hball : ∀ k : closedBall (0 : ℂ) 1 → S.carrier, Continuous k →
      IsPreconnected (k '' {z | ‖(z : ℂ)‖ < 1}) := fun k hk => by
    refine IsPreconnected.image ?_ _ hk.continuousOn
    rw [setOf_norm_lt_eq, ← Topology.IsInducing.subtypeVal.isPreconnected_image,
      Subtype.image_preimage_coe, inter_eq_right.2 ball_subset_closedBall]
    exact (convex_ball _ _).isPreconnected
  have hsub : ∀ k l : closedBall (0 : ℂ) 1 → S.carrier, IsEmbedding k → IsEmbedding l →
      k '' {z | ‖(z : ℂ)‖ = 1} = l '' {z | ‖(z : ℂ)‖ = 1} →
      (k '' {z | ‖(z : ℂ)‖ < 1} ∩ l '' {z | ‖(z : ℂ)‖ < 1}).Nonempty →
      k '' {z | ‖(z : ℂ)‖ < 1} ⊆ l '' {z | ‖(z : ℂ)‖ < 1} := fun k l hk hl hkl hne => by
    refine (hball k hk.continuous).subset_left_of_subset_union (isOpen_openDisc hl)
      (isCompact_range hl.continuous).isClosed.isOpen_compl
      (disjoint_compl_right_iff_subset.2 (image_subset_range _ _)) (fun x hx => ?_) hne
    refine (em (x ∈ range l)).imp_left fun hmem => ?_
    rw [range_disc_eq] at hmem
    exact hmem.resolve_right fun hc =>
      Set.disjoint_left.1 (disjoint_openDisc_edge hk) hx (hkl ▸ hc)
  have hAB : Disjoint A B := by
    by_contra hne
    rw [Set.not_disjoint_iff_nonempty_inter] at hne
    have e : A = B := subset_antisymm (hsub f g hf hg (hfe.trans hge.symm) hne)
      (hsub g f hg hf (hge.trans hfe.symm) (inter_comm A B ▸ hne))
    rw [← e, hf0] at hg1
    exact one_ne_zero hg1.symm
  obtain ⟨Ψ⟩ : Nonempty (↥(range f ∪ range g) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    obtain ⟨J, hJ⟩ := exists_planeDisc_homeomorph
    have hedge : ∀ k : closedBall (0 : ℂ) 1 → S.carrier,
        (k ∘ J) '' {p | ‖p.1‖ = 1} = k '' {z | ‖(z : ℂ)‖ = 1} := fun k => by
      rw [image_comp]
      congr 1
      ext z
      refine ⟨?_, fun hz => ⟨J.symm z, ?_, J.apply_symm_apply z⟩⟩
      · rintro ⟨p, hp, rfl⟩
        exact (hJ p).trans hp
      · show ‖(J.symm z).1‖ = 1
        rw [← hJ, J.apply_symm_apply]
        exact hz
    have hrange : ∀ k : closedBall (0 : ℂ) 1 → S.carrier, range (k ∘ J) = range k := fun k =>
      J.surjective.range_comp k
    have hmain := nonempty_homeomorph_sphere_of_discs (hf.comp J.isEmbedding)
      (hg.comp J.isEmbedding) (by rw [hedge, hedge]; exact hfe.trans hge.symm) (by
        rw [hrange, hrange, hedge, range_disc_eq (f := f), range_disc_eq (f := g), hfe, hge]
        rintro x ⟨hx | hx, hx' | hx'⟩
        exacts [absurd hx' (Set.disjoint_left.1 hAB hx), hx', hx, hx])
    rwa [hrange, hrange] at hmain
  have hinner : ∀ t, t ∈ innerDomain (D.isArc i) := fun t => by rw [hi]; trivial
  have hx : D.curve i 0 ∈ range f ∪ range g :=
    Or.inl (image_subset_range _ _ (hfe.symm.subset ⟨0, innerDomain_subset _ (hinner 0), rfl⟩))
  have hconn : IsPreconnected (range f ∪ range g) :=
    haveI : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
    (isPreconnected_range hf.continuous).union (D.curve i 0)
      (image_subset_range _ _ (hfe.symm.subset ⟨0, innerDomain_subset _ (hinner 0), rfl⟩))
      (image_subset_range _ _ (hge.symm.subset ⟨0, innerDomain_subset _ (hinner 0), rfl⟩))
      (isPreconnected_range hg.continuous)
  have hopen : IsOpen (range f ∪ range g) := isOpen_iff_mem_nhds.2 fun x hx => by
    have hnA : x ∈ A → range f ∪ range g ∈ 𝓝 x := fun h => mem_of_superset
      ((isOpen_openDisc hf).mem_nhds h) fun y hy => Or.inl (image_subset_range _ _ hy)
    have hnB : x ∈ B → range f ∪ range g ∈ 𝓝 x := fun h => mem_of_superset
      ((isOpen_openDisc hg).mem_nhds h) fun y hy => Or.inr (image_subset_range _ _ hy)
    have hC : x ∈ A ∨ x ∈ B ∨ x ∈ D.component i := by
      rcases hx with hx | hx <;> rw [range_disc_eq] at hx <;> rcases hx with hx | hx
      exacts [.inl hx, .inr (.inr (hfe.subset hx)), .inr (.inl hx), .inr (.inr (hge.subset hx))]
    rcases hC with h | h | ⟨s, -, rfl⟩
    · exact hnA h
    · exact hnB h
    obtain ⟨P, hP, hP0, -, hline⟩ := exists_line_param i (hinner s)
      (fun t _ h => exists_int_of_curve_eq hf hfe (hinner s) (hinner t) h.symm) univ_mem
    rw [← hP0]
    refine mem_of_superset (hP.range_mem_nhds 0) (range_subset_iff.2 fun z => ?_)
    have hz0 : z.im = 0 → P z ∈ range f := fun h =>
      image_subset_range _ _ (hfe.symm.subset ((hline z).2 h))
    rcases hP.side_subset hf (fun w => hfe ▸ hline w) with ⟨ha, -⟩ | ⟨ha, -⟩ <;>
    rcases hP.side_subset hg (fun w => hge ▸ hline w) with ⟨hb, -⟩ | ⟨hb, -⟩
    · exact absurd (Set.mem_image_of_mem P (show (0 : ℝ) < Complex.I.im by simp)) fun hm =>
        Set.disjoint_left.1 hAB (ha hm) (hb hm)
    · rcases lt_trichotomy z.im 0 with h | h | h
      exacts [.inr (image_subset_range _ _ (hb ⟨z, h, rfl⟩)), .inl (hz0 h),
        .inl (image_subset_range _ _ (ha ⟨z, h, rfl⟩))]
    · rcases lt_trichotomy z.im 0 with h | h | h
      exacts [.inl (image_subset_range _ _ (ha ⟨z, h, rfl⟩)), .inl (hz0 h),
        .inr (image_subset_range _ _ (hb ⟨z, h, rfl⟩))]
    · exact absurd (Set.mem_image_of_mem P (show (-Complex.I).im < (0 : ℝ) by simp)) fun hm =>
        Set.disjoint_left.1 hAB (ha hm) (hb hm)
  have hclosed : IsClosed (range f ∪ range g) :=
    (isCompact_range hf.continuous).isClosed.union (isCompact_range hg.continuous).isClosed
  have hcc : connectedComponent (D.curve i 0) = range f ∪ range g :=
    subset_antisymm (IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ hx)
      (hconn.subset_connectedComponent hx)
  refine hS ⟨D.curve i 0, ⟨(Homeomorph.setCongr hcc).trans Ψ⟩, ?_⟩
  have hM : ∀ T : Set S.carrier, (T ∩ S.marked).Finite := fun T =>
    S.marked.finite_toSet.subset inter_subset_right
  have hC : D.component i ∩ S.marked = ∅ := eq_empty_iff_forall_notMem.2 fun x hx => by
    obtain ⟨⟨t, -, rfl⟩, hm⟩ := hx
    exact D.isTransverse.notMem_marked (hinner t) hm
  rw [hcc, range_disc_eq (f := f), range_disc_eq (f := g), hfe, hge]
  simp only [union_inter_distrib_right, hC, union_empty]
  rw [show f '' {z | ‖(z : ℂ)‖ < 1} ∩ (S.marked : Set S.carrier) = ∅ from
    (Set.ncard_eq_zero (hM _)).1 hf0, empty_union, hg1]

end CurveDiagram

end MarkedSurface

end Canon

end
