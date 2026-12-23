import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SideDisc
import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.BoundaryHug
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.InnerLoop
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Innermost
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscChain
import Canon.Other.Proofs.Skein.MarkedSkeinAlgebra.Reduced

/-!
# Empty back pieces at boundary edges

A back piece at a boundary edge is a whole arc of the diagram. If it is empty and no loop bounds
a disc, it cuts off a half disc free of marked points with nothing else of the diagram over it:
the arc is parallel to the boundary.

## Main results

* `Canon.IdealTriangulation.IsEmptyBackPiece.exists_halfDisc`
* `Canon.IdealTriangulation.IsEmptyBackPiece.hasBoundaryParallelArc`
-/

noncomputable section

open Set Function Metric Topology Fin.CommRing
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

open Skein TriangleGluing

variable {S : MarkedSurface} {T : IdealTriangulation S} {p : Fin T.numFaces × Fin 3}
  {z : ℝ → EuclideanPlane} {a b : ℝ}

/-- A back piece at a boundary edge is a whole arc. -/
lemma IsBackPiece.exists_arc {α : Tangle S.punctured} {c : Fin α.numLoops ⊕ Fin α.numArcs}
    (h : T.IsBackPiece α c a b p z) (hb : T.gluing.IsBoundarySide p) :
    ∃ i, c = .inr i ∧ a = 0 ∧ b = 1 := by
  have hbd : ∀ t ∈ ({a, b} : Set ℝ), (𝓡∂ 2).IsBoundaryPoint (strandPos α c t) := by
    intro t ht
    refine (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 ?_
    have hE := (T.gluing_isBoundaryEdge_iff _).1 hb
    rcases ht with rfl | rfl
    exacts [hE h.left_mem_inner.1, hE h.left_mem_inner.2]
  have hnot : ∀ {q : S.punctured}, (𝓡∂ 2).IsInteriorPoint q → ¬(𝓡∂ 2).IsBoundaryPoint q :=
    fun hq => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hq
  rcases c with l | i
  · exact absurd (hbd a (.inl rfl)) (hnot (α.isTangleBand.loop_interior l a))
  refine ⟨i, rfl, ?_⟩
  have hend : ∀ t ∈ ({a, b} : Set ℝ), t ∈ Icc (0 : ℝ) 1 → t = 0 ∨ t = 1 := fun t ht htI => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc htI with h | h | h'
    exacts [.inl h, .inr h, absurd (hbd t ht) (hnot (α.isTangleBand.arc_interior i t h'))]
  rcases hend a (.inl rfl) h.left_mem with ha | ha <;>
    rcases hend b (.inr rfl) h.right_mem with hb | hb
  all_goals first | exact ⟨ha, hb⟩ | (exfalso; linarith [h.lt])

/-- **An empty back piece at a boundary edge cuts off a half disc with nothing over it.** -/
theorem IsEmptyBackPiece.exists_halfDisc {α : Tangle S.punctured}
    {c : Fin α.numLoops ⊕ Fin α.numArcs} (hz : T.IsEmptyBackPiece α c a b p z)
    (hd : α.IsEmbeddedDiagram) (hloop : ∀ l, ¬α.IsTrivialLoop l)
    (hb : T.gluing.IsBoundarySide p) :
    ∃ (i : Fin α.numArcs) (g : closedBall (0 : ℂ) 1 → S.carrier), Topology.IsEmbedding g ∧
      (fun t => ((α.arc i t).proj.1 : S.carrier)) '' Icc 0 1 =
        g '' {w | ‖(w : ℂ)‖ = 1 ∧ 0 ≤ (w : ℂ).im} ∧
      g '' {w | ‖(w : ℂ)‖ = 1 ∧ (w : ℂ).im ≤ 0} ⊆ (T.edge (T.side p.1 p.2)).inner ∧
      (∀ x ∈ range g, x ∉ S.marked) ∧
      ∀ k ∈ α.image, (k.1 : S.carrier) ∈ range g → k ∈ (fun t => (α.arc i t).proj) '' Icc 0 1 := by
  obtain ⟨hz, hempty⟩ := hz
  obtain ⟨i, rfl, rfl, rfl⟩ := hz.exists_arc hb
  obtain ⟨f, k⟩ := p
  set γ : ℝ → S.carrier := fun t => ((α.arc i t).proj.1 : S.carrier)
  have hγc : ContinuousOn γ (Icc 0 1) := continuousOn_strandShadow (α := α) (.inr i)
  have hγi : InjOn γ (Icc 0 1) := fun s hs t ht e =>
    (hd.2.2.2.2 i i s hs t ht (Subtype.ext e)).2
  have hγz : ∀ t ∈ Icc (0 : ℝ) 1, T.face f (z t) = γ t := hz.face_eq
  have hzi : InjOn z (Icc 0 1) := fun s hs t ht e =>
    hγi hs ht (by rw [← hγz s hs, e, hγz t ht])
  obtain ⟨G, hGc, hGi, hGS, hGb, hGo⟩ :=
    exists_sideDisc hz.continuousOn hzi hz.mapsTo hz.left_side hz.right_side
  have hsk : segment ℝ (z 0) (z 1) ⊆ stdTriangleSide k :=
    (convex_openSegment _ _).segment_subset hz.left_side hz.right_side
  have hG : ∀ w ∈ closedBall (0 : ℂ) 1, G w ∈ stdTriangleInterior ∪ stdTriangleSide k := by
    intro w hw
    rw [← ball_union_sphere] at hw
    rcases hw with hw | hw
    · exact .inl (hGb (mem_image_of_mem _ hw))
    rcases hGS.subset (mem_image_of_mem _ hw) with ⟨t, ht, e⟩ | h
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
      exacts [.inr (e ▸ hz.left_side), .inr (e ▸ hz.right_side), .inl (e ▸ hz.mapsTo h)]
    · exact .inr (hsk h)
  have htri : MapsTo G (closedBall 0 1) stdTriangle := fun w hw =>
    union_subset stdTriangleInterior_subset (stdTriangleSide_subset k) (hG w hw)
  set D : ℂ → S.carrier := T.face f ∘ G
  have hDc : ContinuousOn D (closedBall 0 1) := (T.face_continuousOn f).comp hGc htri
  have hDi : InjOn D (closedBall 0 1) :=
    (T.injOn_face_interior_union_side f k).comp hGi hG
  have hγD : γ '' Icc 0 1 ⊆ D '' sphere 0 1 := by
    rw [image_comp, hGS]
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨z t, .inl (mem_image_of_mem z ht), hγz t ht⟩
  have hDγ : ∀ x ∈ D '' sphere 0 1,
      x ∈ γ '' Icc 0 1 ∨ ∃ y ∈ segment ℝ (z 0) (z 1), T.face f y = x := by
    rintro x hx
    rw [image_comp, hGS] at hx
    obtain ⟨y, ⟨t, ht, rfl⟩ | hy, rfl⟩ := hx
    · exact .inl ⟨t, ht, (hγz t ht).symm⟩
    · exact .inr ⟨y, hy, rfl⟩
  have hend : ∀ y ∈ segment ℝ (z 0) (z 1), T.face f y ∈ α.surfaceShadow →
      T.face f y ∈ γ '' Icc 0 1 := by
    intro y hy hyZ
    rw [← insert_endpoints_openSegment] at hy
    rcases hy with rfl | rfl | hy
    exacts [⟨0, by simp, (hγz 0 (by simp)).symm⟩, ⟨1, by simp, (hγz 1 (by simp)).symm⟩,
      absurd hyZ (hempty _ hy)]
  have hB : {γ 0, γ 1} ⊆ (T.edge (T.side f k)).inner := by
    rintro x (rfl | rfl)
    exacts [hz.left_mem_inner.1, hz.left_mem_inner.2]
  obtain ⟨g, hg, hup, hlow, hrange⟩ := exists_disc_of_chain (L := 0) (D := fun _ => D)
    (c := fun _ _ => γ 0) (γ := γ) (t := fun j => if j = 0 then 0 else 1)
    (B := (T.edge (T.side f k)).inner)
    (monotone_nat_of_le_succ fun n => by rcases n with _ | n <;> simp) rfl rfl hγc hγi
    ⟨hB (.inl rfl), hB (.inr rfl)⟩ (fun j _ => ⟨hDc, hDi⟩) (fun j hj => absurd hj j.not_lt_zero)
    (fun j hj => by omega) (fun j hj => by
      obtain rfl : j = 0 := Nat.le_zero.1 hj
      simpa using hγD)
    (fun j _ x hx => .inl ((hDγ x hx).imp id fun ⟨_, hy, e⟩ =>
      e ▸ (T.face_side f k).mapsTo (hsk hy)))
    (fun i k hik hk => absurd hk k.not_lt_zero)
  have hrange' : ∀ x ∈ range g, ∃ w ∈ closedBall (0 : ℂ) 1, D w = x := fun x hx => by
    obtain ⟨-, -, hx⟩ := mem_iUnion₂.1 (hrange.subset hx)
    exact hx
  refine ⟨i, g, hg, hup.symm, hlow, fun x hx hm => ?_, fun q hq hqg => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := hrange' x hx
    rcases hG w hw with h | h
    · exact T.notMem_marked f _ h hm
    · obtain ⟨r, hr, e⟩ := (T.face_side f k).mapsTo h
      exact (T.edge _).notMem_marked r hr (e.symm ▸ (show T.face f (G w) ∈ S.marked from hm))
  have hqZ : (q.1 : S.carrier) ∈ α.surfaceShadow := mem_image_of_mem _ hq
  suffices (q.1 : S.carrier) ∈ γ '' Icc 0 1 by
    obtain ⟨t, ht, e⟩ := this
    exact ⟨t, ht, hd.injOn_fst
      ⟨α.arc i t, .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩), rfl⟩ hq (Subtype.ext e)⟩
  obtain ⟨w, hw, hwq⟩ := hrange' _ hqg
  have hsphere : ∀ x ∈ D '' sphere 0 1, x ∈ α.surfaceShadow → x ∈ γ '' Icc 0 1 := by
    intro x hx hxZ
    rcases hDγ x hx with h | ⟨y, hy, rfl⟩
    exacts [h, hend y hy hxZ]
  rw [← ball_union_sphere] at hw
  rcases hw with hw | hw
  swap
  · exact hsphere _ ⟨w, hw, hwq⟩ hqZ
  -- no strand lies in the open disc
  by_contra hne
  obtain ⟨c', t, ht, hct⟩ := mem_surfaceShadow_iff.1 hqZ
  set V : Set S.carrier := T.face f '' (G '' ball 0 1)
  have hVo : IsOpen V := T.isOpen_face_image f hGo hGb
  have hVf : V ⊆ T.openFace f := image_mono hGb
  have hother : ∀ s ∈ times c', α.strandShadow c' s ∉ γ '' Icc 0 1 := by
    rintro s hs ⟨r, hr, e⟩
    rcases c' with l | j
    · exact hd.2.2.2.1 l i s r hr (Subtype.ext e.symm)
    · obtain ⟨rfl, -⟩ := hd.2.2.2.2 j i s hs r hr (Subtype.ext e.symm)
      exact hne ⟨t, ht, hct⟩
  have hsub : α.strandShadow c' '' times c' ⊆ V := by
    refine ((isPreconnected_times c').image _
        (continuousOn_strandShadow c')).subset_of_closure_inter_subset
      hVo ⟨_, mem_image_of_mem _ ht, G w, mem_image_of_mem _ hw, hwq.trans hct.symm⟩ ?_
    rintro x ⟨hxV, s, hs, rfl⟩
    have hcl : α.strandShadow c' s ∈ D '' closedBall 0 1 := by
      refine closure_minimal ?_
        ((isCompact_closedBall _ _).image_of_continuousOn hDc).isClosed hxV
      rw [image_comp]
      exact image_mono (image_mono ball_subset_closedBall)
    rw [← ball_union_sphere, image_union] at hcl
    rcases hcl with h | h
    · rwa [image_comp] at h
    · exact absurd (hsphere _ h (mem_surfaceShadow_iff.2 ⟨c', s, hs, rfl⟩)) (hother s hs)
  have hno : ∀ s ∈ times c', α.strandShadow c' s ∉ T.skeleton := fun s hs h =>
    (T.disjoint_openFace_skeleton f).notMem_of_mem_left (hVf (hsub (mem_image_of_mem _ hs))) h
  rcases c' with l | j
  · exact hloop l (T.isTrivialLoop_of_forall_notMem_skeleton hd fun s => hno s (mem_univ s))
  · have h0 : (0 : ℝ) ∈ times (Sum.inr j : Fin α.numLoops ⊕ Fin α.numArcs) := by simp [times]
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (T.isInteriorPoint_of_mem_openFace (hVf (hsub (mem_image_of_mem _ h0))))
      ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (α.isTangleBand.end_boundary j false))

/-- So the arc is parallel to the boundary. -/
theorem IsEmptyBackPiece.hasBoundaryParallelArc {α : StatedTangle S.punctured}
    {c : Fin α.numLoops ⊕ Fin α.numArcs} (hz : T.IsEmptyBackPiece α.toTangle c a b p z)
    (hd : α.toTangle.IsEmbeddedDiagram) (hloop : ∀ l, ¬α.toTangle.IsTrivialLoop l)
    (hp : α.toTangle.IsPositivelyOrdered) (hb : T.gluing.IsBoundarySide p) :
    S.HasBoundaryParallelArc α := by
  obtain ⟨i, g, hg, hup, hlow, hm, hover⟩ := hz.exists_halfDisc hd hloop hb
  exact ⟨α.toTangle, i, g, .refl _, hp, hg, hup,
    hlow.trans ((T.gluing_isBoundaryEdge_iff _).1 hb), fun x hx hx' => absurd hx (hm x hx'),
    fun s hs t ht e => (hd.2.2.2.2 i i s hs t ht (Subtype.ext e)).2, hd.2.1 i, hover⟩

end Canon.IdealTriangulation

end
