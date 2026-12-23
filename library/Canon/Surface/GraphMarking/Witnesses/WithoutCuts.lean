/-
Markings without cuts are the images of the standard ones.
-/
import Canon.Lemmas.FurtherTheory.GraphMarking.Seams
import Canon.Lemmas.FurtherTheory.GraphMarking.WithoutCuts
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Topology.FiniteClosedPieces
import Canon.Surface.GraphMarking.Witnesses.Pieces

/-!
# Markings without cuts are the images of the standard ones

A surface with boundary that has a marking without cuts is a sphere with holes.  Its markings
without cuts are the images of the standard stars under homeomorphisms from standard spheres.

## Main results

* `FurtherTheory.Marking.exists_homeomorph`: markings without cuts are images of the standard ones.
* `FurtherTheory.Marking.exists_of_homeomorph`: the images are markings without cuts.
-/

open scoped Manifold ContDiff Topology
open Metric Set Surface Surface.Planar Topology

noncomputable section

namespace FurtherTheory.Marking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {V : Set S} {R : ℝ} {a : Finset ℂ} {φ : ℂ → S} {g n : ℕ}

/-- A chart of a surface without cuts covers the interior. -/
theorem image_openHoledDisc_eq (hS : IsOfType S g n 0) (hφ : IsPieceChart X ∅ V R a φ) :
    φ '' openHoledDisc R a = I.interior S := by
  have : ConnectedSpace (I.interior S) := (hS.interior I X.finrank_eq_two).connectedSpace
  obtain ⟨x, hx, h⟩ := hφ.2.2.1
  rw [sUnion_empty, union_empty, ModelWithCorners.compl_boundary] at h hx
  rw [h, (isConnected_iff_connectedSpace.2 this).isPreconnected.connectedComponentIn hx]

/-- A surface with a chart but without cuts is a sphere with as many holes as the chart has boundary
circles. -/
theorem type_eq_of_isPieceChart (hS : IsOfType S g n 0) (hR : 0 < R)
    (hin : ∀ z ∈ a, ‖z‖ + 1 / 2 < R) (hdisj : (a : Set ℂ).Pairwise fun z w => 1 < dist z w)
    (hφ : IsPieceChart X ∅ V R a φ) : g = 0 ∧ n = a.card + 1 := by
  have h := (hS.interior I X.finrank_eq_two).type_unique
    (image_openHoledDisc_eq hS hφ ▸ isOfType_image hR hin hdisj hφ)
  exact ⟨h.1, h.2.2⟩

/-- A chart of a surface without cuts is a bijection from the closed disc with holes: no two
boundary circles are glued. -/
theorem bijOn_of_isPieceChart (hS : IsOfType S g n 0) (hR : 0 < R)
    (hin : ∀ z ∈ a, ‖z‖ + 1 / 2 < R) (hdisj : (a : Set ℂ).Pairwise fun z w => 1 < dist z w)
    (hφ : IsPieceChart X ∅ V R a φ) : BijOn φ (holedDisc R a) univ := by
  have := X.t2Space
  have hn := (type_eq_of_isPieceChart hS hR hin hdisj hφ).2
  have hsub := BordismPresentation.openHoledDisc_subset R a
  have himg := image_openHoledDisc_eq hS hφ
  have hcpt : IsCompact (holedDisc R a) :=
    (isCompact_closedBall _ _).diff (isOpen_biUnion fun _ _ => isOpen_ball)
  have hsurj : SurjOn φ (holedDisc R a) univ := by
    rw [SurjOn, ← (I.dense_interior (M := S)).closure_eq, ← himg]
    exact closure_minimal (image_mono hsub) (hcpt.image_of_continuousOn hφ.1).isClosed
  -- the boundary circle through the image of a point of a circle of the model
  have hbd : ∀ C ∈ circles R a, ∀ z ∈ C, φ z ∈ I.boundary S := fun C hC z hz => by
    obtain ⟨y, -, h⟩ := (hφ.2.2.2.2.1 C hC).2.resolve_left (notMem_empty _)
    exact connectedComponentIn_subset _ _ (h ▸ mem_image_of_mem φ hz)
  have hne : ∀ C ∈ circles R a, C.Nonempty := by
    rintro _ (rfl | ⟨z, -, rfl⟩)
    exacts [NormedSpace.sphere_nonempty.2 hR.le, NormedSpace.sphere_nonempty.2 (by norm_num)]
  let f : circles R a → ConnectedComponents (I.boundary S) := fun C =>
    .mk ⟨φ (hne C C.2).some, hbd C C.2 _ (hne C C.2).some_mem⟩
  have hf : ∀ (C) (hC : C ∈ circles R a) (z) (hz : z ∈ C),
      f ⟨C, hC⟩ = .mk ⟨φ z, hbd C hC z hz⟩ := fun C hC z hz => by
    obtain ⟨y, hy, h⟩ := (hφ.2.2.2.2.1 C hC).2.resolve_left (notMem_empty _)
    rw [connectedComponentIn_eq_image hy] at h
    have key : ∀ w (hw : w ∈ C), (.mk ⟨φ w, hbd C hC w hw⟩ : ConnectedComponents (I.boundary S)) =
        .mk ⟨y, hy⟩ := fun w hw => by
      obtain ⟨y', hy', e⟩ := h ▸ mem_image_of_mem φ hw
      rw [show (⟨φ w, hbd C hC w hw⟩ : I.boundary S) = y' from Subtype.ext e.symm]
      exact ConnectedComponents.coe_eq_coe'.2 hy'
    exact (key _ (hne C hC).some_mem).trans (key z hz).symm
  have hcirc : ∀ z ∈ holedDisc R a, φ z ∈ I.boundary S → ∃ C ∈ circles R a, z ∈ C := fun z hz h =>
    (BordismPresentation.Markings.mem_openHoledDisc_or_mem_circle hz).resolve_left fun h' =>
      (himg ▸ mem_image_of_mem φ h' : φ z ∈ I.interior S) |> fun hi =>
        I.disjoint_interior_boundary.le_bot ⟨hi, h⟩
  have hfs : Function.Surjective f := fun c => by
    obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨z, hz, rfl⟩ := hsurj (mem_univ x)
    obtain ⟨C, hC, hzC⟩ := hcirc z hz hx
    exact ⟨⟨C, hC⟩, hf C hC z hzC⟩
  have hfin : Finite (circles R a) := ((a.finite_toSet.image _).insert _).to_subtype
  have hfi := (hfs.bijective_of_nat_card_le (by
    rw [hS.card_connectedComponents_boundary I X.finrank_eq_two, hn, Nat.card_coe_set_eq, circles]
    refine (ncard_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact (ncard_image_le a.finite_toSet).trans_eq (ncard_coe_finset a))).injective
  refine ⟨fun _ _ => mem_univ _, fun z hz w hw e => ?_, hsurj⟩
  by_cases hb : φ z ∈ I.boundary S
  · obtain ⟨C, hC, hzC⟩ := hcirc z hz hb
    obtain ⟨C', hC', hwC⟩ := hcirc w hw (e ▸ hb)
    obtain rfl : C = C' := congrArg Subtype.val (hfi (a₁ := ⟨C, hC⟩) (a₂ := ⟨C', hC'⟩) (by
      rw [hf C hC z hzC, hf C' hC' w hwC]
      exact congrArg _ (Subtype.ext e)))
    exact (hφ.2.2.2.2.1 C hC).1 hzC hwC e
  · have hz' : φ z ∈ φ '' openHoledDisc R a := by
      rwa [himg, ← ModelWithCorners.compl_boundary]
    exact hφ.2.1 (BordismPresentation.Markings.mem_open_of_apply_mem hφ hz hz')
      (BordismPresentation.Markings.mem_open_of_apply_mem hφ hw (e ▸ hz')) e

/-- A surface which has a marking without cuts has genus zero. -/
theorem genus_eq_zero (hS : IsOfType S g n 0) (M : Marking X) (hM : M.curves = ∅) : g = 0 := by
  have : ConnectedSpace (I.interior S) := (hS.interior I X.finrank_eq_two).connectedSpace
  obtain ⟨⟨x, hx⟩⟩ := (inferInstance : Nonempty (I.interior S))
  have hx' : x ∈ (I.boundary S ∪ ⋃₀ M.curves)ᶜ := by
    rwa [hM, sUnion_empty, union_empty, ModelWithCorners.compl_boundary]
  rcases M.exists_chart x hx' with ⟨R, a, G, D, φ, ⟨ha, hdisj, v, hv, hv', -⟩, hφ, -⟩ | ⟨h, -⟩
  · exact (type_eq_of_isPieceChart hS (by linarith [half_lt_of_vertex hv hv'])
      (fun z hz => (ha z hz).2) hdisj (hM ▸ hφ)).1
  · exact (type_eq_zero_of_isOfType_piece hS M hx' h).1

/-- **Markings without cuts.**  A surface with boundary which has a marking without cuts is the
image of a standard sphere with holes, by a homeomorphism which preserves the orientation and the
marked points, and the marking is the image of the standard one there. -/
theorem exists_homeomorph (hS : IsOfType S g n 0) (hn : n ≠ 0) (M : Marking X)
    (hM : M.curves = ∅) : ∃ (R : ℝ) (a : Finset ℂ) (G D : Set (Set ℂ)) (ψ : ℂ → S),
      IsStandardGraph R a G D ∧ ContinuousOn ψ (holedDisc R a) ∧ BijOn ψ (holedDisc R a) univ ∧
        (∀ z ∈ openHoledDisc R a, PreservesOrientationAt X.orientation ψ z) ∧
        MapsTo ψ (vertices R a) X.markedPoints ∧
        M.edges = (fun A => ψ '' A) '' G ∧ M.distinguished = (fun A => ψ '' A) '' D := by
  have hreg : (I.boundary S ∪ ⋃₀ M.curves)ᶜ = I.interior S := by
    rw [hM, sUnion_empty, union_empty, ModelWithCorners.compl_boundary]
  have : ConnectedSpace (I.interior S) := (hS.interior I X.finrank_eq_two).connectedSpace
  obtain ⟨⟨x, hx⟩⟩ := (inferInstance : Nonempty (I.interior S))
  rcases M.exists_chart x (hreg ▸ hx) with ⟨R, a, G, D, φ, hG, hφ, -, he, hd⟩ | ⟨h, -⟩
  · obtain ⟨ha, hdisj, v, hv, hv', -⟩ := id hG
    have hR : 0 < R := by linarith [half_lt_of_vertex hv hv']
    rw [hM] at hφ
    have hin : ∀ G' ⊆ M.edges, seamsIn G' (φ '' openHoledDisc R a) = G' := fun G' hG' =>
      subset_antisymm (fun _ h => h.1) fun A hA => ⟨hA, by
        rw [image_openHoledDisc_eq hS hφ, ← hreg]
        exact M.edge_meets A (hG' hA)⟩
    rw [hin _ Subset.rfl] at he
    rw [hin _ M.distinguished_subset] at hd
    refine ⟨R, a, G, D, φ, hG, hφ.1,
      bijOn_of_isPieceChart hS hR (fun z hz => (ha z hz).2) hdisj hφ, hφ.2.2.2.1,
      fun z hz => (hφ.2.2.2.2.2 hz).resolve_left fun h => ?_, he, hd⟩
    simpa [hM] using M.points_subset h
  · exact absurd (type_eq_zero_of_isOfType_piece hS M (hreg ▸ hx) h).2 hn

/-- A marking without cuts has an edge for each boundary circle, and one of them is
distinguished. -/
theorem ncard_of_curves_eq_empty (hS : IsOfType S g n 0) (M : Marking X) (hM : M.curves = ∅) :
    M.edges.ncard = n ∧ M.distinguished.ncard = min n 1 := by
  have hreg : (I.boundary S ∪ ⋃₀ M.curves)ᶜ = I.interior S := by
    rw [hM, sUnion_empty, union_empty, ModelWithCorners.compl_boundary]
  have : ConnectedSpace (I.interior S) := (hS.interior I X.finrank_eq_two).connectedSpace
  obtain ⟨⟨x, hx⟩⟩ := (inferInstance : Nonempty (I.interior S))
  have hcomp : connectedComponentIn (I.boundary S ∪ ⋃₀ M.curves)ᶜ x = I.interior S := by
    rw [hreg, (isConnected_iff_connectedSpace.2 this).isPreconnected.connectedComponentIn hx]
  have hin : ∀ G ⊆ M.edges, seamsIn G (I.interior S) = G := fun G hG =>
    subset_antisymm (fun _ h => h.1) fun A hA => ⟨hA, hreg ▸ M.edge_meets A (hG hA)⟩
  obtain rfl := M.genus_eq_zero hS hM
  have h := M.ncard_seamsIn (hreg ▸ hx) (k := n) (by
    rw [hcomp]
    simpa using hS.interior I X.finrank_eq_two)
  rwa [hcomp, hin _ Subset.rfl, hin _ M.distinguished_subset] at h

/-- Different boundary circles of a disc with separated holes are disjoint. -/
theorem pairwiseDisjoint_circles (hin : ∀ z ∈ a, ‖z‖ + 1 / 2 < R)
    (hdisj : (a : Set ℂ).Pairwise fun z w => 1 < dist z w) : (circles R a).PairwiseDisjoint id := by
  have key : ∀ w ∈ a, Disjoint (sphere (0 : ℂ) R) (sphere w (1 / 2)) := fun w hw =>
    disjoint_left.2 fun z hz hz' => by
      rw [mem_sphere_zero_iff_norm] at hz
      rw [mem_sphere, dist_eq_norm] at hz'
      linarith [hin w hw, norm_le_norm_add_norm_sub' z w]
  rintro _ (rfl | ⟨z, hz, rfl⟩) _ (rfl | ⟨w, hw, rfl⟩) hne
  · exact absurd rfl hne
  · exact key w hw
  · exact (key z hz).symm
  · refine disjoint_left.2 fun u hu hu' => ?_
    have h := hdisj hz hw fun e => hne (e ▸ rfl)
    rw [id, mem_sphere] at hu hu'
    linarith [dist_triangle_left z w u]

/-- **The images of the standard ones.**  A homeomorphism from a standard sphere with holes, which
preserves the orientation and the marked points, carries the standard graph to a marking without
cuts. -/
theorem exists_of_homeomorph {G D : Set (Set ℂ)} (hG : IsStandardGraph R a G D)
    (hc : ContinuousOn φ (holedDisc R a)) (hb : BijOn φ (holedDisc R a) univ)
    (ho : ∀ z ∈ openHoledDisc R a, PreservesOrientationAt X.orientation φ z)
    (hv : MapsTo φ (vertices R a) X.markedPoints) :
    ∃ M : Marking X, M.curves = ∅ ∧ M.edges = (fun A => φ '' A) '' G ∧
      M.distinguished = (fun A => φ '' A) '' D := by
  have := X.t2Space
  obtain ⟨ha, hdisj, v, hv₁, hv₂, -⟩ := id hG
  have hR : 0 < R := by linarith [half_lt_of_vertex hv₁ hv₂]
  have hdisj' : ∀ z ∈ a, ∀ w ∈ a, z ≠ w → 1 < ‖z - w‖ := fun z hz w hw hne =>
    dist_eq_norm z w ▸ hdisj hz hw hne
  have hcpt : CompactSpace (holedDisc R a) := isCompact_iff_compactSpace.1
    ((isCompact_closedBall _ _).diff (isOpen_biUnion fun _ _ => isOpen_ball))
  let e : holedDisc R a ≃ₜ S := Continuous.homeoOfEquivCompactToT2
    (f := .ofBijective _ ⟨hb.injOn.injective, fun x => by
      obtain ⟨z, hz, h⟩ := hb.surjOn (mem_univ x)
      exact ⟨⟨z, hz⟩, h⟩⟩) (continuousOn_iff_continuous_domRestrict.1 hc)
  have hsub := BordismPresentation.openHoledDisc_subset R a
  have hiff : ∀ z ∈ holedDisc R a, φ z ∈ I.interior S ↔ z ∈ openHoledDisc R a := fun z hz => by
    rw [interior_eq_setOf_isPlanarAt I X.finrank_eq_two, ← interior_holedDisc hR,
      ← image_isPlanarAt_eq_interior fun x _ => isPlanarAt_complex x]
    refine (isPlanarAt_homeomorph_iff e (x := ⟨z, hz⟩)).trans ⟨fun h => ⟨_, h, rfl⟩, ?_⟩
    rintro ⟨w, hw, rfl⟩
    exact hw
  have hint : φ '' openHoledDisc R a = I.interior S := by
    refine subset_antisymm (image_subset_iff.2 fun z hz => (hiff z (hsub hz)).2 hz) fun x hx => ?_
    obtain ⟨z, hz, rfl⟩ := hb.surjOn (mem_univ x)
    exact mem_image_of_mem φ ((hiff z hz).1 hx)
  have : ConnectedSpace (I.interior S) :=
    (((isOfType_holedDisc hR (fun z hz => (ha z hz).2) hdisj).of_homeomorph e).interior I
      X.finrank_eq_two).connectedSpace
  obtain ⟨-, -, hD⟩ := hG.ncard_eq
  refine exists_of_isPieceChart hG ⟨hc, hb.injOn.mono hsub, hint ▸
    BordismPresentation.isCutComponent_interior (isConnected_iff_connectedSpace.2 this), ho,
    fun C hC => ⟨hb.injOn.mono (circle_subset_holedDisc (fun z hz => (ha z hz).2) hdisj' hC),
      Or.inr ?_⟩, hv⟩ hint hD fun A hA => (hG.edge hA).2
  have hCsub := fun C (hC : C ∈ circles R a) =>
    circle_subset_holedDisc (fun z hz => (ha z hz).2) hdisj' hC
  have hsph : ∀ C ∈ circles R a, ∃ c r, 0 ≤ r ∧ C = sphere (c : ℂ) r := by
    rintro _ (rfl | ⟨w, -, rfl⟩)
    exacts [⟨0, R, hR.le, rfl⟩, ⟨w, 1 / 2, by norm_num, rfl⟩]
  have hbd : I.boundary S = ⋃₀ ((fun C => φ '' C) '' circles R a) := by
    rw [← ModelWithCorners.compl_interior]
    refine subset_antisymm (fun x hx => ?_) ?_
    · obtain ⟨z, hz, rfl⟩ := hb.surjOn (mem_univ x)
      obtain ⟨C', hC', hzC⟩ := (BordismPresentation.Markings.mem_openHoledDisc_or_mem_circle
        hz).resolve_left fun h => hx ((hiff z hz).2 h)
      exact ⟨_, mem_image_of_mem _ hC', mem_image_of_mem φ hzC⟩
    · rintro _ ⟨_, ⟨C', hC', rfl⟩, z, hz, rfl⟩ h
      have hzo := (hiff z (hCsub C' hC' hz)).1 h
      rcases hC' with rfl | ⟨w, hw, rfl⟩
      · exact (mem_ball.1 hzo.1).ne hz
      · exact hzo.2 (mem_iUnion₂.2 ⟨w, hw, sphere_subset_closedBall hz⟩)
  obtain ⟨c, r, hr, rfl⟩ := hsph C hC
  obtain ⟨z, hz⟩ := (NormedSpace.sphere_nonempty (E := ℂ) (x := c)).2 hr
  refine ⟨φ z, hbd ▸ mem_sUnion_of_mem (mem_image_of_mem φ hz) (mem_image_of_mem _ hC), ?_⟩
  rw [hbd]
  refine (Set.Finite.connectedComponentIn_sUnion (((a.finite_toSet.image _).insert _).image _)
    ?_ ?_ ?_ (mem_image_of_mem _ hC) (mem_image_of_mem φ hz)).symm
  · rintro _ ⟨C', hC', rfl⟩
    obtain ⟨c', r', -, rfl⟩ := hsph C' hC'
    exact ((isCompact_sphere c' r').image_of_continuousOn (hc.mono (hCsub _ hC'))).isClosed
  · rintro _ ⟨C', hC', rfl⟩
    obtain ⟨c', r', hr', rfl⟩ := hsph C' hC'
    exact (isPreconnected_sphere (by simp) c' r').image φ (hc.mono (hCsub _ hC'))
  · rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hne
    exact Disjoint.image (pairwiseDisjoint_circles (fun z hz => (ha z hz).2) hdisj hC₁ hC₂
      fun e => hne (e ▸ rfl)) hb.injOn (hCsub _ hC₁) (hCsub _ hC₂)

end FurtherTheory.Marking
