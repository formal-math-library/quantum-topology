/-
A gluing continued over the caps of the circles which stay.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.TopPoints
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Surface.ExtendedDiscs

/-!
# Gluings on capped surfaces

A gluing continues over the caps of the circles which are not glued by the disc coordinates.  It
then takes the capped surface without the two open caps onto the capped glued surface and
identifies only the corresponding points of the two glued circles.

## Main definitions

* `BordismPresentation.ModularFunctor.pairBody S a b`: the capped surface without two open caps.
* `BordismPresentation.ModularFunctor.cappedMap G`: the continued gluing map.

## Main results

* `BordismPresentation.ModularFunctor.cappedMap_eq_iff`, `surjOn_cappedMap`,
  `continuousOn_cappedMap`.
-/

open BordismB BordismB.ParametrizedSurface Metric Set Topology

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {a b : S.index}

/-- The capped surface without the open caps of the circles `a` and `b`. -/
def pairBody (S : ParametrizedSurface) (a b : S.index) : Set S.surface.carrier :=
  (S.disc a '' ball 0 1 ∪ S.disc b '' ball 0 1)ᶜ

/-- The surface lies in it. -/
theorem body_subset_pairBody (S : ParametrizedSurface) (a b : S.index) :
    S.body ⊆ pairBody S a b :=
  compl_subset_compl.2 (union_subset
    (subset_iUnion (fun i => S.disc i '' ball 0 1) a)
    (subset_iUnion (fun i => S.disc i '' ball 0 1) b))

open Classical in
/-- The gluing map continued over the caps of the circles which stay. -/
def cappedMap (G : Gluing S a b T) (x : S.surface.carrier) : T.surface.carrier :=
  if h : ∃ p : T.index × ℂ, p.2 ∈ closedBall (0 : ℂ) 1 ∧ S.disc (G.keep p.1) p.2 = x then
    T.disc h.choose.1 h.choose.2
  else G.toFun x

variable (G : Gluing S a b T)

/-- On a cap which stays it is the disc. -/
theorem cappedMap_disc (j : T.index) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    cappedMap G (S.disc (G.keep j) z) = T.disc j z := by
  have h : ∃ p : T.index × ℂ, p.2 ∈ closedBall (0 : ℂ) 1 ∧
      S.disc (G.keep p.1) p.2 = S.disc (G.keep j) z := ⟨(j, z), hz, rfl⟩
  obtain ⟨h1, h2⟩ := disc_eq_disc_imp h.choose_spec.1 hz h.choose_spec.2
  rw [cappedMap, dif_pos h, G.injective_keep h1, h2]

/-- On the surface it is the gluing map. -/
theorem cappedMap_of_mem_body {x : S.surface.carrier} (hx : x ∈ S.body) :
    cappedMap G x = G.toFun x := by
  by_cases h : ∃ p : T.index × ℂ, p.2 ∈ closedBall (0 : ℂ) 1 ∧ S.disc (G.keep p.1) p.2 = x
  · obtain ⟨⟨j, z⟩, hz, rfl⟩ := h
    rw [cappedMap_disc G j hz, G.toFun_disc j z (mem_sphere_of_disc_mem_body _ hz hx)]
  · exact dif_neg h

/-- The capped surface without the glued caps consists of the surface and the caps which stay. -/
theorem pairBody_eq :
    pairBody S a b = S.body ∪ ⋃ j, S.disc (G.keep j) '' closedBall 0 1 := by
  refine Subset.antisymm (fun x hx => ?_) (union_subset (body_subset_pairBody S a b) ?_)
  · by_contra h
    rw [mem_union, not_or, body, notMem_compl_iff, mem_iUnion] at h
    obtain ⟨⟨i, z, hz, rfl⟩, h⟩ := h
    by_cases hi : i ∈ range G.keep
    · obtain ⟨j, rfl⟩ := hi
      exact h (mem_iUnion.2 ⟨j, z, ball_subset_closedBall hz, rfl⟩)
    · rw [G.range_keep, notMem_compl_iff] at hi
      rcases hi with rfl | hi
      · exact hx (Or.inl ⟨z, hz, rfl⟩)
      · exact hx (Or.inr ⟨z, hz, by rw [mem_singleton_iff.1 hi]⟩)
  · refine iUnion_subset fun j => ?_
    rintro _ ⟨z, hz, rfl⟩ (⟨w, hw, e⟩ | ⟨w, hw, e⟩)
    · exact (keep_ne_glued G j).1 (disc_eq_disc_imp hz (ball_subset_closedBall hw) e.symm).1
    · exact (keep_ne_glued G j).2 (disc_eq_disc_imp hz (ball_subset_closedBall hw) e.symm).1

/-- The continued map is continuous. -/
theorem continuousOn_cappedMap : ContinuousOn (cappedMap G) (pairBody S a b) := by
  obtain ⟨D, hD, hDe, -⟩ := exists_extendedDiscs S
  have hd : ∀ i, IsClosed (S.disc i '' closedBall 0 1) := fun i =>
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (S.continuousOn_disc i)).isClosed
  have hball : ∀ i, IsOpen (S.disc i '' ball (0 : ℂ) 1) := fun i => by
    rw [← image_congr fun z hz => hDe i (ball_subset_closedBall hz)]
    exact (hD i).isOpenMap _ isOpen_ball
  rw [pairBody_eq G]
  refine ContinuousOn.union_of_isClosed
    (G.continuousOn_toFun.congr fun x hx => cappedMap_of_mem_body G hx) ?_
    (isOpen_iUnion hball).isClosed_compl (isClosed_iUnion_of_finite fun j => hd _)
  refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _) (fun j => hd _) fun j => ?_
  rw [← image_congr fun z hz => hDe (G.keep j) hz]
  let e := (hD (G.keep j)).toOpenPartialHomeomorph (D (G.keep j))
  have he : ∀ z, e.symm (D (G.keep j) z) = z := fun z => e.left_inv (x := z) (by simp [e])
  refine (ContinuousOn.comp (g := T.disc j) (f := e.symm) (T.continuousOn_disc j)
    (e.continuousOn_symm.mono ?_) ?_).congr ?_
  · rintro _ ⟨z, hz, rfl⟩
    simp [e]
  · rintro _ ⟨z, hz, rfl⟩
    rw [he]
    exact hz
  · rintro _ ⟨z, hz, rfl⟩
    show cappedMap G (D (G.keep j) z) = T.disc j (e.symm (D (G.keep j) z))
    rw [he, hDe (G.keep j) hz, cappedMap_disc G j hz]

/-- It takes the capped surface without the glued caps onto the capped glued surface. -/
theorem surjOn_cappedMap : SurjOn (cappedMap G) (pairBody S a b) univ := by
  intro y _
  by_cases hy : y ∈ T.body
  · obtain ⟨x, hx, rfl⟩ := G.image_body.ge hy
    exact ⟨x, body_subset_pairBody S a b hx, cappedMap_of_mem_body G hx⟩
  · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hy)
    refine ⟨S.disc (G.keep j) z, ?_, cappedMap_disc G j (ball_subset_closedBall hz)⟩
    rw [pairBody_eq G]
    exact Or.inr (mem_iUnion.2 ⟨j, z, ball_subset_closedBall hz, rfl⟩)

/-- It identifies exactly the corresponding points of the glued circles. -/
theorem cappedMap_eq_iff {x y : S.surface.carrier} (hx : x ∈ pairBody S a b)
    (hy : y ∈ pairBody S a b) :
    cappedMap G x = cappedMap G y ↔ x = y ∨ S.Seam a b x y ∨ S.Seam a b y x := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hout : ∀ {j : T.index} {z : ℂ}, z ∈ ball (0 : ℂ) 1 → T.disc j z ∉ T.body :=
      fun {j z} hz hm => (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1
        (mem_sphere_of_disc_mem_body j (ball_subset_closedBall hz) hm))
    have hsplit : ∀ {x}, x ∈ pairBody S a b →
        x ∈ S.body ∨ ∃ j, ∃ z ∈ ball (0 : ℂ) 1, x = S.disc (G.keep j) z := by
      intro x hx
      rw [pairBody_eq G] at hx
      rcases hx with hx | hx
      · exact Or.inl hx
      · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hx
        rw [← ball_union_sphere] at hz
        exact hz.symm.imp (fun hz => disc_mem_body_of_mem_sphere _ hz) fun hz => ⟨j, z, hz, rfl⟩
    rcases hsplit hx with hx' | ⟨j, z, hz, rfl⟩ <;> rcases hsplit hy with hy' | ⟨k, w, hw, rfl⟩
    · rw [cappedMap_of_mem_body G hx', cappedMap_of_mem_body G hy'] at h
      exact (G.toFun_eq_iff x hx' y hy').1 h
    · rw [cappedMap_of_mem_body G hx', cappedMap_disc G k (ball_subset_closedBall hw)] at h
      exact absurd (h ▸ G.image_body.le (mem_image_of_mem _ hx')) (hout hw)
    · rw [cappedMap_of_mem_body G hy', cappedMap_disc G j (ball_subset_closedBall hz)] at h
      exact absurd (h ▸ G.image_body.le (mem_image_of_mem _ hy')) (hout hz)
    · rw [cappedMap_disc G j (ball_subset_closedBall hz),
        cappedMap_disc G k (ball_subset_closedBall hw)] at h
      obtain ⟨rfl, rfl⟩ := disc_eq_disc_imp (ball_subset_closedBall hz)
        (ball_subset_closedBall hw) h
      exact Or.inl rfl
  · have hb : ∀ {u v}, S.Seam a b u v → cappedMap G u = cappedMap G v := by
      rintro _ _ ⟨w, hw, rfl, rfl⟩
      have hw' : -starRingEnd ℂ w ∈ sphere (0 : ℂ) 1 := by simpa using hw
      have hu := disc_mem_body_of_mem_sphere (S := S) a hw
      have hv := disc_mem_body_of_mem_sphere (S := S) b hw'
      rw [cappedMap_of_mem_body G hu, cappedMap_of_mem_body G hv, G.toFun_eq_iff _ hu _ hv]
      exact Or.inr (Or.inl ⟨w, hw, rfl, rfl⟩)
    rcases h with rfl | h | h
    exacts [rfl, hb h, (hb h).symm]

end BordismPresentation.ModularFunctor

end
