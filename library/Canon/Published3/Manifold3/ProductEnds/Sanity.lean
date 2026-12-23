/-
Tests for the product ends of a compact manifold.
-/
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.TopManifold.OpenCollar
import Canon.Published3.Manifold3.ProductEnds
import Canon.Published3.Manifold3.ProductRegion.Sanity
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Tests of the product ends

* The product of a compact manifold with an interval has its two ends for product ends.
* The ends can be exchanged.  They are disjoint compact subsets of the boundary, which they make up
  if they have no boundary of their own, and they are homotopy equivalent.
* The two ends of a cylinder together are no product end, and neither are both ends of one of two
  cylinders.
* A point of the boundary of a disc and the rest of the boundary are no product ends, for the point
  is no curve.  A cylinder with a doubled point has none, for it is no manifold, and an infinite
  strip has none, for it is not compact.
-/

namespace Published3

open Set CategoryTheory Topology TopManifold
open scoped ContinuousMap

variable {n : ℕ} [NeZero n] {N : Type*} [TopologicalSpace N] {P Q : Set N}

/-- Property. The ends can be exchanged. -/
theorem HasProductEnds.symm (h : HasProductEnds n P Q) : HasProductEnds n Q P := by
  obtain ⟨V, hV, hb, hP, hQ⟩ := h.exists_region
  exact ⟨h.compactSpace, h.isManifold, h.isManifold_right, h.isManifold_left,
    ⟨V, hV.symm, by rw [← hb, union_assoc, union_comm, union_comm V], hQ, hP⟩,
    h.exists_equiv_right, h.exists_equiv_left⟩

/-- Property. The ends lie in the boundary. -/
theorem HasProductEnds.union_subset_boundary (h : HasProductEnds n P Q) :
    P ∪ Q ⊆ boundary (n + 1) N := by
  obtain ⟨V, -, hb, -⟩ := h.exists_region
  rw [← hb, union_right_comm]
  exact subset_union_left

/-- Property. The ends are disjoint. -/
theorem HasProductEnds.disjoint (h : HasProductEnds n P Q) : Disjoint P Q := by
  obtain ⟨V, hV, -, hP, hQ⟩ := h.exists_region
  exact disjoint_left.2 fun x h1 h2 => hV.disjoint.notMem_of_mem_left
    (hP.subset ⟨h1, .inr h2⟩) (hQ.subset ⟨h2, .inr h1⟩)

/-- Property. The ends are compact. -/
theorem HasProductEnds.isCompact (h : HasProductEnds n P Q) : IsCompact P := by
  have := h.compactSpace
  have hd := h.disjoint
  obtain ⟨V, hV, hb, hP, hQ⟩ := h.exists_region
  obtain ⟨f, hf, h0, h1, rfl⟩ := hV.symm
  obtain ⟨O, hO, hO'⟩ := exists_isOpen_inter_eq_union_collar (B := boundary (n + 1) N)
    exists_chart_boundary h.isManifold_right.exists_halfSpace_chart hf.continuous hf.injective h0
    (fun x hx => hb ▸ .inr hx) (fun x hx => hb ▸ .inl (.inr hx))
    ((inter_subset_inter_right Q subset_union_left).trans hQ.subset)
  -- the rest of the boundary is the other end with an open collar
  suffices P = boundary (n + 1) N \ O by
    rw [this]
    exact ((isClosed_boundary_of_forall_exists_chart
      h.isManifold.exists_halfSpace_chart).sdiff hO).isCompact
  ext x
  refine ⟨fun hx => ⟨hb ▸ .inl (.inl hx), fun hxO => ?_⟩, fun hx => ?_⟩
  · rcases hO'.subset ⟨hb ▸ .inl (.inl hx), hxO⟩ with hxQ | ⟨y, hy, rfl⟩
    · exact hd.notMem_of_mem_left hx hxQ
    · obtain ⟨s, hs⟩ := h1.superset (hP.subset ⟨hx, .inl (mem_range_self y)⟩)
      exact hy (congrArg Prod.snd (hf.injective hs)).symm
  · have hx' (h : x ∈ Q ∪ f '' {x | x.2 ≠ 1}) : x ∈ P := absurd (hO'.superset h).2 hx.2
    rcases hb.superset hx.1 with (h | ⟨⟨s, u⟩, rfl⟩) | h
    · exact h
    · by_cases hu : u = 1
      · subst hu
        exact (hP.superset (h1.subset (mem_range_self s))).1
      · exact hx' (.inr (mem_image_of_mem f hu))
    · exact hx' (.inl h)

/-- Property. Ends without boundary, such as closed surfaces, make up the whole boundary. -/
theorem HasProductEnds.union_eq_boundary (h : HasProductEnds n P Q) (hP : boundary n P = ∅) :
    P ∪ Q = boundary (n + 1) N := by
  obtain ⟨V, ⟨f, -, -, -, rfl⟩, hb, -⟩ := h.exists_region
  have : IsEmpty ((↑) '' boundary n P : Set N) := by simp [hP]
  rw [← hb, range_eq_empty, union_empty]

/-- Property. The two ends are homotopy equivalent. -/
theorem HasProductEnds.nonempty_homotopyEquiv (h : HasProductEnds n P Q) : Nonempty (P ≃ₕ Q) := by
  obtain ⟨e, -⟩ := h.exists_equiv_left
  obtain ⟨e', -⟩ := h.exists_equiv_right
  exact ⟨e.trans e'.symm⟩

/-- Property. The inclusion of an end is an equivalence of the fundamental groupoids, so that each
end has one component in every component of the manifold, with the same fundamental group. -/
theorem HasProductEnds.isEquivalence (h : HasProductEnds n P Q) :
    (FundamentalGroupoid.map ⟨((↑) : P → N), continuous_subtype_val⟩).IsEquivalence := by
  obtain ⟨e, he⟩ := h.exists_equiv_left
  rw [show ⟨((↑) : P → N), continuous_subtype_val⟩ = e.toFun from ContinuousMap.ext fun x =>
    (congrFun he x).symm]
  exact (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).isEquivalence_functor

/-- Property. The inclusion of a level of a cylinder is a homotopy equivalence. -/
theorem exists_homotopyEquiv_level (F : Type*) [TopologicalSpace F] (t : unitInterval) :
    ∃ e : (univ ×ˢ {t} : Set (F × unitInterval)) ≃ₕ F × unitInterval, ⇑e = (↑) :=
  ⟨{toFun := ⟨(↑), continuous_subtype_val⟩
    invFun := ⟨fun p => ⟨(p.1, t), by simp⟩, by fun_prop⟩
    left_inv := by
      convert ContinuousMap.Homotopic.refl _
      ext ⟨⟨x, s⟩, h⟩
      · rfl
      · exact congrArg Subtype.val h.2
    right_inv := ⟨⟨⟨fun p => (p.2.1, ⟨(1 - p.1) * t + p.1 * p.2.2,
      convex_Icc (0 : ℝ) 1 t.2 p.2.2.2 (sub_nonneg.2 p.1.2.2) p.1.2.1 (by simp)⟩),
      by fun_prop⟩, fun p => by simp, fun p => by simp⟩⟩}, rfl⟩

/-- Value. The boundary of a subspace that is a copy of `F` is the copy of the boundary of `F`. -/
theorem image_boundary_range {F : Type*} [TopologicalSpace F] {f : F → N} (hf : IsEmbedding f) :
    ((↑) '' boundary n (range f) : Set N) = f '' boundary n F := by
  rw [← image_boundary hf.toHomeomorph, image_image]
  rfl

/-- Example. The product of a compact manifold with an interval has its two ends for product
ends. -/
theorem hasProductEnds_prod {F : Type*} [TopologicalSpace F] [CompactSpace F]
    (hF : IsTopologicalManifold n F) :
    HasProductEnds n (univ ×ˢ {0} : Set (F × unitInterval)) (univ ×ˢ {1}) := by
  have he (t : unitInterval) : IsEmbedding fun x : F => (x, t) := isEmbedding_prodMkLeft t
  have hr (t : unitInterval) : range (fun x : F => (x, t)) = univ ×ˢ {t} := by
    ext ⟨x, s⟩
    simp [eq_comm]
  have hM (t : unitInterval) : IsTopologicalManifold n (univ ×ˢ {t} : Set (F × unitInterval)) :=
    hr t ▸ hF.of_homeomorph (he t).toHomeomorph
  have hb (t : unitInterval) : ((↑) '' boundary n (univ ×ˢ {t} : Set (F × unitInterval)) :
      Set (F × unitInterval)) = boundary n F ×ˢ {t} := by
    rw [← hr, image_boundary_range (he t), prod_singleton]
  refine ⟨inferInstance, hF.prod_one isTopologicalManifold_unitInterval, hM 0, hM 1,
    ⟨boundary n F ×ˢ univ, ?_, ?_, ?_, ?_⟩, exists_homotopyEquiv_level F 0,
    exists_homotopyEquiv_level F 1⟩
  · rw [hb, hb]
    convert isProductRegion_range (IsEmbedding.prodMap
      (.subtypeVal : IsEmbedding ((↑) : boundary n F → F)) (.id (X := unitInterval)))
      using 1
    all_goals ext ⟨x, t⟩; simp [eq_comm, and_comm]
  · rw [hF.boundary_prod_unitInterval]
    ext ⟨x, t⟩
    simp
    tauto
  · rw [hb]
    ext ⟨x, t⟩
    simp
    aesop
  · rw [hb]
    ext ⟨x, t⟩
    simp
    aesop

/-- Non-example. The two ends of a cylinder together are not one end of a product. -/
theorem not_hasProductEnds_cylinder :
    ¬ HasProductEnds 1 (univ ×ˢ {0, 1} : Set (Circle × unitInterval)) ∅ := by
  intro h
  obtain ⟨e⟩ := h.nonempty_homotopyEquiv
  exact (e ⟨(1, 0), by simp⟩).2.elim

/-- Non-example. Both ends of one cylinder and both ends of another are not the ends of a product,
though either pair is homotopy equivalent to the two cylinders. -/
theorem not_hasProductEnds_cylinders :
    ¬ HasProductEnds 1 (range .inl ×ˢ {0, 1} : Set ((Circle ⊕ Circle) × unitInterval))
      (range .inr ×ˢ {0, 1}) := by
  intro h
  obtain ⟨e, he⟩ := h.exists_equiv_left
  obtain ⟨H⟩ := e.right_inv
  have hl : IsClopen {t | (H (t, (.inr 1, 0))).1 ∈ range .inl} :=
    ⟨isClosed_range_inl.preimage (by fun_prop), isOpen_range_inl.preimage (by fun_prop)⟩
  have h0 : (H (0, (.inr 1, 0))).1 ∈ range .inl := by
    rw [H.apply_zero]
    change (e (e.symm (.inr 1, 0))).1 ∈ _
    rw [he]
    exact (e.symm (.inr 1, 0)).2.1
  obtain ⟨x, hx⟩ := (hl.eq_univ ⟨0, h0⟩).superset (mem_univ 1)
  rw [H.apply_one] at hx
  exact Sum.inl_ne_inr hx

/-- Non-example. A point of the boundary of a disc and the rest of the boundary are not the ends of
a product: a point is not a curve. -/
theorem not_hasProductEnds_point (v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ¬ HasProductEnds 1 {v} {x | ‖x.1‖ = 1 ∧ x ≠ v} := by
  intro h
  exact not_isTopologicalManifold_of_discreteTopology h.isManifold_left

/-- Non-example. A cylinder with a doubled point, which has the neighbourhoods of the given one, is
not a manifold, so it has no product ends, though it contains its ends as the cylinder does. -/
theorem not_hasProductEnds_doubled (c : Circle × unitInterval) :
    ¬ @HasProductEnds 1 _ (Option (Circle × unitInterval))
      (.induced (Option.getD · c) inferInstance) (some '' univ ×ˢ {0}) (some '' univ ×ˢ {1}) := by
  intro h
  let _ : TopologicalSpace (Option (Circle × unitInterval)) :=
    .induced (Option.getD · c) inferInstance
  have := h.isManifold.t2Space
  have hi : IsInducing fun x : Option (Circle × unitInterval) => x.getD c := ⟨rfl⟩
  exact Option.some_ne_none c ((hi.inseparable_iff (x := some c) (y := none)).1 (.of_eq rfl)).eq

/-- Non-example. A strip without ends is not compact, so it has no product ends. -/
theorem not_hasProductEnds_strip :
    ¬ HasProductEnds 1 (univ ×ˢ {0} : Set (ℝ × unitInterval)) (univ ×ˢ {1}) :=
  fun h => not_compactSpace_iff.2 inferInstance h.compactSpace

end Published3
