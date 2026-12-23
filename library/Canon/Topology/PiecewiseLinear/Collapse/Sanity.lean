import Canon.Lemmas.HandleCalculus.Collapse.Cube
import Canon.Lemmas.HandleCalculus.Collapse.Euler
import Canon.Lemmas.PiecewiseLinear.RealSegment
import Canon.Lemmas.SimplicialComplex.Points
import Canon.Lemmas.SimplicialComplex.OnFinsuppMap
import Canon.Lemmas.SimplicialComplex.SquareCircle
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic
import Canon.Topology.PiecewiseLinear.Collapse
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.PathConnected

/-!
# Tests for simplicial collapses and collapses of polyhedra

A segment collapses to an endpoint and, subdivided, to a part of itself, and a cube of any
dimension to its centre; the boundary of a triangle has no free face, and no triangulation of the
circle collapses to a point; a collapse removes two simplices, stays inside the polyhedron, loses
none of its components and keeps the Euler characteristic; collapses can be composed.  Only compact
polyhedra collapse.
-/

namespace Geometry.SimplicialComplex

open Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

omit [AddCommGroup E] [Module ℝ E] in
/-- The faces of a pair. -/
theorem eq_of_subset_pair [DecidableEq E] {a b : E} {s : Finset E} (hs : s ⊆ {a, b})
    (hne : s.Nonempty) : s = {a} ∨ s = {b} ∨ s = {a, b} := by
  by_cases ha : a ∈ s
  · by_cases hb : b ∈ s
    · exact Or.inr (Or.inr (hs.antisymm (Finset.insert_subset ha (by simpa using hb))))
    · refine Or.inl ((Finset.singleton_subset_iff.2 ha).antisymm' fun x hx => ?_)
      rcases Finset.mem_insert.1 (hs hx) with rfl | h
      · exact Finset.mem_singleton_self x
      · exact absurd (Finset.mem_singleton.1 h ▸ hx) hb
  · exact Or.inr (Or.inl (hne.subset_singleton_iff.1
      ((Finset.subset_insert_iff_of_notMem ha).1 hs)))

/-- A sequence of collapses stays inside the polyhedron. -/
theorem space_subset_of_reflTransGen {K L : SimplicialComplex ℝ E}
    (h : Relation.ReflTransGen IsElementaryCollapse K L) : L.space ⊆ K.space := by
  induction h with
  | refl => exact Subset.rfl
  | tail _ hstep ih =>
    obtain ⟨σ, τ, -, -, -, -, -, hL⟩ := hstep
    refine Subset.trans (fun x hx => ?_) ih
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    rw [hL] at hs
    exact convexHull_subset_space hs.1 hxs

/-- An edge and one of its ends form an elementary collapse. -/
theorem isElementaryCollapse_realSegment :
    IsElementaryCollapse (realSegment 0 1 zero_lt_one) (ofPoints {(0 : ℝ)}) := by
  have h01 : (0 : ℝ) ≠ 1 := zero_ne_one
  refine ⟨{0, 1}, {1}, pair_mem_faces_realSegment zero_lt_one,
    ⟨Finset.singleton_nonempty _, by simp⟩, by simp, by simp [h01], fun s hs h1 => ?_, ?_⟩
  · rcases eq_of_subset_pair hs.2 hs.1 with rfl | rfl | rfl
    · simp at h1
    · exact Or.inl rfl
    · exact Or.inr rfl
  · ext s
    constructor
    · rintro ⟨x, rfl, rfl⟩
      exact ⟨⟨Finset.singleton_nonempty _, by simp⟩, by simp [Finset.ext_iff]⟩
    · rintro ⟨hs, hne⟩
      refine ⟨0, rfl, ?_⟩
      rcases eq_of_subset_pair hs.2 hs.1 with rfl | rfl | rfl
      · rfl
      · exact absurd (Or.inr rfl) hne
      · exact absurd (Or.inl rfl) hne

/-- A segment collapses onto an endpoint. -/
theorem polyhedronCollapses_segment : PolyhedronCollapses (Icc (0 : ℝ) 1) {0} :=
  ⟨realSegment 0 1 zero_lt_one, ofPoints {0},
    (finite_univ (α := ({0, 1} : Finset ℝ).powerset)).image Subtype.val |>.subset
      fun s hs => ⟨⟨s, Finset.mem_powerset.2 hs.2⟩, mem_univ _, rfl⟩,
    space_realSegment _, space_ofPoints _, .single isElementaryCollapse_realSegment⟩

/-- A segment collapses onto a shorter one: a subdivision is allowed. -/
theorem polyhedronCollapses_subsegment : PolyhedronCollapses (Icc (0 : ℝ) 2) (Icc 0 1) := by
  have h0 : (0 : ℝ) ≠ 2 := two_ne_zero.symm
  refine ⟨realBrokenSegment 0 1 2 zero_lt_one one_lt_two, realSegment 0 1 zero_lt_one,
    ((Finset.finite_toSet ({0, 1, 2} : Finset ℝ).powerset)).subset fun s hs =>
      Finset.mem_powerset.2 (hs.2.elim (fun h => h.trans (by simp [Finset.subset_iff]))
        fun h => h.trans (by simp [Finset.subset_iff])),
    space_realBrokenSegment _ _, space_realSegment _, .single ?_⟩
  refine ⟨{1, 2}, {2}, ⟨⟨1, by simp⟩, Or.inr (Finset.Subset.refl _)⟩,
    ⟨Finset.singleton_nonempty _, Or.inr (by simp)⟩, by simp, by simp,
    fun s hs h2 => ?_, ?_⟩
  · rcases hs.2 with h | h
    · have := h (Finset.singleton_subset_iff.1 h2)
      norm_num at this
    · by_cases h1 : (1 : ℝ) ∈ s
      · exact Or.inr (h.antisymm (Finset.insert_subset h1 h2))
      · exact Or.inl (((Finset.subset_insert_iff_of_notMem h1).1 h).antisymm h2)
  · ext s
    simp only [mem_faces_realSegment, Set.mem_sdiff, mem_faces_realBrokenSegment,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · rintro ⟨hne, hs⟩
      refine ⟨⟨hne, Or.inl hs⟩, ?_, ?_⟩ <;> rintro rfl <;>
        simpa using hs (show (2 : ℝ) ∈ _ by simp)
    · rintro ⟨⟨hne, hs | hs⟩, h12, h2⟩
      · exact ⟨hne, hs⟩
      · refine ⟨hne, ?_⟩
        by_cases h : (2 : ℝ) ∈ s
        · by_cases h1 : (1 : ℝ) ∈ s
          · exact absurd (hs.antisymm (Finset.insert_subset h1
              (Finset.singleton_subset_iff.2 h))) h12
          · exact absurd (((Finset.subset_insert_iff_of_notMem h1).1 hs).antisymm
              (Finset.singleton_subset_iff.2 h)) h2
        · rw [Finset.pair_comm, Finset.subset_insert_iff_of_notMem h] at hs
          exact hs.trans (by simp)

/-- A compact polyhedron collapses onto itself. -/
theorem polyhedronCollapses_self (K : SimplicialComplex ℝ ℝ) (hK : K.faces.Finite) :
    PolyhedronCollapses K.space K.space :=
  ⟨K, K, hK, rfl, rfl, .refl⟩

/-- Collapses of polyhedra can be composed, whatever triangulations they use. -/
theorem polyhedronCollapses_trans {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P Q R : Set E} (h : PolyhedronCollapses P Q) (h' : PolyhedronCollapses Q R) :
    PolyhedronCollapses P R :=
  HandleCalculus.polyhedronCollapses_trans h h'

/-- The cube of any dimension collapses onto its centre. -/
theorem polyhedronCollapses_cube (n : ℕ) :
    PolyhedronCollapses (Icc (-1 : Fin n → ℝ) 1) {0} := by
  have h := HandleCalculus.polyhedronCollapses_cube (Nat.zero_le n)
  convert h using 1
  ext p
  simp only [mem_singleton_iff, mem_union, HandleCalculus.slab, attachingRegion, mem_ofPred_eq,
    Nat.not_lt_zero, false_and, exists_false, and_false, or_false, Nat.zero_le, true_imp_iff]
  refine ⟨fun h => ⟨?_, fun k => congrFun h k⟩, fun h => funext h.2⟩
  rw [h]
  exact ⟨neg_nonpos.2 zero_le_one, zero_le_one⟩

/-- An elementary collapse removes exactly two simplices. -/
theorem ncard_faces_add_two {K L : SimplicialComplex ℝ ℝ} (hK : K.faces.Finite)
    (h : IsElementaryCollapse K L) : L.faces.ncard + 2 = K.faces.ncard := by
  obtain ⟨σ, τ, hσ, hτ, -, hc, -, hL⟩ := h
  have hne : σ ≠ τ := fun e => by rw [e] at hc; omega
  rw [hL, ← Set.ncard_pair hne, Set.ncard_sdiff (by simp [insert_subset_iff, hσ, hτ]) (by simp)]
  exact Nat.sub_add_cancel (Set.ncard_le_ncard (by simp [insert_subset_iff, hσ, hτ]) hK)

/-- The polyhedron collapsed onto is part of the one collapsed. -/
theorem subset_of_polyhedronCollapses {P Q : Set ℝ} (h : PolyhedronCollapses P Q) : Q ⊆ P := by
  obtain ⟨S, L, -, rfl, rfl, h⟩ := h
  exact space_subset_of_reflTransGen h

/-- A polyhedron that collapses is compact: it has a finite triangulation. -/
theorem isCompact_of_polyhedronCollapses {P Q : Set ℝ} (h : PolyhedronCollapses P Q) :
    IsCompact P := by
  obtain ⟨S, L, hS, rfl, -, -⟩ := h
  exact hS.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

/-- Every point is joined inside the polyhedron to a point of the polyhedron it collapses
onto. -/
theorem joinedIn_of_polyhedronCollapses [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {P Q : Set E} (h : PolyhedronCollapses P Q) :
    ∀ x ∈ P, ∃ y ∈ Q, JoinedIn P x y := by
  obtain ⟨S, L, -, rfl, rfl, h⟩ := h
  suffices H : ∀ x ∈ S.space, ∃ s ∈ L.faces, ∀ y ∈ convexHull ℝ (s : Set E),
      JoinedIn S.space x y by
    intro x hx
    obtain ⟨s, hs, hy⟩ := H x hx
    obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces hs
    exact ⟨v, L.subset_space hs hv, hy v (subset_convexHull ℝ _ hv)⟩
  induction h with
  | refl =>
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    exact ⟨s, hs, fun y hy => ((convex_convexHull ℝ _).segment_subset hxs hy).trans
      (S.convexHull_subset_space hs) |> fun h => JoinedIn.of_segment_subset h⟩
  | @tail B C hSB hstep ih =>
    intro x hx
    obtain ⟨s, hs, hy⟩ := ih x hx
    obtain ⟨σ, τ, hσ, hτ, hτσ, hc, hfree, hL⟩ := hstep
    by_cases hC : s ∈ C.faces
    · exact ⟨s, hC, hy⟩
    -- `s` was removed, so it is joined through `σ` to another vertex of `σ`
    have hB : B.space ⊆ S.space := space_subset_of_reflTransGen hSB
    have hsσ : s ⊆ σ := by
      rw [hL] at hC
      rcases not_not.1 (fun h => hC ⟨hs, h⟩) with h | h
      · exact h.subset
      · exact (Set.mem_singleton_iff.1 h).subset.trans hτσ
    obtain ⟨a, haσ, haτ⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : τ.card < σ.card)
    obtain ⟨v, hv⟩ := B.nonempty_of_mem_faces hs
    have hat : ({a} : Finset E) ∈ C.faces := by
      rw [hL]
      refine ⟨B.down_closed hσ (by simpa using haσ) (Finset.singleton_nonempty a), ?_⟩
      rintro (h | h)
      · have h1 := (B.nonempty_of_mem_faces hτ).card_pos
        rw [← h, Finset.card_singleton] at hc
        omega
      · exact haτ ((Set.mem_singleton_iff.1 h) ▸ Finset.mem_singleton_self a)
    refine ⟨{a}, hat, fun y hy' => ?_⟩
    rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hy'
    subst hy'
    refine (hy v (subset_convexHull ℝ _ hv)).trans (JoinedIn.of_segment_subset ?_)
    exact ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (hsσ hv))
      (subset_convexHull ℝ _ haσ)).trans ((B.convexHull_subset_space hσ).trans hB)

/-- A collapse loses no component: a segment with a point apart does not collapse onto the two
ends of the segment. -/
theorem not_polyhedronCollapses_apart :
    ¬PolyhedronCollapses (Icc (0 : ℝ) 1 ∪ {5}) {0, 1} := by
  intro h
  obtain ⟨y, hy, hj⟩ := joinedIn_of_polyhedronCollapses h 5 (Or.inr rfl)
  have hle : y ≤ 1 := by rcases hy with rfl | rfl <;> norm_num
  obtain ⟨γ, hγ⟩ := hj
  have h3 : (3 : ℝ) ∈ range γ :=
    (isPreconnected_range γ.continuous).ordConnected.out ⟨1, γ.target⟩ ⟨0, γ.source⟩
      ⟨by linarith, by norm_num⟩
  obtain ⟨t, ht⟩ := h3
  have := hγ t
  rw [ht] at this
  rcases this with h | h
  · linarith [h.2]
  · norm_num at h

/-- The boundary of a triangle has no free face. -/
theorem not_isElementaryCollapse_stdSimplexBoundary (L : SimplicialComplex ℝ (Fin 3 →₀ ℝ)) :
    ¬IsElementaryCollapse (stdSimplexBoundary 2) L := by
  rintro ⟨σ, τ, hσ, hτ, hτσ, hc, hfree, -⟩
  obtain ⟨u, hu, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hσ
  obtain ⟨w, hw, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hτ
  simp only [Finset.card_image_of_injective _ (Finsupp.single_left_injective one_ne_zero)] at hc
  have hsub : w ⊆ u :=
    (Finset.image_subset_image_iff (Finsupp.single_left_injective one_ne_zero)).1 hτσ
  obtain ⟨t, ht, hwt, ht1, ht2⟩ := (by decide : ∀ u w : Finset (Fin 3),
    w.Nonempty → u ≠ Finset.univ → w ⊆ u → u.card = w.card + 1 →
      ∃ t : Finset (Fin 3), (t.Nonempty ∧ t ≠ Finset.univ) ∧ w ⊆ t ∧ t ≠ w ∧ t ≠ u)
    u w hw.1 hu.2 hsub hc
  rcases hfree _ ((image_single_mem_faces_onFinsupp _ t).2 ht)
    (Finset.image_subset_image hwt) with h | h
  · exact ht1 (Finset.image_injective (Finsupp.single_left_injective one_ne_zero) h)
  · exact ht2 (Finset.image_injective (Finsupp.single_left_injective one_ne_zero) h)

/-- A collapse keeps the Euler characteristic. -/
theorem euler_eq_of_polyhedronCollapses {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L : SimplicialComplex ℝ E} (hK : K.faces.Finite) (hL : L.faces.Finite)
    (h : PolyhedronCollapses K.space L.space) :
    ∑ s ∈ hK.toFinset, (-1 : ℤ) ^ (s.card - 1) = ∑ s ∈ hL.toFinset, (-1 : ℤ) ^ (s.card - 1) :=
  HandleCalculus.euler_sum_eq_of_polyhedronCollapses hK hL h

/-- A circle, the boundary of a triangle, does not collapse to a point. -/
theorem not_polyhedronCollapses_circle (x : Fin 3 → ℝ) :
    ¬PolyhedronCollapses {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∃ i, y i = 0} {x} := by
  classical
  intro h
  let Φ := (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 3)).toLinearMap
  have hΦ : Function.Injective Φ := (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 3)).injective
  let K := (stdSimplexBoundary 2).imageOfInjOn Φ hΦ.injOn
  have hK : K.faces.Finite := finite_faces_imageOfInjOn _ _ _ (finite_faces_onFinsupp _)
  have hL : (ofPoints {x}).faces.Finite := (finite_faces_ofPoints_iff _).2 (finite_singleton x)
  have hs : K.space = {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∃ i, y i = 0} := by
    ext y
    rw [space_imageOfInjOn]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (mem_space_stdSimplexBoundary 2 z).1 hz
    · intro hy
      refine ⟨(Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 3)).symm y,
        (mem_space_stdSimplexBoundary 2 _).2 hy, LinearEquiv.apply_symm_apply _ y⟩
  rw [← hs, ← space_ofPoints {x}] at h
  have he := euler_eq_of_polyhedronCollapses hK hL h
  have hi : Function.Injective fun u : Finset (Fin 3) =>
      (u.image fun i => Finsupp.single i (1 : ℝ)).image Φ :=
    (Finset.image_injective hΦ).comp (Finset.image_injective single_one_injective)
  have hf : hK.toFinset = (Finset.univ.filter fun u : Finset (Fin 3) =>
      u.Nonempty ∧ u ≠ Finset.univ).image
        fun u => (u.image fun i => Finsupp.single i (1 : ℝ)).image Φ := by
    ext s
    simp only [Finite.mem_toFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  have hg : hL.toFinset = {{x}} := by
    ext s
    simp [mem_faces_ofPoints, eq_comm]
  rw [hf, hg, Finset.sum_image hi.injOn, Finset.sum_singleton] at he
  simp only [Finset.card_image_of_injective _ hΦ, Finset.card_image_of_injective _
    single_one_injective] at he
  revert he
  simp only [Finset.card_singleton]
  decide

end Geometry.SimplicialComplex
