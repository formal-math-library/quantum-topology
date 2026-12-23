import Canon.Lemmas.Skein.DiscCircleComplement
import Canon.Skein.EssentialCircle

/-!
# Tests for `Skein.IsEssentialCircle`

* Properties: an essential circle is compact and avoids the boundary and `V`; a circle which
  avoids them and has connected complement is essential; more distinguished points off the
  circle keep a circle essential.
* Examples in the closed unit disc, a compact connected surface, with the circle of radius `1/2`
  about the centre. It is essential when two points of `V` are inside and one is outside, and when
  two are inside and two outside.
* Non-examples: with one point inside, the circle splits off a disc with one point; with two
  inside and none outside, it splits off an annulus without a point; the boundary circle and a
  circle through a point of `V` are never essential.
-/

namespace Skein.EssentialCircleSanity

open Set
open scoped Manifold ContDiff

section General

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {V W C : Set F}

/-- An essential circle is compact and avoids the boundary and the distinguished points. -/
theorem isCompact_and_disjoint (h : IsEssentialCircle V C) :
    IsCompact C ∧ Disjoint C ((𝓡∂ 2).boundary F) ∧ Disjoint C V := by
  obtain ⟨⟨e⟩, hd, -⟩ := h
  have : CompactSpace C := e.symm.compactSpace
  exact ⟨isCompact_iff_compactSpace.2 this, (disjoint_union_right.1 hd).1,
    (disjoint_union_right.1 hd).2⟩

/-- A circle with connected complement is essential as soon as it avoids the boundary and the
distinguished points. -/
theorem isEssentialCircle_of_isPreconnected_compl (hC : Nonempty (C ≃ₜ Circle))
    (hd : Disjoint C ((𝓡∂ 2).boundary F ∪ V)) (hc : IsPreconnected (Cᶜ : Set F)) :
    IsEssentialCircle V C := by
  refine ⟨hC, hd, fun h => ?_⟩
  have := isPreconnected_iff_preconnectedSpace.1 hc
  have h1 : Nat.card (ConnectedComponents ↥(Cᶜ : Set F)) ≤ 1 :=
    Finite.card_le_one_iff_subsingleton.2 inferInstance
  omega

/-- Further distinguished points off the circle keep it essential. -/
theorem isEssentialCircle_mono (h : IsEssentialCircle V C) (hVW : V ⊆ W)
    (hW : Disjoint C W) : IsEssentialCircle W C := by
  obtain ⟨hC, hd, hn⟩ := h
  refine ⟨hC, disjoint_union_right.2 ⟨(disjoint_union_right.1 hd).1, hW⟩, ?_⟩
  rintro ⟨h2, x, hx, h'⟩
  refine hn ⟨h2, x, hx, h'.imp ?_ ?_⟩
  · exact fun h => ⟨h.1, h.2.anti (inter_subset_inter_right _ hVW)⟩
  · exact fun h => ⟨h.1, h.2.mono_right hVW⟩

end General

section Disc

open Canon.Models.CayleyDisc DiscCircleComplement

/-- The circle of radius `r` avoids a set which has no point at distance `r` from the centre, and
the boundary. -/
theorem disjoint_circ {r : ℝ} (h1 : r < 1) {V : Set Surface}
    (hV : ∀ x ∈ V, ‖val x‖ ≠ r) :
    Disjoint (circ r) ((𝓡∂ 2).boundary Surface ∪ V) := by
  refine Set.disjoint_left.2 fun x (hx : ‖val x‖ = r) h => h.elim (fun hb => ?_) fun h => hV x h hx
  rw [mem_boundary_iff] at hb
  exact h1.ne (hx.symm.trans hb)

/-- The circle of radius `r` is essential exactly when, avoiding `V`, it has two points of `V`
inside and one outside. -/
theorem isEssentialCircle_circ_iff {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {V : Set Surface}
    (hV : ∀ x ∈ V, ‖val x‖ ≠ r) :
    IsEssentialCircle V (circ r) ↔
      ¬ (V ∩ {x | ‖val x‖ < r}).Subsingleton ∧ (V ∩ {x | r < ‖val x‖}).Nonempty := by
  have hci : closure (inner r) ∩ V = V ∩ {x | ‖val x‖ < r} := by
    rw [closure_inner h0 h1.le, inter_comm]
    ext x
    exact and_congr_right fun hx => ⟨fun h => show ‖val x‖ < r from lt_of_le_of_ne h (hV x hx),
      fun h => show ‖val x‖ ≤ r from le_of_lt h⟩
  have hco : ∀ x, x ∈ closure (outer r) ∩ V ↔ x ∈ V ∩ {x | r < ‖val x‖} := fun x => by
    rw [closure_outer h0.le h1, inter_comm]
    exact and_congr_right fun hx => ⟨fun h => show r < ‖val x‖ from lt_of_le_of_ne h (hV x hx).symm,
      fun h => show r ≤ ‖val x‖ from le_of_lt h⟩
  constructor
  · intro h
    constructor
    · intro hs
      refine h.2.2 ⟨card_connectedComponents h0 h1, ptAt 0 (by simp), fun e => h0.ne
        ((norm_ptAt _ le_rfl).symm.trans e), Or.inl ?_⟩
      rw [connectedComponentIn_inner h1.le (show ‖val (ptAt 0 (by simp))‖ < r by
        rw [norm_ptAt _ le_rfl]; exact h0), hci]
      exact ⟨nonempty_homeomorph_closure_inner h0 h1.le, hs⟩
    · by_contra hs
      refine h.2.2 ⟨card_connectedComponents h0 h1, ptAt 1 (by simp), fun e => h1.ne'
        ((norm_ptAt _ zero_le_one).symm.trans e), Or.inr ?_⟩
      rw [connectedComponentIn_outer (show r < ‖val (ptAt 1 (by simp))‖ by
        rw [norm_ptAt _ zero_le_one]; exact h1)]
      exact ⟨nonempty_homeomorph_closure_outer h0 h1,
        Set.disjoint_left.2 fun x hx hxV => hs ⟨x, (hco x).1 ⟨hx, hxV⟩⟩⟩
  · rintro ⟨hin, z, hz⟩
    refine ⟨nonempty_homeomorph_circ h0 h1.le, disjoint_circ h1 hV, ?_⟩
    rintro ⟨-, x, hx, h⟩
    rcases lt_or_gt_of_ne (show ‖val x‖ ≠ r from hx) with hx' | hx'
    · rw [connectedComponentIn_inner h1.le hx', hci] at h
      rcases h with ⟨-, h⟩ | ⟨hh, -⟩
      · exact hin h
      · obtain ⟨e⟩ := hh
        obtain ⟨g⟩ := nonempty_homeomorph_closure_inner h0 h1.le
        exact not_nonempty_disc_homeomorph_annulus ⟨g.symm.trans e⟩
    · rw [connectedComponentIn_outer hx'] at h
      rcases h with ⟨hh, -⟩ | ⟨-, h⟩
      · exact not_homeomorph_closure_outer h0 h1 hh
      · exact Set.disjoint_left.1 h ((hco z).2 hz).1 hz.1

/-- **Example.** With two points inside the circle of radius `1/2` and one outside, the circle is
essential. -/
theorem isEssentialCircle_two_inside_one_outside :
    IsEssentialCircle {quarter 0, quarter 1, quarter 3} (circ (1 / 2)) := by
  refine (isEssentialCircle_circ_iff (by norm_num) (by norm_num) ?_).2 ⟨fun h => ?_,
    quarter 3, by simp, ?_⟩
  · rintro x (rfl | rfl | rfl) <;> norm_num [norm_quarter]
  · have := h (x := quarter 0) ⟨by simp, by norm_num [norm_quarter]⟩
      (y := quarter 1) ⟨by simp, by norm_num [norm_quarter]⟩
    have := congrArg (fun p : Surface => ‖val p‖) this
    norm_num [norm_quarter] at this
  · norm_num [norm_quarter]

/-- **Example.** With two points on either side the circle is essential. -/
theorem isEssentialCircle_two_two :
    IsEssentialCircle {quarter 0, quarter 1, quarter 3, quarter 4} (circ (1 / 2)) := by
  refine isEssentialCircle_mono isEssentialCircle_two_inside_one_outside ?_ ?_
  · rintro x (rfl | rfl | rfl) <;> simp
  · refine Set.disjoint_left.2 fun x (hx : ‖val x‖ = 1 / 2) h => ?_
    rcases h with rfl | rfl | rfl | rfl <;> norm_num [norm_quarter] at hx

/-- The closed unit disc is a compact connected surface, and the sets of distinguished points of
the examples are finite and not empty. -/
theorem isCompact_disc_and_finite :
    CompactSpace Surface ∧ ConnectedSpace Surface ∧
      ({quarter 0, quarter 1, quarter 3} : Set Surface).Finite :=
  ⟨inferInstance, inferInstance, Set.toFinite _⟩

/-- **Non-example.** With one point inside, the circle splits off a disc with one point. -/
theorem not_isEssentialCircle_one_inside :
    ¬ IsEssentialCircle {quarter 0, quarter 3, quarter 4} (circ (1 / 2)) := by
  intro h
  refine ((isEssentialCircle_circ_iff (by norm_num) (by norm_num) ?_).1 h).1 ?_
  · rintro x (rfl | rfl | rfl) <;> norm_num [norm_quarter]
  · have key : ∀ x ∈ ({quarter 0, quarter 3, quarter 4} : Set Surface) ∩
        {x | ‖val x‖ < 1 / 2}, x = quarter 0 := by
      rintro x ⟨rfl | rfl | rfl, hx⟩
      · rfl
      all_goals norm_num [norm_quarter] at hx
    exact fun x hx y hy => (key x hx).trans (key y hy).symm

/-- **Non-example.** With two points inside and none outside, the circle splits off an annulus
without a point. -/
theorem not_isEssentialCircle_none_outside :
    ¬ IsEssentialCircle {quarter 0, quarter 1} (circ (1 / 2)) := by
  intro h
  obtain ⟨-, x, hxV, hx⟩ := (isEssentialCircle_circ_iff (by norm_num) (by norm_num)
    (by rintro x (rfl | rfl) <;> norm_num [norm_quarter])).1 h
  rcases hxV with rfl | rfl <;> norm_num [norm_quarter] at hx

/-- **Non-example.** The boundary circle is never essential. -/
theorem not_isEssentialCircle_boundary : ¬ IsEssentialCircle {quarter 0, quarter 1} (circ 1) := by
  intro h
  refine (isCompact_and_disjoint h).2.1.ne_of_mem (a := quarter 4) (b := quarter 4) ?_ ?_ rfl
  · show ‖val (quarter 4)‖ = 1
    norm_num [norm_quarter]
  · rw [mem_boundary_iff]
    show ‖val (quarter 4)‖ = 1
    norm_num [norm_quarter]

/-- **Non-example.** A circle through a distinguished point is not essential. -/
theorem not_isEssentialCircle_through_point :
    ¬ IsEssentialCircle {quarter 0, quarter 1, quarter 2, quarter 3} (circ (1 / 2)) := by
  intro h
  refine (isCompact_and_disjoint h).2.2.ne_of_mem (a := quarter 2) (b := quarter 2) ?_ (by simp) rfl
  show ‖val (quarter 2)‖ = 1 / 2
  norm_num [norm_quarter]

end Disc

end Skein.EssentialCircleSanity
