/-
Tests for N-links of a marked 3-manifold.
-/
import Canon.Skein.NLink
import Canon.Lemmas.Skein.HalfSpaceBand
import Canon.Lemmas.Skein.HalfSpaceMarking
import Canon.Lemmas.Skein.TangleBands

/-!
# Tests for `N`-links

General properties of the `N`-links of a marked 3-manifold `(M, N)`:

* the empty set is an `N`-link, an `N`-link is compact and is not a single point;
* the points of an `N`-link on the marking are exactly its points on the boundary of `M`;
* a framed link in the interior of `M` is an `N`-link, and for the empty marking the `N`-links
  are exactly the framed links.

In the closed half-space, marked by segments of its boundary plane parallel to the second axis
and directed by the increasing second coordinate:

* a straight band joining two marked segments is an `N`-link;
* the same band is not an `N`-link as soon as one of its end points is not marked;
* an `N`-link inside a plane orthogonal to the boundary plane and parallel to the segments has
  no end points: in particular a flat band which leaves a marked segment and turns back to it is
  not an `N`-link, because one of its ends runs against the direction of the marking.
-/

namespace Skein.NLinkSanity

open Set Topology
open scoped Manifold ContDiff

section General

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {N : Set M}

/-- The empty set is an `N`-link. -/
theorem exists_carrier_eq_empty (S : MarkedThreeManifold M N) : ∃ L : NLink S, L.carrier = ∅ :=
  ⟨⟨∅, 0, 0, Fin.elim0, Fin.elim0,
    ⟨HalfPlaneBand.isBandSystem_elim0_right HalfPlaneBand.isBandFamily_elim0, fun j => j.elim0⟩,
    ((HalfPlaneBand.bandSystemSet_eq_empty_iff _ _).2 ⟨rfl, rfl⟩).symm⟩, rfl⟩

/-- An `N`-link is determined by the set of its points. -/
theorem carrier_injective (S : MarkedThreeManifold M N) :
    Function.Injective (NLink.carrier : NLink S → Set M) := by
  rintro ⟨B, hB⟩ ⟨B', hB'⟩ h
  cases h
  rfl

/-- An `N`-link is compact. -/
theorem isCompact_carrier {S : MarkedThreeManifold M N} (L : NLink S) : IsCompact L.carrier := by
  obtain ⟨n, m, c, a, ⟨hsys, -⟩, hcar⟩ := L.exists_bands
  rw [hcar]
  exact hsys.isCompact

/-- **The end points.**  The points of an `N`-link on the marking `N` are exactly its points on
the boundary of the 3-manifold: the `N`-link meets the boundary only on the marking. -/
theorem carrier_inter_eq {S : MarkedThreeManifold M N} (L : NLink S) :
    L.carrier ∩ N = L.carrier ∩ (𝓡∂ 3).boundary M := by
  refine Subset.antisymm (inter_subset_inter_right _ S.subset_boundary) ?_
  rintro x ⟨hx, hb⟩
  refine ⟨hx, ?_⟩
  obtain ⟨n, m, c, a, ⟨hsys, hend⟩, hcar⟩ := L.exists_bands
  rw [hcar] at hx
  rcases hx with hx | hx
  · exact absurd hb (((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).1
      (HalfPlaneBand.bandSet_subset_interior hsys.1 hx))
  · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨h, -⟩ := hend j p.1 ((hsys.2.2.2.2.1 j p hp).1 hb) p.2 hp.2
    exact h

/-- An `N`-link is not a single point. -/
theorem carrier_ne_singleton {S : MarkedThreeManifold M N} (L : NLink S) (x : M) :
    L.carrier ≠ {x} := by
  intro h
  obtain ⟨n, m, c, a, ⟨hsys, -⟩, hcar⟩ := L.exists_bands
  rw [hcar] at h
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [(HalfPlaneBand.bandSystemSet_eq_empty_iff c a).2 ⟨rfl, rfl⟩] at h
      exact (singleton_ne_empty x) h.symm
    · have h0 : c ⟨0, hn⟩ (0, 0) ∈ bandSystemSet c a := Or.inl ⟨_, 0, 0, by simp, rfl⟩
      have h1 : c ⟨0, hn⟩ (0, 1) ∈ bandSystemSet c a := Or.inl ⟨_, 0, 1, by simp, rfl⟩
      rw [h] at h0 h1
      have h2 := (hsys.1.2.2.2.1 _ _ 0 0 0 1 (by simp) (by simp) (h0.trans h1.symm)).2.1
      exact zero_ne_one h2
  · have h0 := HalfPlaneBand.arc_mem_bandSystemSet c a ⟨0, hm⟩
      (HalfPlaneBand.mk_half_mem_bandRect (t := 0) (by simp))
    have h1 := HalfPlaneBand.arc_mem_bandSystemSet c a ⟨0, hm⟩
      (HalfPlaneBand.mk_half_mem_bandRect (t := 1) (by simp))
    rw [h] at h0 h1
    have h2 := (hsys.2.2.2.1 _ _ _ (HalfPlaneBand.mk_half_mem_bandRect (t := 0) (by simp)) _
      (HalfPlaneBand.mk_half_mem_bandRect (t := 1) (by simp)) (h0.trans h1.symm)).2
    exact zero_ne_one (congrArg Prod.fst h2)

/-- A framed link in the interior of the 3-manifold is an `N`-link, whatever the marking: it has
no end points. -/
theorem exists_carrier_eq_framedLink (S : MarkedThreeManifold M N) (K : FramedLink (𝓡∂ 3) M) :
    ∃ L : NLink S, L.carrier = K.carrier := by
  obtain ⟨n, b, hb, hK⟩ := K.exists_bands
  exact ⟨⟨K.carrier, n, 0, b, Fin.elim0,
    ⟨HalfPlaneBand.isBandSystem_elim0_right hb, fun j => j.elim0⟩,
    by rw [HalfPlaneBand.bandSystemSet_elim0_right]; exact hK⟩, rfl⟩

/-- **The empty marking.**  When nothing is marked, the `N`-links are exactly the framed links
in the interior of the 3-manifold (`Skein.FramedLink`). -/
theorem exists_carrier_eq_iff_of_empty (S : MarkedThreeManifold M ∅) (B : Set M) :
    (∃ L : NLink S, L.carrier = B) ↔ ∃ K : FramedLink (𝓡∂ 3) M, K.carrier = B := by
  constructor
  · rintro ⟨L, rfl⟩
    obtain ⟨n, m, c, a, ⟨hsys, hend⟩, hcar⟩ := L.exists_bands
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨⟨L.carrier, n, c, hsys.1, ?_⟩, rfl⟩
      rw [hcar, bandSystemSet, arcBandSet, iUnion_of_empty, union_empty]
    · obtain ⟨h, -⟩ := hend ⟨0, hm⟩ 0 (by simp) 0 (by simp)
      exact h.elim
  · rintro ⟨K, rfl⟩
    exact exists_carrier_eq_framedLink S K

end General

section HalfSpace

open Skein.HalfSpaceSegment Skein.HalfSpaceBand

attribute [local instance] t2Space_halfSpace secondCountableTopology_halfSpace

variable {N : Set (EuclideanHalfSpace 3)}

/-- **Example.**  Mark the closed half-space by segments of its boundary plane, directed by the
increasing second coordinate, among them the segments at the heights `0` and `1`.  The straight
band which joins these two segments is an `N`-link: its two ends lie on the marking and run in
its direction. -/
theorem exists_carrier_eq_arcBand (S : MarkedThreeManifold (EuclideanHalfSpace 3) N)
    (h0 : segment 0 0 ⊆ N) (h1 : segment 0 1 ⊆ N) (hS : ∀ x, S.direction x = ray x) :
    ∃ L : NLink S, L.carrier = arcBand (1 / 2) '' bandRect := by
  refine ⟨⟨_, 0, 1, Fin.elim0, fun _ => arcBand (1 / 2), ⟨isBandSystem_arcBand _, ?_⟩,
    (HalfPlaneBand.bandSystemSet_single _).symm⟩, rfl⟩
  intro j t ht s hs
  have hp : (t, s) ∈ bandRect := by
    rcases ht with rfl | rfl
    · exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩
  have hmem : arcBand (1 / 2) (t, s) ∈ N := by
    rcases ht with rfl | rfl
    · rw [arcBand_zero]
      exact h0 ⟨_, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
    · rw [arcBand_one]
      exact h1 ⟨_, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
  have hv : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (arcBand (1 / 2)) bandRect (t, s)
      ((0, 1) : ℝ × ℝ) ≠ 0 := by
    rw [mfderivWithin_arcBand_snd _ hp]
    exact smul_ne_zero (by norm_num) (e_ne_zero _)
  refine ⟨hmem, hv, ?_⟩
  rw [hS]
  exact ((rayOfNeZero_smul_e hv (mfderivWithin_arcBand_snd _ hp)).1 (by norm_num)).symm

/-- **Example.**  There is an `N`-link with end points: a marked 3-manifold and an `N`-link in
it which meets the marking. -/
theorem exists_carrier_inter_nonempty :
    ∃ (N : Set (EuclideanHalfSpace 3)) (S : MarkedThreeManifold (EuclideanHalfSpace 3) N)
      (L : NLink S), (L.carrier ∩ N).Nonempty := by
  obtain ⟨S, hS⟩ := HalfSpaceMarking.exists_two_segments
  obtain ⟨L, hL⟩ := exists_carrier_eq_arcBand S subset_union_left subset_union_right hS
  refine ⟨_, S, L, arcBand (1 / 2) (0, 0), ?_, ?_⟩
  · rw [hL]
    exact mem_image_of_mem _ ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
  · rw [arcBand_zero]
    exact Or.inl ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩

/-- **Non-example: the end points lie on the marking.**  If one of the two end points of the core
of the straight band is not marked, the band is not an `N`-link. -/
theorem not_exists_carrier_eq_arcBand (S : MarkedThreeManifold (EuclideanHalfSpace 3) N) {t : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) (h : arcBand (1 / 2) (t, 0) ∉ N) :
    ¬ ∃ L : NLink S, L.carrier = arcBand (1 / 2) '' bandRect := by
  rintro ⟨L, hL⟩
  have hp : (t, (0 : ℝ)) ∈ bandRect := by
    rcases ht with rfl | rfl
    · exact ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, by norm_num, by norm_num⟩
  have hx : arcBand (1 / 2) (t, 0) ∈ L.carrier ∩ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) :=
    ⟨by rw [hL]; exact mem_image_of_mem _ hp, (arcBand_mem_boundary_iff _ _).2 ht⟩
  rw [← carrier_inter_eq] at hx
  exact h hx.2

/-- **The direction of the ends.**  Mark the closed half-space by segments of its boundary
plane, all directed by the increasing second coordinate.  An `N`-link which lies in a plane
`x₂ = c`, orthogonal to the boundary plane and parallel to the segments, has no end points: the
two ends of a flat band with end points run in opposite directions, so that one of them runs
against the marking. -/
theorem disjoint_boundary_of_flat {S : MarkedThreeManifold (EuclideanHalfSpace 3) N}
    (hS : ∀ x, S.direction x = ray x) (L : NLink S) {c : ℝ}
    (hL : ∀ x ∈ L.carrier, x.1 2 = c) :
    Disjoint L.carrier ((𝓡∂ 3).boundary (EuclideanHalfSpace 3)) := by
  obtain ⟨n, m, b, a, ⟨hsys, hend⟩, hcar⟩ := L.exists_bands
  rw [Set.disjoint_left]
  intro x hx hb
  rw [hcar] at hx
  have hm : 0 < m := HalfPlaneBand.pos_of_mem_boundary hsys.1 hx hb
  have hflat : ∀ p ∈ bandRect, (a ⟨0, hm⟩ p).1 2 = c := fun p hp =>
    hL _ (by rw [hcar]; exact HalfPlaneBand.arc_mem_bandSystemSet b a _ hp)
  obtain ⟨r₀, r₁, hneg, e0, e1⟩ := exists_smul_e_of_flat (hsys.2.1 _) (hsys.2.2.1 _)
    (hsys.2.2.2.2.1 _) hflat
  have key : ∀ t ∈ ({0, 1} : Set ℝ), ∀ r : ℝ,
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (a ⟨0, hm⟩) bandRect (t, 1 / 2) ((0, 1) : ℝ × ℝ) =
        r • e (a ⟨0, hm⟩ (t, 1 / 2)) → 0 < r := by
    intro t ht r hr
    obtain ⟨h, hv, hd⟩ := hend ⟨0, hm⟩ t ht (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hS] at hd
    by_contra hr'
    rcases (not_lt.1 hr').lt_or_eq with hlt | heq
    · exact ray_ne_neg _ (hd.trans ((rayOfNeZero_smul_e hv hr).2 hlt))
    · exact hv (by rw [hr, heq, zero_smul])
  exact absurd (mul_pos (key 0 (by simp) r₀ e0) (key 1 (by simp) r₁ e1)) (not_lt.2 hneg.le)

/-- **Non-example: the framing points in the direction of the marking.**  The flat band which
leaves a marked segment and turns back to it is an embedded band whose two ends lie on the
marking and are tangent to it, but its end `t = 1` runs against the direction of the marking:
it is not an `N`-link. -/
theorem not_exists_carrier_eq_uTurn (S : MarkedThreeManifold (EuclideanHalfSpace 3) N)
    (hS : ∀ x, S.direction x = ray x) (c : ℝ) :
    ¬ ∃ L : NLink S, L.carrier = uTurn c '' bandRect := by
  rintro ⟨L, hL⟩
  have hp : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
  refine Set.disjoint_left.1 (disjoint_boundary_of_flat hS L (c := c) ?_)
    (by rw [hL]; exact mem_image_of_mem _ hp) ((uTurn_mem_boundary_iff c hp).2 (Or.inl rfl))
  rw [hL]
  rintro x ⟨p, -, rfl⟩
  exact uTurn_val_two c p

end HalfSpace

end Skein.NLinkSanity
