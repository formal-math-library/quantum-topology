/-
Tests for simple threefold branched coverings and their local form.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.CubicModel
import Canon.Lemmas.BranchedCover.ThreeFold.FinishLocal
import Canon.Lemmas.BranchedCover.ThreeFold.FinishMonodromy
import Canon.Manifold3.BranchedCover.Sanity
import Canon.Published2.ThreeFold
import Canon.Topology.BranchedCover.Simple
import Canon.Lemmas.FurtherTheory.BranchedCover.LinkIndex

/-!
# Tests for simple threefold branched coverings

The example is the map `(z, θ) ↦ (z³ - 3 z, θ)` of the 3-sphere.  A fibre has three points off the
branch set and two points over it, so that a double branched covering is no example.  Over a link of
the 3-sphere a simple threefold covering is simple in the library's sense: its meridians act as
transpositions.  Near a point of the branch set it splits into a double covering and a single sheet.
-/

namespace Published2.ThreeFold.Sanity

open Set Topology TopologicalSpace Manifold3
open scoped Manifold

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {K : Set X}
  {U : Opens X} {A B : Opens M} {y : X}

/-- A map is continuous at a point where it has a branching index. -/
theorem continuousAt_of_hasBranchingIndex {x : M} {m : ℕ} (h : HasBranchingIndex ℝ p K x m) :
    ContinuousAt p x := by
  obtain ⟨-, e, e', hm, -, hx, -, -, -, hp, -⟩ := h
  have h1 : ContinuousAt (fun y => e'.symm ((e y).1 ^ m, (e y).2)) x := by
    have h2 : ContinuousAt (fun y => ((e y).1 ^ m, (e y).2)) x :=
      (by fun_prop : Continuous fun q : ℂ × ℝ => (q.1 ^ m, q.2)).continuousAt.comp
        (e.continuousAt hx)
    refine ContinuousAt.comp (g := e'.symm) ?_ h2
    rw [← hp x hx]
    exact e'.continuousAt_symm (e'.map_source (hm hx))
  refine h1.congr ?_
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  rw [← hp y hy, e'.left_inv (hm hy)]

/-- A simple threefold covering in the form that the lemmas of the library use. -/
theorem isThreeFoldModel (h : IsSimpleCovering p K) : BranchedCover.IsThreeFoldModel p K where
  continuous := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : p x ∈ K
    · obtain ⟨a, b, hab, ha, hb⟩ := h.exists_pair hx
      have hx' : x ∈ p ⁻¹' {p x} := rfl
      rw [hab] at hx'
      rcases hx' with rfl | rfl
      exacts [continuousAt_of_hasBranchingIndex ha, continuousAt_of_hasBranchingIndex hb]
    · exact (h.isEvenlyCovered hx).continuousAt
  isCoveringMapOn _ hy := (h.isEvenlyCovered hy).to_isEvenlyCovered_preimage
  card_fiber _ hy := by
    rw [← Nat.card_congr (h.isEvenlyCovered hy).fiberHomeomorph.toEquiv, Nat.card_fin]
  exists_pair _ hy := by
    obtain ⟨a, b, hab, ha, hb⟩ := h.exists_pair hy
    refine ⟨a, b, ?_, hab, ha, hb⟩
    rintro rfl
    exact absurd (ha.unique hb) (by decide)

/-! ### Examples -/

/-- The map `(z, θ) ↦ (z³ - 3 z, θ)` of the 3-sphere is a simple threefold covering branched along
two circles. -/
theorem isSimpleCovering_cubicCover :
    IsSimpleCovering BranchedCover.cubicCover BranchedCover.cubicBranch where
  isEvenlyCovered {y} hy := by
    have h := BranchedCover.isThreeFoldModel_cubicCover
    have h1 := h.isCoveringMapOn y hy
    have : DiscreteTopology (BranchedCover.cubicCover ⁻¹' {y}) := h1.1
    have : Finite (BranchedCover.cubicCover ⁻¹' {y}) := h.finite_fiber y
    exact h1.of_fiber_homeomorph
      (Finite.equivFinOfCardEq (h.card_fiber y hy)).toHomeomorphOfDiscrete
  exists_pair hy := by
    obtain ⟨a, b, -, h⟩ := BranchedCover.isThreeFoldModel_cubicCover.exists_pair _ hy
    exact ⟨a, b, h⟩

/-- A double covering branched along `K` is no simple threefold covering, unless `K` is the whole
space. -/
theorem not_isSimpleCovering_of_double (h : IsDoubleBranchedCover p K) (hy : y ∉ K) :
    ¬ IsSimpleCovering p K := fun h3 => by
  have h1 := (isThreeFoldModel h3).card_fiber y hy
  rw [h.natCard_fiber_of_notMem hy] at h1
  exact absurd h1 (by decide)

/-! ### Properties -/

/-- A fibre has three points off the branch set and two points over it. -/
theorem card_fiber (h : IsSimpleCovering p K) :
    (y ∉ K → (p ⁻¹' {y}).ncard = 3) ∧ (y ∈ K → (p ⁻¹' {y}).ncard = 2) := by
  refine ⟨fun hy => (isThreeFoldModel h).card_fiber y hy, fun hy => ?_⟩
  obtain ⟨a, b, hab, h1, -⟩ := (isThreeFoldModel h).exists_pair y hy
  rw [h1, ncard_pair hab]

/-- Over a link of the 3-sphere a simple threefold covering by a compact manifold is a simple
branched covering in the library's sense: every meridian acts on the three sheets as a
transposition. -/
theorem isSimpleBranchedCovering [CompactSpace M] [T2Space M] [LocallyConnectedSpace M] {n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : IsSimpleCovering p L.carrier)
    (hL : IsClassicalLink L.carrier) : IsSimpleBranchedCovering L p where
  toIsBranchedCoveringOverLink := (isThreeFoldModel h).isBranchedCoveringOverLink hL
  isSwap _ _ hg := (isThreeFoldModel h).isSwap_monodromy _ hg

/-- Near each point of the branch set a simple threefold covering splits into a double covering and
a single sheet. -/
theorem exists_isSplit [CompactSpace M] [T2Space M] [T2Space X] (h : IsSimpleCovering p K)
    (hy : y ∈ K) {V : Opens X} (hyV : y ∈ V) :
    ∃ U ≤ V, y ∈ U ∧ ∃ A B, IsSplit p K U A B := by
  obtain ⟨U, hUV, hyU, ⟨s⟩⟩ := (isThreeFoldModel h).exists_sheetPair hy V.isOpen hyV
  refine ⟨⟨U, s.isOpen_base⟩, hUV, hyU, ⟨s.fold, s.isOpen_fold⟩, ⟨s.flat, s.isOpen_flat⟩,
    { disjoint := s.disjoint
      union_eq := s.union_eq
      double := s.isDoubleBranchedCover _
      single := ⟨(isThreeFoldModel h).continuous.restrict _, fun O hO => ?_, ?_⟩ }⟩
  · refine isOpen_induced_iff.2 ⟨p '' (Subtype.val '' O), s.isOpenMap_flat _
      (Subtype.coe_image_subset _ _) (s.isOpen_flat.isOpenMap_subtype_val O hO), ?_⟩
    ext u
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hu⟩
      exact ⟨x, hx, Subtype.ext hu⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, ⟨x, hx, rfl⟩, rfl⟩
  · exact s.bijOn_flat.bijective

/-- Where a map splits, a fibre has three points off the branch set and two points over it. -/
theorem card_fiber_of_isSplit (h : IsSplit p K U A B) (hy : y ∈ U) :
    (y ∉ K → (p ⁻¹' {y}).ncard = 3) ∧ (y ∈ K → (p ⁻¹' {y}).ncard = 2) := by
  have hfib {C : Set M} (hC : MapsTo p C U) :
      C ∩ p ⁻¹' {y} = Subtype.val '' (hC.restrict ⁻¹' {⟨y, hy⟩}) := by
    ext x
    constructor
    · rintro ⟨hx, hxy⟩
      exact ⟨⟨x, hx⟩, Subtype.ext hxy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, congrArg Subtype.val hx⟩
  have hA : MapsTo p A U := fun _ hx => h.union_eq.subset (Or.inl hx)
  have hB : MapsTo p B U := fun _ hx => h.union_eq.subset (Or.inr hx)
  have h1 : ((B : Set M) ∩ p ⁻¹' {y}).ncard = 1 := by
    obtain ⟨b, hb, hu⟩ := h.single.bijective.existsUnique ⟨y, hy⟩
    rw [hfib hB, ncard_image_of_injective _ Subtype.val_injective, ncard_eq_one]
    exact ⟨b, Set.ext fun x => ⟨hu x, fun hx => hx ▸ hb⟩⟩
  have hsum {k : ℕ} (hk : k ≠ 0) (h2 : ((A : Set M) ∩ p ⁻¹' {y}).ncard = k) :
      (p ⁻¹' {y}).ncard = k + 1 := by
    have hU : p ⁻¹' {y} = (A : Set M) ∩ p ⁻¹' {y} ∪ (B : Set M) ∩ p ⁻¹' {y} := by
      rw [← union_inter_distrib_right, h.union_eq]
      exact (inter_eq_right.2 (preimage_mono (singleton_subset_iff.2 hy))).symm
    rw [hU, ncard_union_eq (h.disjoint.mono inter_subset_left inter_subset_left)
      (finite_of_ncard_ne_zero (h2 ▸ hk)) (finite_of_ncard_ne_zero (h1 ▸ one_ne_zero)), h2, h1]
  constructor
  · intro hK
    refine hsum two_ne_zero ?_
    rw [hfib hA, ncard_image_of_injective _ Subtype.val_injective]
    exact h.double.natCard_fiber_of_notMem hK
  · intro hK
    refine hsum one_ne_zero ?_
    rw [hfib hA, ncard_image_of_injective _ Subtype.val_injective]
    exact h.double.natCard_fiber_of_mem hK

end Published2.ThreeFold.Sanity
