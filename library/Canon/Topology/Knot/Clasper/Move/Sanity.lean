import Canon.Topology.Knot.Clasper.Move
import Canon.Lemmas.SharedLemmasB.HandlebodyModel
import Canon.Clasper.SimpleDiskLeaf
import Canon.Lemmas.Topology.Knot.Clasper.PlaneClasperChart
import Canon.Models.PlaneDiskLeafClasper
import Canon.Models.EmptyClasperSurgery
import Canon.Models.TwoCircleHopf
import Canon.Lemmas.Topology.Knot.Clasper.TetrahedralClasper

/-!
# Tests for the point sets of a clasper and for the pictures of a move

The sets of the constituents of each kind and of the edges of a clasper, and the pictures that a
clasper shows in a box, are computed on the I-shaped claspers of `PlaneClasper` in `ℂ × ℝ`: two
leaves (or two disk-leaves) of radius `1` about `-2` and `2`, joined by one band. The output
ends are computed on the tetrahedral clasper with four boxes.

Simple disk-leaves are tested in general (one crossing point, in the open disc; the kind follows
from the crossing; a trivial disk-leaf and a disk-leaf crossed twice are not simple; agreement
with the simple disk-leaves of claspers given as subsets) and on two claspers in `ℂ × ℝ`: the
disk-leaf of `PlaneDiskLeafClasper.clasper`, crossed once by a circle of the link, at `(-2, 0)`,
is simple and its leaf is not; for the empty link the disk-leaves of the I-shaped disk clasper
are trivial and not simple, and the leaves of the I-shaped leaf clasper are not simple
disk-leaves.

The model handlebodies are the standard ones, and they are unions of handlebodies in `ℂ × ℝ`. A
closed ball is a regular neighbourhood of its centre and not of the sphere of half its radius; in the
closed topologist's sine curve the vertical segment has a compact neighbourhood that is a collar
outside of it, and no regular one.

The clasper without constituents is tame, and for two such claspers the notation `∼` of figures
means that the links are equivalent and agree outside the figure: with the whole manifold as the
figure it is ambient isotopy, with the empty figure it is equality of the links, and the split
circles and the Hopf link are not related.
-/

noncomputable section

namespace Clasper.MoveSanity

open Set PlaneClasper
open scoped Manifold ContDiff

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold 𝓜 ∞ M] {P : LinkPattern 𝓜 M} {γ : P.Link} (G : Clasper γ)

/-- The image of a constituent lies in the set of the constituents of its kind. -/
theorem range_piece_subset_kindSet (c : G.Constituent) :
    range (G.piece c) ⊆ G.kindSet (G.kind c) := fun _ hx =>
  mem_iUnion₂.2 ⟨c, rfl, hx⟩

/-- The image of every band lies in the set of the edges. -/
theorem range_band_subset_edgeSet (e : G.Edge) : range (G.band e).toFun ⊆ G.edgeSet :=
  subset_iUnion (fun e => range (G.band e).toFun) e

/-- The surface of a clasper is the union of its constituents of the four kinds and of its
edges. -/
theorem surface_eq_iUnion_kindSet_union_edgeSet : G.surface = (⋃ k, G.kindSet k) ∪ G.edgeSet := by
  have h : (⋃ c, range (G.piece c)) = ⋃ k, G.kindSet k := by
    ext x
    simp only [mem_iUnion, kindSet]
    exact ⟨fun ⟨c, hc⟩ => ⟨G.kind c, c, rfl, hc⟩, fun ⟨_, c, _, hc⟩ => ⟨c, hc⟩⟩
  rw [surface, h, edgeSet]

/-- The sets of the constituents of two different kinds are disjoint: the leaves, the disk-leaves,
the nodes and the boxes of a clasper do not meet. -/
theorem disjoint_kindSet {k k' : ConstituentKind} (h : k ≠ k') :
    Disjoint (G.kindSet k) (G.kindSet k') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨c, hc, z, rfl⟩ := mem_iUnion₂.1 hx
  obtain ⟨c', hc', z', hz'⟩ := mem_iUnion₂.1 hx'
  have e := congrArg Sigma.fst
    (G.piece_injective (a₁ := ⟨c', z'⟩) (a₂ := ⟨c, z⟩) hz')
  simp only at e
  exact h (hc ▸ hc' ▸ congrArg G.kind e.symm)

/-- The set of the constituents of kind `k` is empty exactly when the clasper has no constituent of
kind `k`. -/
theorem kindSet_eq_empty_iff (k : ConstituentKind) : G.kindSet k = ∅ ↔ ∀ c, G.kind c ≠ k := by
  constructor
  · intro h c hc
    have hne : ((G.kind c).model).Nonempty := by
      refine ⟨1, ?_⟩
      cases G.kind c
      · change 1 / 2 ≤ ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ ≤ 1
        norm_num
      all_goals exact mem_closedBall_zero_iff.2 (by norm_num)
    obtain ⟨z, hz⟩ := hne
    have hmem : G.piece c ⟨z, hz⟩ ∈ G.kindSet k := mem_iUnion₂.2 ⟨c, hc, ⟨z, hz⟩, rfl⟩
    rw [h] at hmem
    exact hmem
  · intro h
    ext x
    simp only [kindSet, mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
    exact fun c hc _ => h c hc

/-- A clasper shows at most one picture in a box: the four sets of the picture are the preimages of
the link, of the edges, of the outputs of the boxes and of the constituents of each kind. -/
theorem shows_unique {A A' : MovePicture} {β : C(SkeinCube, M)} (h : G.Shows A β)
    (h' : G.Shows A' β) : A = A' := by
  obtain ⟨s, e, o, c⟩ := A
  obtain ⟨s', e', o', c'⟩ := A'
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  simp only at h1 h2 h3 h4 h1' h2' h3' h4'
  have hc : c = c' := funext fun k => (h4 k).symm.trans (h4' k)
  rw [← h1, ← h2, ← h3, hc, h1', h2', h3']

/-- Every clasper shows a picture in every box, the one read off from the preimages; its edges are
the preimage of the edge set. -/
theorem exists_shows (β : C(SkeinCube, M)) :
    ∃ A : MovePicture, G.Shows A β ∧ A.edges = β ⁻¹' G.edgeSet :=
  ⟨⟨_, _, _, fun k => β ⁻¹' G.kindSet k⟩, ⟨rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩

/-- A clasper agrees with itself outside any set. -/
theorem agreeOutside_self (U : Set M) : G.AgreeOutside U G :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, fun _ => rfl⟩

end General

/-! ### The I-shaped claspers -/

/-- The leaves of the I-shaped leaf clasper are the two model leaves of the basic clasper: the
annuli `½ ≤ ‖z ± 2‖ ≤ 1` in the plane of height `0`. -/
theorem kindSet_leafClasper_leaf :
    leafClasper.kindSet .leaf = BasicClasper.modelLeaf 0 ∪ BasicClasper.modelLeaf 1 := by
  rw [← range_piece_leaf, ← range_piece_leaf]
  ext q
  simp only [kindSet, mem_iUnion, mem_union]
  constructor
  · rintro ⟨c, -, hq⟩
    fin_cases c
    · exact Or.inl hq
    · exact Or.inr hq
  · rintro (hq | hq)
    · exact ⟨(0 : Fin 2), rfl, hq⟩
    · exact ⟨(1 : Fin 2), rfl, hq⟩

/-- The I-shaped leaf clasper has no disk-leaf, no node and no box. -/
theorem kindSet_leafClasper_of_ne {k : ConstituentKind} (hk : k ≠ .leaf) :
    leafClasper.kindSet k = ∅ :=
  (kindSet_eq_empty_iff _ k).2 fun _ h => hk h.symm

/-- The disk-leaves of the I-shaped disk clasper are the two closed unit discs about `-2` and `2`
in the plane of height `0`. -/
theorem mem_kindSet_diskClasper_diskLeaf_iff (q : ℂ × ℝ) :
    q ∈ diskClasper.kindSet .diskLeaf ↔ (‖q.1 + 2‖ ≤ 1 ∨ ‖q.1 - 2‖ ≤ 1) ∧ q.2 = 0 := by
  have c0 : BasicClasper.center 0 = -2 := rfl
  have c1 : BasicClasper.center 1 = 2 := rfl
  have h0 := mem_range_piece_diskLeaf_iff 0 q
  have h1 := mem_range_piece_diskLeaf_iff 1 q
  rw [c0, sub_neg_eq_add] at h0
  rw [c1] at h1
  simp only [kindSet, mem_iUnion]
  constructor
  · rintro ⟨c, -, hq⟩
    fin_cases c
    · exact ⟨Or.inl (h0.1 hq).1, (h0.1 hq).2⟩
    · exact ⟨Or.inr (h1.1 hq).1, (h1.1 hq).2⟩
  · rintro ⟨hq | hq, hz⟩
    · exact ⟨(0 : Fin 2), rfl, h0.2 ⟨hq, hz⟩⟩
    · exact ⟨(1 : Fin 2), rfl, h1.2 ⟨hq, hz⟩⟩

/-- The I-shaped disk clasper has no leaf: its two constituents are disk-leaves. -/
theorem kindSet_diskClasper_leaf : diskClasper.kindSet .leaf = ∅ :=
  (kindSet_eq_empty_iff _ _).2 fun _ h => by cases h

/-- The centre `(-2, 0)` of the first constituent is in the disk-leaf of the disk clasper, and it is
in the hole of the leaf of the leaf clasper: the kind of a constituent is seen by its set. -/
theorem center_mem_kindSet_diskClasper_notMem_kindSet_leafClasper :
    ((-2 : ℂ), (0 : ℝ)) ∈ diskClasper.kindSet .diskLeaf ∧
      ∀ k, ((-2 : ℂ), (0 : ℝ)) ∉ leafClasper.kindSet k := by
  refine ⟨(mem_kindSet_diskClasper_diskLeaf_iff _).2 ⟨Or.inl (by simp), rfl⟩, fun k hk => ?_⟩
  by_cases h : k = .leaf
  · subst h
    rw [kindSet_leafClasper_leaf] at hk
    have c0 : BasicClasper.center 0 = -2 := rfl
    have c1 : BasicClasper.center 1 = 2 := rfl
    rcases hk with ⟨h1, -, -⟩ | ⟨-, h2, -⟩
    · simp only [c0, sub_self, norm_zero] at h1
      norm_num at h1
    · simp only [c1] at h2
      norm_num at h2
  · rw [kindSet_leafClasper_of_ne h] at hk
    exact hk

/-- The edge set of the I-shaped leaf clasper is its one band: the points of height `0` with
imaginary part `y`, `|y| ≤ ¼`, and real part `x`, `|x| ≤ 2 - √(1 - y²)`, between the two unit
circles. -/
theorem mem_edgeSet_leafClasper_iff (q : ℂ × ℝ) :
    q ∈ leafClasper.edgeSet ↔
      q.2 = 0 ∧ |q.1.im| ≤ 1 / 4 ∧ |q.1.re| ≤ 2 - Real.sqrt (1 - q.1.im ^ 2) := by
  rw [← mem_range_bandFun_iff]
  simp only [edgeSet, mem_iUnion]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

/-- The two I-shaped claspers have the same edge. -/
theorem edgeSet_diskClasper : diskClasper.edgeSet = leafClasper.edgeSet := rfl

/-- The origin is on the edge of the I-shaped leaf clasper, the point `i/2` of the plane is not,
and neither is the point of height `1` over the origin. -/
theorem origin_mem_edgeSet_leafClasper :
    ((0 : ℂ), (0 : ℝ)) ∈ leafClasper.edgeSet ∧
      ((1 / 2 : ℝ) * Complex.I, (0 : ℝ)) ∉ leafClasper.edgeSet ∧
        ((0 : ℂ), (1 : ℝ)) ∉ leafClasper.edgeSet := by
  refine ⟨(mem_edgeSet_leafClasper_iff _).2 ⟨rfl, by simp, by simp⟩, fun h => ?_, fun h => ?_⟩
  · have h2 := ((mem_edgeSet_leafClasper_iff _).1 h).2.1
    simp only [Complex.im_ofReal_mul, Complex.I_im, mul_one] at h2
    rw [abs_of_pos (by norm_num)] at h2
    norm_num at h2
  · exact one_ne_zero ((mem_edgeSet_leafClasper_iff _).1 h).1

/-- The leaves of the I-shaped leaf clasper lie outside the slab `|Re| < 1`, across which its edge
runs: a point of a leaf has real part of absolute value at least `1`. -/
theorem one_le_abs_re_of_mem_kindSet_leafClasper {q : ℂ × ℝ}
    (hq : q ∈ leafClasper.kindSet .leaf) : 1 ≤ |q.1.re| := by
  rw [kindSet_leafClasper_leaf] at hq
  have c0 : BasicClasper.center 0 = -2 := rfl
  have c1 : BasicClasper.center 1 = 2 := rfl
  rcases hq with ⟨-, h, -⟩ | ⟨-, h, -⟩
  · have a := abs_le.1 ((Complex.abs_re_le_norm _).trans h)
    simp only [c0, Complex.sub_re, Complex.neg_re, Complex.re_ofNat] at a
    rw [le_abs]
    exact Or.inr (by linarith)
  · have a := abs_le.1 ((Complex.abs_re_le_norm _).trans h)
    simp only [c1, Complex.sub_re, Complex.re_ofNat] at a
    rw [le_abs]
    exact Or.inl (by linarith)

/-! ### Pictures -/

/-- The preimage of the band of the I-shaped claspers in the box `midChart`. -/
theorem preimage_midChart_edgeSet :
    midChart ⁻¹' leafClasper.edgeSet = {p | |p.1.2.1| ≤ 1 / 2 ∧ p.1.2.2 = 0} := by
  ext p
  rw [mem_preimage, mem_ofPred_eq, ← midChart_mem_range_bandFun_iff]
  simp only [edgeSet, mem_iUnion]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

/-- The I-shaped claspers have no box, so no output. -/
theorem outputSet_iClasper (κ : ConstituentKind) (hκ : κ = .leaf ∨ κ = .diskLeaf) :
    (iClasper κ hκ).outputSet = ∅ := by
  rw [outputSet, iUnion_eq_empty]
  rintro ⟨c, hc⟩
  rcases hκ with rfl | rfl <;> cases hc

/-- The box `midChart` meets no constituent of an I-shaped clasper. -/
theorem preimage_midChart_kindSet (κ : ConstituentKind) (hκ : κ = .leaf ∨ κ = .diskLeaf)
    (k : ConstituentKind) : midChart ⁻¹' (iClasper κ hκ).kindSet k = ∅ := by
  ext p
  simp only [kindSet, mem_preimage, mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
  exact fun c _ h => midChart_notMem_range_piece hκ c p h

/-- The example: in the box `midChart` about the middle of its edge, the I-shaped leaf clasper
shows the picture of one flat band across the cube, the strip `|y| ≤ ½`, `z = 0`, and nothing
else: no strand of the link, no output, no constituent. -/
theorem shows_leafClasper_midChart :
    leafClasper.Shows ⟨∅, {p | |p.1.2.1| ≤ 1 / 2 ∧ p.1.2.2 = 0}, ∅, fun _ => ∅⟩ midChart := by
  refine ⟨?_, preimage_midChart_edgeSet, ?_, fun k => preimage_midChart_kindSet _ _ k⟩
  · ext p
    simp only [mem_preimage, mem_range, mem_empty_iff_false, iff_false, not_exists]
    exact fun x => isEmptyElim x
  · change midChart ⁻¹' (iClasper .leaf (.inl rfl)).outputSet = ∅
    rw [outputSet_iClasper, preimage_empty]

/-- In that box the leaf clasper does not show the empty picture: the band is seen. -/
theorem not_shows_leafClasper_midChart_empty :
    ¬ leafClasper.Shows ⟨∅, ∅, ∅, fun _ => ∅⟩ midChart := fun h => by
  have h2 : {p : SkeinCube | |p.1.2.1| ≤ 1 / 2 ∧ p.1.2.2 = 0} = ∅ :=
    congrArg MovePicture.edges (shows_unique _ shows_leafClasper_midChart h)
  have h0 : (⟨(0, 0, 0), ⟨by norm_num, by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num, by norm_num⟩⟩ : SkeinCube) ∈
      {p : SkeinCube | |p.1.2.1| ≤ 1 / 2 ∧ p.1.2.2 = 0} :=
    ⟨by simp, rfl⟩
  rw [h2] at h0
  exact h0

/-- A clasper for the empty link shows no picture with a strand of the link in it. -/
theorem not_shows_leafClasper_of_strands_nonempty {A : MovePicture} (hA : A.strands.Nonempty)
    (β : C(SkeinCube, ℂ × ℝ)) : ¬ leafClasper.Shows A β := fun h => by
  obtain ⟨p, hp⟩ := hA
  rw [← h.1] at hp
  obtain ⟨x, -⟩ := hp
  exact isEmptyElim x

/-- The four parts of a picture are kept apart: a set drawn as a strand of the link and the same
set drawn as an edge are two different pictures. -/
theorem movePicture_strands_ne_edges {s : Set SkeinCube} (hs : s.Nonempty) :
    (⟨s, ∅, ∅, fun _ => ∅⟩ : MovePicture) ≠ ⟨∅, s, ∅, fun _ => ∅⟩ := fun h =>
  hs.ne_empty (congrArg MovePicture.strands h)

/-- The parts of a picture that show the constituents are kept apart by kind: a set drawn as a leaf
and the same set drawn as a node are two different pictures. -/
theorem movePicture_leaf_ne_node {s : Set SkeinCube} (hs : s.Nonempty) :
    (⟨∅, ∅, ∅, fun k => if k = .leaf then s else ∅⟩ : MovePicture) ≠
      ⟨∅, ∅, ∅, fun k => if k = .node then s else ∅⟩ := fun h => by
  have h2 := congrFun (congrArg MovePicture.constituents h) .leaf
  simp only [if_true] at h2
  rw [if_neg (by decide)] at h2
  exact hs.ne_empty h2

/-! ### Agreement outside a set -/

/-- The leaf clasper and the disk clasper agree outside a set exactly when the set contains the two
closed unit discs about `∓2` in the plane of height `0`, where they differ. -/
theorem agreeOutside_leafClasper_diskClasper_iff (U : Set (ℂ × ℝ)) :
    leafClasper.AgreeOutside U diskClasper ↔ diskClasper.kindSet .diskLeaf ⊆ U := by
  have hl : leafClasper.kindSet .leaf ⊆ diskClasper.kindSet .diskLeaf := by
    intro q hq
    rw [kindSet_leafClasper_leaf] at hq
    have c0 : BasicClasper.center 0 = -2 := rfl
    have c1 : BasicClasper.center 1 = 2 := rfl
    rw [mem_kindSet_diskClasper_diskLeaf_iff]
    rcases hq with ⟨-, h, hz⟩ | ⟨-, h, hz⟩
    · rw [c0, sub_neg_eq_add] at h
      exact ⟨Or.inl h, hz⟩
    · rw [c1] at h
      exact ⟨Or.inr h, hz⟩
  constructor
  · rintro ⟨-, -, -, -, h⟩
    have h' := h .diskLeaf
    rw [kindSet_leafClasper_of_ne (by decide), empty_sdiff] at h'
    exact sdiff_eq_empty.1 h'.symm
  · intro h
    refine ⟨fun x => isEmptyElim x, fun x => isEmptyElim x, rfl, ?_, fun k => ?_⟩
    · change (iClasper .leaf (.inl rfl)).outputSet \ U =
        (iClasper .diskLeaf (.inr rfl)).outputSet \ U
      rw [outputSet_iClasper, outputSet_iClasper]
    · cases k
      · rw [kindSet_diskClasper_leaf, empty_sdiff, sdiff_eq_empty]
        exact hl.trans h
      · rw [kindSet_leafClasper_of_ne (by decide), empty_sdiff, eq_comm, sdiff_eq_empty]
        exact h
      · rw [kindSet_leafClasper_of_ne (by decide), empty_sdiff, eq_comm, sdiff_eq_empty,
          (kindSet_eq_empty_iff _ _).2 fun _ h => by cases h]
        exact empty_subset _
      · rw [kindSet_leafClasper_of_ne (by decide), empty_sdiff, eq_comm, sdiff_eq_empty,
          (kindSet_eq_empty_iff _ _).2 fun _ h => by cases h]
        exact empty_subset _

/-- Something that fails: the leaf clasper and the disk clasper do not agree outside the empty
set. -/
theorem not_agreeOutside_leafClasper_diskClasper_empty :
    ¬ leafClasper.AgreeOutside ∅ diskClasper := fun h =>
  ((agreeOutside_leafClasper_diskClasper_iff ∅).1 h)
    center_mem_kindSet_diskClasper_notMem_kindSet_leafClasper.1

/-- With links: the leaf clasper taken for the round circle at height `0` and the same clasper
taken for the round circle at height `1` agree outside a set exactly when the set contains both
circles, since the two circles differ at every point: outside the set the links have to coincide,
point by point, in both directions. -/
theorem agreeOutside_leafClasperZero_leafClasperOne_iff (U : Set (ℂ × ℝ)) :
    leafClasperZero.AgreeOutside U leafClasperOne ↔
      range (circLink 0).toFun ⊆ U ∧ range (circLink 1).toFun ⊆ U := by
  constructor
  · rintro ⟨h1, h2, -⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      by_contra hx
      exact circLink_zero_apply_ne_one x (h1 x hx).symm
    · rintro _ ⟨x, rfl⟩
      by_contra hx
      exact circLink_zero_apply_ne_one x (h2 x hx)
  · rintro ⟨h0, h1⟩
    exact ⟨fun x hx => absurd (h0 ⟨x, rfl⟩) hx, fun x hx => absurd (h1 ⟨x, rfl⟩) hx, rfl, rfl,
      fun _ => rfl⟩

/-- Something that fails: the two circles are different links, so the leaf clasper for the one
and for the other do not agree outside the first circle alone (the second link is not kept), while
they agree outside the whole space. -/
theorem not_agreeOutside_leafClasperZero_leafClasperOne_range :
    ¬ leafClasperZero.AgreeOutside (range (circLink 0).toFun) leafClasperOne ∧
      leafClasperZero.AgreeOutside univ leafClasperOne :=
  ⟨fun h => circLink_one_notMem_range_zero
      (((agreeOutside_leafClasperZero_leafClasperOne_iff _).1 h).2 ⟨_, rfl⟩),
    (agreeOutside_leafClasperZero_leafClasperOne_iff _).2 ⟨subset_univ _, subset_univ _⟩⟩

/-! ### The model handlebodies -/

/-- The model handlebody of genus `0` is the solid cylinder over the closed unit disc, a ball: there
is no hole. -/
theorem mem_handlebodyModel_zero_iff (p : ℂ × ℝ) :
    p ∈ handlebodyModel 0 ↔ ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1 := by
  simp [handlebodyModel]

/-- The model handlebody of genus `1` is a solid torus: the solid cylinder of radius `2` without
the open cylinder of radius `¼` about its axis. -/
theorem mem_handlebodyModel_one_iff (p : ℂ × ℝ) :
    p ∈ handlebodyModel 1 ↔ 1 / 4 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 2 ∧ |p.2| ≤ 1 := by
  have h : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
  simp only [handlebodyModel, mem_ofPred_eq, h]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have := h2 0
    simp at this
    exact ⟨by linarith, h1, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2, fun k => ?_, h3⟩
    fin_cases k
    simp
    linarith

/-- The model handlebody of genus `2` contains the origin, between its two holes. -/
theorem zero_mem_handlebodyModel_two : ((0 : ℂ), (0 : ℝ)) ∈ handlebodyModel 2 := by
  refine ⟨by norm_num, fun k => ?_, by simp⟩
  fin_cases k
  · norm_num
  · norm_num

/-- The two holes of the model handlebody of genus `2` are about the points `-1` and `1`, which
are not in it. -/
theorem one_notMem_handlebodyModel_two :
    ((1 : ℂ), (0 : ℝ)) ∉ handlebodyModel 2 ∧ ((-1 : ℂ), (0 : ℝ)) ∉ handlebodyModel 2 := by
  constructor
  · intro h
    have := h.2.1 1
    norm_num at this
  · intro h
    have := h.2.1 0
    norm_num at this

/-- The model handlebody of genus `g` lies in the solid cylinder of radius `g + 1` and height `2`,
and it misses the centre `2k + 1 - g` of each of its `g` holes at every height. -/
theorem centre_notMem_handlebodyModel (g : ℕ) (k : Fin g) (h : ℝ) :
    (((2 * k + 1 - g : ℝ) : ℂ), h) ∉ handlebodyModel g := fun hp => by
  have := hp.2.1 k
  simp only [sub_self, norm_zero] at this
  norm_num at this

/-- The model handlebody of genus `g` is the standard handlebody of the three-manifolds of the
library, up to a homeomorphism which carries the boundary to the boundary. -/
theorem exists_homeomorph_handlebody (g : ℕ) :
    ∃ e : Manifold3.handlebody g ≃ₜ handlebodyModel g, ∀ x : Manifold3.handlebody g,
      (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g) ↔
        (e x : ℂ × ℝ) ∈ frontier (handlebodyModel g) :=
  SharedLemmasB.HandlebodyModel.exists_homeomorph g

/-- The middle section of the model handlebody of genus `g` is a connected surface of genus `0` with
`g + 1` boundary circles. -/
theorem isOfType_section_handlebodyModel (g : ℕ) :
    Surface.IsOfType {z : ℂ | (z, (0 : ℝ)) ∈ handlebodyModel g} 0 (g + 1) 0 := by
  have h : {z : ℂ | (z, (0 : ℝ)) ∈ handlebodyModel g} =
      {z | ‖z‖ ≤ g + 1 ∧ ∀ k : Fin g, 1 / 4 ≤ ‖z - ((2 * k + 1 - g : ℝ) : ℂ)‖} := by
    ext z
    simp [handlebodyModel]
  rw [h]
  exact SharedLemmasB.HandlebodyModel.isOfType_disc g

/-! ### Regular neighbourhoods and unions of handlebodies -/

section RegularNbhd

open Metric

/-- The example: a closed ball of positive radius is a regular neighbourhood of its centre. -/
theorem isRegularNbhd_closedBall {r : ℝ} (hr : 0 < r) :
    IsRegularNbhd (closedBall (0 : ℂ × ℝ) r) {0} := by
  have hf : frontier (closedBall (0 : ℂ × ℝ) r) = sphere 0 r := frontier_closedBall _ hr.ne'
  have hn (x : frontier (closedBall (0 : ℂ × ℝ) r)) : ‖(x : ℂ × ℝ)‖ = r :=
    mem_sphere_zero_iff_norm.1 (hf ▸ x.2)
  have hs (x : frontier (closedBall (0 : ℂ × ℝ) r)) (t : Ico (0 : ℝ) 1) :
      ‖(1 - (t : ℝ)) • (x : ℂ × ℝ)‖ = (1 - t) * r := by
    rw [norm_smul, hn, Real.norm_of_nonneg (by linarith [t.2.2])]
  have h0 (y : ↥(closedBall (0 : ℂ × ℝ) r \ {0})) : 0 < ‖(y : ℂ × ℝ)‖ := norm_pos_iff.2 y.2.2
  have hy (y : ↥(closedBall (0 : ℂ × ℝ) r \ {0})) : ‖(r / ‖(y : ℂ × ℝ)‖) • (y : ℂ × ℝ)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hr (h0 y)).le, div_mul_cancel₀ _ (h0 y).ne']
  refine ⟨isCompact_closedBall _ _, singleton_subset_iff.2
    (ball_subset_interior_closedBall (mem_ball_self hr)),
    { toFun p := ⟨(1 - (p.2 : ℝ)) • (p.1 : ℂ × ℝ), mem_closedBall_zero_iff.2 ?_, ?_⟩
      invFun y := (⟨(r / ‖(y : ℂ × ℝ)‖) • (y : ℂ × ℝ), ?_⟩, ⟨1 - ‖(y : ℂ × ℝ)‖ / r, ?_, ?_⟩)
      left_inv p := ?_
      right_inv y := ?_
      continuous_toFun := by fun_prop
      continuous_invFun := ?_ }, fun x => ⟨?_, 0, rfl, ?_⟩⟩
  · have h := p.2.2
    rw [hs]
    nlinarith [h.1]
  · intro h
    have h1 := hs p.1 p.2
    rw [mem_singleton_iff.1 h, norm_zero] at h1
    exact (mul_pos (by linarith [p.2.2.2]) hr).ne h1
  · rw [hf, mem_sphere_zero_iff_norm]
    exact hy y
  · rw [sub_nonneg, div_le_one hr]
    exact mem_closedBall_zero_iff.1 y.2.1
  · linarith [div_pos (h0 y) hr]
  · have h : 1 - (p.2 : ℝ) ≠ 0 := by linarith [p.2.2.2]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (r / ‖(1 - (p.2 : ℝ)) • (p.1 : ℂ × ℝ)‖) • (1 - (p.2 : ℝ)) • (p.1 : ℂ × ℝ) = p.1
      rw [hs, smul_smul, show r / ((1 - p.2) * r) * (1 - p.2) = 1 by field_simp, one_smul]
    · change 1 - ‖(1 - (p.2 : ℝ)) • (p.1 : ℂ × ℝ)‖ / r = p.2
      rw [hs, mul_div_cancel_right₀ _ hr.ne', sub_sub_cancel]
  · refine Subtype.ext ?_
    change (1 - (1 - ‖(y : ℂ × ℝ)‖ / r)) • (r / ‖(y : ℂ × ℝ)‖) • (y : ℂ × ℝ) = y
    have := (h0 y).ne'
    rw [sub_sub_cancel, smul_smul, show ‖(y : ℂ × ℝ)‖ / r * (r / ‖(y : ℂ × ℝ)‖) = 1 by field_simp,
      one_smul]
  · exact ((((continuous_const.div (by fun_prop) fun y => (h0 y).ne').smul
      continuous_subtype_val).subtype_mk _).prodMk (Continuous.subtype_mk (by fun_prop) _))
  · simp
  · have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (Filter.tendsto_comap.comp Filter.tendsto_snd)).smul
      ((continuous_subtype_val.tendsto x).comp
        (Filter.tendsto_fst (g := Filter.comap ((↑) : Ico (0 : ℝ) 1 → ℝ) (nhds 1))))
    rwa [sub_self, zero_smul] at h

/-- Something that fails: a closed ball is not a regular neighbourhood of the concentric sphere of
half the radius: the part inside that sphere cannot be reached from the frontier. -/
theorem not_isRegularNbhd_closedBall_sphere :
    ¬ IsRegularNbhd (closedBall (0 : ℂ × ℝ) 2) (sphere 0 1) := by
  rintro ⟨-, -, h, h0⟩
  obtain ⟨⟨x, t⟩, ht⟩ := h.surjective ⟨0, mem_closedBall_self zero_le_two, by simp⟩
  have hx : ‖(x : ℂ × ℝ)‖ = 2 := mem_sphere_zero_iff_norm.1 (frontier_closedBall_subset_sphere x.2)
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge (c := (1 : ℝ))
    (f := fun s : unitInterval => ‖(h (x, ⟨s * t, mul_nonneg s.2.1 t.2.1,
      (mul_le_of_le_one_left t.2.1 s.2.2).trans_lt t.2.2⟩) : ℂ × ℝ)‖) (by fun_prop)
    ⟨1, by simp [ht]⟩ ⟨0, by
      simp [show (h (x, 0) : ℂ × ℝ) = x from (h0 x).1, hx]⟩
  exact (h _).2.2 (mem_sphere_zero_iff_norm.2 hs)

/-- Something that fails: in the closed topologist's sine curve the part up to the abscissa `1` is
not a regular neighbourhood of the vertical segment, although outside the segment it is a collar of
its frontier: the collar line oscillates and has no end. -/
theorem not_isRegularNbhd_sineCurve :
    ¬ IsRegularNbhd
      {p : {p : ℝ × ℝ | 0 ≤ p.1 ∧ |p.2| ≤ 1 ∧ (0 < p.1 → p.2 = Real.sin p.1⁻¹)} | p.1.1 ≤ 1}
      {p | p.1.1 = 0} := by
  rintro ⟨-, -, h, h0⟩
  let x := (h.symm ⟨⟨(1, Real.sin 1⁻¹), zero_le_one, Real.abs_sin_le_one _, fun _ => rfl⟩,
    le_refl (1 : ℝ), one_ne_zero⟩).1
  obtain ⟨-, y, hy, hlim⟩ := h0 x
  have hl := hlim.comp (tendsto_const_nhds.prodMk Filter.tendsto_id)
  have h1 := ((continuous_fst.comp continuous_subtype_val).tendsto y).comp hl
  have h2 := ((continuous_snd.comp continuous_subtype_val).tendsto y).comp hl
  have hpos (s : Ico (0 : ℝ) 1) : 0 < (h (x, s)).1.1.1 :=
    lt_of_le_of_ne (h (x, s)).1.2.1 (Ne.symm (h (x, s)).2.2)
  have hF (P : Ico (0 : ℝ) 1 → Prop)
      (hP : ∀ᶠ s in Filter.comap ((↑) : Ico (0 : ℝ) 1 → ℝ) (nhds 1), P s) :
      ∃ s₀, ∀ s, s₀ ≤ s → P s := by
    obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_comap.1 hP)
    refine ⟨⟨max 0 (1 - ε / 2), le_max_left _ _, max_lt one_pos (by linarith)⟩,
      fun s hs => H ?_ s rfl⟩
    have := (le_max_right _ _).trans (Subtype.coe_le_coe.2 hs)
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [s.2.2])]
    linarith
  have key (e : ℝ) (he : ∀ K : ℝ, ∃ c, K ≤ c ∧ Real.sin c = e) : y.1.2 = e := by
    refine isClosed_singleton.mem_of_frequently_of_tendsto (s := {e}) (fun H => ?_) h2
    obtain ⟨s₀, hs₀⟩ := hF _ H
    obtain ⟨c, hc, rfl⟩ := he (h (x, s₀)).1.1.1⁻¹
    have hc0 : 0 < c := (inv_pos.2 (hpos s₀)).trans_le hc
    obtain ⟨s₁, hs₁⟩ := hF _ (h1.eventually_lt_const (u := c⁻¹) (lt_of_eq_of_lt hy (inv_pos.2 hc0)))
    have hd : (0 : ℝ) ≤ max (s₀ : ℝ) s₁ - s₀ := sub_nonneg.2 (le_max_left _ _)
    have hm (u : unitInterval) : (s₀ : ℝ) + u * (max (s₀ : ℝ) s₁ - s₀) ∈ Ico (0 : ℝ) 1 := by
      refine ⟨add_nonneg s₀.2.1 (mul_nonneg u.2.1 hd), ?_⟩
      linarith [mul_le_of_le_one_left hd u.2.2, max_lt s₀.2.2 s₁.2.2]
    obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge (c := c⁻¹)
      (f := fun u : unitInterval => (h (x, ⟨_, hm u⟩)).1.1.1) (by fun_prop)
      ⟨1, (hs₁ _ (by simp [← Subtype.coe_le_coe])).le⟩
      ⟨0, by simpa using inv_le_of_inv_le₀ (hpos s₀) hc⟩
    refine hs₀ ⟨_, hm u⟩ (le_add_of_nonneg_right (mul_nonneg u.2.1 hd)) ?_
    change (h (x, ⟨_, hm u⟩)).1.1.2 = _
    have hu' : (h (x, ⟨_, hm u⟩)).1.1.1 = c⁻¹ := hu
    rw [(h (x, ⟨_, hm u⟩)).1.2.2.2 (hpos _), hu', inv_inv]
  have e1 := key 1 fun K => by
    obtain ⟨n, hn⟩ := exists_nat_ge K
    refine ⟨Real.pi / 2 + n * (2 * Real.pi), ?_, by
      rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]⟩
    nlinarith [Real.two_le_pi, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have e2 := key (-1) fun K => by
    obtain ⟨n, hn⟩ := exists_nat_ge K
    refine ⟨Real.pi / 2 + n * (2 * Real.pi) + Real.pi, ?_, by
      rw [Real.sin_add_pi, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]⟩
    nlinarith [Real.two_le_pi, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  linarith

end RegularNbhd

section Handlebodies

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The standard handlebody of genus `g` is a union of one handlebody in `ℂ × ℝ`. -/
theorem exists_carrier_eq_handlebodyModel (g : ℕ) :
    ∃ V : HandlebodyUnion 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ), V.carrier = handlebodyModel g := by
  refine ⟨⟨Unit, fun _ => g, fun _ => ⟨Subtype.val, continuous_subtype_val⟩, ?_, fun _ _ => ?_⟩, ?_⟩
  · rintro ⟨⟨⟩, p⟩ ⟨⟨⟩, q⟩ h
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext h))
  · rw [ModelWithCorners.interior_eq_univ]
    trivial
  · ext x
    exact mem_iUnion.trans ⟨fun ⟨_, p, hp⟩ => hp ▸ p.2, fun hx => ⟨(), ⟨x, hx⟩, rfl⟩⟩

/-- A union of handlebodies is compact and lies in the interior of the manifold. -/
theorem isCompact_carrier (V : HandlebodyUnion 𝓜 M) :
    IsCompact V.carrier ∧ V.carrier ⊆ 𝓜.interior M := by
  have := V.fintype
  refine ⟨isCompact_iUnion fun i => ?_,
    iUnion_subset fun i => range_subset_iff.2 (V.mem_interior i)⟩
  have := isCompact_iff_compactSpace.1 (Manifold3.isCompact_handlebody (V.genus i))
  obtain ⟨e, -⟩ := exists_homeomorph_handlebody (V.genus i)
  have := e.compactSpace
  exact isCompact_range (V.toFun i).continuous

end Handlebodies

/-! ### Simple disk-leaves -/

section SimpleDiskLeaf

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold 𝓜 ∞ M] {P : LinkPattern 𝓜 M} {γ : P.Link} (G : Clasper γ)

/-- A constituent that the link meets in exactly one point is a simple disk-leaf: its kind need
not be asked, since the link meets no leaf, node or box of a clasper. -/
theorem isSimpleDiskLeaf_iff_exists_inter_eq (c : G.Constituent) :
    G.IsSimpleDiskLeaf c ↔ ∃ p, range (G.piece c) ∩ range γ.toFun = {p} := by
  refine ⟨fun h => h.2, fun ⟨p, hp⟩ => ⟨?_, p, hp⟩⟩
  by_contra hk
  have hmem : p ∈ range (G.piece c) ∩ range γ.toFun := hp ▸ mem_singleton p
  obtain ⟨⟨z, hz⟩, x, hx⟩ := hmem
  exact G.disjoint_link.1 c z x hk (hz.trans hx.symm)

/-- Counting: a constituent is a simple disk-leaf exactly when the set of its points on the link
has one element. -/
theorem isSimpleDiskLeaf_iff_ncard (c : G.Constituent) :
    G.IsSimpleDiskLeaf c ↔ (range (G.piece c) ∩ range γ.toFun).ncard = 1 := by
  rw [isSimpleDiskLeaf_iff_exists_inter_eq, ncard_eq_one]

variable {G}

/-- The link crosses a simple disk-leaf once: two points of the model disc that are carried onto
the link are equal. -/
theorem IsSimpleDiskLeaf.eq_of_piece_eq {c : G.Constituent} (h : G.IsSimpleDiskLeaf c)
    {z z' : (G.kind c).model} {x x' : P.Source} (hz : G.piece c z = γ.toFun x)
    (hz' : G.piece c z' = γ.toFun x') : z = z' := by
  obtain ⟨-, p, hp⟩ := h
  have h1 : G.piece c z ∈ range (G.piece c) ∩ range γ.toFun := ⟨⟨z, rfl⟩, x, hz.symm⟩
  have h2 : G.piece c z' ∈ range (G.piece c) ∩ range γ.toFun := ⟨⟨z', rfl⟩, x', hz'.symm⟩
  rw [hp, mem_singleton_iff] at h1 h2
  have hs : (⟨c, z⟩ : Σ c, (G.kind c).model) = ⟨c, z'⟩ := G.piece_injective (h1.trans h2.symm)
  exact eq_of_heq (Sigma.mk.inj hs).2

/-- The crossing point of a simple disk-leaf lies in the open disc, off the boundary circle. -/
theorem IsSimpleDiskLeaf.norm_lt_one {c : G.Constituent} (h : G.IsSimpleDiskLeaf c)
    {z : (G.kind c).model} {x : P.Source} (hz : G.piece c z = γ.toFun x) : ‖(z : ℂ)‖ < 1 :=
  ((G.diskLeaf_meets c h.1).2 z x hz).1

/-- A trivial disk-leaf, one that the link does not meet, is not simple. -/
theorem not_isSimpleDiskLeaf_of_isTrivialDiskLeaf {c : G.Constituent}
    (h : G.IsTrivialDiskLeaf c) : ¬ G.IsSimpleDiskLeaf c := by
  rintro ⟨-, p, hp⟩
  have hmem : p ∈ range (G.piece c) ∩ range γ.toFun := hp ▸ mem_singleton p
  exact disjoint_left.1 h.2 hmem.1 hmem.2

/-- A disk-leaf that the link crosses in two different points is not simple. -/
theorem not_isSimpleDiskLeaf_of_ne {c : G.Constituent} {p q : M}
    (hp : p ∈ range (G.piece c) ∩ range γ.toFun) (hq : q ∈ range (G.piece c) ∩ range γ.toFun)
    (hne : p ≠ q) : ¬ G.IsSimpleDiskLeaf c := by
  rintro ⟨-, r, hr⟩
  rw [hr, mem_singleton_iff] at hp hq
  exact hne (hp.trans hq.symm)

variable (G)

/-- Link with the simple disk-leaves of the claspers given as subsets of the manifold
(`Clasper.BoxedClasper.IsSimpleDiskLeaf`): a constituent whose image is, as a set, a disk-leaf of
such a clasper for the image of the link is a simple disk-leaf exactly when that disk-leaf is
simple. -/
theorem isSimpleDiskLeaf_iff_boxedClasper {o : Manifold.Orientation 𝓜 M}
    (B : BoxedClasper o (range γ.toFun)) (d : Fin B.numDiskLeaves) (c : G.Constituent)
    (h : B.diskLeaf d = range (G.piece c)) :
    G.IsSimpleDiskLeaf c ↔ B.IsSimpleDiskLeaf d := by
  rw [isSimpleDiskLeaf_iff_exists_inter_eq, ← h]
  exact Iff.rfl

end SimpleDiskLeaf

/-- The disk-leaf of the clasper of `PlaneDiskLeafClasper`, the unit disc about `-2` at height
`0`, is simple for the link of two circles: the first circle crosses it once. -/
theorem isSimpleDiskLeaf_planeDiskLeafClasper :
    PlaneDiskLeafClasper.clasper.IsSimpleDiskLeaf (0 : Fin 2) :=
  PlaneDiskLeafClasper.isSimpleDiskLeaf

/-- The crossing point of that disk-leaf with the link is its centre `(-2, 0)`. -/
theorem range_piece_inter_range_twoLink :
    range (PlaneDiskLeafClasper.clasper.piece (0 : Fin 2)) ∩
      range PlaneDiskLeafClasper.twoLink.toFun = {((-2 : ℂ), (0 : ℝ))} := by
  obtain ⟨-, p, hp⟩ := PlaneDiskLeafClasper.isSimpleDiskLeaf
  have hmem : ((-2 : ℂ), (0 : ℝ)) ∈ range (PlaneDiskLeafClasper.clasper.piece (0 : Fin 2)) ∩
      range PlaneDiskLeafClasper.twoLink.toFun := by
    refine ⟨⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, ?_⟩, Sum.inl ⟨false, 1⟩, ?_⟩
    · change (BasicClasper.center 0 + 0, (0 : ℝ)) = _
      rw [add_zero]
      rfl
    · change PlaneDiskLeafClasper.circ (false, 1) = _
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
        simp [PlaneDiskLeafClasper.circ, PlaneDiskLeafClasper.shiftRe]
      norm_num
  rw [hp] at hmem ⊢
  rw [mem_singleton_iff.1 hmem]

/-- The other constituent of that clasper, the annulus about `2`, is a leaf and not a simple
disk-leaf: the link does not meet it. -/
theorem not_isSimpleDiskLeaf_planeDiskLeafClasper_leaf :
    ¬ PlaneDiskLeafClasper.clasper.IsSimpleDiskLeaf (1 : Fin 2) := by
  intro h
  obtain ⟨p, hp⟩ := (isSimpleDiskLeaf_iff_exists_inter_eq PlaneDiskLeafClasper.clasper _).1 h
  have hmem : p ∈ range (PlaneDiskLeafClasper.clasper.piece (1 : Fin 2)) ∩
      range PlaneDiskLeafClasper.twoLink.toFun := hp ▸ mem_singleton p
  obtain ⟨⟨z, hz⟩, x, hx⟩ := hmem
  exact PlaneDiskLeafClasper.clasper.disjoint_link.1 (1 : Fin 2) z x (by decide)
    (hz.trans hx.symm)

/-- For the empty link the two disk-leaves of the I-shaped disk clasper are trivial. -/
theorem isTrivialDiskLeaf_diskClasper (c : Fin 2) : diskClasper.IsTrivialDiskLeaf c := by
  refine ⟨rfl, disjoint_left.2 ?_⟩
  rintro _ - ⟨x, -⟩
  exact isEmptyElim x

/-- For the empty link no disk-leaf of the I-shaped disk clasper is simple. -/
theorem not_isSimpleDiskLeaf_diskClasper (c : Fin 2) : ¬ diskClasper.IsSimpleDiskLeaf c :=
  not_isSimpleDiskLeaf_of_isTrivialDiskLeaf (isTrivialDiskLeaf_diskClasper c)

/-- The two leaves of the I-shaped leaf clasper are not simple disk-leaves: a simple disk-leaf is
a disk-leaf. -/
theorem not_isSimpleDiskLeaf_leafClasper (c : Fin 2) : ¬ leafClasper.IsSimpleDiskLeaf c :=
  fun h => by cases h.1

/-! ### Outputs of boxes -/

section Outputs

open TetrahedralClasper
open scoped unitInterval

/-- The example of the source: in the tetrahedral clasper with four boxes the outputs are the
lower and the upper end of the band `01` and the upper ends of the bands `02` and `03`. -/
theorem outputSet_tetrahedralBox :
    (clasper .box rfl).outputSet =
      {q | ∃ t : I, q = ((4 : ℂ) * arc (angle 0 t), 0) ∨ q = (arc (angle 0 t), 1) ∨
        q = (arc (angle 1 t), 2) ∨ q = ((4 : ℂ) * arc (angle 2 t), 3)} := by
  ext q
  simp only [outputSet, mem_iUnion, mem_range, mem_ofPred_eq]
  have key : ∀ (k : Fin 4) (t : I), TetrahedralClasper.bandFun (outEnd k).1 (if (outEnd k).2 then 1 else 0, t) =
      (((rad k : ℝ) : ℂ) * arc (angle (outEnd k).1 t), ((k : ℕ) : ℝ)) := by
    intro k t
    fin_cases k <;> simp [TetrahedralClasper.bandFun, outEnd, rho, rad, ht, lo, hi]
  constructor
  · rintro ⟨⟨(k : Fin 4), hk⟩, t, rfl⟩
    refine ⟨t, ?_⟩
    change TetrahedralClasper.bandFun (outEnd k).1 _ = _ ∨ TetrahedralClasper.bandFun (outEnd k).1 _ = _ ∨ TetrahedralClasper.bandFun (outEnd k).1 _ = _ ∨
      TetrahedralClasper.bandFun (outEnd k).1 _ = _
    erw [key k t]
    fin_cases k <;> simp [outEnd, rad]
  · rintro ⟨t, h | h | h | h⟩ <;> subst h
    · exact ⟨⟨(0 : Fin 4), rfl⟩, t, (key 0 t).trans (by simp [outEnd, rad])⟩
    · exact ⟨⟨(1 : Fin 4), rfl⟩, t, (key 1 t).trans (by simp [outEnd, rad])⟩
    · exact ⟨⟨(2 : Fin 4), rfl⟩, t, (key 2 t).trans (by simp [outEnd, rad])⟩
    · exact ⟨⟨(3 : Fin 4), rfl⟩, t, (key 3 t).trans (by simp [outEnd, rad])⟩

/-- In the tetrahedral clasper with four boxes the boxes are the four discs: the whole surface
outside the bands lies in the kind box, and there is no node although a node too has three ends. -/
theorem kindSet_tetrahedralBox :
    (clasper .box rfl).kindSet .box = ⋃ k, range ((clasper .box rfl).piece k) ∧
      (clasper .box rfl).kindSet .node = ∅ ∧ (clasper .node rfl).kindSet .box = ∅ :=
  ⟨by simp only [kindSet]; ext q; simp only [mem_iUnion, mem_range]; exact ⟨fun ⟨c, _, h⟩ => ⟨c, h⟩, fun ⟨c, h⟩ => ⟨c, rfl, h⟩⟩,
    (kindSet_eq_empty_iff _ _).2 (fun _ h => ConstituentKind.noConfusion h),
    (kindSet_eq_empty_iff _ _).2 (fun _ h => ConstituentKind.noConfusion h)⟩

/-- Something that fails: the lower end of the band `02` lies on the box of the level `0` and on
the band, and is not an output, as that band has its output at the upper end. -/
theorem inputEnd_notMem_outputSet_tetrahedralBox :
    ((4 : ℂ) * arc (angle 1 (0 : I)), (0 : ℝ)) ∈
      ((clasper .box rfl).kindSet .box ∩ (clasper .box rfl).edgeSet) \
        (clasper .box rfl).outputSet := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact mem_iUnion₂.2 ⟨(0 : Fin 4), rfl, ⟨arc (angle 1 (0 : I)), arc_mem_model .box _⟩,
      show (((rad 0 : ℝ) : ℂ) * _, ((0 : ℕ) : ℝ)) = _ by simp [rad]⟩
  · exact mem_iUnion.2 ⟨(1 : Fin 6), (0, 0), show TetrahedralClasper.bandFun 1 (0, 0) = _ by simp [TetrahedralClasper.bandFun, rho, rad, ht, lo, hi]⟩
  · rw [outputSet_tetrahedralBox]
    rintro ⟨t, h | h | h | h⟩ <;> obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
    · have h3 : arc (angle 1 (0 : I)) = arc (angle 0 t) := mul_left_cancel₀ (by norm_num) h1
      have h4 := congrArg Complex.arg h3
      rw [arg_arc (angle_mem _ _), arg_arc (angle_mem _ _)] at h4
      exact absurd (angle_inj h4).1 (by decide)
    all_goals norm_num at h2

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold 𝓜 ∞ M] {P : LinkPattern 𝓜 M} {γ : P.Link}

/-- The outputs are ends of edges on boxes. -/
theorem outputSet_subset (G : Clasper γ) : G.outputSet ⊆ G.kindSet .box ∩ G.edgeSet := by
  intro q hq
  obtain ⟨c, t, rfl⟩ := mem_iUnion.1 hq
  refine ⟨?_, mem_iUnion.2 ⟨_, mem_range_self _⟩⟩
  obtain ⟨z, -, hz⟩ := G.end_mem (G.output c).1 (G.output c).2 t
  refine mem_iUnion₂.2 ⟨G.target (G.output c), ?_, z, hz⟩
  rw [G.target_output c]
  exact c.2

end Outputs

section FigureNotation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold 𝓜 ∞ M] {P : LinkPattern 𝓜 M} [FiniteDimensional ℝ E] [SecondCountableTopology M]
  [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation 𝓜 M)

/-- The clasper without constituents is tame. -/
theorem isTame_emptyClasper (γ : P.Link) : (emptyClasper γ).IsTame o :=
  let ⟨V, T, hV⟩ := exists_emptyClasper_tameIn o γ
  ⟨V, hV, ⟨T⟩⟩

/-- A tame clasper and itself are related by the notation of figures, whatever the figure. -/
theorem figureEquiv_self {γ : P.Link} (G : Clasper γ) (hG : G.IsTame o) (U : Set M) :
    G.FigureEquiv o U G := by
  obtain ⟨V, hV, ⟨T⟩⟩ := hG
  exact ⟨agreeOutside_self G U, V, V, T, T, hV, hV, ContinuousMap.id M,
    ContinuousMap.HomotopicWith.refl _ ⟨⟨Homeomorph.refl M, rfl⟩, fun _ _ => rfl⟩,
    ContinuousMap.id_comp _⟩

/-- The surgeries on two claspers without constituents are equivalent exactly when the links are
ambient isotopic. -/
theorem surgeryEquiv_emptyClasper_iff (γ γ' : P.Link) :
    (emptyClasper γ).SurgeryEquiv o (emptyClasper γ') ↔ γ.AmbientIsotopic γ' := by
  constructor
  · rintro ⟨V, V', T, T', hV, hV', φ, hφ, he⟩
    rw [emptyClasper_result_eq o T hV, emptyClasper_result_eq o T' hV'] at he
    exact ⟨φ, hφ, he⟩
  · rintro ⟨φ, hφ, he⟩
    obtain ⟨V, T, hV⟩ := exists_emptyClasper_tameIn o γ
    obtain ⟨V', T', hV'⟩ := exists_emptyClasper_tameIn o γ'
    refine ⟨V, V', T, T', hV, hV', φ, hφ, ?_⟩
    rw [emptyClasper_result_eq o T hV, emptyClasper_result_eq o T' hV']
    exact he

/-- There is a tame surgery on the clasper without constituents in a regular neighbourhood of
its surface, and in every such neighbourhood the result of the surgery is the link itself. -/
theorem tameIn_emptyClasper (γ : P.Link) :
    (∃ V : HandlebodyUnion 𝓜 M, Nonempty ((emptyClasper γ).TameIn o V) ∧ V.carrier = ∅) ∧
      ∀ (V : HandlebodyUnion 𝓜 M) (T : (emptyClasper γ).TameIn o V),
        IsRegularNbhd V.carrier (emptyClasper γ).surface → T.result = γ.toFun := by
  obtain ⟨V, T, hV⟩ := exists_emptyClasper_tameIn o γ
  refine ⟨⟨V, ⟨T⟩, ?_⟩, fun V T hV => emptyClasper_result_eq o T hV⟩
  rw [emptyClasper_surface] at hV
  exact eq_empty_of_isRegularNbhd_empty hV

omit [FiniteDimensional ℝ E] [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] in
/-- A union of handlebodies is empty exactly when it has no handlebody: every handlebody is
nonempty. -/
theorem carrier_eq_empty_iff (V : HandlebodyUnion 𝓜 M) : V.carrier = ∅ ↔ IsEmpty V.ι := by
  constructor
  · intro h
    refine ⟨fun i => ?_⟩
    have hmem : V.toFun i ⟨((((V.genus i : ℝ) + 1 : ℝ) : ℂ), 0), ?_, ?_, by simp⟩ ∈ V.carrier :=
      mem_iUnion.2 ⟨i, mem_range_self _⟩
    · rw [h] at hmem
      exact hmem
    · exact (Complex.norm_of_nonneg (by positivity)).le
    · intro k
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hk : (k : ℝ) + 1 ≤ V.genus i := by exact_mod_cast k.2
      rw [abs_of_nonneg (by push_cast; linarith)]
      push_cast
      linarith
  · intro h
    simp [HandlebodyUnion.carrier]

omit [FiniteDimensional ℝ E] [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] in
/-- A regular neighbourhood contains the set in its interior, and a compact set which does not is
none: the segment `[0, 1]` is no regular neighbourhood of the point `0`. -/
theorem not_isRegularNbhd_Icc : ¬ IsRegularNbhd (Icc (0 : ℝ) 1) {0} := fun h => by
  have h' := h.2.1 rfl
  rw [interior_Icc] at h'
  exact lt_irrefl _ h'.1

/-- With no move, no two claspers are related by moves. -/
theorem not_relatedByMoves_empty {γ γ' : P.Link} (G : Clasper γ) (G' : Clasper γ') :
    ¬ G.RelatedByMoves o (fun _ => ∅) G' := by
  rintro ⟨k, A, hA, -⟩
  exact hA

omit [FiniteDimensional ℝ E] [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] in
/-- Two claspers without constituents agree outside `U` exactly when their links do. -/
theorem agreeOutside_emptyClasper_iff (γ γ' : P.Link) (U : Set M) :
    (emptyClasper γ).AgreeOutside U (emptyClasper γ') ↔
      (∀ x, γ.toFun x ∉ U → γ'.toFun x = γ.toFun x) ∧
        ∀ x, γ'.toFun x ∉ U → γ.toFun x = γ'.toFun x := by
  simp [AgreeOutside, edgeSet, outputSet, kindSet, emptyClasper]

/-- In the figure which shows the whole manifold, `∼` between claspers without constituents is
ambient isotopy of the links. -/
theorem figureEquiv_emptyClasper_univ_iff (γ γ' : P.Link) :
    (emptyClasper γ).FigureEquiv o univ (emptyClasper γ') ↔ γ.AmbientIsotopic γ' := by
  simp [FigureEquiv, agreeOutside_emptyClasper_iff, surgeryEquiv_emptyClasper_iff]

/-- In the figure which shows nothing, `∼` between claspers without constituents is equality of
the links: the parts which are not drawn coincide. -/
theorem figureEquiv_emptyClasper_empty_iff (γ γ' : P.Link) :
    (emptyClasper γ).FigureEquiv o ∅ (emptyClasper γ') ↔ γ.toFun = γ'.toFun := by
  constructor
  · rintro ⟨h, -⟩
    exact ContinuousMap.ext fun x => (h.1 x (notMem_empty _)).symm
  · intro h
    refine ⟨(agreeOutside_emptyClasper_iff γ γ' ∅).2
      ⟨fun x _ => by rw [h], fun x _ => by rw [h]⟩, (surgeryEquiv_emptyClasper_iff o γ γ').2 ?_⟩
    exact ⟨ContinuousMap.id M,
      ContinuousMap.HomotopicWith.refl _ ⟨⟨Homeomorph.refl M, rfl⟩, fun _ _ => rfl⟩, h⟩

end FigureNotation

/-- Agreement outside the figure is not enough: in the figure which shows all of `ℂ × ℝ`, the
split circles and the Hopf link without claspers are not related by `∼`. -/
theorem not_figureEquiv_twoLink_hopfLink [Fact (Module.finrank ℝ (ℂ × ℝ) = 3)]
    (o : ManifoldOrientation 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)) :
    (emptyClasper PlaneDiskLeafClasper.twoLink).AgreeOutside univ
        (emptyClasper TwoCircleHopf.hopfLink) ∧
      ¬ (emptyClasper PlaneDiskLeafClasper.twoLink).FigureEquiv o univ
        (emptyClasper TwoCircleHopf.hopfLink) :=
  ⟨(agreeOutside_emptyClasper_iff _ _ _).2
      ⟨fun _ h => absurd (mem_univ _) h, fun _ h => absurd (mem_univ _) h⟩,
    fun h => TwoCircleHopf.hopfLink_isotopyClass_ne
      (Quot.sound ((figureEquiv_emptyClasper_univ_iff o _ _).1 h)).symm⟩

attribute [local instance] PlaneClasper.fact_finrank

/-- Ambient isotopy is not enough: in the figure which shows nothing, the circle at height `0` and
the circle at height `1` are not related by `∼`, although they are ambient isotopic. -/
theorem not_figureEquiv_circLink_zero_one :
    ¬ (emptyClasper (circLink 0)).FigureEquiv PlaneClasper.orientation ∅ (emptyClasper (circLink 1)) := fun h =>
  circLink_zero_apply_ne_one (Sum.inl ⟨(), 1⟩)
    (DFunLike.congr_fun ((figureEquiv_emptyClasper_empty_iff PlaneClasper.orientation _ _).1 h) _)

end Clasper.MoveSanity

end
