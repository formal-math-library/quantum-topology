import Canon.Topology.Knot.Clasper.Subtree
import Canon.Topology.Knot.Clasper.BandKit
import Mathlib.Analysis.Convex.Contractible

noncomputable section

open Set
open scoped Manifold ContDiff

local instance clasperSubtreeSanity_fact_finrank : Fact (Module.finrank ℝ (ℂ × ℝ) = 3) :=
  ⟨by rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]⟩

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace Clasper

variable [IsManifold 𝓜 ∞ M] {P : LinkPattern 𝓜 M} {γ : P.Link}

namespace SubtreeSanity

/-- The empty clasper (no constituents, no edges) for `γ`. -/
def empty (γ : P.Link) : Clasper γ where
  Constituent := Empty
  kind c := c.elim
  Edge := Empty
  target x := x.1.elim
  piece c := c.elim
  piece_tame c := c.elim
  band e := e.elim
  piece_injective x := x.1.elim
  band_injective x := x.1.elim
  end_mem e := e.elim
  band_meets e := e.elim
  mem_interior := ⟨fun c => c.elim, fun e => e.elim⟩
  disjoint_link := ⟨fun c => c.elim, fun e => e.elim⟩
  diskLeaf_meets c := c.elim
  card_ends c := c.elim
  output c := c.1.elim
  target_output c := c.1.elim

instance isEmpty_empty_edge : IsEmpty (empty γ).Edge := inferInstanceAs (IsEmpty Empty)

theorem one_le_ends (k : ConstituentKind) : 1 ≤ k.ends := by
  cases k <;> simp [ConstituentKind.ends]

/-- Every constituent carries an edge end. -/
theorem exists_target_eq (G : Clasper γ) (c : G.Constituent) : ∃ x, G.target x = c := by
  by_contra hne
  push Not at hne
  have : IsEmpty {x // G.target x = c} := ⟨fun x => hne x.1 x.2⟩
  have h := G.card_ends c
  rw [Nat.card_of_isEmpty] at h
  have := one_le_ends (G.kind c)
  omega

/-- Every box carries an input end (it has three ends, one of them the output). -/
theorem exists_isInputEnd (G : Clasper γ) (c : G.Constituent) (h : G.kind c = .box) :
    ∃ x, G.IsInputEnd x ∧ G.target x = c := by
  by_contra hne
  push Not at hne
  have key : ∀ z : {x // G.target x = c}, z.1 = G.output ⟨c, h⟩ := by
    rintro ⟨x, rfl⟩
    by_contra hz
    exact hne x ⟨h, fun e => hz e.symm⟩ rfl
  have hs : Subsingleton {x // G.target x = c} :=
    ⟨fun y z => Subtype.ext ((key y).trans (key z).symm)⟩
  have h3 := Finite.card_le_one_iff_subsingleton.2 hs
  rw [G.card_ends c, h] at h3
  simp [ConstituentKind.ends] at h3

end SubtreeSanity

open SubtreeSanity

variable {G : Clasper γ}

/-- Characterisation: a subtree contains an edge (a constituent of `T` brings its edges). -/
theorem Subtree.edges_nonempty (T : G.Subtree) : T.edges.Nonempty := by
  obtain ⟨p, hp⟩ := T.isConnected.nonempty
  simp only [surfaceOf, mem_union, mem_iUnion] at hp
  rcases hp with ⟨c, hc, -⟩ | ⟨e, he, -⟩
  · obtain ⟨x, hx⟩ := exists_target_eq G c
    exact ⟨x.1, T.edge_mem x (hx ▸ hc)⟩
  · exact ⟨e, he⟩

/-- Degenerate: the empty clasper has no subtree (a subtree is connected, hence nonempty). -/
theorem isEmpty_subtree_empty : IsEmpty (SubtreeSanity.empty γ).Subtree :=
  ⟨fun T => isEmptyElim T.edges_nonempty.some⟩

/-- Characterisation: a subtree is strict iff its constituents are nodes and disk-leaves. -/
theorem Subtree.isStrict_iff (T : G.Subtree) :
    T.IsStrict ↔ ∀ c ∈ T.constituents, G.kind c = .node ∨ G.kind c = .diskLeaf := by
  constructor
  · intro h c hc
    have hb := T.kind_ne_box c hc
    have hl := h c hc
    revert hb hl
    cases G.kind c <;> simp
  · intro h c hc hl
    rcases h c hc with h' | h' <;> rw [hl] at h' <;> cases h'

/-- Degenerate: a subtree without constituents (edges only) is strict. -/
theorem Subtree.isStrict_of_constituents_eq_empty (T : G.Subtree) (h : T.constituents = ∅) :
    T.IsStrict := by
  intro c hc
  rw [h] at hc
  exact hc.elim

/-- Characterisation: twice the degree of a strict subtree is its number of constituents. -/
theorem Subtree.IsStrict.two_mul_degree {T : G.Subtree} (h : T.IsStrict) :
    2 * T.degree = Nat.card T.constituents := by
  have : Nat.card {c // c ∈ T.constituents ∧ (G.kind c = .diskLeaf ∨ G.kind c = .node)} =
      Nat.card T.constituents :=
    Nat.card_congr (Equiv.subtypeEquivRight fun c =>
      and_iff_left_of_imp fun hc => ((T.isStrict_iff.1 h) c hc).symm)
  rw [Subtree.degree, this]
  ring

/-- Degenerate: the degree vanishes exactly when all constituents are leaves. -/
theorem Subtree.degree_eq_zero_iff (T : G.Subtree) :
    T.degree = 0 ↔ ∀ c ∈ T.constituents, G.kind c = .leaf := by
  rw [Subtree.degree, div_eq_zero_iff, Nat.cast_eq_zero, Finite.card_eq_zero_iff,
    isEmpty_subtype]
  simp only [two_ne_zero, or_false]
  constructor
  · intro h c hc
    have h1 := h c
    have hb := T.kind_ne_box c hc
    revert h1 hb
    cases G.kind c <;> simp [hc]
  · rintro h c ⟨hc, hk⟩
    rw [h c hc] at hk
    simp at hk

/-- Degenerate: a subtree with no ends has no adjacent output subtree, so its e-degree is its
degree. -/
theorem Subtree.eDegree_eq_degree_of_ends_eq_empty (T : G.Subtree) (h : T.ends = ∅) :
    T.eDegree = T.degree := by
  have : ∀ T' : G.Subtree, ¬ T.IsAdjacent T' := by
    rintro T' ⟨-, x, hx, -⟩
    rw [h] at hx
    exact hx
  simp [Subtree.eDegree, this]

/-- Characterisation: the e-degree of a subtree is at least its degree (the adjacent output
subtrees contribute nonnegative degrees). -/
theorem Subtree.degree_le_eDegree (T : G.Subtree) : T.degree ≤ T.eDegree := by
  have hd : ∀ T' : G.Subtree, 0 ≤ T'.degree := fun T' => by
    unfold Subtree.degree
    positivity
  have : 0 ≤ ∑ᶠ (T' : G.Subtree) (_ : T.IsAdjacent T'), T'.degree :=
    finsum_nonneg fun T' => finsum_nonneg fun _ => hd T'
  rw [Subtree.eDegree]
  linarith

/-- A clasper has finitely many subtrees (a subtree is determined by its sets of
constituents and edges), so the adjacent sum in `Subtree.eDegree` has finite support. -/
instance Subtree.instFinite : Finite G.Subtree :=
  Finite.of_injective (fun T : G.Subtree => (T.constituents, T.edges)) fun T T' h => by
    cases T; cases T'; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl

/-- Characterisation: an adjacent output subtree contributes its degree to the e-degree. -/
theorem Subtree.IsAdjacent.degree_add_le_eDegree {T T' : G.Subtree} (h : T.IsAdjacent T') :
    T.degree + T'.degree ≤ T.eDegree := by
  have hd : ∀ T'' : G.Subtree, 0 ≤ T''.degree := fun T'' => by
    unfold Subtree.degree
    positivity
  rw [Subtree.eDegree]
  gcongr
  calc T'.degree = ∑ᶠ (_ : T.IsAdjacent T'), T'.degree := by
        classical rw [finsum_eq_if, if_pos h]
    _ ≤ ∑ᶠ (T'' : G.Subtree) (_ : T.IsAdjacent T''), T''.degree :=
      single_le_finsum T' (toFinite _) fun T'' => finsum_nonneg fun _ => hd T''

/-- Characterisation: each end of an input subtree lies on a box. -/
theorem Subtree.IsInput.kind_eq_box {T : G.Subtree} (h : T.IsInput) {x : G.Edge × Bool}
    (hx : x ∈ T.ends) : G.kind (G.target x) = .box :=
  (h x hx).1

/-- Degenerate: a subtree with no ends is (vacuously) an input subtree. -/
theorem Subtree.isInput_of_ends_eq_empty (T : G.Subtree) (h : T.ends = ∅) : T.IsInput := by
  intro x hx
  rw [h] at hx
  exact hx.elim

/-- Non-instance: no output end of a box is an input end. -/
theorem IsInputEnd.ne_output {x : G.Edge × Bool} (h : G.IsInputEnd x)
    (R : {c // G.kind c = .box}) : G.output R ≠ x := by
  intro he
  subst he
  obtain ⟨h', hne⟩ := h
  exact hne (congrArg G.output (Subtype.ext (G.target_output R)))

/-- Non-instance: an output subtree is not an input subtree. -/
theorem Subtree.IsOutputAt.not_isInput {T : G.Subtree} {R : G.Constituent} (h : T.IsOutputAt R) :
    ¬ T.IsInput := by
  intro hi
  obtain ⟨hR, hT⟩ := h
  have hx : G.output ⟨R, hR⟩ ∈ T.ends := by rw [hT]; exact mem_singleton _
  obtain ⟨h', hne⟩ := hi _ hx
  exact hne (congrArg G.output (Subtype.ext (G.target_output _)))

/-- Characterisation: an output subtree has exactly one end. -/
theorem Subtree.IsOutputAt.ncard_ends {T : G.Subtree} {R : G.Constituent} (h : T.IsOutputAt R) :
    T.ends.ncard = 1 := by
  obtain ⟨_, h⟩ := h
  rw [h, ncard_singleton]

/-- Characterisation: beyond the end-edge of an output subtree lies one of its constituents, so a
leaf, a disk-leaf or a node (the case split of the zip construction). -/
theorem Subtree.IsOutputAt.target_far_mem {T : G.Subtree} {R : G.Constituent}
    (h : T.IsOutputAt R) {y : G.Edge × Bool} (hy : y ∈ T.ends) :
    G.target (y.1, !y.2) ∈ T.constituents ∧ G.kind (G.target (y.1, !y.2)) ≠ .box := by
  have hm : G.target (y.1, !y.2) ∈ T.constituents := by
    by_contra hn
    have h1 : (y.1, !y.2) ∈ T.ends := ⟨hy.1, hn⟩
    obtain ⟨_, hT⟩ := h
    rw [hT, mem_singleton_iff] at hy h1
    have := congrArg Prod.snd (h1.trans hy.symm)
    exact absurd this (by cases y.2 <;> simp)
  exact ⟨hm, T.kind_ne_box _ hm⟩

/-- Characterisation: an output subtree is incident to only one box. -/
theorem Subtree.IsOutputAt.eq {T : G.Subtree} {R R' : G.Constituent} (h : T.IsOutputAt R)
    (h' : T.IsOutputAt R') : R = R' := by
  obtain ⟨hR, hT⟩ := h
  obtain ⟨hR', hT'⟩ := h'
  have := congrArg G.target (singleton_eq_singleton_iff.1 (hT.symm.trans hT'))
  rwa [G.target_output, G.target_output] at this

/-- Degenerate: the empty set is a marking. -/
theorem isMarking_empty (G : Clasper γ) : G.IsMarking ∅ :=
  ⟨fun _ h => h.elim, pairwise_empty _⟩

/-- Characterisation: a marking has at most one end on each box. -/
theorem IsMarking.eq_of_target_eq {S : Set (G.Edge × Bool)} (h : G.IsMarking S)
    {x y : G.Edge × Bool} (hx : x ∈ S) (hy : y ∈ S) (he : G.target x = G.target y) :
    x = y := by
  by_contra hne
  exact h.2 hx hy hne he

/-- Non-instance: no output end of a box belongs to a marking. -/
theorem IsMarking.output_not_mem {S : Set (G.Edge × Bool)} (h : G.IsMarking S)
    (R : {c // G.kind c = .box}) : G.output R ∉ S := by
  intro hm
  obtain ⟨⟨h', hne⟩, -⟩ := h.1 _ hm
  exact hne (congrArg G.output (Subtype.ext (G.target_output R)))

/-- Characterisation: an output subtree adjacent to a good input subtree is strict. -/
theorem Subtree.IsAdjacent.isStrict {T T' : G.Subtree} (h : T.IsAdjacent T') : T'.IsStrict := by
  obtain ⟨hg, x, hx, hT'⟩ := h
  exact hg.2.2.2 x hx T' hT'

/-- Characterisation: an adjacent output subtree has exactly one end. -/
theorem Subtree.IsAdjacent.ncard_ends {T T' : G.Subtree} (h : T.IsAdjacent T') :
    T'.ends.ncard = 1 := by
  obtain ⟨-, x, -, hT'⟩ := h
  exact hT'.ncard_ends

/-- Characterisation: distinct ends of a good input subtree lie on distinct boxes. -/
theorem Subtree.IsGood.eq_of_target_eq {T : G.Subtree} (h : T.IsGood) {x y : G.Edge × Bool}
    (hx : x ∈ T.ends) (hy : y ∈ T.ends) (he : G.target x = G.target y) : x = y :=
  h.2.2.1.eq_of_target_eq hx hy he

/-- Non-instance: an output subtree is not a good input subtree. -/
theorem Subtree.IsOutputAt.not_isGood {T : G.Subtree} {R : G.Constituent} (h : T.IsOutputAt R) :
    ¬ T.IsGood := fun hg => h.not_isInput hg.1

/-- Degenerate: a strict subtree with no ends (a strict tree component) is good. -/
theorem Subtree.isGood_of_ends_eq_empty (T : G.Subtree) (hs : T.IsStrict) (h : T.ends = ∅) :
    T.IsGood := by
  refine ⟨T.isInput_of_ends_eq_empty h, hs, h ▸ isMarking_empty G, fun x hx => ?_⟩
  rw [h] at hx
  exact hx.elim

/-- Non-instance: an output subtree adjacent to `T` is not `T` itself (`T` is an input subtree,
an output subtree is not). -/
theorem Subtree.IsAdjacent.ne {T T' : G.Subtree} (h : T.IsAdjacent T') : T ≠ T' := by
  rintro rfl
  obtain ⟨hg, x, -, hT⟩ := h
  exact hT.not_isInput hg.1

/-- Characterisation: twice the degree of a simple subtree is its number of constituents. -/
theorem Subtree.IsSimple.two_mul_degree {T : G.Subtree} (h : T.IsSimple) :
    2 * T.degree = Nat.card T.constituents :=
  Subtree.IsStrict.two_mul_degree h.1

/-- Characterisation: each disk-leaf of an e-simple subtree meets `γ` in exactly one point. -/
theorem Subtree.IsESimple.ncard_inter_eq_one {T : G.Subtree} (h : T.IsESimple)
    {c : G.Constituent} (hc : c ∈ T.constituents) (hk : G.kind c = .diskLeaf) :
    (range (G.piece c) ∩ range γ.toFun).ncard = 1 := by
  obtain ⟨-, p, hp⟩ := h.2.1.2 c hc hk
  rw [hp, ncard_singleton]

/-- Characterisation: each disk-leaf of an output subtree adjacent to an e-simple subtree meets
`γ` in exactly one point. -/
theorem Subtree.IsESimple.adjacent_ncard_inter_eq_one {T T' : G.Subtree} (h : T.IsESimple)
    (ha : T.IsAdjacent T') {c : G.Constituent} (hc : c ∈ T'.constituents)
    (hk : G.kind c = .diskLeaf) : (range (G.piece c) ∩ range γ.toFun).ncard = 1 := by
  obtain ⟨-, p, hp⟩ := (h.2.2 T' ha).2 c hc hk
  rw [hp, ncard_singleton]

/-- Degenerate: a good simple subtree with no ends has no adjacent output subtree, so it is
e-simple. -/
theorem Subtree.isESimple_of_ends_eq_empty (T : G.Subtree) (hg : T.IsGood) (h : T.ends = ∅)
    (hs : T.IsSimple) : T.IsESimple := by
  refine ⟨hg, hs, fun T' hT' => ?_⟩
  obtain ⟨-, x, hx, -⟩ := hT'
  rw [h] at hx
  exact hx.elim

/-- Non-instance: an e-simple subtree has no trivial disk-leaf. -/
theorem Subtree.IsESimple.not_isTrivialDiskLeaf {T : G.Subtree} (h : T.IsESimple)
    {c : G.Constituent} (hc : c ∈ T.constituents) : ¬ G.IsTrivialDiskLeaf c := by
  rintro ⟨hk, hd⟩
  have h1 := h.ncard_inter_eq_one hc hk
  rw [disjoint_iff_inter_eq_empty.1 hd, ncard_empty] at h1
  exact zero_ne_one h1

variable (moves : Fin 12 → Set (MovePicture × MovePicture))
  (marks : Set (MovePicture × MovePicture × Set SkeinCube × Set SkeinCube))
  [FiniteDimensional ℝ E]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation 𝓜 M)

/-- Test (Habiro Definition 3.12): moves 5, 6 and 11 at a leaf, a disk-leaf and a node. -/
theorem zipMove_spec :
    zipMove .leaf = 4 ∧ zipMove .diskLeaf = 5 ∧ zipMove .node = 10 :=
  ⟨rfl, rfl, rfl⟩

/-- Agreement: the arc at the output end of a box is a box-output arc of `Clasper.outputSet`. -/
theorem endArc_output_subset_outputSet (G : Clasper γ) (R : {c // G.kind c = .box}) :
    G.endArc (G.output R) ⊆ G.outputSet :=
  subset_iUnion (fun c => G.endArc (G.output c)) R

/-- Degenerate: no zip step starts from the empty marking. -/
theorem not_zipStep_empty (G : Clasper γ) (t : Σ G : Clasper γ, Set (G.Edge × Bool)) :
    ¬ ZipStep moves marks o ⟨G, ∅⟩ t := by
  rintro ⟨e, he, -⟩
  exact he

/-- Degenerate: `Zip(G, ∅) = G`. -/
theorem isZip_empty_self (G : Clasper γ) : G.IsZip moves marks o ∅ G :=
  ⟨isMarking_empty G, .refl⟩

/-- Degenerate: `G` is the only zip of the empty marking. -/
theorem IsZip.eq_of_empty {G' : Clasper γ} (h : G.IsZip moves marks o ∅ G') : G' = G := by
  rcases h.2.cases_head with h | ⟨c, hc, -⟩
  · exact (congrArg Sigma.fst h).symm
  · exact (not_zipStep_empty moves marks o G c hc).elim

/-- Non-instance: an output end of a box cannot be zipped (it is not a marking). -/
theorem not_isZip_output (R : {c // G.kind c = .box}) (G' : Clasper γ) :
    ¬ G.IsZip moves marks o {G.output R} G' := fun h =>
  h.1.output_not_mem R (mem_singleton _)

/-- Characterisation: in the node case (move 11) the new marked ends in the cube are the ends
arising from the move, their arcs the image of the designated marked arcs of the picture. -/
theorem ZipStep.node_marks {s t : Σ G : Clasper γ, Set (G.Edge × Bool)}
    (h : ZipStep moves marks o s t) :
    ∃ e ∈ s.2, ∃ T : s.1.Subtree, T.IsOutputAt (s.1.target e) ∧ ∃ y ∈ T.ends,
      ∃ A : MovePicture × MovePicture, ∃ β, s.1.IsLocalMove o A β t.1 ∧
        (s.1.kind (s.1.target (y.1, !y.2)) = .node → ∃ m₀ m, (A.1, A.2, m₀, m) ∈ marks ∧
          ⋃ x ∈ {x ∈ t.2 | t.1.endArc x ⊆ range β}, t.1.endArc x = β '' m) := by
  obtain ⟨e, he, T, hT, y, hy, A, -, β, hA, -, -, -, -, -, m₀, m, hm, -, hn⟩ := h
  exact ⟨e, he, T, hT, y, hy, A, β, hA, fun k => ⟨m₀, m, hm, hn k⟩⟩

/-- Characterisation: a zip step zips along its marked end `e`: the arc of `e` is the image under
the cube `β` of the zipped input arc `m₀` that `marks` designates in the left-hand picture. -/
theorem ZipStep.endArc_eq_image {s t : Σ G : Clasper γ, Set (G.Edge × Bool)}
    (h : ZipStep moves marks o s t) :
    ∃ e ∈ s.2, ∃ A : MovePicture × MovePicture, ∃ β, s.1.IsLocalMove o A β t.1 ∧
      ∃ m₀ m, (A.1, A.2, m₀, m) ∈ marks ∧ s.1.endArc e = β '' m₀ := by
  obtain ⟨e, he, -, -, -, -, A, -, β, hA, -, -, -, -, -, m₀, m, hm, harc, -⟩ := h
  exact ⟨e, he, A, β, hA, m₀, m, hm, harc⟩

/-- Degenerate: with no designated move-11 marked arcs, no zip step acts across a node. -/
theorem ZipStep.not_node_of_marks_empty {s t : Σ G : Clasper γ, Set (G.Edge × Bool)}
    (h : ZipStep moves ∅ o s t) :
    ∃ e ∈ s.2, ∃ T : s.1.Subtree, T.IsOutputAt (s.1.target e) ∧ ∃ y ∈ T.ends,
      s.1.kind (s.1.target (y.1, !y.2)) ≠ .node := by
  obtain ⟨e, he, T, hT, y, hy, _, -, _, -, -, -, -, -, -, _, _, hm, -⟩ := h
  exact ⟨e, he, T, hT, y, hy, fun _ => hm⟩

/-- Characterisation: each box of a smoothable union keeps an input edge. -/
theorem IsSmoothable.exists_inputEnd {C : Set G.Constituent} {E : Set G.Edge}
    (h : G.IsSmoothable C E) {c : G.Constituent} (hc : c ∈ C) (hb : G.kind c = .box) :
    ∃ x, G.IsInputEnd x ∧ G.target x = c ∧ x.1 ∈ E :=
  (h.2.2 c hc hb).2

/-- Agreement: the whole clasper is smoothable. -/
theorem isSmoothable_univ (G : Clasper γ) : G.IsSmoothable univ univ :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun c _ h =>
    ⟨trivial, let ⟨x, hx, hc⟩ := exists_isInputEnd G c h; ⟨x, hx, hc, trivial⟩⟩⟩

/-- Degenerate: the whole clasper has no one-input box. -/
theorem oneInputBoxes_univ (G : Clasper γ) : G.oneInputBoxes univ univ = ∅ := by
  ext c
  simp [oneInputBoxes]

/-- Agreement: the whole clasper is a smoothing of itself. -/
theorem isSmoothing_univ (G : Clasper γ) : G.IsSmoothing univ univ G := by
  refine ⟨isSmoothable_univ G, fun k => ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [oneInputBoxes_univ]
  · simp [kindSet]
  · simp [surfaceOf, edgeSet]
  · simp [surfaceOf, edgeSet]
  · simp
  · simp only [sdiff_empty, mem_univ, iUnion_true]
    rw [outputSet, iUnion_subtype]
    rfl

/-- Non-instance: a one-input box is not a box of the smoothing. -/
theorem IsSmoothing.not_subset_kindSet_box {C : Set G.Constituent} {E : Set G.Edge}
    {G' : Clasper γ} (h : G.IsSmoothing C E G') {c : G.Constituent}
    (hc : c ∈ G.oneInputBoxes C E) : ¬ range (G.piece c) ⊆ G'.kindSet .box := by
  intro hs
  have h0 : (0 : ℂ) ∈ (G.kind c).model := by rw [hc.2.1]; simp [ConstituentKind.model]
  have hm := hs (mem_range_self (⟨0, h0⟩ : (G.kind c).model))
  rw [h.2.1] at hm
  simp only [mem_iUnion, mem_range] at hm
  obtain ⟨c', hc', -, z, hz⟩ := hm
  obtain rfl := (Sigma.mk.inj (@G.piece_injective ⟨c', z⟩ ⟨c, ⟨0, h0⟩⟩ hz)).1
  exact hc'.2 hc

/-- Degenerate: a smoothing of the empty union is the empty clasper. -/
theorem IsSmoothing.of_empty {G' : Clasper γ} (h : G.IsSmoothing ∅ ∅ G') :
    Nat.card G'.Edge = 0 ∧ ∀ k, G'.kindSet k = ∅ := by
  refine ⟨?_, fun k => by simpa using h.2.1 k⟩
  have := h.2.2.2.2.1
  rw [ncard_empty] at this
  omega

/-- Degenerate: `G ⊖ ∅ = G`. -/
theorem isSmoothingSDiff_empty (G : Clasper γ) : G.IsSmoothingSDiff ∅ ∅ G := by
  unfold IsSmoothingSDiff
  simp only [compl_empty]
  exact isSmoothing_univ G

/-- Degenerate: `G ⊖ G` is the empty clasper. -/
theorem IsSmoothingSDiff.univ {G' : Clasper γ} (h : G.IsSmoothingSDiff univ univ G') :
    Nat.card G'.Edge = 0 ∧ ∀ k, G'.kindSet k = ∅ := by
  unfold IsSmoothingSDiff at h
  simp only [compl_univ] at h
  exact h.of_empty

namespace SubtreeSanity.IWitness

open unitInterval

/-- The empty pattern on `ℂ × ℝ`: no circles, no arcs. -/
def emptyPattern : LinkPattern 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) where
  circles := Empty
  arcs := Empty
  endpoint e := e.1.elim
  endpoint_injective e := e.1.elim
  endpoint_mem e := e.1.elim

instance instIsEmptySource : IsEmpty emptyPattern.Source :=
  ⟨fun x => by rcases x with ⟨c, _⟩ | ⟨a, _⟩; exacts [Empty.elim c, Empty.elim a]⟩

/-- The empty link of the empty pattern. -/
def emptyLink : emptyPattern.Link where
  toFun := ⟨isEmptyElim, continuous_iff_continuousAt.2 fun x => isEmptyElim x⟩
  toFun_boundaryPoint e := e.1.elim
  mem_interior x _ := isEmptyElim x
  tame := ⟨⟨fun x => isEmptyElim x.1, continuous_iff_continuousAt.2 fun x => isEmptyElim x.1⟩,
    fun x => isEmptyElim x.1, fun x => isEmptyElim x, fun e => e.1.elim⟩

/-- The height coordinate `y = (t - ½)/2 ∈ [-¼, ¼]` across the band. -/
def bandY (t : I) : ℝ := ((t : ℝ) - 1 / 2) / 2

/-- `a = √(1 - y²)`, so that `a + iy` lies on the unit circle. -/
def bandA (t : I) : ℝ := Real.sqrt (1 - bandY t ^ 2)

theorem bandY_sq_le (t : I) : bandY t ^ 2 ≤ 1 / 16 := by
  have h1 := t.2.1; have h2 := t.2.2
  unfold bandY
  nlinarith

theorem bandA_sq (t : I) : bandA t ^ 2 = 1 - bandY t ^ 2 :=
  Real.sq_sqrt (by linarith [bandY_sq_le t])

theorem bandA_nonneg (t : I) : 0 ≤ bandA t := Real.sqrt_nonneg _

theorem bandA_le_one (t : I) : bandA t ≤ 1 := by
  rw [bandA, Real.sqrt_le_one]; nlinarith [sq_nonneg (bandY t)]

/-- The band `(s, t) ↦ ((a - 2)(1 - 2s) + iy, 0)`, from the arc `-2 + (a + iy)` of the
outer circle of the leaf about `-2` to the arc `2 + (-a + iy)` of that about `2`. -/
def bandFun (p : I × I) : ℂ × ℝ :=
  (((bandA p.2 - 2) * (1 - 2 * (p.1 : ℝ)) : ℝ) + (bandY p.2 : ℂ) * Complex.I, 0)

theorem continuous_bandFun : Continuous bandFun := by
  unfold bandFun bandA bandY; fun_prop

theorem bandFun_re (p : I × I) :
    (bandFun p).1.re = (bandA p.2 - 2) * (1 - 2 * (p.1 : ℝ)) := by
  simp [bandFun]

theorem bandFun_im (p : I × I) : (bandFun p).1.im = bandY p.2 := by
  simp [bandFun]

theorem bandFun_injective : Function.Injective bandFun := by
  intro p q h
  have him : bandY p.2 = bandY q.2 := by rw [← bandFun_im, ← bandFun_im, h]
  have ht : p.2 = q.2 := Subtype.ext (by unfold bandY at him; linarith)
  have hre := congrArg (fun x : ℂ × ℝ => x.1.re) h
  simp only [bandFun_re, ht] at hre
  have ha : bandA q.2 - 2 ≠ 0 := by linarith [bandA_le_one q.2]
  have hs := mul_left_cancel₀ ha hre
  exact Prod.ext (Subtype.ext (by linarith)) ht

/-- The map of the plane whose restriction to the unit square is `bandFun`:
`(s, t) ↦ ((a - 2)(1 - 2s) + iy, 0)` with `y = (t - ½)/2` and `a = √(1 - y²)`. -/
def bandPlane (q : ℝ × ℝ) : ℂ × ℝ :=
  (((Real.sqrt (1 - ((q.2 - 1 / 2) / 2) ^ 2) - 2) * (1 - 2 * q.1) : ℝ) +
    (((q.2 - 1 / 2) / 2 : ℝ) : ℂ) * Complex.I, 0)

/-- The plane map is smooth near the unit square (there `1 - y² ≥ 15/16`). -/
theorem contDiffAt_bandPlane (p : I × I) :
    ContDiffAt ℝ ∞ bandPlane (SmoothBandKit.squareIncl p) := by
  have hy := bandY_sq_le p.2
  have hpos : 1 - (((SmoothBandKit.squareIncl p).2 - 1 / 2) / 2) ^ 2 ≠ 0 := by
    change 1 - bandY p.2 ^ 2 ≠ 0
    linarith
  have hre : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
      (Real.sqrt (1 - ((q.2 - 1 / 2) / 2) ^ 2) - 2) * (1 - 2 * q.1))
      (SmoothBandKit.squareIncl p) := by
    fun_prop (disch := exact hpos)
  have him : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (q.2 - 1 / 2) / 2)
      (SmoothBandKit.squareIncl p) := by
    fun_prop
  have hC : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
      Complex.ofRealCLM ((Real.sqrt (1 - ((q.2 - 1 / 2) / 2) ^ 2) - 2) * (1 - 2 * q.1)) +
        Complex.ofRealCLM ((q.2 - 1 / 2) / 2) * Complex.I)
      (SmoothBandKit.squareIncl p) :=
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ hre).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ him).mul contDiffAt_const))
  exact hC.prodMk contDiffAt_const

/-- The derivative of the plane map is injective at each point: the imaginary part
`y` moves with `t` alone, and the real part moves with `s` at the rate `-2(a - 2) ≠ 0`. -/
theorem fderiv_bandPlane_injective (q : ℝ × ℝ) (hd : DifferentiableAt ℝ bandPlane q) :
    Function.Injective (fderiv ℝ bandPlane q) := by
  obtain ⟨x, y⟩ := q
  set D := fderiv ℝ bandPlane (x, y)
  have hD : HasFDerivAt bandPlane D (x, y) := hd.hasFDerivAt
  let Pim : ℂ × ℝ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  let Pre : ℂ × ℝ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  have hP : HasFDerivAt (fun q => Pim (bandPlane q)) (Pim.comp D) (x, y) :=
    Pim.hasFDerivAt.comp (x, y) hD
  have hL : HasFDerivAt (fun q : ℝ × ℝ => (q.2 - 1 / 2) / 2)
      ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
    have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (x, y))).sub_const (1 / 2 : ℝ)
    have h2 := h.const_smul (1 / 2 : ℝ)
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    rw [Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_snd']
    ring
  have hfun : (fun q => Pim (bandPlane q)) = fun q : ℝ × ℝ => (q.2 - 1 / 2) / 2 :=
    funext fun q => by simp [Pim, bandPlane]
  rw [hfun] at hP
  have k2 : ∀ v, Pim (D v) = (1 / 2 : ℝ) * v.2 := fun v => by
    have := DFunLike.congr_fun (hP.unique hL) v
    simpa using this
  set a := Real.sqrt (1 - ((y - 1 / 2) / 2) ^ 2) with ha_def
  have ha : a - 2 ≠ 0 := by
    have : a ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg ((y - 1 / 2) / 2)])
    linarith
  have hl : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have hD' : HasFDerivAt bandPlane D ((fun s : ℝ => (s, y)) x) := hD
  have hc := hD'.comp_hasDerivAt x hl
  have hQ := Pre.hasFDerivAt.comp_hasDerivAt x hc
  have h1 : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-2) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub 1
  have hx : HasDerivAt (fun s => Pre (bandPlane (s, y))) ((a - 2) * -2) x := by
    have e : (fun s => Pre (bandPlane (s, y))) = fun s : ℝ => (a - 2) * (1 - 2 * s) :=
      funext fun s => by simp [Pre, bandPlane, ha_def]
    rw [e]
    exact h1.const_mul (a - 2)
  have k1 : Pre (D ((1 : ℝ), (0 : ℝ))) = (a - 2) * -2 := hQ.unique hx
  intro v v' hv
  have e2 : v.2 = v'.2 := by
    have := congrArg Pim hv
    rw [k2, k2] at this
    linarith
  have hsplit : v - v' = (v.1 - v'.1) • ((1 : ℝ), (0 : ℝ)) := by
    ext
    · simp
    · simp [e2]
  have h0 : D (v - v') = 0 := by rw [map_sub, hv, sub_self]
  rw [hsplit, map_smul] at h0
  have h01 := congrArg Pre h0
  rw [map_smul, k1, map_zero, smul_eq_mul] at h01
  have hne : (a - 2) * -2 ≠ 0 := mul_ne_zero ha (by norm_num)
  have e1 : v.1 = v'.1 := by
    have := (mul_eq_zero.1 h01).resolve_right hne
    linarith
  exact Prod.ext e1 e2

/-- The band of the I-clasper, the smooth band cut out of `bandPlane` (its map is
`bandFun`). -/
def iBand : EmbeddedBand 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) :=
  SmoothBandKit.ofPlaneMap bandPlane contDiffAt_bandPlane
    (fun p => fderiv_bandPlane_injective _ ((contDiffAt_bandPlane p).differentiableAt (by simp)))
    (fun p q h => bandFun_injective h)

/-- Every constituent of the I-clasper is a leaf. -/
def iKind (_ : Fin 2) : Clasper.ConstituentKind := .leaf

/-- The end `(e, false)` is on the leaf `0` (about `-2`), the end `(e, true)` on the
leaf `1`. -/
def iTarget (x : Unit × Bool) : Fin 2 := if x.2 then 1 else 0

/-- The leaf `c`: `z ↦ (cᵢ + z, 0)` on the annulus `½ ≤ ‖z‖ ≤ 1`. -/
def iPiece (c : Fin 2) : C((iKind c).model, ℂ × ℝ) :=
  ⟨fun z => (BasicClasper.center c + (z : ℂ), 0), by fun_prop⟩

theorem re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem norm_le_one_of_mem {c : Fin 2} (z : (iKind c).model) : ‖(z : ℂ)‖ ≤ 1 := z.2.2

theorem norm_arc (t : I) (sg : ℝ) (hsg : sg ^ 2 = 1) :
    ‖((sg * bandA t : ℝ) : ℂ) + (bandY t : ℂ) * Complex.I‖ = 1 := by
  have h := re_sq_add_im_sq (((sg * bandA t : ℝ) : ℂ) + (bandY t : ℂ) * Complex.I)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
    zero_add] at h
  rw [mul_pow, hsg, one_mul, bandA_sq] at h
  have h0 := norm_nonneg (((sg * bandA t : ℝ) : ℂ) + (bandY t : ℂ) * Complex.I)
  nlinarith

/-- The point `sga + iy` (`sg = ±1`) of the unit circle, in the leaf model. -/
def arcPoint (c : Fin 2) (t : I) (sg : ℝ) (hsg : sg ^ 2 = 1) : (iKind c).model :=
  ⟨((sg * bandA t : ℝ) : ℂ) + (bandY t : ℂ) * Complex.I, by
    show 1 / 2 ≤ _ ∧ _ ≤ 1
    rw [norm_arc t sg hsg]; norm_num⟩

/-- The I-clasper in `ℂ × ℝ`: two leaves and one edge (Habiro's basic clasper viewed as
a clasper, for the empty link). -/
def iClasper : Clasper emptyLink where
  Constituent := Fin 2
  kind := iKind
  Edge := Unit
  target := iTarget
  piece := iPiece
  piece_tame c := ⟨⟨fun q => (BasicClasper.center c + (q.1 : ℂ), (q.2 : ℝ) - 1 / 2),
      by fun_prop⟩, by
    rintro ⟨z, u⟩ ⟨z', u'⟩ h
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq, add_right_inj] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext (by linarith [h.2])), fun z => by
    simp only [ContinuousMap.coe_mk, iPiece]
    exact Prod.ext rfl (by norm_num)⟩
  band _ := iBand
  piece_injective := by
    rintro ⟨c, z⟩ ⟨c', z'⟩ h
    simp only [iPiece, ContinuousMap.coe_mk, Prod.mk.injEq, and_true] at h
    have hz := norm_le_one_of_mem z
    have hz' := norm_le_one_of_mem z'
    have a := Complex.abs_re_le_norm (z : ℂ)
    have b := Complex.abs_re_le_norm (z' : ℂ)
    have hre := congrArg Complex.re h
    have c0 : BasicClasper.center 0 = -2 := rfl
    have c1 : BasicClasper.center 1 = 2 := rfl
    fin_cases c <;> fin_cases c'
    · exact Sigma.ext rfl (heq_of_eq (Subtype.ext (add_left_cancel h)))
    · simp only [Fin.zero_eta, Fin.mk_one, c0, c1, Complex.add_re, Complex.neg_re,
        Complex.re_ofNat] at hre
      linarith [abs_le.1 a, abs_le.1 b]
    · simp only [Fin.zero_eta, Fin.mk_one, c0, c1, Complex.add_re, Complex.neg_re,
        Complex.re_ofNat] at hre
      linarith [abs_le.1 a, abs_le.1 b]
    · exact Sigma.ext rfl (heq_of_eq (Subtype.ext (add_left_cancel h)))
  band_injective := by
    rintro ⟨⟨⟩, p⟩ ⟨⟨⟩, q⟩ h
    exact Prod.ext rfl (bandFun_injective h)
  end_mem e b t := by
    have c0 : BasicClasper.center 0 = -2 := rfl
    have c1 : BasicClasper.center 1 = 2 := rfl
    cases b
    · refine ⟨arcPoint 0 t 1 (by norm_num), norm_arc t 1 (by norm_num), ?_⟩
      show (BasicClasper.center 0 + _, (0 : ℝ)) = bandFun (0, t)
      refine Prod.ext ?_ rfl
      apply Complex.ext
      · simp [bandFun, c0, arcPoint]; ring
      · simp [bandFun, c0, arcPoint]
    · refine ⟨arcPoint 1 t (-1) (by norm_num), norm_arc t (-1) (by norm_num), ?_⟩
      show (BasicClasper.center 1 + _, (0 : ℝ)) = bandFun (1, t)
      refine Prod.ext ?_ rfl
      apply Complex.ext
      · simp [bandFun, c1, arcPoint]; ring
      · simp [bandFun, c1, arcPoint]
  band_meets e p c z h := by
    have c0 : BasicClasper.center 0 = -2 := rfl
    have c1 : BasicClasper.center 1 = 2 := rfl
    have h1 : (bandFun p).1 = BasicClasper.center c + (z : ℂ) := congrArg Prod.fst h
    have hz := norm_le_one_of_mem z
    have hn := re_sq_add_im_sq (z : ℂ)
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    rw [bandFun_re] at hre
    rw [bandFun_im] at him
    have ha0 := bandA_nonneg p.2
    have ha1 := bandA_le_one p.2
    have ha2 := bandA_sq p.2
    have hs0 := p.1.2.1
    have hs1 := p.1.2.2
    have hz2 : ‖(z : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z : ℂ)]
    fin_cases c
    · simp only [Fin.zero_eta, c0, Complex.add_re, Complex.neg_re, Complex.re_ofNat,
        Complex.add_im, Complex.neg_im, Complex.im_ofNat, neg_zero, zero_add] at hre him
      have hk : (z : ℂ).re = bandA p.2 + 2 * (p.1 : ℝ) * (2 - bandA p.2) := by linarith
      rw [hk, ← him] at hn
      have hs : (p.1 : ℝ) = 0 := by
        nlinarith [mul_nonneg (mul_nonneg ha0 hs0) (by linarith : (0 : ℝ) ≤ 2 - bandA p.2),
          mul_nonneg hs0 hs0]
      exact Or.inl ⟨Subtype.ext hs, rfl⟩
    · simp only [Fin.mk_one, c1, Complex.add_re, Complex.re_ofNat, Complex.add_im,
        Complex.im_ofNat, zero_add] at hre him
      have hk : (z : ℂ).re = -(bandA p.2 + 2 * (1 - (p.1 : ℝ)) * (2 - bandA p.2)) := by
        linarith
      rw [hk, ← him] at hn
      have hs : (p.1 : ℝ) = 1 := by
        nlinarith [mul_nonneg (mul_nonneg ha0 (by linarith : (0 : ℝ) ≤ 1 - p.1))
          (by linarith : (0 : ℝ) ≤ 2 - bandA p.2),
          mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - p.1) (by linarith : (0 : ℝ) ≤ 1 - p.1)]
      exact Or.inr ⟨Subtype.ext hs, rfl⟩
  mem_interior := by
    rw [ModelWithCorners.interior_eq_univ]
    exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  disjoint_link := ⟨fun _ _ x _ => isEmptyElim x, fun _ _ x => isEmptyElim x⟩
  diskLeaf_meets c h := absurd h (by simp [iKind])
  card_ends c := by
    rw [Nat.card_eq_fintype_card]
    fin_cases c <;> rfl
  output c := absurd c.2 (by simp [iKind])
  target_output c := absurd c.2 (by simp [iKind])

/-- The leaf model, the annulus `½ ≤ ‖z‖ ≤ 1`, is the image of `[½, 1] × ℝ` under polar
coordinates, hence connected. -/
theorem isConnected_leafModel : IsConnected Clasper.ConstituentKind.leaf.model := by
  have h : Clasper.ConstituentKind.leaf.model =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
        Icc (1 / 2 : ℝ) 1 ×ˢ univ := by
    ext z
    simp only [Clasper.ConstituentKind.model, mem_ofPred_eq, mem_image, mem_prod, mem_Icc,
      mem_univ, and_true, Prod.exists]
    constructor
    · rintro h
      exact ⟨‖z‖, z.arg, h, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨r, θ, hr, rfl⟩
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hr.1])]
      exact hr
  rw [h]
  exact ((isConnected_Icc (by norm_num)).prod isConnected_univ).image _ (by fun_prop)

instance instConnectedSpaceModel (c : Fin 2) : ConnectedSpace (iKind c).model :=
  isConnected_iff_connectedSpace.1 isConnected_leafModel

/-- The range of the band is a disc: homeomorphic to `[0,1]²`, so simply connected. -/
instance instSimplyConnectedSpaceRangeBandFun : SimplyConnectedSpace (range bandFun) :=
  haveI : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
  haveI := ((continuous_bandFun.isClosedEmbedding bandFun_injective).isEmbedding.toHomeomorph
    ).symm.contractibleSpace
  inferInstance

/-- The band of the I-clasper meets its leaf `c`. -/
theorem band_inter_piece (c : Fin 2) : (range bandFun ∩ range (iPiece c)).Nonempty := by
  fin_cases c
  · obtain ⟨z, -, hz⟩ := iClasper.end_mem () false 0
    exact ⟨bandFun (0, 0), mem_range_self _, z, hz⟩
  · obtain ⟨z, -, hz⟩ := iClasper.end_mem () true 0
    exact ⟨bandFun (1, 0), mem_range_self _, z, hz⟩

end SubtreeSanity.IWitness

open SubtreeSanity.IWitness in
/-- The I-shaped clasper in `ℂ × ℝ` (two leaves, the annuli `½ ≤ ‖w ∓ 2‖ ≤ 1`, joined by one
band) as a subtree of itself: both leaves and the edge. Its union is connected (each leaf meets
the band) and minus its leaves it is the band, a disc, hence simply connected (Habiro,
Definition 3.10: a tree clasper is a subtree of itself).
Catalogue: qt-def-subtree-of-a-clasper. -/
def iSubtree_prepWitness : iClasper.Subtree where
  constituents := univ
  edges := univ
  kind_ne_box _ _ := by simp [iClasper, iKind]
  edge_mem _ _ := trivial
  isConnected := by
    have h : iClasper.surfaceOf univ univ =
        (range (iPiece 0) ∪ range bandFun) ∪ range (iPiece 1) := by
      change ((⋃ c ∈ (univ : Set (Fin 2)), range (iPiece c)) ∪
        ⋃ e ∈ (univ : Set Unit), range bandFun) = _
      ext p
      simp only [mem_univ, iUnion_true, mem_union, mem_iUnion, Fin.exists_fin_two,
        exists_const]
      tauto
    rw [h]
    refine IsConnected.union ?_ (IsConnected.union ?_ ?_ ?_) (isConnected_range (by fun_prop))
    · obtain ⟨p, hb, hp⟩ := band_inter_piece 1
      exact ⟨p, Or.inr hb, hp⟩
    · obtain ⟨p, hb, hp⟩ := band_inter_piece 0
      exact ⟨p, hp, hb⟩
    · exact isConnected_range (by fun_prop)
    · exact isConnected_range continuous_bandFun
  simplyConnected := by
    have h : iClasper.surfaceOf {c ∈ univ | iClasper.kind c ≠ .leaf} univ = range bandFun := by
      change ((⋃ c ∈ {c : Fin 2 | c ∈ univ ∧ iKind c ≠ .leaf}, range (iPiece c)) ∪
        ⋃ e ∈ (univ : Set Unit), range bandFun) = _
      simp [iKind, iUnion_const]
    rw [h]
    infer_instance

namespace SubtreeSanity.IOracle

open unitInterval SubtreeSanity.IWitness

/-- Test object: the edge of the I-clasper alone, a subtree with no constituents and two ends
(one on each leaf).
Catalogue: qt-def-subtree-of-a-clasper. -/
def edgeSubtree : iClasper.Subtree where
  constituents := ∅
  edges := univ
  kind_ne_box _ h := by simp at h
  edge_mem _ h := by simp at h
  isConnected := by
    change IsConnected ((⋃ c ∈ (∅ : Set (Fin 2)), range (iPiece c)) ∪
      ⋃ e ∈ (univ : Set Unit), range bandFun)
    have h : ((⋃ c ∈ (∅ : Set (Fin 2)), range (iPiece c)) ∪
        ⋃ e ∈ (univ : Set Unit), range bandFun) = range bandFun := by
      simp [iUnion_const]
    rw [h]
    exact isConnected_range continuous_bandFun
  simplyConnected := by
    change SimplyConnectedSpace ↥((⋃ c ∈ {c : Fin 2 | c ∈ (∅ : Set (Fin 2)) ∧ iKind c ≠ .leaf},
      range (iPiece c)) ∪ ⋃ e ∈ (univ : Set Unit), range bandFun)
    have h : ((⋃ c ∈ {c : Fin 2 | c ∈ (∅ : Set (Fin 2)) ∧ iKind c ≠ .leaf},
        range (iPiece c)) ∪ ⋃ e ∈ (univ : Set Unit), range bandFun) = range bandFun := by
      simp [iUnion_const]
    rw [h]
    infer_instance

/-- Test object: the leaf about `-2` of the I-clasper together with the edge, a subtree with
exactly one end (on the other leaf).
Catalogue: qt-def-subtree-of-a-clasper. -/
def leafEdgeSubtree : iClasper.Subtree where
  constituents := ({0} : Set (Fin 2))
  edges := univ
  kind_ne_box _ _ := by simp [iClasper, iKind]
  edge_mem _ _ := trivial
  isConnected := by
    change IsConnected ((⋃ c ∈ ({0} : Set (Fin 2)), range (iPiece c)) ∪
      ⋃ e ∈ (univ : Set Unit), range bandFun)
    have h : ((⋃ c ∈ ({0} : Set (Fin 2)), range (iPiece c)) ∪
        ⋃ e ∈ (univ : Set Unit), range bandFun) = range (iPiece 0) ∪ range bandFun := by
      simp [iUnion_const]
    rw [h]
    obtain ⟨p, hb, hp⟩ := band_inter_piece 0
    exact IsConnected.union ⟨p, hp, hb⟩ (isConnected_range (by fun_prop))
      (isConnected_range continuous_bandFun)
  simplyConnected := by
    change SimplyConnectedSpace ↥((⋃ c ∈ {c : Fin 2 | c ∈ ({0} : Set (Fin 2)) ∧
      iKind c ≠ .leaf}, range (iPiece c)) ∪ ⋃ e ∈ (univ : Set Unit), range bandFun)
    have h : ((⋃ c ∈ {c : Fin 2 | c ∈ ({0} : Set (Fin 2)) ∧ iKind c ≠ .leaf},
        range (iPiece c)) ∪ ⋃ e ∈ (univ : Set Unit), range bandFun) = range bandFun := by
      simp [iKind, iUnion_const]
    rw [h]
    infer_instance

/-- Test point: `1` in the leaf model, the annulus `½ ≤ ‖z‖ ≤ 1`. -/
def oneLeafPoint : (iKind 0).model :=
  ⟨1, by show 1 / 2 ≤ ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ ≤ 1; norm_num⟩

/-- Value check for `surfaceOf`: the surface of the whole I-clasper contains `(-1, 0)` (a point of
the leaf about `-2`) and misses `(0, 1)` (the clasper lies at height `0`), so it is neither `∅`
nor `univ`.
Catalogue: qt-def-subtree-of-a-clasper. -/
theorem surfaceOf_iClasper_test :
    ((-1 : ℂ), (0 : ℝ)) ∈ surfaceOf iClasper univ univ ∧
      ((0 : ℂ), (1 : ℝ)) ∉ surfaceOf iClasper univ univ := by
  constructor
  · refine Or.inl (mem_iUnion₂.2 ⟨(0 : Fin 2), mem_univ _, oneLeafPoint, ?_⟩)
    show (BasicClasper.center 0 + (1 : ℂ), (0 : ℝ)) = ((-1 : ℂ), (0 : ℝ))
    have c0 : BasicClasper.center 0 = -2 := rfl
    rw [c0]
    norm_num
  · intro h
    rcases h with h | h
    · obtain ⟨c, -, z, hz⟩ := mem_iUnion₂.1 h
      have h2 := congrArg Prod.snd hz
      change (0 : ℝ) = 1 at h2
      norm_num at h2
    · obtain ⟨e, -, p, hp⟩ := mem_iUnion₂.1 h
      have h2 := congrArg Prod.snd hp
      change (0 : ℝ) = 1 at h2
      norm_num at h2

/-- Value check for `IsInputEnd`: neither end of the I-clasper's edge is an input end (both lie on
leaves, not on boxes), so `IsInputEnd` is not identically `True`; the I-clasper has no box, so the
positive direction is not reachable here.
Catalogue: qt-def-input-subtree. -/
theorem not_isInputEnd_iClasper_test :
    ¬ IsInputEnd iClasper ((), false) ∧ ¬ IsInputEnd iClasper ((), true) := by
  constructor
  · rintro ⟨h, -⟩
    exact absurd h (by simp [iClasper, iKind])
  · rintro ⟨h, -⟩
    exact absurd h (by simp [iClasper, iKind])

/-- Value check for `endArc`: the arc at the end `((), false)` of the I-clasper's band contains the
band's corner `bandFun (0, 0)` and not the opposite corner `bandFun (1, 0)`, so it is neither `∅`
nor `univ` nor the whole band.
Catalogue: qt-con-zip-construction-claspers. -/
theorem endArc_iClasper_test :
    bandFun (0, 0) ∈ endArc iClasper ((), false) ∧
      bandFun (1, 0) ∉ endArc iClasper ((), false) := by
  refine ⟨⟨0, rfl⟩, ?_⟩
  rintro ⟨t, ht⟩
  have ht' : bandFun (0, t) = bandFun (1, 0) := ht
  have h := congrArg (fun p : I × I => (p.1 : ℝ)) (bandFun_injective ht')
  norm_num at h

/-- Value check for `ends`: the subtree made of the leaf about `-2` and the edge has exactly one
end, the end of the edge on the other leaf (not `∅`, not `univ`).
Catalogue: qt-def-subtree-of-a-clasper. -/
theorem ends_leafEdgeSubtree_test :
    Subtree.ends leafEdgeSubtree = {((), true)} := by
  ext ⟨⟨⟩, b⟩
  cases b
  · refine ⟨fun h => absurd (mem_singleton (0 : Fin 2)) h.2, fun h => ?_⟩
    exact (Bool.false_ne_true (congrArg Prod.snd h)).elim
  · refine ⟨fun _ => rfl, fun _ => ⟨mem_univ _, ?_⟩⟩
    show (1 : Fin 2) ∉ ({0} : Set (Fin 2))
    simp

/-- Value check for `IsStrict`: the edge of the I-clasper alone is strict, the whole I-clasper
(two leaves) is not, so `IsStrict` is neither identically `True` nor identically `False`.
Catalogue: qt-def-strict-subtree. -/
theorem isStrict_test :
    Subtree.IsStrict edgeSubtree ∧ ¬ Subtree.IsStrict iSubtree_prepWitness := by
  refine ⟨fun c hc => by simp [edgeSubtree] at hc, fun h => h (0 : Fin 2) (mem_univ _) rfl⟩

/-- Value check for `degree`: a subtree whose only constituent is a node has degree `½`, not the
junk value `0`.
Catalogue: qt-def-degree-of-a-strict-subtree. -/
theorem degree_of_node (T : G.Subtree) (c : G.Constituent)
    (hT : T.constituents = {c}) (hc : G.kind c = .node) : Subtree.degree T = 1 / 2 := by
  have e : {c' // c' ∈ T.constituents ∧ (G.kind c' = .diskLeaf ∨ G.kind c' = .node)} ≃
      ({c} : Set G.Constituent) :=
    Equiv.subtypeEquivRight fun c' => by
      rw [hT, mem_singleton_iff]
      constructor
      · exact fun h => h.1
      · rintro rfl
        exact ⟨rfl, Or.inr hc⟩
  rw [Subtree.degree, Nat.card_congr e, Nat.card_unique]
  norm_num

/-- Value check for `IsInput`: the whole I-clasper (no ends) is an input subtree, the leaf-and-edge
subtree (its one end on a leaf) is not, so `IsInput` is neither identically `True` nor `False`.
Catalogue: qt-def-input-subtree. -/
theorem isInput_test :
    Subtree.IsInput iSubtree_prepWitness ∧ ¬ Subtree.IsInput leafEdgeSubtree := by
  constructor
  · rintro x ⟨-, hx⟩
    exact (hx (mem_univ _)).elim
  · intro h
    obtain ⟨hb, -⟩ := h ((), true) (by rw [ends_leafEdgeSubtree_test]; exact mem_singleton _)
    exact absurd hb (by simp [iClasper, iKind])

/-- Value check for `IsOutputAt`: the leaf-and-edge subtree has exactly one end, but on a leaf, so
it is an output subtree at neither constituent (`IsOutputAt` is not identically `True`); the
I-clasper has no box, so the positive direction is not reachable here.
Catalogue: qt-def-output-subtree. -/
theorem not_isOutputAt_test :
    ¬ Subtree.IsOutputAt leafEdgeSubtree (0 : Fin 2) ∧
      ¬ Subtree.IsOutputAt leafEdgeSubtree (1 : Fin 2) :=
  ⟨fun ⟨h, _⟩ => absurd h (by simp [iClasper, iKind]),
    fun ⟨h, _⟩ => absurd h (by simp [iClasper, iKind])⟩

/-- Value check for `IsMarking`: on the I-clasper the empty set is a marking and the end
`((), true)` (on a leaf) is not, so `IsMarking` is neither identically `True` nor `False`.
Catalogue: qt-def-marking-on-a-clasper. -/
theorem isMarking_test :
    IsMarking iClasper ∅ ∧ ¬ IsMarking iClasper {((), true)} := by
  refine ⟨isMarking_empty iClasper, fun h => ?_⟩
  obtain ⟨⟨hb, -⟩, -⟩ := h.1 ((), true) (mem_singleton _)
  exact absurd hb (by simp [iClasper, iKind])

/-- Value check for `IsGood`: the whole I-clasper is an input subtree but not strict, and the
leaf-and-edge subtree is not an input subtree, so neither is good (`IsGood` is not identically
`True`); no subtree of the I-clasper is good, so the positive direction is not reachable here.
Catalogue: qt-def-good-input-subtree-adjacent-output-subtree. -/
theorem not_isGood_test :
    ¬ Subtree.IsGood iSubtree_prepWitness ∧ ¬ Subtree.IsGood leafEdgeSubtree :=
  ⟨fun h => isStrict_test.2 h.2.1, fun h => isInput_test.2 h.1⟩

/-- Value check for `IsAdjacent`: the leaf-and-edge subtree is not adjacent to the whole
I-clasper (`IsAdjacent` is not identically `True`); the I-clasper has no box, so the positive
direction is not reachable here.
Catalogue: qt-def-good-input-subtree-adjacent-output-subtree. -/
theorem not_isAdjacent_test :
    ¬ Subtree.IsAdjacent iSubtree_prepWitness leafEdgeSubtree :=
  fun h => not_isGood_test.1 h.1

/-- Value check for `IsSimple`: the edge of the I-clasper alone is simple, the whole I-clasper
(not strict) is not, so `IsSimple` is neither identically `True` nor identically `False`.
Catalogue: qt-def-e-simple-input-subtree. -/
theorem isSimple_test :
    Subtree.IsSimple edgeSubtree ∧ ¬ Subtree.IsSimple iSubtree_prepWitness :=
  ⟨⟨isStrict_test.1, fun c hc => by simp [edgeSubtree] at hc⟩,
    fun h => isStrict_test.2 h.1⟩

/-- Value check for `IsESimple`: the whole I-clasper is not e-simple (it is not good), so
`IsESimple` is not identically `True`; no subtree of the I-clasper is good, so the positive
direction is not reachable here.
Catalogue: qt-def-e-simple-input-subtree. -/
theorem not_isESimple_test : ¬ Subtree.IsESimple iSubtree_prepWitness :=
  fun h => not_isGood_test.1 h.1

/-- Value check for `eDegree`: a subtree whose only constituent is a node has e-degree at least
`½`, so not the junk value `0`.
Catalogue: qt-def-degree-of-a-strict-subtree. -/
theorem eDegree_node (T : G.Subtree) (c : G.Constituent)
    (hT : T.constituents = {c}) (hc : G.kind c = .node) : 1 / 2 ≤ Subtree.eDegree T := by
  have h := T.degree_le_eDegree
  rwa [degree_of_node T c hT hc] at h

/-- Value check for `ZipStep`: no zip step starts from the I-clasper marked at the end
`((), true)` (it lies on a leaf, with no output subtree), whatever the move schemas, so
`ZipStep` is not identically `True`; the I-clasper has no box, so the positive direction is not
reachable here.
Catalogue: qt-con-zip-construction-claspers. -/
theorem not_zipStep_test (mv : Fin 12 → Set (MovePicture × MovePicture))
    (mk : Set (MovePicture × MovePicture × Set SkeinCube × Set SkeinCube))
    (ob : ManifoldOrientation 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)) (t : Σ G' : Clasper emptyLink, Set (G'.Edge × Bool)) :
    ¬ ZipStep mv mk ob ⟨iClasper, {((), true)}⟩ t := by
  rintro ⟨e, -, T, ⟨h, -⟩, -⟩
  exact absurd h (by simp [iClasper, iKind])

/-- Value check for `IsZip`: the I-clasper is a zip of itself on the empty marking, and nothing is
a zip of it on `{((), true)}` (not a marking), so `IsZip` is neither identically `True` nor
identically `False`.
Catalogue: qt-con-zip-construction-claspers. -/
theorem isZip_test (mv : Fin 12 → Set (MovePicture × MovePicture))
    (mk : Set (MovePicture × MovePicture × Set SkeinCube × Set SkeinCube))
    (ob : ManifoldOrientation 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)) :
    IsZip iClasper mv mk ob ∅ iClasper ∧ ¬ IsZip iClasper mv mk ob {((), true)} iClasper :=
  ⟨isZip_empty_self mv mk ob iClasper, fun h => isMarking_test.2 h.1⟩

/-- Value check for `oneInputBoxes`: a box `c` is a one-input box of `({c}, ∅)` and not of
`({c}, univ)`, so the value is neither `∅` nor `univ`.
Catalogue: qt-def-smoothing-of-a-clasper-subgraph. -/
theorem box_mem (c : G.Constituent) (hc : G.kind c = .box) :
    c ∈ oneInputBoxes G {c} ∅ ∧ c ∉ oneInputBoxes G {c} univ := by
  refine ⟨⟨mem_singleton c, hc, ?_⟩, fun h => ?_⟩
  · obtain ⟨x, hx⟩ := exists_target_eq G c
    exact ⟨x, hx, fun h => h⟩
  · obtain ⟨-, -, x, -, hx⟩ := h
    exact hx (mem_univ _)

/-- Value check for `IsSmoothingSDiff`: `iClasper ⊖ ∅` is the I-clasper and not the empty clasper
(which has no edge), so `IsSmoothingSDiff` is neither identically `True` nor `False`.
Catalogue: qt-not-g-y-notation. -/
theorem isSmoothingSDiff_test :
    IsSmoothingSDiff iClasper ∅ ∅ iClasper ∧
      ¬ IsSmoothingSDiff iClasper ∅ ∅ (SubtreeSanity.empty emptyLink) := by
  refine ⟨isSmoothingSDiff_empty iClasper, fun h => ?_⟩
  unfold IsSmoothingSDiff at h
  simp only [compl_empty] at h
  have h5 := h.2.2.2.2.1
  rw [oneInputBoxes_univ, ncard_empty, add_zero, ncard_univ] at h5
  change Nat.card Empty = Nat.card Unit at h5
  simp at h5

end SubtreeSanity.IOracle

end Clasper
