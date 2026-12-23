/-
Tests for embedded tangle diagrams and trivial arcs.
-/
import Canon.Published2.TangleDiagram.Embedded
import Canon.Skein.SimpleIncreasingClasses
import Canon.Lemmas.Skein.HalfPlaneDiagramLoops
import Canon.Lemmas.Links2.TangleDiagram.NestedArcs

/-!
# Tests for embedded tangle diagrams and trivial arcs

Embedded diagrams.  A tangle stands over an embedded diagram exactly when it is swept out by
vertical bands in general position that run through every point of the surface at most once.
Examples: the empty tangle, the round loop and the U-turn of the half-plane, the arc across the
strip, and the diagrams of Lê's basis.  Non-examples: two crossing arches, which have one double
point; and the flat loop, which has no double point but whose framing is not vertical.

Trivial arcs.  The notion agrees with the condition on the arcs of a simple tangle diagram
(`Skein.IsTrivialArcOf`) as soon as the arc misses the other components.  The end points of a
trivial arc lie on one boundary edge; an arc that is trivial among more components is trivial
among fewer; the direction in which the arc is run through does not matter.  Of two nested arcs
of parabola in the half-plane the inner one is trivial and the outer one is not, since the inner
one is in its way.  The arc across the strip is not trivial.
-/

namespace Published2.TangleDiagram.Test

open scoped Manifold ContDiff

open Set Skein NestedArcs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-! ### Embedded diagrams -/

section Embedded

variable {X : Set S} {L : Type*}

/-- **The projection is injective.**  A tangle stands over an embedded diagram exactly when it is
swept out by vertical bands in general position whose cores run through every point of the
surface at most once. -/
theorem isEmbedded_iff (T : StatedTangle I X L) :
    IsEmbedded T ↔ ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
      (σ : Fin m → Bool → L), IsDiagramPosition I X c a ∧
        T.1 = (bandSystemSet c a, bandEnds a σ) ∧
        ∀ κ κ', ∀ t ∈ coreDomain n m κ, ∀ t' ∈ coreDomain n m κ',
          coreShadow c a κ t = coreShadow c a κ' t' → (κ, t) = (κ', t') := by
  constructor
  · rintro ⟨⟨n, m, c, a, σ, h, e⟩, hT⟩
    refine ⟨n, m, c, a, σ, h, e, fun κ κ' t ht t' ht' he => ?_⟩
    by_contra hne
    rw [h.doublePoints_eq (congrArg Prod.fst e)] at hT
    exact hT.subset ⟨κ, κ', t, ht, t', ht', hne, he, rfl⟩
  · rintro ⟨n, m, c, a, σ, h, e, hinj⟩
    refine ⟨⟨n, m, c, a, σ, h, e⟩, ?_⟩
    rw [h.doublePoints_eq (congrArg Prod.fst e)]
    refine eq_empty_of_forall_notMem ?_
    rintro z ⟨κ, κ', t, ht, t', ht', hne, hz, hz'⟩
    exact hne (hinj κ κ' t ht t' ht' (hz.trans hz'.symm))

/-- The empty tangle stands over an embedded diagram, the empty one. -/
theorem isEmbedded_empty : IsEmbedded (StatedTangle.empty I X L) := by
  refine ⟨isInDiagramPosition_empty, eq_empty_of_forall_notMem ?_⟩
  rintro z ⟨h₁, h, h₂, -, -, hm, -⟩
  exact hm

/-- **Lê's basis.**  The diagrams whose classes form the set `B(S)` of Lê are embedded. -/
theorem isEmbedded_of_isSimpleIncreasing [IsManifold I ∞ S] {o : Manifold.Orientation I S}
    {D : PositiveDiagram o} (h : D.IsSimpleIncreasing) : IsEmbedded D.1 :=
  ⟨D.2.1, h.1⟩

/-- Over every point of the diagram of a tangle in diagram position there are at least two points
of the tangle, since its bands are vertical. -/
theorem exists_ne_of_isDiagramPosition {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsDiagramPosition I X c a) {p : S × ℝ}
    (hp : p ∈ bandSystemSet c a) :
    ∃ q ∈ bandSystemSet c a, ∃ q' ∈ bandSystemSet c a, q.1 = q'.1 ∧ q ≠ q' := by
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h1' : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  rcases hp with ⟨i, s, t, -, -⟩ | hp
  · refine ⟨c i (s, 1), Or.inl ⟨i, s, 1, by norm_num, rfl⟩, c i (s, -1),
      Or.inl ⟨i, s, -1, by norm_num, rfl⟩, ?_, fun e => ?_⟩
    · rw [h.2.1 i s 1 h1, h.2.1 i s (-1) h1']
    · have := (h.1.1.1.2.2.2.1 i i s 1 s (-1) (by norm_num) (by norm_num) e).2.1
      norm_num at this
  · obtain ⟨j, q, hq, -⟩ := mem_iUnion.1 hp
    have m1 : (q.1, (1 : ℝ)) ∈ bandRect := ⟨hq.1, h1⟩
    have m2 : (q.1, (-1 : ℝ)) ∈ bandRect := ⟨hq.1, h1'⟩
    refine ⟨a j (q.1, 1), Or.inr (mem_iUnion.2 ⟨j, _, m1, rfl⟩), a j (q.1, -1),
      Or.inr (mem_iUnion.2 ⟨j, _, m2, rfl⟩), ?_, fun e => ?_⟩
    · rw [h.2.2.1 j _ m1, h.2.2.1 j _ m2]
    · have := congrArg Prod.snd (h.1.1.2.2.2.1 j j _ m1 _ m2 e).2
      norm_num at this

end Embedded

/-- A closed curve: the round loop of the half-plane stands over an embedded diagram. -/
theorem isEmbedded_roundLoop (L : Type*) : IsEmbedded (roundLoop L) := by
  refine ⟨isInDiagramPosition_roundLoop, eq_empty_of_forall_notMem ?_⟩
  rintro z ⟨h₁, h, h₂, hlt, hlt', hm, hn, hm'⟩
  have key : (roundLoop L).1.1 = {p | ∃ t, p.1 = morphCurve 1 t ∧ |p.2 - 0| ≤ |1 / 2|} := by
    rw [← bandSet_verticalBand_fin_one (morphCurve 1) (fun _ => 0), ← roundLoop_band_eq]
    rfl
  rw [key] at hm hn hm'
  obtain ⟨t, ht, h1⟩ := hm
  obtain ⟨-, -, h2⟩ := hm'
  refine hn ⟨t, ht, ?_⟩
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- An arc: the U-turn of the half-plane stands over an embedded diagram. -/
theorem isEmbedded_uTurn {h₀ h₁ : ℝ} (hh : 1 < |h₀ - h₁|) {L : Type*} (ε₀ ε₁ : L) :
    IsEmbedded (uTurnTangle h₀ h₁ hh ε₀ ε₁) :=
  ⟨isInDiagramPosition_uTurn hh ε₀ ε₁,
    ((isDiagramPosition_uTurn hh).doublePoints_eq rfl).trans coreDoublePoints_uTurn⟩

/-- An arc: the arc across the strip stands over an embedded diagram. -/
theorem isEmbedded_stripTangle {h₀ h₁ r : ℝ} (hr : 0 < r) {L : Type*} (ε₀ ε₁ : L) :
    IsEmbedded (stripTangle h₀ h₁ r hr ε₀ ε₁) :=
  ⟨isInDiagramPosition_stripTangle hr ε₀ ε₁,
    ((isDiagramPosition_stripPath hr).doublePoints_eq rfl).trans coreDoublePoints_stripPath⟩

/-- **A crossing.**  The tangle of two crossing arches of the half-plane stands over a diagram with
one double point, which is not embedded. -/
theorem not_isEmbedded_archPair : ¬ IsEmbedded (ArchPair.tangle fun _ _ => ()) := fun h => by
  have h' := h.2
  rw [ArchPair.doublePoints_tangle] at h'
  exact singleton_ne_empty _ h'

/-- **The framing.**  The flat loop of the thickened half-plane lies in a horizontal plane.  It has
no double points, but its framing is not vertical, so that it does not stand over a diagram. -/
theorem not_isEmbedded_flatLoop : ¬ IsEmbedded (flatLoop Unit) := by
  have key : ∀ p ∈ (flatLoop Unit).1.1, p.2 = 0 := by
    rw [flatLoop_bands]
    rintro _ ⟨q, hq, rfl⟩
    exact hq.1
  rintro ⟨⟨n, m, c, a, σ, h, e⟩, -⟩
  have e1 : (flatLoop Unit).1.1 = bandSystemSet c a := congrArg Prod.fst e
  have hp : (flatLoop Unit).1.1.Nonempty := ⟨_, 0, 0, 0, by norm_num, rfl⟩
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq, q', hq', hqq', hne⟩ := exists_ne_of_isDiagramPosition h (e1 ▸ hp)
  rw [← e1] at hq hq'
  exact hne (Prod.ext hqq' ((key q hq).trans (key q' hq').symm))

/-! ### Trivial arcs -/

section Trivial

variable {R : Set S} {γ : unitInterval → S}

/-- **The condition of a simple diagram.**  When the arc `γ` misses the other components, which
cover `R`, it is trivial exactly when it is a trivial arc of the diagram `R ∪ range γ` in the sense
of `Skein.IsTrivialArcOf`, the condition that occurs in `Skein.IsSimpleTangleDiagram`. -/
theorem isTrivialArc_iff (hR : Disjoint R (range γ)) :
    IsTrivialArc I R γ ↔ IsTrivialArcOf I (R ∪ range γ) γ := by
  constructor
  · rintro ⟨x, y, p, q, hp, ⟨F⟩, b, hb⟩
    refine ⟨fun z => F z, continuous_subtype_val.comp F.continuous, fun t => ?_, fun s => ⟨?_, ?_⟩,
      fun z hz => hz.resolve_left (F z).2, b, fun t => ?_⟩
    · rw [← hp]
      exact congrArg Subtype.val (F.apply_zero t)
    · rw [← hp]
      exact congrArg Subtype.val ((F.source s).trans p.source.symm)
    · rw [← hp]
      exact congrArg Subtype.val ((F.target s).trans p.target.symm)
    · have e : F (1, t) = q t := F.apply_one t
      change (F (1, t) : S) ∈ _
      rw [e]
      exact hb t
  · rintro ⟨h, hc, h0, hends, havoid, b, hb⟩
    have hn : ∀ z, h z ∈ Rᶜ := fun z hz =>
      disjoint_left.1 hR hz (havoid z (Or.inl hz))
    have hc' : Continuous fun z => (⟨h z, hn z⟩ : ↥Rᶜ) := hc.subtype_mk hn
    refine ⟨⟨h (0, 0), hn _⟩, ⟨h (0, 1), hn _⟩,
      ⟨⟨fun t => ⟨h (0, t), hn _⟩, hc'.comp (by fun_prop : Continuous fun t : unitInterval =>
        ((0 : unitInterval), t))⟩, rfl, rfl⟩,
      ⟨⟨fun t => ⟨h (1, t), hn _⟩, hc'.comp (by fun_prop : Continuous fun t : unitInterval =>
        ((1 : unitInterval), t))⟩, ?_, ?_⟩, h0, ⟨⟨⟨⟨fun z => ⟨h z, hn z⟩, hc'⟩, fun t => rfl,
        fun t => rfl⟩, ?_⟩⟩, b, hb⟩
    · exact Subtype.ext ((hends 1).1.trans (hends 0).1.symm)
    · exact Subtype.ext ((hends 1).2.trans (hends 0).2.symm)
    · rintro s t (rfl | rfl)
      · exact Subtype.ext ((hends s).1.trans (hends 0).1.symm)
      · exact Subtype.ext ((hends s).2.trans (hends 0).2.symm)

/-- The end points of a trivial arc lie on one boundary edge. -/
theorem mem_edge_of_isTrivialArc (h : IsTrivialArc I R γ) :
    γ 0 ∈ I.boundary S ∧ γ 1 ∈ connectedComponentIn (I.boundary S) (γ 0) := by
  obtain ⟨x, y, p, q, hp, -, b, hb⟩ := h
  have h0 := hb 0
  have h1 := hb 1
  rw [q.source, ← p.source, hp] at h0
  rw [q.target, ← p.target, hp] at h1
  rw [connectedComponentIn_eq h0] at h1
  exact ⟨connectedComponentIn_subset _ _ h0, h1⟩

/-- An arc that is trivial among more components is trivial among fewer. -/
theorem isTrivialArc_mono {R' : Set S} (hR : R' ⊆ R) (h : IsTrivialArc I R γ) :
    IsTrivialArc I R' γ := by
  obtain ⟨x, y, p, q, hp, hpq, b, hb⟩ := h
  let f : C(↥Rᶜ, ↥R'ᶜ) := ⟨inclusion (compl_subset_compl.2 hR), continuous_inclusion _⟩
  exact ⟨f x, f y, p.map f.continuous, q.map f.continuous, hp, hpq.map f, b, hb⟩

/-- The direction in which an arc is run through does not matter. -/
theorem isTrivialArc_symm (h : IsTrivialArc I R γ) :
    IsTrivialArc I R fun t => γ (unitInterval.symm t) := by
  obtain ⟨x, y, p, q, hp, hpq, b, hb⟩ := h
  exact ⟨y, x, p.symm, q.symm, fun t => hp _, hpq.symm₂, b, fun t => hb _⟩

end Trivial

/-- The arc across the strip, the bigon, is not trivial: it joins two different boundary edges. -/
theorem not_isTrivialArc_strip :
    ¬ IsTrivialArc ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∅ fun t : unitInterval => stripPath t := fun h =>
  connectedComponentIn_boundary_strip_ne
    (by simpa using connectedComponentIn_eq (mem_edge_of_isTrivialArc h).2)

/-- **Nested arcs.**  The arcs of the parabolas `x₀ = r² - x₁²` in the half-plane, for positive
`r`, are nested.  Of two of them the inner one is trivial and the outer one is not: it can be moved
into the boundary line only across the inner one. -/
theorem isTrivialArc_arc_iff {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IsTrivialArc (𝓡∂ 2) (range (arc s)) (arc r) ↔ r < s := by
  constructor
  · rintro ⟨x, y, p, q, hp, -, b, hb⟩
    by_contra hlt
    obtain ⟨t, ht⟩ := exists_mem_range_arc hs (not_lt.1 hlt)
      (continuous_subtype_val.comp q.continuous) (fun t => connectedComponentIn_subset _ _ (hb t))
      (by rw [Function.comp_apply, q.source, ← p.source, hp])
      (by rw [Function.comp_apply, q.target, ← p.target, hp])
    exact (q t).2 ht
  · intro hrs
    refine (isTrivialArc_iff (disjoint_right.2 ?_)).2
      ⟨push r, continuous_push r, fun t => rfl, push_ends r,
        fun z hz => hz.resolve_left (push_notMem_range_arc hr hrs z), _, push_one_mem r⟩
    rintro _ ⟨t, rfl⟩
    exact push_notMem_range_arc hr hrs (0, t)

/-- The arc of the parabola `x₀ = 4 - x₁²` is not trivial above the arc of `x₀ = 1 - x₁²`. -/
theorem not_isTrivialArc_outer : ¬ IsTrivialArc (𝓡∂ 2) (range (arc 1)) (arc 2) := by
  rw [isTrivialArc_arc_iff two_pos one_pos]
  norm_num

end Published2.TangleDiagram.Test
