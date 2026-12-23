/-
Tests for the gluing of stated tangles.
-/
import Canon.Skein.TangleGluing
import Canon.Lemmas.Skein.StripGluing
import Canon.Skein.TangleMonoid
import Canon.Lemmas.Skein.TangleEndOrder
import Canon.Lemmas.Skein.TangleStates
import Canon.Surface.EdgeGluing
import Canon.Surface.EdgeGluing.Sanity

/-!
# Tests for `Skein.StatedTangle.IsGluing` and `Skein.StatedTangle.IsSelfGluing`

* The gluing of the surfaces: in a gluing the two maps are injective, cover the glued surface and
  meet only along boundary points; the strip `[0, 1] × ℝ` is glued from two strips by the maps
  onto its halves, and from the disjoint union of two strips by the induced map; the identity
  maps glue nothing, and two maps onto the same half do not glue.
* The link with `Surface.IsEdgeGluing`: the projection of a gluing of two boundary edges of an
  oriented smooth surface glues two boundary components in the sense used here; a gluing of a
  boundary edge of one oriented surface to a boundary edge of another one, compatible with the
  orientations, glues the two surfaces in the sense used here.  A real example with
  orientations: two half-planes glued to the plane.
* The link with the gluings of triangulated surfaces (`Surface.IdealTriangulation.Gluing`,
  `Surface.IdealTriangulation.SelfGluing`): their maps glue boundary components in the sense
  used here, so along them the relations are the conditions on the tangles alone; the states of
  the pieces agree with the state of the glued tangle over the edges that are not glued, and
  with each other over the glued edge, where the glued tangle has no end.
* Finiteness: with finitely many labels, only finitely many pairs of stated tangles glue to a
  given one, so the sums over compatible states are finite sums.
* Properties: the two pieces of a gluing can be exchanged; the band sets of the pieces are
  determined by the glued tangle; the glued tangle, with its state, is determined by the pieces;
  the two pieces cross the glued edge at the same points, which are ends of both, with the same
  label; the empty tangles glue; a gluing of two pieces is a self-gluing of their disjoint union.
* Real examples, given by equations: the arc across the strip `[0, 1] × ℝ` is obtained by gluing
  the arcs across its two halves, and also by gluing to itself the tangle of these two arcs in
  the disjoint union of two strips; in both cases the states are compatible exactly when the
  outer labels agree with those of the glued arc and the two labels at the glued ends are equal,
  so with two labels there are exactly two compatible pairs of states.  The lifts of the arc
  along the cut of the strip into two strips are listed: the pairs of half arcs with one common
  label at the two new ends, one for each label and no other, so a sum over the lifts of the arc
  is a sum over the labels.  Each of the two clauses on the labels is needed: the pairs that keep
  the old labels satisfy every clause but the one on the glued ends, and the pairs with a common
  new label satisfy every clause but the one on the old ends.
* Things that fail: two pieces whose labels differ at the glued ends, for a gluing and for a
  self-gluing; a piece with another label at an outer end; the glued arc itself taken as both
  pieces; any tangles along the identity map.
-/

namespace Skein.TangleGluingSanity

open scoped Manifold ContDiff
open Set

universe u

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S S₁ S₂ : Type u} [TopologicalSpace S] [ChartedSpace H S]
  [TopologicalSpace S₁] [ChartedSpace H S₁] [TopologicalSpace S₂] [ChartedSpace H S₂]
  {X : Set S} {L : Type*}

/-- The ends of a stated tangle lie over its end locus. -/
theorem fst_mem_of_mem_ends (T : StatedTangle I X L) {l : L} {p : S × ℝ} (hp : p ∈ T.1.2 l) :
    p.1 ∈ X := by
  obtain ⟨n, m, c, a, σ, h, -, he⟩ := T.2
  rw [he] at hp
  obtain ⟨j, s, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := hp
  · exact (h.2.1 j 0 (by simp) s hs).1
  · exact (h.2.1 j 1 (by simp) s hs).1

/-! ### The gluing of the surfaces -/

omit [ChartedSpace H S] in
/-- Gluing two surfaces along a boundary component of each is symmetric in the two pieces. -/
theorem isBoundaryGluing_comm {j₁ : S₁ → S} {j₂ : S₂ → S} :
    IsBoundaryGluing I j₁ j₂ ↔ IsBoundaryGluing I j₂ j₁ := by
  constructor
  · rintro ⟨h₁, h₂, hc, x₁, hx₁, x₂, hx₂, e₁, e₂⟩
    exact ⟨h₂, h₁, by rw [union_comm]; exact hc, x₂, hx₂, x₁, hx₁, by rw [inter_comm]; exact e₂,
      by rw [inter_comm]; exact e₁⟩
  · rintro ⟨h₁, h₂, hc, x₁, hx₁, x₂, hx₂, e₁, e₂⟩
    exact ⟨h₂, h₁, by rw [union_comm]; exact hc, x₂, hx₂, x₁, hx₁, by rw [inter_comm]; exact e₂,
      by rw [inter_comm]; exact e₁⟩

/-- In a gluing of stated tangles the two maps glue the surfaces: each is injective, and together
they cover the glued surface. -/
theorem injective_of_isGluing {j₁ : S₁ → S} {j₂ : S₂ → S} {T : StatedTangle I (I.boundary S) L}
    {T₁ : StatedTangle I (I.boundary S₁) L} {T₂ : StatedTangle I (I.boundary S₂) L}
    (h : StatedTangle.IsGluing j₁ j₂ T T₁ T₂) :
    Function.Injective j₁ ∧ Function.Injective j₂ ∧ range j₁ ∪ range j₂ = univ :=
  ⟨h.1.1.injective, h.1.2.1.injective, h.1.2.2.1⟩

/-- In a gluing of stated tangles the two pieces of the surface meet only along their
boundaries: a point of `S₁` and a point of `S₂` with the same image are boundary points. -/
theorem mem_boundary_of_isGluing {j₁ : S₁ → S} {j₂ : S₂ → S} {T : StatedTangle I (I.boundary S) L}
    {T₁ : StatedTangle I (I.boundary S₁) L} {T₂ : StatedTangle I (I.boundary S₂) L}
    (h : StatedTangle.IsGluing j₁ j₂ T T₁ T₂) {z₁ : S₁} {z₂ : S₂} (e : j₁ z₁ = j₂ z₂) :
    z₁ ∈ I.boundary S₁ ∧ z₂ ∈ I.boundary S₂ := by
  obtain ⟨⟨h₁, h₂, -, x₁, -, x₂, -, e₁, e₂⟩, -⟩ := h
  have hmem : j₁ z₁ ∈ range j₁ ∩ range j₂ := ⟨⟨z₁, rfl⟩, ⟨z₂, e.symm⟩⟩
  constructor
  · rw [e₁] at hmem
    obtain ⟨a, ha, ea⟩ := hmem
    rw [← h₁.injective ea]
    exact connectedComponentIn_subset _ _ ha
  · rw [e₂] at hmem
    obtain ⟨b, hb, eb⟩ := hmem
    rw [← h₂.injective (eb.trans e)]
    exact connectedComponentIn_subset _ _ hb

omit [ChartedSpace H S] in
/-- Two maps that glue two surfaces along a boundary component of each induce a map that glues
the disjoint union to itself. -/
theorem isBoundarySelfGluing_sumElim {j₁ : S₁ → S} {j₂ : S₂ → S}
    (h : IsBoundaryGluing I j₁ j₂) : IsBoundarySelfGluing I (Sum.elim j₁ j₂) :=
  sumElim_boundarySelfGluing h

/-- The identity map glues nothing: it does not glue two boundary components to each other. -/
theorem not_isBoundarySelfGluing_id : ¬ IsBoundarySelfGluing I (id : S → S) := by
  rintro ⟨-, x₁, hx₁, x₂, hx₂, hne, e, -⟩
  exact not_boundarySelfGluing_id ⟨x₁, hx₁, x₂, hx₂, hne, e⟩

omit [ChartedSpace H S] in
/-- A map that glues two boundary components to each other is not injective: the two components
are different and have the same image. -/
theorem not_injective_of_isBoundarySelfGluing {j : S₁ → S} (h : IsBoundarySelfGluing I j) :
    ¬ Function.Injective j := by
  obtain ⟨-, x₁, hx₁, x₂, hx₂, hne, e, -⟩ := h
  intro hj
  have hmem : j x₂ ∈ j '' connectedComponentIn (I.boundary S₁) x₁ := by
    rw [e]
    exact ⟨x₂, mem_connectedComponentIn hx₂, rfl⟩
  obtain ⟨a, ha, ea⟩ := hmem
  exact hne (hj ea ▸ ha)

/-! ### Properties of the gluing of tangles -/

/-- The two pieces of a gluing play symmetric roles. -/
theorem isGluing_comm {j₁ : S₁ → S} {j₂ : S₂ → S} {T : StatedTangle I (I.boundary S) L}
    {T₁ : StatedTangle I (I.boundary S₁) L} {T₂ : StatedTangle I (I.boundary S₂) L} :
    StatedTangle.IsGluing j₁ j₂ T T₁ T₂ ↔ StatedTangle.IsGluing j₂ j₁ T T₂ T₁ := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    exact ⟨isBoundaryGluing_comm.1 h0, h2, h1, h4, h3,
      fun l p₂ p₁ e e' => (h5 l p₁ p₂ e.symm e'.symm).symm⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    exact ⟨isBoundaryGluing_comm.1 h0, h2, h1, h4, h3,
      fun l p₁ p₂ e e' => (h5 l p₂ p₁ e.symm e'.symm).symm⟩

/-- A point of a piece belongs to the piece exactly when its image belongs to the glued
tangle. -/
theorem mem_bands_iff {j₁ : S₁ → S} {j₂ : S₂ → S} {T : StatedTangle I (I.boundary S) L}
    {T₁ : StatedTangle I (I.boundary S₁) L} {T₂ : StatedTangle I (I.boundary S₂) L}
    (h : StatedTangle.IsGluing j₁ j₂ T T₁ T₂) (z : S₁) (x : ℝ) :
    (z, x) ∈ T₁.1.1 ↔ (j₁ z, x) ∈ T.1.1 := by
  rw [h.2.1]
  rfl

/-- The glued tangle is the union of the images of its pieces. -/
theorem bands_eq_union {j₁ : S₁ → S} {j₂ : S₂ → S} {T : StatedTangle I (I.boundary S) L}
    {T₁ : StatedTangle I (I.boundary S₁) L} {T₂ : StatedTangle I (I.boundary S₂) L}
    (h : StatedTangle.IsGluing j₁ j₂ T T₁ T₂) :
    T.1.1 = Prod.map j₁ id '' T₁.1.1 ∪ Prod.map j₂ id '' T₂.1.1 := by
  have hj := h.1.2.2.1
  ext q
  constructor
  · intro hq
    have hq1 : q.1 ∈ range j₁ ∪ range j₂ := by rw [hj]; exact mem_univ _
    rcases hq1 with ⟨z, hz⟩ | ⟨z, hz⟩
    · left
      refine ⟨(z, q.2), ?_, Prod.ext hz rfl⟩
      rw [h.2.1, mem_preimage]
      simpa [Prod.map, hz] using hq
    · right
      refine ⟨(z, q.2), ?_, Prod.ext hz rfl⟩
      rw [h.2.2.1, mem_preimage]
      simpa [Prod.map, hz] using hq
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · rw [h.2.1] at hp
      exact hp
    · rw [h.2.2.1] at hp
      exact hp

/-- The glued tangle and its state are determined by the two pieces and their states. -/
theorem eq_of_isGluing {j₁ : S₁ → S} {j₂ : S₂ → S} {T T' : StatedTangle I (I.boundary S) L}
    {T₁ : StatedTangle I (I.boundary S₁) L} {T₂ : StatedTangle I (I.boundary S₂) L}
    (h : StatedTangle.IsGluing j₁ j₂ T T₁ T₂) (h' : StatedTangle.IsGluing j₁ j₂ T' T₁ T₂) :
    T = T' := by
  have hj := h.1.2.2.1
  have key : ∀ {U U' : StatedTangle I (I.boundary S) L}, StatedTangle.IsGluing j₁ j₂ U T₁ T₂ →
      StatedTangle.IsGluing j₁ j₂ U' T₁ T₂ → ∀ l, U.1.2 l ⊆ U'.1.2 l := by
    intro U U' hU hU' l q hq
    have hX := fst_mem_of_mem_ends U hq
    have hq1 : q.1 ∈ range j₁ ∪ range j₂ := by rw [hj]; exact mem_univ _
    rcases hq1 with ⟨z, hz⟩ | ⟨z, hz⟩
    · have e : q = (j₁ (z, q.2).1, (z, q.2).2) := Prod.ext hz.symm rfl
      rw [e] at hq ⊢
      exact (hU'.2.2.2.1 l (z, q.2) (by simpa [hz] using hX)).1
        ((hU.2.2.2.1 l (z, q.2) (by simpa [hz] using hX)).2 hq)
    · have e : q = (j₂ (z, q.2).1, (z, q.2).2) := Prod.ext hz.symm rfl
      rw [e] at hq ⊢
      exact (hU'.2.2.2.2.1 l (z, q.2) (by simpa [hz] using hX)).1
        ((hU.2.2.2.2.1 l (z, q.2) (by simpa [hz] using hX)).2 hq)
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · rw [bands_eq_union h, bands_eq_union h']
  · exact Subset.antisymm (key h h' l) (key h' h l)

/-- The band sets of the two pieces are determined by the glued tangle. -/
theorem bands_eq_of_isGluing {j₁ : S₁ → S} {j₂ : S₂ → S} {T : StatedTangle I (I.boundary S) L}
    {T₁ T₁' : StatedTangle I (I.boundary S₁) L} {T₂ T₂' : StatedTangle I (I.boundary S₂) L}
    (h : StatedTangle.IsGluing j₁ j₂ T T₁ T₂) (h' : StatedTangle.IsGluing j₁ j₂ T T₁' T₂') :
    T₁.1.1 = T₁'.1.1 ∧ T₂.1.1 = T₂'.1.1 :=
  ⟨h.2.1.trans h'.2.1.symm, h.2.2.1.trans h'.2.2.1.symm⟩

/-- The state sums are finite: if the labels are finitely many, only finitely many pairs of
stated tangles glue to a given stated tangle.  Their bands are determined, and a set of bands
carries finitely many states. -/
theorem finite_setOf_isGluing [Finite L] (j₁ : S₁ → S) (j₂ : S₂ → S)
    (T : StatedTangle I (I.boundary S) L) :
    {q : StatedTangle I (I.boundary S₁) L × StatedTangle I (I.boundary S₂) L |
      StatedTangle.IsGluing j₁ j₂ T q.1 q.2}.Finite := by
  refine ((StatedTangle.finite_setOf_fst_eq (Prod.map j₁ id ⁻¹' T.1.1)).prod
    (StatedTangle.finite_setOf_fst_eq (Prod.map j₂ id ⁻¹' T.1.1))).subset ?_
  rintro ⟨q₁, q₂⟩ h
  exact ⟨h.2.1, h.2.2.1⟩

/-- The state sums are finite: if the labels are finitely many, only finitely many stated
tangles glue to themselves into a given stated tangle. -/
theorem finite_setOf_isSelfGluing [Finite L] (j : S₁ → S) (T : StatedTangle I (I.boundary S) L) :
    {q : StatedTangle I (I.boundary S₁) L | StatedTangle.IsSelfGluing j T q}.Finite :=
  (StatedTangle.finite_setOf_fst_eq (Prod.map j id ⁻¹' T.1.1)).subset fun _ h => h.2.1

/-- The empty tangles glue to the empty tangle exactly when the maps glue the surfaces. -/
theorem isGluing_empty_iff (j₁ : S₁ → S) (j₂ : S₂ → S) :
    StatedTangle.IsGluing j₁ j₂ (StatedTangle.empty I (I.boundary S) L)
        (StatedTangle.empty I (I.boundary S₁) L) (StatedTangle.empty I (I.boundary S₂) L) ↔
      IsBoundaryGluing I j₁ j₂ :=
  ⟨fun h => h.1,
    fun h => ⟨h, rfl, rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl⟩⟩

/-- A nonempty tangle is not a piece of the empty tangle. -/
theorem not_isGluing_empty_of_mem {j₁ : S₁ → S} {j₂ : S₂ → S}
    {T₁ : StatedTangle I (I.boundary S₁) L} {T₂ : StatedTangle I (I.boundary S₂) L} {p : S₁ × ℝ}
    (hp : p ∈ T₁.1.1) :
    ¬ StatedTangle.IsGluing j₁ j₂ (StatedTangle.empty I (I.boundary S) L) T₁ T₂ := by
  rintro ⟨-, h1, -⟩
  rw [h1] at hp
  exact hp

/-- The two pieces of a gluing cross the glued edge at the same points: over two points of `S₁`
and `S₂` that are glued to each other the two pieces have the same heights, so they meet the
glued edge in the same number of points. -/
theorem mem_bands_iff_of_eq {j₁ : S₁ → S} {j₂ : S₂ → S} {T : StatedTangle I (I.boundary S) L}
    {T₁ : StatedTangle I (I.boundary S₁) L} {T₂ : StatedTangle I (I.boundary S₂) L}
    (h : StatedTangle.IsGluing j₁ j₂ T T₁ T₂) {z₁ : S₁} {z₂ : S₂} (e : j₁ z₁ = j₂ z₂) (x : ℝ) :
    (z₁, x) ∈ T₁.1.1 ↔ (z₂, x) ∈ T₂.1.1 := by
  rw [h.2.1, h.2.2.1, mem_preimage, mem_preimage, Prod.map_apply, Prod.map_apply, e]

/-- Where a piece of a gluing crosses the glued edge it ends, and the other piece ends at the
glued point with the same label: the points of the two pieces over the glued edge are their ends
there, and the two states coincide on them. -/
theorem exists_mem_ends_of_isGluing {j₁ : S₁ → S} {j₂ : S₂ → S}
    {T : StatedTangle I (I.boundary S) L} {T₁ : StatedTangle I (I.boundary S₁) L}
    {T₂ : StatedTangle I (I.boundary S₂) L} (h : StatedTangle.IsGluing j₁ j₂ T T₁ T₂)
    {z₁ : S₁} {z₂ : S₂} (e : j₁ z₁ = j₂ z₂) {x : ℝ} (hx : (z₁, x) ∈ T₁.1.1) :
    ∃ l, (z₁, x) ∈ T₁.1.2 l ∧ (z₂, x) ∈ T₂.1.2 l := by
  have hmem : (z₁, x) ∈ {p | ∃ l, p ∈ T₁.1.2 l} := by
    rw [StatedTangle.iUnion_ends_eq_inter_boundary]
    exact ⟨hx, TangleStack.mem_boundary_prod_real_iff.2 (mem_boundary_of_isGluing h e).1⟩
  obtain ⟨l, hl⟩ := hmem
  exact ⟨l, hl, (h.2.2.2.2.2 l (z₁, x) (z₂, x) e rfl).1 hl⟩

/-- The glued tangle and its state are determined by the piece of a self-gluing and its
state. -/
theorem eq_of_isSelfGluing {j : S₁ → S} {T T' : StatedTangle I (I.boundary S) L}
    {T₁ : StatedTangle I (I.boundary S₁) L} (h : StatedTangle.IsSelfGluing j T T₁)
    (h' : StatedTangle.IsSelfGluing j T' T₁) : T = T' := by
  have hj : Function.Surjective j := h.1.1.surjective
  have hb : ∀ {U : StatedTangle I (I.boundary S) L}, StatedTangle.IsSelfGluing j U T₁ →
      U.1.1 = Prod.map j id '' T₁.1.1 := by
    intro U hU
    ext q
    constructor
    · intro hq
      obtain ⟨z, hz⟩ := hj q.1
      refine ⟨(z, q.2), ?_, Prod.ext hz rfl⟩
      rw [hU.2.1, mem_preimage]
      simpa [Prod.map, hz] using hq
    · rintro ⟨p, hp, rfl⟩
      rw [hU.2.1] at hp
      exact hp
  have key : ∀ {U U' : StatedTangle I (I.boundary S) L}, StatedTangle.IsSelfGluing j U T₁ →
      StatedTangle.IsSelfGluing j U' T₁ → ∀ l, U.1.2 l ⊆ U'.1.2 l := by
    intro U U' hU hU' l q hq
    have hX := fst_mem_of_mem_ends U hq
    obtain ⟨z, hz⟩ := hj q.1
    have e : q = (j (z, q.2).1, (z, q.2).2) := Prod.ext hz.symm rfl
    rw [e] at hq ⊢
    exact (hU'.2.2.1 l (z, q.2) (by simpa [hz] using hX)).1
      ((hU.2.2.1 l (z, q.2) (by simpa [hz] using hX)).2 hq)
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · rw [hb h, hb h']
  · exact Subset.antisymm (key h h' l) (key h' h l)

/-- The band set of the piece of a self-gluing is determined by the glued tangle. -/
theorem bands_eq_of_isSelfGluing {j : S₁ → S} {T : StatedTangle I (I.boundary S) L}
    {T₁ T₁' : StatedTangle I (I.boundary S₁) L} (h : StatedTangle.IsSelfGluing j T T₁)
    (h' : StatedTangle.IsSelfGluing j T T₁') : T₁.1.1 = T₁'.1.1 :=
  h.2.1.trans h'.2.1.symm

/-- In a self-gluing of stated tangles the map is onto the glued surface and is not injective:
it glues two different boundary components. -/
theorem surjective_of_isSelfGluing {j : S₁ → S} {T : StatedTangle I (I.boundary S) L}
    {T₁ : StatedTangle I (I.boundary S₁) L} (h : StatedTangle.IsSelfGluing j T T₁) :
    Function.Surjective j ∧ ¬ Function.Injective j :=
  ⟨h.1.1.surjective, not_injective_of_isBoundarySelfGluing h.1⟩

/-- Where the piece of a self-gluing crosses one of the two glued edges it ends, and it also
ends at the point glued to it, with the same label. -/
theorem exists_mem_ends_of_isSelfGluing {j : S₁ → S} {T : StatedTangle I (I.boundary S) L}
    {T₁ : StatedTangle I (I.boundary S₁) L} (h : StatedTangle.IsSelfGluing j T T₁) {z z' : S₁}
    (hne : z ≠ z') (e : j z = j z') {x : ℝ} (hx : (z, x) ∈ T₁.1.1) :
    ∃ l, (z, x) ∈ T₁.1.2 l ∧ (z', x) ∈ T₁.1.2 l := by
  obtain ⟨-, x₁, -, x₂, -, -, -, hf⟩ := h.1
  have hb : z ∈ I.boundary S₁ := by
    rcases hf z z' e with h0 | ⟨h1, -⟩ | ⟨h2, -⟩
    · exact absurd h0 hne
    · exact connectedComponentIn_subset _ _ h1
    · exact connectedComponentIn_subset _ _ h2
  have hmem : (z, x) ∈ {p | ∃ l, p ∈ T₁.1.2 l} := by
    rw [StatedTangle.iUnion_ends_eq_inter_boundary]
    exact ⟨hx, TangleStack.mem_boundary_prod_real_iff.2 hb⟩
  obtain ⟨l, hl⟩ := hmem
  exact ⟨l, hl, (h.2.2.2 l (z, x) (z', x) e rfl).1 hl⟩

/-- Something that fails: along the identity map, which glues nothing, no tangle is a
self-gluing of any tangle. -/
theorem not_isSelfGluing_id (T T' : StatedTangle I (I.boundary S) L) :
    ¬ StatedTangle.IsSelfGluing id T T' :=
  fun h => not_isBoundarySelfGluing_id h.1

/-- Gluing two surfaces is gluing their disjoint union to itself: if the two maps glue `S₁` and
`S₂` along a boundary component of each, and a stated tangle `T₁₂` over the disjoint union of
`S₁` and `S₂` restricts to `T₁` over `S₁` and to `T₂` over `S₂`, then `T` is a self-gluing of
`T₁₂` along the map induced on the disjoint union exactly when it is a gluing of `T₁` and
`T₂`. -/
theorem isSelfGluing_sumElim_iff {j₁ : S₁ → S} {j₂ : S₂ → S} {T : StatedTangle I (I.boundary S) L}
    {T₁ : StatedTangle I (I.boundary S₁) L} {T₂ : StatedTangle I (I.boundary S₂) L}
    {T₁₂ : StatedTangle I (I.boundary (S₁ ⊕ S₂)) L} (hj : IsBoundaryGluing I j₁ j₂)
    (hb₁ : ∀ p : S₁ × ℝ, p ∈ T₁.1.1 ↔ (Sum.inl p.1, p.2) ∈ T₁₂.1.1)
    (hb₂ : ∀ p : S₂ × ℝ, p ∈ T₂.1.1 ↔ (Sum.inr p.1, p.2) ∈ T₁₂.1.1)
    (he₁ : ∀ l, ∀ p : S₁ × ℝ, p ∈ T₁.1.2 l ↔ (Sum.inl p.1, p.2) ∈ T₁₂.1.2 l)
    (he₂ : ∀ l, ∀ p : S₂ × ℝ, p ∈ T₂.1.2 l ↔ (Sum.inr p.1, p.2) ∈ T₁₂.1.2 l) :
    StatedTangle.IsSelfGluing (Sum.elim j₁ j₂) T T₁₂ ↔ StatedTangle.IsGluing j₁ j₂ T T₁ T₂ := by
  have hj₁ : Function.Injective j₁ := hj.1.injective
  have hj₂ : Function.Injective j₂ := hj.2.1.injective
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    refine ⟨hj, ?_, ?_, ?_, ?_, ?_⟩
    · ext p
      rw [hb₁, h1]
      rfl
    · ext p
      rw [hb₂, h1]
      rfl
    · intro l p hp
      rw [he₁]
      exact h2 l (Sum.inl p.1, p.2) hp
    · intro l p hp
      rw [he₂]
      exact h2 l (Sum.inr p.1, p.2) hp
    · intro l p₁ p₂ e e'
      rw [he₁, he₂]
      exact h3 l (Sum.inl p₁.1, p₁.2) (Sum.inr p₂.1, p₂.2) e e'
  · rintro ⟨-, h1, h2, h3, h4, h5⟩
    refine ⟨isBoundarySelfGluing_sumElim hj, ?_, ?_, ?_⟩
    · ext ⟨z | z, x⟩
      · rw [← hb₁ (z, x), h1]
        rfl
      · rw [← hb₂ (z, x), h2]
        rfl
    · rintro l ⟨z | z, x⟩ hp
      · rw [← he₁ l (z, x)]
        exact h3 l (z, x) hp
      · rw [← he₂ l (z, x)]
        exact h4 l (z, x) hp
    · rintro l ⟨z | z, x⟩ ⟨z' | z', x'⟩ e e'
      · have : z = z' := hj₁ e
        simp only at e'
        rw [this, e']
      · rw [← he₁ l (z, x), ← he₂ l (z', x')]
        exact h5 l (z, x) (z', x') e e'
      · rw [← he₂ l (z, x), ← he₁ l (z', x')]
        exact (h5 l (z', x') (z, x) e.symm e'.symm).symm
      · have : z = z' := hj₂ e
        simp only at e'
        rw [this, e']

end General

/-! ### The link with the gluing of two boundary edges of an oriented smooth surface -/

section EdgeGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S S₀ : Type u} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] [TopologicalSpace S₀] [ChartedSpace H S₀] [IsManifold I ∞ S₀] {L : Type*}
  {o₀ : Manifold.Orientation I S₀} {o : Manifold.Orientation I S} {a b : Set S₀} {pr : S₀ → S}

/-- The projection of a gluing of two boundary edges of an oriented smooth surface
(`Surface.IsEdgeGluing`) glues two boundary components in the sense used for tangles, which
forgets the smoothness and the orientations. -/
theorem isBoundarySelfGluing_of_isEdgeGluing (h : Surface.IsEdgeGluing o₀ o a b pr) :
    IsBoundarySelfGluing I pr :=
  boundarySelfGluing_of_isEdgeGluing h

/-- Along the projection of a gluing of two boundary edges of an oriented smooth surface the
empty tangle is obtained by gluing the empty tangle to itself. -/
theorem isSelfGluing_empty_of_isEdgeGluing (h : Surface.IsEdgeGluing o₀ o a b pr) :
    StatedTangle.IsSelfGluing pr (StatedTangle.empty I (I.boundary S) L)
      (StatedTangle.empty I (I.boundary S₀) L) :=
  ⟨isBoundarySelfGluing_of_isEdgeGluing h, rfl, fun _ _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl⟩

/-- Along the projection of a gluing of two boundary edges of an oriented smooth surface, the
self-gluings of tangles are the lifts with compatible states: the condition on the map holds by
itself. -/
theorem isSelfGluing_iff_of_isEdgeGluing (h : Surface.IsEdgeGluing o₀ o a b pr)
    (T : StatedTangle I (I.boundary S) L) (T₀ : StatedTangle I (I.boundary S₀) L) :
    StatedTangle.IsSelfGluing pr T T₀ ↔
      T₀.1.1 = Prod.map pr id ⁻¹' T.1.1 ∧
      (∀ l, ∀ p : S₀ × ℝ, pr p.1 ∈ I.boundary S → (p ∈ T₀.1.2 l ↔ (pr p.1, p.2) ∈ T.1.2 l)) ∧
      ∀ l, ∀ p p' : S₀ × ℝ, pr p.1 = pr p'.1 → p.2 = p'.2 → (p ∈ T₀.1.2 l ↔ p' ∈ T₀.1.2 l) :=
  ⟨fun h' => h'.2, fun h' => ⟨isBoundarySelfGluing_of_isEdgeGluing h, h'⟩⟩

end EdgeGluing

section EdgeGluingSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S S₁ S₂ : Type u} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂] {L : Type*}
  {o₀ : Manifold.Orientation I (S₁ ⊕ S₂)} {o : Manifold.Orientation I S} {a₁ : Set S₁}
  {b₂ : Set S₂} {j₁ : S₁ → S} {j₂ : S₂ → S}

/-- With orientations the notion is that of the source: if the oriented smooth surface `S` is
obtained from the disjoint union of `S₁` and `S₂` by gluing a boundary edge `a₁` of `S₁` to a
boundary edge `b₂` of `S₂` compatibly with the orientations (`Surface.IsEdgeGluing`), the
projection being a closed map, then the two maps `j₁`, `j₂` glue the surfaces in the sense used
for tangles, which forgets the smoothness and the orientations. -/
theorem isBoundaryGluing_of_isEdgeGluing_sum
    (h : Surface.IsEdgeGluing o₀ o (Sum.inl '' a₁) (Sum.inr '' b₂) (Sum.elim j₁ j₂))
    (hc : IsClosedMap (Sum.elim j₁ j₂)) : IsBoundaryGluing I j₁ j₂ :=
  boundaryGluing_of_isEdgeGluing_sum h hc

/-- Along a gluing of a boundary edge of `S₁` to a boundary edge of `S₂` that is compatible with
the orientations, the empty tangles glue, and a tangle is a gluing of two pieces exactly when it
is a self-gluing of a tangle of the disjoint union that restricts to the two pieces: the
condition on the maps holds by itself. -/
theorem isGluing_iff_isSelfGluing_of_isEdgeGluing_sum
    (h : Surface.IsEdgeGluing o₀ o (Sum.inl '' a₁) (Sum.inr '' b₂) (Sum.elim j₁ j₂))
    (hc : IsClosedMap (Sum.elim j₁ j₂)) {T : StatedTangle I (I.boundary S) L}
    {T₁ : StatedTangle I (I.boundary S₁) L} {T₂ : StatedTangle I (I.boundary S₂) L}
    {T₁₂ : StatedTangle I (I.boundary (S₁ ⊕ S₂)) L}
    (hb₁ : ∀ p : S₁ × ℝ, p ∈ T₁.1.1 ↔ (Sum.inl p.1, p.2) ∈ T₁₂.1.1)
    (hb₂ : ∀ p : S₂ × ℝ, p ∈ T₂.1.1 ↔ (Sum.inr p.1, p.2) ∈ T₁₂.1.1)
    (he₁ : ∀ l, ∀ p : S₁ × ℝ, p ∈ T₁.1.2 l ↔ (Sum.inl p.1, p.2) ∈ T₁₂.1.2 l)
    (he₂ : ∀ l, ∀ p : S₂ × ℝ, p ∈ T₂.1.2 l ↔ (Sum.inr p.1, p.2) ∈ T₁₂.1.2 l) :
    StatedTangle.IsGluing j₁ j₂ (StatedTangle.empty I (I.boundary S) L)
        (StatedTangle.empty I (I.boundary S₁) L) (StatedTangle.empty I (I.boundary S₂) L) ∧
      (StatedTangle.IsGluing j₁ j₂ T T₁ T₂ ↔
        StatedTangle.IsSelfGluing (Sum.elim j₁ j₂) T T₁₂) :=
  ⟨(isGluing_empty_iff j₁ j₂).2 (isBoundaryGluing_of_isEdgeGluing_sum h hc),
    (isSelfGluing_sumElim_iff (isBoundaryGluing_of_isEdgeGluing_sum h hc) hb₁ hb₂ he₁ he₂).symm⟩

end EdgeGluingSum

/-! ### The link with the gluings of triangulated surfaces -/

section TriangulationB

universe v w

variable {S S₁ S₂ : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
  {F F₁ F₂ : Type v} {E E₁ E₂ : Type w} {L : Type*}
  {lam : Surface.IdealTriangulation S F E} {lam₁ : Surface.IdealTriangulation S₁ F₁ E₁}
  {lam₂ : Surface.IdealTriangulation S₂ F₂ E₂}
  {K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) L}
  {K₁ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) L}
  {K₂ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S₂) L}

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The gluings of the source: when the triangulated surface `(S, lam)` is obtained by gluing
`(S₁, lam₁)` and `(S₂, lam₂)` along a boundary edge of each
(`Surface.IdealTriangulation.Gluing`), the two maps glue the surfaces in the sense used for
tangles.  No smoothness is needed. -/
theorem isBoundaryGluing_of_gluing (G : Surface.IdealTriangulation.Gluing lam₁ lam₂ lam) :
    IsBoundaryGluing (𝓡∂ 2) G.map₁ G.map₂ :=
  G.boundaryGluing

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- When the triangulated surface `(S, lam)` is obtained from `(S₁, lam₁)` by gluing two of its
boundary edges to each other (`Surface.IdealTriangulation.SelfGluing`), the map glues two
boundary components in the sense used for tangles.  Here `S₁` may be connected. -/
theorem isBoundarySelfGluing_of_selfGluing
    (G : Surface.IdealTriangulation.SelfGluing lam₁ lam) :
    IsBoundarySelfGluing (𝓡∂ 2) G.map :=
  G.boundarySelfGluing

/-- Along a gluing of triangulated surfaces the empty tangles glue, and the gluings of stated
tangles are given by the conditions on the tangles alone: the condition on the maps holds by
itself. -/
theorem isGluing_iff_of_gluing (G : Surface.IdealTriangulation.Gluing lam₁ lam₂ lam) :
    StatedTangle.IsGluing G.map₁ G.map₂ (StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary S) L)
        (StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) L)
        (StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary S₂) L) ∧
      (StatedTangle.IsGluing G.map₁ G.map₂ K K₁ K₂ ↔
        K₁.1.1 = Prod.map G.map₁ id ⁻¹' K.1.1 ∧ K₂.1.1 = Prod.map G.map₂ id ⁻¹' K.1.1 ∧
        (∀ l, ∀ p : S₁ × ℝ, G.map₁ p.1 ∈ (𝓡∂ 2).boundary S →
          (p ∈ K₁.1.2 l ↔ (G.map₁ p.1, p.2) ∈ K.1.2 l)) ∧
        (∀ l, ∀ p : S₂ × ℝ, G.map₂ p.1 ∈ (𝓡∂ 2).boundary S →
          (p ∈ K₂.1.2 l ↔ (G.map₂ p.1, p.2) ∈ K.1.2 l)) ∧
        ∀ l, ∀ p₁ : S₁ × ℝ, ∀ p₂ : S₂ × ℝ, G.map₁ p₁.1 = G.map₂ p₂.1 → p₁.2 = p₂.2 →
          (p₁ ∈ K₁.1.2 l ↔ p₂ ∈ K₂.1.2 l)) :=
  ⟨(isGluing_empty_iff _ _).2 (isBoundaryGluing_of_gluing G),
    fun h => h.2, fun h => ⟨isBoundaryGluing_of_gluing G, h⟩⟩

/-- Along a self-gluing of a triangulated surface the empty tangle glues to itself, and the
self-gluings of stated tangles are given by the conditions on the tangles alone. -/
theorem isSelfGluing_iff_of_selfGluing (G : Surface.IdealTriangulation.SelfGluing lam₁ lam) :
    StatedTangle.IsSelfGluing G.map (StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary S) L)
        (StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) L) ∧
      (StatedTangle.IsSelfGluing G.map K K₁ ↔
        K₁.1.1 = Prod.map G.map id ⁻¹' K.1.1 ∧
        (∀ l, ∀ p : S₁ × ℝ, G.map p.1 ∈ (𝓡∂ 2).boundary S →
          (p ∈ K₁.1.2 l ↔ (G.map p.1, p.2) ∈ K.1.2 l)) ∧
        ∀ l, ∀ p p' : S₁ × ℝ, G.map p.1 = G.map p'.1 → p.2 = p'.2 →
          (p ∈ K₁.1.2 l ↔ p' ∈ K₁.1.2 l)) :=
  ⟨⟨isBoundarySelfGluing_of_selfGluing G, rfl, fun _ _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl⟩,
    fun h => h.2, fun h => ⟨isBoundarySelfGluing_of_selfGluing G, h⟩⟩

/-- Compatibility with the state of the glued tangle: in a gluing of triangulated surfaces, over
a boundary edge of the first piece other than the glued one the ends of the first piece are the
ends of the glued tangle, with the same labels. -/
theorem mem_ends_iff_of_gluing (G : Surface.IdealTriangulation.Gluing lam₁ lam₂ lam)
    (h : StatedTangle.IsGluing G.map₁ G.map₂ K K₁ K₂) {e : E₁} (he : lam₁.IsBoundaryEdge e)
    (hne : e ≠ G.edge₁) {p : S₁ × ℝ} (hp : p.1 ∈ lam₁.edgeSet e) (l : L) :
    p ∈ K₁.1.2 l ↔ (G.map₁ p.1, p.2) ∈ K.1.2 l :=
  h.2.2.2.1 l p (G.map₁_mem_boundary he hne hp)

/-- The same for the second piece. -/
theorem mem_ends_iff_of_gluing' (G : Surface.IdealTriangulation.Gluing lam₁ lam₂ lam)
    (h : StatedTangle.IsGluing G.map₁ G.map₂ K K₁ K₂) {e : E₂} (he : lam₂.IsBoundaryEdge e)
    (hne : e ≠ G.edge₂) {p : S₂ × ℝ} (hp : p.1 ∈ lam₂.edgeSet e) (l : L) :
    p ∈ K₂.1.2 l ↔ (G.map₂ p.1, p.2) ∈ K.1.2 l :=
  h.2.2.2.2.1 l p (G.map₂_mem_boundary he hne hp)

/-- Compatibility of the two states with each other: in a gluing of triangulated surfaces, a
point of the first piece over the glued edge is an end of it; the second piece has an end with
the same label at the same height over the point of its glued edge that is glued to it; and
the glued tangle has no end there, the glued edge being inside the glued surface. -/
theorem exists_mem_ends_of_gluing (G : Surface.IdealTriangulation.Gluing lam₁ lam₂ lam)
    (h : StatedTangle.IsGluing G.map₁ G.map₂ K K₁ K₂) {p : S₁ × ℝ} (hp : p ∈ K₁.1.1)
    (he : p.1 ∈ lam₁.edgeSet G.edge₁) :
    ∃ l, p ∈ K₁.1.2 l ∧ (∃ z₂ ∈ lam₂.edgeSet G.edge₂, G.map₂ z₂ = G.map₁ p.1 ∧
      (z₂, p.2) ∈ K₂.1.2 l) ∧ ∀ l', (G.map₁ p.1, p.2) ∉ K.1.2 l' := by
  have hmem : G.map₁ p.1 ∈ G.map₂ '' lam₂.edgeSet G.edge₂ := by
    rw [G.image_edgeSet₂, ← G.edgeMap₁_edge₁, ← G.image_edgeSet₁]
    exact ⟨p.1, he, rfl⟩
  obtain ⟨z₂, hz₂, e₂⟩ := hmem
  obtain ⟨l, hl, hl'⟩ := exists_mem_ends_of_isGluing h e₂.symm (x := p.2) hp
  exact ⟨l, hl, ⟨z₂, hz₂, e₂, hl'⟩,
    fun l' hl' => G.map₁_notMem_boundary he (fst_mem_of_mem_ends K hl')⟩

/-- Compatibility with the state of the glued tangle, for a self-gluing of a triangulated
surface: over a boundary edge other than the two glued ones the ends of the piece are the ends
of the glued tangle, with the same labels. -/
theorem mem_ends_iff_of_selfGluing (G : Surface.IdealTriangulation.SelfGluing lam₁ lam)
    (h : StatedTangle.IsSelfGluing G.map K K₁) {e : E₁} (he : lam₁.IsBoundaryEdge e)
    (h₁ : e ≠ G.edge₁) (h₂ : e ≠ G.edge₂) {p : S₁ × ℝ} (hp : p.1 ∈ lam₁.edgeSet e) (l : L) :
    p ∈ K₁.1.2 l ↔ (G.map p.1, p.2) ∈ K.1.2 l :=
  h.2.2.1 l p (G.map_mem_boundary he h₁ h₂ hp)

/-- Compatibility of the state with itself, for a self-gluing of a triangulated surface: a
point of the piece over the first glued edge is an end of it; the piece has an end with the same
label at the same height over the point of the second glued edge that is glued to it; and the
glued tangle has no end there. -/
theorem exists_mem_ends_of_selfGluing (G : Surface.IdealTriangulation.SelfGluing lam₁ lam)
    (h : StatedTangle.IsSelfGluing G.map K K₁) {p : S₁ × ℝ} (hp : p ∈ K₁.1.1)
    (he : p.1 ∈ lam₁.edgeSet G.edge₁) :
    ∃ l, p ∈ K₁.1.2 l ∧ (∃ z₂ ∈ lam₁.edgeSet G.edge₂, G.map z₂ = G.map p.1 ∧
      (z₂, p.2) ∈ K₁.1.2 l) ∧ ∀ l', (G.map p.1, p.2) ∉ K.1.2 l' := by
  have hmem : G.map p.1 ∈ G.map '' lam₁.edgeSet G.edge₂ := by
    rw [G.image_edgeSet, ← G.edgeMap_edge₁, ← G.image_edgeSet]
    exact ⟨p.1, he, rfl⟩
  obtain ⟨z₂, hz₂, e₂⟩ := hmem
  have hne : p.1 ≠ z₂ := fun h' =>
    Set.disjoint_left.1 (lam₁.edgeSet_disjoint G.edge_ne) he (h' ▸ hz₂)
  obtain ⟨l, hl, hl'⟩ := exists_mem_ends_of_isSelfGluing h hne e₂.symm (x := p.2) hp
  exact ⟨l, hl, ⟨z₂, hz₂, e₂, hl'⟩,
    fun l' hl' => G.map_notMem_boundary (Or.inl he) (fst_mem_of_mem_ends K hl')⟩

end TriangulationB

/-! ### A real example with orientations: two half-planes glued to the plane -/

section HalfPlanes

/-- A real example with orientations: two closed half-planes with the same constant orientation
`w` are glued along their boundary lines to the plane with the orientation `w` (the plane being
charted over the half-plane), by the inclusion of the first one and the inclusion of the second
one followed by the half turn `x ↦ -x`.  This is a gluing compatible with the orientations
(`Surface.IsEdgeGluing`), the two maps glue the half-planes in the sense used for tangles, and
the empty tangles glue along them. -/
theorem isBoundaryGluing_halfPlanes {L : Type*}
    (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    {j₁ j₂ : EuclideanHalfSpace 2 → Manifold.OverHalfSpace 2 (EuclideanSpace ℝ (Fin 2))}
    (hj₁ : ∀ x, j₁ x = Manifold.OverHalfSpace.diffeomorph 2 (EuclideanSpace ℝ (Fin 2)) ∞ x.val)
    (hj₂ : ∀ x, j₂ x =
      Manifold.OverHalfSpace.diffeomorph 2 (EuclideanSpace ℝ (Fin 2)) ∞ (-x.val)) :
    Surface.IsEdgeGluing
        ((Manifold.Orientation.ofModel (𝓡∂ 2) w).sum (Manifold.Orientation.ofModel (𝓡∂ 2) w))
        (Manifold.OverHalfSpace.orientation 2 (Manifold.Orientation.ofModel (𝓡 2) w))
        (Sum.inl '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
        (Sum.inr '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (Sum.elim j₁ j₂) ∧
      IsBoundaryGluing (𝓡∂ 2) j₁ j₂ ∧
      StatedTangle.IsGluing j₁ j₂ (StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary _) L)
        (StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary _) L)
        (StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary _) L) := by
  have e : Sum.elim j₁ j₂ = Manifold.OverHalfSpace.diffeomorph 2 (EuclideanSpace ℝ (Fin 2)) ∞ ∘
      Sum.elim (fun x : EuclideanHalfSpace 2 => (x.val : EuclideanSpace ℝ (Fin 2)))
        (fun x : EuclideanHalfSpace 2 => -(x.val : EuclideanSpace ℝ (Fin 2))) := by
    funext z
    rcases z with z | z
    · exact hj₁ z
    · exact hj₂ z
  have h := Surface.EdgeGluingSanity.isEdgeGluing_halfPlanes_overHalfSpace w
  rw [← e] at h
  have hc : IsClosedMap (Sum.elim j₁ j₂) := by
    rw [e]
    exact (Manifold.OverHalfSpace.diffeomorph 2 (EuclideanSpace ℝ (Fin 2))
      ∞).toHomeomorph.isClosedMap.comp Surface.HalfPlanes.isClosedMap_glue
  have hg := isBoundaryGluing_of_isEdgeGluing_sum h hc
  exact ⟨h, hg, (isGluing_empty_iff j₁ j₂).2 hg⟩

end HalfPlanes

/-! ### The arc across the strip is glued from the arcs across its two halves -/

section Strip

variable {L : Type*} {h₀ h₁ r : ℝ} (hr : 0 < r)

/-- The arc across the strip, from height `h₀` with label `ε₀` to height `h₁` with label `ε₁`, is
obtained by gluing the arc across the left half, from `h₀` with label `ε₀` to the middle height
with any label `μ`, and the arc across the right half, from the middle height with the same
label `μ` to `h₁` with label `ε₁`. -/
theorem isGluing_stripTangle (ε₀ μ ε₁ : L) :
    StatedTangle.IsGluing stripLeft stripRight (stripTangle h₀ h₁ r hr ε₀ ε₁)
      (stripTangle h₀ ((h₀ + h₁) / 2) r hr ε₀ μ)
      (stripTangle ((h₀ + h₁) / 2) h₁ r hr μ ε₁) :=
  ⟨stripHalves_boundaryGluing, stripTangle_bands_left hr ε₀ ε₁ ε₀ μ,
    stripTangle_bands_right hr ε₀ ε₁ μ ε₁,
    fun l p hp => stripTangle_ends_left hr ε₀ ε₁ μ l p
      ((stripLeft_mem_boundary_iff p.1).1 hp),
    fun l p hp => stripTangle_ends_right hr ε₀ ε₁ μ l p
      ((stripRight_mem_boundary_iff p.1).1 hp),
    fun l p₁ p₂ e e' => stripTangle_ends_middle hr ε₀ μ ε₁ l p₁ p₂ e e'⟩

/-- The compatible states of the two half arcs: the pieces with labels `δ₀`, `μ` and `μ'`, `δ₁`
glue to the arc with labels `ε₀`, `ε₁` exactly when `δ₀ = ε₀`, `δ₁ = ε₁` and the two labels at
the middle line agree. -/
theorem isGluing_stripTangle_iff (ε₀ ε₁ δ₀ μ μ' δ₁ : L) :
    StatedTangle.IsGluing stripLeft stripRight (stripTangle h₀ h₁ r hr ε₀ ε₁)
      (stripTangle h₀ ((h₀ + h₁) / 2) r hr δ₀ μ)
      (stripTangle ((h₀ + h₁) / 2) h₁ r hr μ' δ₁) ↔ δ₀ = ε₀ ∧ δ₁ = ε₁ ∧ μ = μ' := by
  constructor
  · rintro ⟨-, -, -, h3, h4, h5⟩
    have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    refine ⟨?_, ?_, ?_⟩
    · -- the end of the left piece over the boundary line `x = 0`
      have hp : stripLeft ((⟨0, z0⟩, 0) : Icc (0 : ℝ) 1 × ℝ) ∈
          ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
        (stripLeft_mem_boundary_iff _).2 rfl
      have := (h3 δ₀ ((⟨0, z0⟩, 0), h₀) hp).1
        ((mem_stripTangle_ends hr δ₀ μ δ₀ _).2 ⟨rfl, Or.inl ⟨rfl, rfl, by simp [hr.le]⟩⟩)
      rw [mem_stripTangle_ends] at this
      rcases this.2 with ⟨e, -, -⟩ | ⟨-, e, -⟩
      · exact e.symm
      · simp [stripLeft] at e
    · -- the end of the right piece over the boundary line `x = 1`
      have hp : stripRight ((⟨1, z1⟩, 0) : Icc (0 : ℝ) 1 × ℝ) ∈
          ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
        (stripRight_mem_boundary_iff _).2 rfl
      have := (h4 δ₁ ((⟨1, z1⟩, 0), h₁) hp).1
        ((mem_stripTangle_ends hr μ' δ₁ δ₁ _).2 ⟨rfl, Or.inr ⟨rfl, rfl, by simp [hr.le]⟩⟩)
      rw [mem_stripTangle_ends] at this
      rcases this.2 with ⟨-, e, -⟩ | ⟨e, -, -⟩
      · simp [stripRight] at e
      · exact e.symm
    · -- the two ends over the middle line
      have e : stripLeft ((⟨1, z1⟩, 0) : Icc (0 : ℝ) 1 × ℝ) =
          stripRight ((⟨0, z0⟩, 0) : Icc (0 : ℝ) 1 × ℝ) :=
        (stripLeft_eq_stripRight_iff _ _).2 ⟨rfl, rfl, rfl⟩
      have := (h5 μ ((⟨1, z1⟩, 0), (h₀ + h₁) / 2) ((⟨0, z0⟩, 0), (h₀ + h₁) / 2) e rfl).1
        ((mem_stripTangle_ends hr δ₀ μ μ _).2 ⟨rfl, Or.inr ⟨rfl, rfl, by simp [hr.le]⟩⟩)
      rw [mem_stripTangle_ends] at this
      rcases this.2 with ⟨e, -, -⟩ | ⟨-, e, -⟩
      · exact e.symm
      · simp at e
  · rintro ⟨rfl, rfl, rfl⟩
    exact isGluing_stripTangle hr δ₀ μ δ₁

end Strip

/-! ### Real examples, by equations -/

section Explicit

variable {L : Type*}

/-- The sets `B` and `e` are the points and the ends of the *arc across the strip* `[0, 1] × ℝ`
from height `a`, with label `ε`, to height `b`, with label `ε'`, of half-width `r`: `B` consists
of the points over `(x, 0)` within `r` of the height `a + (b - a) x`, the end over `(0, 0)` has
the label `ε` and the end over `(1, 0)` has the label `ε'`. -/
def IsStripArc (B : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)) (e : L → Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ))
    (a b r : ℝ) (ε ε' : L) : Prop :=
  B = {q | q.1.2 = 0 ∧ |q.2 - (a + (b - a) * (q.1.1 : ℝ))| ≤ r} ∧
    ∀ l, e l = {q | q.1.2 = 0 ∧ ((ε = l ∧ (q.1.1 : ℝ) = 0 ∧ |q.2 - a| ≤ r) ∨
      (ε' = l ∧ (q.1.1 : ℝ) = 1 ∧ |q.2 - b| ≤ r))}

/-- The strip tangle of the lemma file is the arc across the strip. -/
theorem isStripArc_stripTangle (a b r : ℝ) (hr : 0 < r) (ε ε' : L) :
    IsStripArc (stripTangle a b r hr ε ε').1.1 (stripTangle a b r hr ε ε').1.2 a b r ε ε' :=
  ⟨Set.ext (mem_stripTangle_bands hr ε ε'), fun l => Set.ext (mem_stripTangle_ends hr ε ε' l)⟩

/-- **Two strips glued along a boundary line.**  The maps of the strip onto its left and right
halves, `(x, y) ↦ (x / 2, y)` and `(x, y) ↦ ((x + 1) / 2, y)`, glue two strips along a boundary
component of each, the line `x = 1` of the first and the line `x = 0` of the second: the empty
tangles of the two strips glue to the empty tangle. -/
theorem isGluing_strip_empty {j₁ j₂ : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ}
    (hj₁ : ∀ z, ((j₁ z).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j₁ z).2 = z.2)
    (hj₂ : ∀ z, ((j₂ z).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j₂ z).2 = z.2) :
    StatedTangle.IsGluing j₁ j₂
      (StatedTangle.empty ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L)
      (StatedTangle.empty ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L)
      (StatedTangle.empty ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L) := by
  rw [eq_stripLeft hj₁, eq_stripRight hj₂]
  exact (isGluing_empty_iff _ _).2 stripHalves_boundaryGluing

/-- Something that fails: the identity maps do not glue two copies of the strip, so nothing is
glued along them; the two images meet along the whole strip, not along a boundary line. -/
theorem not_isGluing_strip_id
    (T T₁ T₂ : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L) :
    ¬ StatedTangle.IsGluing id id T T₁ T₂ := by
  rintro ⟨⟨-, -, -, x₁, hx₁, -, -, e, -⟩, -⟩
  exact strip_not_boundaryGluing_id ⟨x₁, hx₁, e⟩

/-- Something that fails: two copies of the map onto the left half do not glue two strips, so
nothing is glued along them; they do not cover the strip. -/
theorem not_isGluing_strip_left {j₁ : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ}
    (hj₁ : ∀ z, ((j₁ z).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j₁ z).2 = z.2)
    (T T₁ T₂ : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L) :
    ¬ StatedTangle.IsGluing j₁ j₁ T T₁ T₂ := by
  rintro ⟨⟨-, -, hc, -⟩, -⟩
  rw [eq_stripLeft hj₁, union_self, range_stripLeft] at hc
  have hmem : ((⟨1, right_mem_Icc.2 zero_le_one⟩, 0) : Icc (0 : ℝ) 1 × ℝ) ∈
      {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) ≤ 1 / 2} := by
    rw [hc]
    exact mem_univ _
  norm_num at hmem

/-- **Cutting the arc across the strip in two.**  Let `j₁` and `j₂` be the maps of the strip onto
its left and right halves, `(x, y) ↦ (x / 2, y)` and `(x, y) ↦ ((x + 1) / 2, y)`, which glue two
strips along a boundary line of each.  Let `T` be the arc across the strip from height `h₀` with
label `ε₀` to height `h₁` with label `ε₁`, let `T₁` be the arc from `h₀` with label `δ₀` to the
middle height with label `μ`, and `T₂` the arc from the middle height with label `μ'` to `h₁`
with label `δ₁`.  Then `T` is obtained by gluing `T₁` and `T₂` exactly when the states are
compatible: `δ₀ = ε₀`, `δ₁ = ε₁`, and the two labels at the glued ends agree. -/
theorem isGluing_strip_iff {j₁ j₂ : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ}
    (hj₁ : ∀ z, ((j₁ z).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j₁ z).2 = z.2)
    (hj₂ : ∀ z, ((j₂ z).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j₂ z).2 = z.2)
    {T T₁ T₂ : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L}
    {h₀ h₁ r : ℝ} {ε₀ ε₁ δ₀ μ μ' δ₁ : L} (hr : 0 < r)
    (hT : IsStripArc T.1.1 T.1.2 h₀ h₁ r ε₀ ε₁)
    (hT₁ : IsStripArc T₁.1.1 T₁.1.2 h₀ ((h₀ + h₁) / 2) r δ₀ μ)
    (hT₂ : IsStripArc T₂.1.1 T₂.1.2 ((h₀ + h₁) / 2) h₁ r μ' δ₁) :
    StatedTangle.IsGluing j₁ j₂ T T₁ T₂ ↔ δ₀ = ε₀ ∧ δ₁ = ε₁ ∧ μ = μ' := by
  rw [eq_stripLeft hj₁, eq_stripRight hj₂, eq_stripTangle hr hT.1 hT.2,
    eq_stripTangle hr hT₁.1 hT₁.2, eq_stripTangle hr hT₂.1 hT₂.2]
  exact isGluing_stripTangle_iff hr ε₀ ε₁ δ₀ μ μ' δ₁

/-- The example exists: there are maps onto the two halves of the strip and three arcs across
the strip as in `isGluing_strip_iff`, with compatible states, and the arc across the strip is
obtained by gluing the two others.  The middle label `μ` is arbitrary: with two labels there are
two compatible pairs of states. -/
theorem exists_isGluing_strip (h₀ h₁ r : ℝ) (hr : 0 < r) (ε₀ μ ε₁ : L) :
    ∃ (j₁ j₂ : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ)
      (T T₁ T₂ : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L),
      (∀ z, ((j₁ z).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j₁ z).2 = z.2) ∧
      (∀ z, ((j₂ z).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j₂ z).2 = z.2) ∧
      IsStripArc T.1.1 T.1.2 h₀ h₁ r ε₀ ε₁ ∧
      IsStripArc T₁.1.1 T₁.1.2 h₀ ((h₀ + h₁) / 2) r ε₀ μ ∧
      IsStripArc T₂.1.1 T₂.1.2 ((h₀ + h₁) / 2) h₁ r μ ε₁ ∧
      StatedTangle.IsGluing j₁ j₂ T T₁ T₂ :=
  ⟨stripLeft, stripRight, _, _, _, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
    isStripArc_stripTangle h₀ h₁ r hr ε₀ ε₁, isStripArc_stripTangle _ _ r hr ε₀ μ,
    isStripArc_stripTangle _ _ r hr μ ε₁, isGluing_stripTangle hr ε₀ μ ε₁⟩

/-- Something that fails: two half arcs whose labels differ at the middle line, where they are
glued, do not glue. -/
theorem not_isGluing_strip_of_ne {j₁ j₂ : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ}
    (hj₁ : ∀ z, ((j₁ z).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j₁ z).2 = z.2)
    (hj₂ : ∀ z, ((j₂ z).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j₂ z).2 = z.2)
    {T T₁ T₂ : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L}
    {h₀ h₁ r : ℝ} {ε₀ ε₁ μ μ' : L} (hr : 0 < r)
    (hT : IsStripArc T.1.1 T.1.2 h₀ h₁ r ε₀ ε₁)
    (hT₁ : IsStripArc T₁.1.1 T₁.1.2 h₀ ((h₀ + h₁) / 2) r ε₀ μ)
    (hT₂ : IsStripArc T₂.1.1 T₂.1.2 ((h₀ + h₁) / 2) h₁ r μ' ε₁) (hμ : μ ≠ μ') :
    ¬ StatedTangle.IsGluing j₁ j₂ T T₁ T₂ :=
  fun h => hμ ((isGluing_strip_iff hj₁ hj₂ hr hT hT₁ hT₂).1 h).2.2

/-- Something that fails: an arc across the strip whose two ends have different heights, further
apart than the width of its band, is not glued from two copies of itself: its part over the left
half is a different arc. -/
theorem not_isGluing_strip_self {j₁ j₂ : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ}
    (hj₁ : ∀ z, ((j₁ z).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j₁ z).2 = z.2)
    {T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L}
    {h₀ h₁ r : ℝ} {ε₀ ε₁ : L} (hr : 0 < r) (hh : 2 * r < |h₀ - h₁|)
    (hT : IsStripArc T.1.1 T.1.2 h₀ h₁ r ε₀ ε₁) : ¬ StatedTangle.IsGluing j₁ j₂ T T T := by
  intro h
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hmem : (((⟨1, z1⟩, 0), h₁) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈ T.1.1 := by
    rw [hT.1]
    refine ⟨rfl, ?_⟩
    have e : h₁ - (h₀ + (h₁ - h₀) * 1) = 0 := by ring
    simp only [e, abs_zero]
    exact hr.le
  rw [h.2.1, mem_preimage, hT.1] at hmem
  have e : h₁ - (h₀ + (h₁ - h₀) * ((1 : ℝ) / 2)) = -((h₀ + h₁) / 2 - h₁) := by ring
  have hle : |(h₀ + h₁) / 2 - h₁| ≤ r := by
    have := hmem.2
    simp only [Prod.map_fst, Prod.map_snd, id, (hj₁ _).1] at this
    rw [e, abs_neg] at this
    exact this
  have e2 : (h₀ + h₁) / 2 - h₁ = (h₀ - h₁) / 2 := by ring
  rw [e2, abs_div, abs_two] at hle
  linarith

end Explicit

section SelfGluing

variable {L : Type*} {j : (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ) → Icc (0 : ℝ) 1 × ℝ}
  {T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L}
  {T₁₂ : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))) L}
  {h₀ h₁ r : ℝ} {ε₀ ε₁ δ₀ μ μ' δ₁ : L}

/-- **A real self-gluing.**  Let `j` map the disjoint union of two strips onto one strip, the
first onto the left half and the second onto the right half: the right boundary line of the
first strip is glued to the left boundary line of the second.  Let `T` be the arc across the
strip from height `h₀` with label `ε₀` to height `h₁` with label `ε₁`, and let `T₁₂` be a stated
tangle of the disjoint union whose part over the first strip is the arc from `h₀` with label
`δ₀` to the middle height with label `μ`, and whose part over the second strip is the arc from
the middle height with label `μ'` to `h₁` with label `δ₁`.  Then `T` is obtained by gluing `T₁₂`
to itself exactly when `δ₀ = ε₀`, `δ₁ = ε₁`, and the two labels at the glued ends agree. -/
theorem isSelfGluing_strip_iff
    (hjl : ∀ z, ((j (Sum.inl z)).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j (Sum.inl z)).2 = z.2)
    (hjr : ∀ z, ((j (Sum.inr z)).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j (Sum.inr z)).2 = z.2)
    (hr : 0 < r) (hT : IsStripArc T.1.1 T.1.2 h₀ h₁ r ε₀ ε₁)
    (hl : IsStripArc (Prod.map Sum.inl id ⁻¹' T₁₂.1.1) (fun l => Prod.map Sum.inl id ⁻¹' T₁₂.1.2 l)
      h₀ ((h₀ + h₁) / 2) r δ₀ μ)
    (hr' : IsStripArc (Prod.map Sum.inr id ⁻¹' T₁₂.1.1)
      (fun l => Prod.map Sum.inr id ⁻¹' T₁₂.1.2 l) ((h₀ + h₁) / 2) h₁ r μ' δ₁) :
    StatedTangle.IsSelfGluing j T T₁₂ ↔ δ₀ = ε₀ ∧ δ₁ = ε₁ ∧ μ = μ' := by
  rw [eq_sumElim_strip hjl hjr, eq_stripTangle hr hT.1 hT.2,
    ← isGluing_stripTangle_iff hr ε₀ ε₁ δ₀ μ μ' δ₁]
  refine isSelfGluing_sumElim_iff stripHalves_boundaryGluing ?_ ?_ ?_ ?_
  · intro p
    have h : p ∈ Prod.map Sum.inl id ⁻¹' T₁₂.1.1 ↔ (Sum.inl p.1, p.2) ∈ T₁₂.1.1 := Iff.rfl
    rw [mem_stripTangle_bands, ← h, hl.1]
    rfl
  · intro p
    have h : p ∈ Prod.map Sum.inr id ⁻¹' T₁₂.1.1 ↔ (Sum.inr p.1, p.2) ∈ T₁₂.1.1 := Iff.rfl
    rw [mem_stripTangle_bands, ← h, hr'.1]
    rfl
  · intro l p
    have h : p ∈ Prod.map Sum.inl id ⁻¹' T₁₂.1.2 l ↔ (Sum.inl p.1, p.2) ∈ T₁₂.1.2 l := Iff.rfl
    rw [mem_stripTangle_ends, ← h, show Prod.map Sum.inl id ⁻¹' T₁₂.1.2 l = _ from hl.2 l]
    rfl
  · intro l p
    have h : p ∈ Prod.map Sum.inr id ⁻¹' T₁₂.1.2 l ↔ (Sum.inr p.1, p.2) ∈ T₁₂.1.2 l := Iff.rfl
    rw [mem_stripTangle_ends, ← h, show Prod.map Sum.inr id ⁻¹' T₁₂.1.2 l = _ from hr'.2 l]
    rfl

/-- The real self-gluing exists: there are a map of the disjoint union of two strips onto the
strip and stated tangles as in `isSelfGluing_strip_iff`, with compatible states, and the arc
across the strip is obtained by gluing the tangle of the two half arcs to itself. -/
theorem exists_isSelfGluing_strip {L : Type*} (h₀ h₁ r : ℝ) (hr : 0 < r) (ε₀ μ ε₁ : L) :
    ∃ (j : (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ) → Icc (0 : ℝ) 1 × ℝ)
      (T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L)
      (T₁₂ : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))) L),
      StatedTangle.IsSelfGluing j T T₁₂ ∧
      (∀ z, ((j (Sum.inl z)).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j (Sum.inl z)).2 = z.2) ∧
      (∀ z, ((j (Sum.inr z)).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j (Sum.inr z)).2 = z.2) ∧
      IsStripArc T.1.1 T.1.2 h₀ h₁ r ε₀ ε₁ ∧
      IsStripArc (Prod.map Sum.inl id ⁻¹' T₁₂.1.1) (fun l => Prod.map Sum.inl id ⁻¹' T₁₂.1.2 l)
        h₀ ((h₀ + h₁) / 2) r ε₀ μ ∧
      IsStripArc (Prod.map Sum.inr id ⁻¹' T₁₂.1.1) (fun l => Prod.map Sum.inr id ⁻¹' T₁₂.1.2 l)
        ((h₀ + h₁) / 2) h₁ r μ ε₁ := by
  have hjl : ∀ z : Icc (0 : ℝ) 1 × ℝ,
      (((Sum.elim stripLeft stripRight (Sum.inl z)).1 : Icc (0 : ℝ) 1) : ℝ) = (z.1 : ℝ) / 2 ∧
        (Sum.elim stripLeft stripRight (Sum.inl z)).2 = z.2 := fun _ => ⟨rfl, rfl⟩
  have hjr : ∀ z : Icc (0 : ℝ) 1 × ℝ,
      (((Sum.elim stripLeft stripRight (Sum.inr z)).1 : Icc (0 : ℝ) 1) : ℝ) =
        ((z.1 : ℝ) + 1) / 2 ∧
        (Sum.elim stripLeft stripRight (Sum.inr z)).2 = z.2 := fun _ => ⟨rfl, rfl⟩
  have hT := isStripArc_stripTangle h₀ h₁ r hr ε₀ ε₁
  have hl : IsStripArc
      (Prod.map Sum.inl id ⁻¹' (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr
        ε₀ μ μ ε₁).1.1)
      (fun l => Prod.map Sum.inl id ⁻¹' (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr
        ε₀ μ μ ε₁).1.2 l) h₀ ((h₀ + h₁) / 2) r ε₀ μ := by
    refine ⟨Set.ext fun q => ?_, fun l => Set.ext fun q => ?_⟩
    · exact (mem_sumStripTangle_bands_inl hr ε₀ μ μ ε₁ q.1 q.2).trans
        (mem_stripTangle_bands hr ε₀ μ q)
    · exact (mem_sumStripTangle_ends_inl hr ε₀ μ μ ε₁ l q.1 q.2).trans
        (mem_stripTangle_ends hr ε₀ μ l q)
  have hr' : IsStripArc
      (Prod.map Sum.inr id ⁻¹' (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr
        ε₀ μ μ ε₁).1.1)
      (fun l => Prod.map Sum.inr id ⁻¹' (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr
        ε₀ μ μ ε₁).1.2 l) ((h₀ + h₁) / 2) h₁ r μ ε₁ := by
    refine ⟨Set.ext fun q => ?_, fun l => Set.ext fun q => ?_⟩
    · exact (mem_sumStripTangle_bands_inr hr ε₀ μ μ ε₁ q.1 q.2).trans
        (mem_stripTangle_bands hr μ ε₁ q)
    · exact (mem_sumStripTangle_ends_inr hr ε₀ μ μ ε₁ l q.1 q.2).trans
        (mem_stripTangle_ends hr μ ε₁ l q)
  exact ⟨Sum.elim stripLeft stripRight, _, _,
    (isSelfGluing_strip_iff hjl hjr hr hT hl hr').2 ⟨rfl, rfl, rfl⟩, hjl, hjr, hT, hl, hr'⟩

/-- Something that fails: the tangle of two half arcs whose labels differ at the two ends that
are glued to each other does not glue to itself. -/
theorem not_isSelfGluing_strip_of_ne
    (hjl : ∀ z, ((j (Sum.inl z)).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j (Sum.inl z)).2 = z.2)
    (hjr : ∀ z, ((j (Sum.inr z)).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j (Sum.inr z)).2 = z.2)
    (hr : 0 < r) (hT : IsStripArc T.1.1 T.1.2 h₀ h₁ r ε₀ ε₁)
    (hl : IsStripArc (Prod.map Sum.inl id ⁻¹' T₁₂.1.1) (fun l => Prod.map Sum.inl id ⁻¹' T₁₂.1.2 l)
      h₀ ((h₀ + h₁) / 2) r ε₀ μ)
    (hr' : IsStripArc (Prod.map Sum.inr id ⁻¹' T₁₂.1.1)
      (fun l => Prod.map Sum.inr id ⁻¹' T₁₂.1.2 l) ((h₀ + h₁) / 2) h₁ r μ' ε₁) (hμ : μ ≠ μ') :
    ¬ StatedTangle.IsSelfGluing j T T₁₂ :=
  fun h => hμ ((isSelfGluing_strip_iff hjl hjr hr hT hl hr').1 h).2.2

/-- Something that fails: the tangle of two half arcs whose label at the outer end over the first
strip is not the label of the glued arc at that end does not glue to it. -/
theorem not_isSelfGluing_strip_of_ne_left
    (hjl : ∀ z, ((j (Sum.inl z)).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j (Sum.inl z)).2 = z.2)
    (hjr : ∀ z, ((j (Sum.inr z)).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j (Sum.inr z)).2 = z.2)
    (hr : 0 < r) (hT : IsStripArc T.1.1 T.1.2 h₀ h₁ r ε₀ ε₁)
    (hl : IsStripArc (Prod.map Sum.inl id ⁻¹' T₁₂.1.1) (fun l => Prod.map Sum.inl id ⁻¹' T₁₂.1.2 l)
      h₀ ((h₀ + h₁) / 2) r δ₀ μ)
    (hr' : IsStripArc (Prod.map Sum.inr id ⁻¹' T₁₂.1.1)
      (fun l => Prod.map Sum.inr id ⁻¹' T₁₂.1.2 l) ((h₀ + h₁) / 2) h₁ r μ ε₁) (hδ : δ₀ ≠ ε₀) :
    ¬ StatedTangle.IsSelfGluing j T T₁₂ :=
  fun h => hδ ((isSelfGluing_strip_iff hjl hjr hr hT hl hr').1 h).1

/-- The map of the disjoint union of two strips onto the strip, the first onto the left half and
the second onto the right half, glues two boundary components of the disjoint union to each
other: the empty tangle of the two strips glues to the empty tangle of the strip. -/
theorem isSelfGluing_strip_empty
    (hjl : ∀ z, ((j (Sum.inl z)).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j (Sum.inl z)).2 = z.2)
    (hjr : ∀ z, ((j (Sum.inr z)).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j (Sum.inr z)).2 = z.2) :
    StatedTangle.IsSelfGluing j
      (StatedTangle.empty ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L)
      (StatedTangle.empty ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))) L) := by
  rw [eq_sumElim_strip hjl hjr]
  exact ⟨isBoundarySelfGluing_sumElim stripHalves_boundaryGluing, rfl, fun _ _ _ => Iff.rfl,
    fun _ _ _ _ _ => Iff.rfl⟩

end SelfGluing

/-! ### All the lifts of an arc that crosses the cut once -/

section SelfGluingLifts

variable {L : Type*} {h₀ h₁ r : ℝ}

/-- A stated tangle of the two strips with the same set of points as two arcs across them is
these two arcs with some labels at their four ends. -/
theorem exists_eq_sumStripTangle_of_bands_eq {a₀ a₁ b₀ b₁ : ℝ} (hr : 0 < r) (δ₀ δ₁ δ₂ δ₃ : L)
    (T₁₂ : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))) L)
    (hB : T₁₂.1.1 = (sumStripTangle a₀ a₁ b₀ b₁ r hr δ₀ δ₁ δ₂ δ₃).1.1) :
    ∃ μ₀ μ₁ ν₀ ν₁ : L, T₁₂ = sumStripTangle a₀ a₁ b₀ b₁ r hr μ₀ μ₁ ν₀ ν₁ := by
  obtain ⟨σ, hσ⟩ := T₁₂.exists_labels_of_bands_eq
    (isTangleParam_sumPath (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁) hr
      (fun i : Fin 0 => i.elim0)) hB
  have e : σ = fun j b => if j = 0 then (bif b then σ 0 true else σ 0 false)
      else (bif b then σ 1 true else σ 1 false) := by
    funext j b
    fin_cases j <;> cases b <;> rfl
  exact ⟨σ 0 false, σ 0 true, σ 1 false, σ 1 true,
    Subtype.ext (Prod.ext hB (hσ.trans (congrArg (bandEnds _) e)))⟩

/-- **The lifts of an arc that crosses the cut once.**  The strip is cut along its middle line
into two strips.  The stated tangles of the two strips from which the arc across the strip, from
height `h₀` with label `ε₀` to height `h₁` with label `ε₁`, is obtained by gluing are the pairs of
half arcs that keep the labels `ε₀` and `ε₁` at the two old ends and carry one common label `μ`
at the two new ends: one for each label, and no other. -/
theorem isSelfGluing_stripTangle_iff (hr : 0 < r) (ε₀ ε₁ : L)
    (T₁₂ : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))) L) :
    StatedTangle.IsSelfGluing (Sum.elim stripLeft stripRight) (stripTangle h₀ h₁ r hr ε₀ ε₁)
        T₁₂ ↔
      ∃ μ : L, T₁₂ =
        sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr ε₀ μ μ ε₁ := by
  have key : ∀ μ₀ μ₁ ν₀ ν₁ : L,
      StatedTangle.IsSelfGluing (Sum.elim stripLeft stripRight) (stripTangle h₀ h₁ r hr ε₀ ε₁)
        (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr μ₀ μ₁ ν₀ ν₁) ↔
        μ₀ = ε₀ ∧ ν₁ = ε₁ ∧ μ₁ = ν₀ := by
    intro μ₀ μ₁ ν₀ ν₁
    rw [← isGluing_stripTangle_iff hr ε₀ ε₁ μ₀ μ₁ ν₀ ν₁]
    exact isSelfGluing_sumElim_iff stripHalves_boundaryGluing
      (fun p => (mem_sumStripTangle_bands_inl hr μ₀ μ₁ ν₀ ν₁ p.1 p.2).symm)
      (fun p => (mem_sumStripTangle_bands_inr hr μ₀ μ₁ ν₀ ν₁ p.1 p.2).symm)
      (fun l p => (mem_sumStripTangle_ends_inl hr μ₀ μ₁ ν₀ ν₁ l p.1 p.2).symm)
      (fun l p => (mem_sumStripTangle_ends_inr hr μ₀ μ₁ ν₀ ν₁ l p.1 p.2).symm)
  constructor
  · intro h
    have hB : T₁₂.1.1 =
        (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr ε₀ ε₀ ε₁ ε₁).1.1 := by
      rw [h.2.1]
      ext ⟨z | z, x⟩
      · rw [mem_sumStripTangle_bands_inl, stripTangle_bands_left hr ε₀ ε₁ ε₀ ε₀]
        rfl
      · rw [mem_sumStripTangle_bands_inr, stripTangle_bands_right hr ε₀ ε₁ ε₁ ε₁]
        rfl
    obtain ⟨μ₀, μ₁, ν₀, ν₁, rfl⟩ := exists_eq_sumStripTangle_of_bands_eq hr ε₀ ε₀ ε₁ ε₁ T₁₂ hB
    obtain ⟨rfl, rfl, rfl⟩ := (key μ₀ μ₁ ν₀ ν₁).1 h
    exact ⟨μ₁, rfl⟩
  · rintro ⟨μ, rfl⟩
    exact (key ε₀ μ μ ε₁).2 ⟨rfl, rfl, rfl⟩

/-- The lifts of the arc across the strip with different labels at the new ends are different
tangles. -/
theorem sumStripTangle_injective (hr : 0 < r) (ε₀ ε₁ : L) :
    Function.Injective fun μ : L =>
      sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr ε₀ μ μ ε₁ := by
  intro μ μ' h
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hm : (((⟨1, z1⟩, 0), (h₀ + h₁) / 2) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈
      (stripTangle h₀ ((h₀ + h₁) / 2) r hr ε₀ μ).1.2 μ :=
    (mem_stripTangle_ends hr ε₀ μ μ _).2 ⟨rfl, Or.inr ⟨rfl, rfl, by simp [hr.le]⟩⟩
  rw [← mem_sumStripTangle_ends_inl hr ε₀ μ μ ε₁] at hm
  have hm' : (Sum.inl ((⟨1, z1⟩, 0) : Icc (0 : ℝ) 1 × ℝ), (h₀ + h₁) / 2) ∈
      (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr ε₀ μ' μ' ε₁).1.2 μ := by
    have h' : sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr ε₀ μ μ ε₁ =
        sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr ε₀ μ' μ' ε₁ := h
    rw [← h']
    exact hm
  rw [mem_sumStripTangle_ends_inl, mem_stripTangle_ends] at hm'
  rcases hm'.2 with ⟨-, e, -⟩ | ⟨e, -, -⟩
  · simp at e
  · exact e.symm

/-- **A sum over the lifts of an arc that crosses the cut once** is a sum over the labels of the
crossing point: the lifts are the pairs of half arcs with a common label at the two new ends. -/
theorem finsum_isSelfGluing_stripTangle [Fintype L] {M : Type*} [AddCommMonoid M] (hr : 0 < r)
    (ε₀ ε₁ : L)
    (g : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))) L → M) :
    ∑ᶠ (T₁₂ : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))) L)
        (_ : StatedTangle.IsSelfGluing (Sum.elim stripLeft stripRight)
          (stripTangle h₀ h₁ r hr ε₀ ε₁) T₁₂), g T₁₂ =
      ∑ μ : L, g (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr ε₀ μ μ ε₁) := by
  have hset : {T₁₂ | StatedTangle.IsSelfGluing (Sum.elim stripLeft stripRight)
      (stripTangle h₀ h₁ r hr ε₀ ε₁) T₁₂} = range fun μ : L =>
        sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr ε₀ μ μ ε₁ := by
    ext T₁₂
    rw [mem_ofPred_eq, isSelfGluing_stripTangle_iff]
    exact ⟨fun ⟨μ, h⟩ => ⟨μ, h.symm⟩, fun ⟨μ, h⟩ => ⟨μ, h.symm⟩⟩
  rw [← finsum_eq_sum_of_fintype, ← finsum_mem_range (sumStripTangle_injective hr ε₀ ε₁),
    ← hset]
  rfl

end SelfGluingLifts

/-! ### Which clause excludes which pair of half arcs -/

section SelfGluingClauses

variable {L : Type*} {h₀ h₁ r : ℝ}

/-- **Which pairs of half arcs are lifts.**  The tangle of two half arcs of the two strips, with
labels `μ₀`, `μ₁` on the first and `ν₀`, `ν₁` on the second, is a lift of the arc across the strip
with labels `ε₀`, `ε₁` exactly when the labels at the two old ends are kept, `μ₀ = ε₀` and
`ν₁ = ε₁`, and the two new ends carry the same label, `μ₁ = ν₀`. -/
theorem isSelfGluing_sumStripTangle_iff (hr : 0 < r) (ε₀ ε₁ μ₀ μ₁ ν₀ ν₁ : L) :
    StatedTangle.IsSelfGluing (Sum.elim stripLeft stripRight) (stripTangle h₀ h₁ r hr ε₀ ε₁)
        (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr μ₀ μ₁ ν₀ ν₁) ↔
      μ₀ = ε₀ ∧ ν₁ = ε₁ ∧ μ₁ = ν₀ := by
  rw [isSelfGluing_stripTangle_iff]
  constructor
  · rintro ⟨μ, h⟩
    have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    -- the labels of the four ends are read off from the tangle
    have hl : ∀ (l : L) (z : Icc (0 : ℝ) 1 × ℝ) (x : ℝ),
        (z, x) ∈ (stripTangle h₀ ((h₀ + h₁) / 2) r hr μ₀ μ₁).1.2 l ↔
          (z, x) ∈ (stripTangle h₀ ((h₀ + h₁) / 2) r hr ε₀ μ).1.2 l := fun l z x => by
      rw [← mem_sumStripTangle_ends_inl hr μ₀ μ₁ ν₀ ν₁, h, mem_sumStripTangle_ends_inl]
    have hr' : ∀ (l : L) (z : Icc (0 : ℝ) 1 × ℝ) (x : ℝ),
        (z, x) ∈ (stripTangle ((h₀ + h₁) / 2) h₁ r hr ν₀ ν₁).1.2 l ↔
          (z, x) ∈ (stripTangle ((h₀ + h₁) / 2) h₁ r hr μ ε₁).1.2 l := fun l z x => by
      rw [← mem_sumStripTangle_ends_inr hr μ₀ μ₁ ν₀ ν₁, h, mem_sumStripTangle_ends_inr]
    have e1 := (stripTangle_eq_stripTangle_iff hr μ₀ μ₁ ε₀ μ).1
      (Subtype.ext (Prod.ext rfl (funext fun l => Set.ext fun p => hl l p.1 p.2)))
    have e2 := (stripTangle_eq_stripTangle_iff hr ν₀ ν₁ μ ε₁).1
      (Subtype.ext (Prod.ext rfl (funext fun l => Set.ext fun p => hr' l p.1 p.2)))
    exact ⟨e1.1, e2.2, e1.2.trans e2.1.symm⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨μ₁, rfl⟩

/-- The clauses of a lift other than the last one, spelled out, hold for every pair of half arcs
that keeps the labels of the two old ends, whatever labels `μ` and `μ'` the two new ends carry:
the map glues two boundary lines of the two strips, the band set is the preimage, and the ends
over the boundary of the strip keep their labels.  So it is the last clause alone, two glued
ends carry the same label, that excludes the pairs with `μ ≠ μ'`. -/
theorem sumStripTangle_clauses_of_outer (hr : 0 < r) (ε₀ ε₁ μ μ' : L) :
    IsBoundarySelfGluing ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Sum.elim stripLeft stripRight) ∧
      (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr ε₀ μ μ' ε₁).1.1 =
        Prod.map (Sum.elim stripLeft stripRight) id ⁻¹' (stripTangle h₀ h₁ r hr ε₀ ε₁).1.1 ∧
      ∀ l, ∀ p : ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)) × ℝ,
        Sum.elim stripLeft stripRight p.1 ∈
            ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) →
          (p ∈ (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr ε₀ μ μ' ε₁).1.2 l ↔
            (Sum.elim stripLeft stripRight p.1, p.2) ∈ (stripTangle h₀ h₁ r hr ε₀ ε₁).1.2 l) := by
  have h := (isSelfGluing_sumStripTangle_iff (h₀ := h₀) (h₁ := h₁) hr ε₀ ε₁ ε₀ μ μ ε₁).2
    ⟨rfl, rfl, rfl⟩
  refine ⟨h.1, h.2.1, ?_⟩
  rintro l ⟨z | z, x⟩ hp
  · exact (mem_sumStripTangle_ends_inl hr ε₀ μ μ' ε₁ l z x).trans
      (stripTangle_ends_left hr ε₀ ε₁ μ l (z, x) ((stripLeft_mem_boundary_iff z).1 hp))
  · exact (mem_sumStripTangle_ends_inr hr ε₀ μ μ' ε₁ l z x).trans
      (stripTangle_ends_right hr ε₀ ε₁ μ' l (z, x) ((stripRight_mem_boundary_iff z).1 hp))

/-- The clauses of a lift other than the one on the old ends, spelled out, hold for every pair of
half arcs whose two new ends carry the same label, whatever labels `δ₀` and `δ₁` the two old ends
carry: the map glues two boundary lines of the two strips, the band set is the preimage, and two
glued ends carry the same label.  So it is the clause on the old ends alone that excludes the
pairs with `δ₀ ≠ ε₀` or `δ₁ ≠ ε₁`. -/
theorem sumStripTangle_clauses_of_middle (hr : 0 < r) (ε₀ ε₁ δ₀ δ₁ μ : L) :
    IsBoundarySelfGluing ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Sum.elim stripLeft stripRight) ∧
      (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr δ₀ μ μ δ₁).1.1 =
        Prod.map (Sum.elim stripLeft stripRight) id ⁻¹' (stripTangle h₀ h₁ r hr ε₀ ε₁).1.1 ∧
      ∀ l, ∀ p p' : ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)) × ℝ,
        Sum.elim stripLeft stripRight p.1 = Sum.elim stripLeft stripRight p'.1 → p.2 = p'.2 →
          (p ∈ (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr δ₀ μ μ δ₁).1.2 l ↔
            p' ∈ (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr δ₀ μ μ δ₁).1.2 l) := by
  have h := (isSelfGluing_sumStripTangle_iff (h₀ := h₀) (h₁ := h₁) hr δ₀ δ₁ δ₀ μ μ δ₁).2
    ⟨rfl, rfl, rfl⟩
  exact ⟨h.1, h.2.1, h.2.2.2⟩

end SelfGluingClauses

end Skein.TangleGluingSanity
