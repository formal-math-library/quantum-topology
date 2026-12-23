/-
Tests for the stated tangles of a surface, for the tangles of a marked surface, for stated
boundary tangles in general and for their isotopy.
-/
import Canon.Skein.BoundaryTangle
import Canon.Skein.TangleMonoid
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.TangleStack
import Canon.Lemmas.Skein.TangleEnds
import Canon.Lemmas.Skein.TangleEndOrder
import Canon.Lemmas.Skein.TangleStates
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.MarkedHalfPlane
import Canon.Lemmas.Skein.TangleEndDirection
import Canon.Lemmas.Skein.TangleConnected
import Canon.Lemmas.Skein.EasedRect
import Canon.Lemmas.Skein.RoughRect

/-!
# Tests for stated tangles of a surface, `P`-tangles, stated boundary tangles and isotopy

Stated tangles of a surface, `Skein.StatedSurfaceTangle I S`.

* They are the stated boundary tangles whose end locus is the boundary of the surface and whose
  labels are the two signs; every boundary point of such a tangle has exactly one of the states
  `+` and `-`; the boundary points over one component of the boundary of the surface have
  pairwise distinct heights; the ends are vertical; the set of points is compact, and the empty
  tangle is the only one without points; a connected tangle is a single component, with end
  points over at most two points of the surface.
* Closed components are allowed: every framed link of the thickened surface is a stated tangle
  of the surface without ends, for instance the cylinder over the unit circle of the plane.
* Real examples, in the thickened half-plane and the thickened strip, and things that fail: see
  below; the examples with ends are stated tangles of these surfaces.

`P`-tangles of a marked surface, `Skein.MarkedTangle I P`.

* They are the boundary tangles with end locus `P` and without states: the end points lie over
  marked points, the ends are vertical, the set of points is compact and determines the tangle,
  and the second component is the set of the end points.  Closed components are allowed: every
  framed link of the thickened surface, for instance the cylinder over the unit circle of the
  plane, is a `P`-tangle without ends, whatever `P` is.  When the marked points are isolated,
  as in the source, the sets of points of the `P`-tangles are exactly those of the systems of
  bands whose ends are vertical segments over marked points, with no condition on the heights;
  more marked points give more tangles.
* Real examples, in the half-plane with the two marked boundary points `(0, 0)` and `(0, 1)`: the
  level U-turn, whose two ends lie over the two marked points at one height; the teardrop, with
  two ends over one marked point at different heights.
* Things that fail: the U-turn when one of its end points is not marked; a flat band; a band in
  the vertical plane `y = 0`, such as a half-annulus, which is framed upwards at one end and
  downwards at the other.

Stated boundary tangles, with any end locus and any labels.

* Properties: the end points are the points of the bands on the boundary of the thickened
  surface; they lie over the end locus; over one connected component of the end locus they have
  pairwise distinct heights; the ends are vertical segments; the set of points is compact; a
  tangle without points has no ends.
* Special cases: with an empty end locus the tangles are the framed links of the thickened
  surface, and every framed link is a tangle without ends; with one label a tangle is determined
  by its points.
* Real examples: the empty tangle; the U-turn, a stated tangle of the half-plane, with its
  points and its ends with their states written out; the teardrop, with two ends over one
  boundary point; an arc across the thickened strip, a stated tangle of the strip whose ends lie
  over the two components of the boundary at one height; the cylinder over the unit circle of
  the plane.
* Things that fail: the band of the U-turn at a constant height is not a stated tangle of the
  half-plane (two ends at one height over the connected boundary line); the band of the U-turn
  for an end locus that misses one of its end points; a flat band, whose ends are not
  vertical; a band with vertical ends framed upwards at one end and downwards at the other, the
  half-annulus `1 ≤ x ^ 2 + h ^ 2 ≤ 4` of the vertical plane `y = 0`: a stated tangle of the
  half-plane inside this plane has no ends at all; the union of two U-turns that cross; the
  union of a closed band and two U-turns that it meets; a band with vertical upward ends and
  a cusp in the middle, the image of the rectangle under a smooth injective map that is not an
  immersion; a rectangle that is only once continuously differentiable.

Isotopy.

* Properties: it is reflexive and symmetric; two deformations, the second starting with the
  parametrisation at which the first stops, can be run one after the other; moving a tangle
  along a change of heights is an isotopy; isotopic tangles are empty together, so that the
  empty tangle is isotopic only to itself, and have the same labels on their ends; over a
  connected end locus the order of the heights of ends with different labels is kept; over a
  totally disconnected end locus, such as a finite set of marked points, the ends stay over the
  same points; the classes are those of the equivalence relation generated by isotopy, that is,
  two tangles have the same class exactly when a chain of isotopies joins them.
* Real examples and things that fail, for stated tangles of the half-plane: the U-turn is
  isotopic to its translate by one unit of height, a different tangle, and to its translate
  along the boundary line, whose ends lie over other boundary points; it is not isotopic to the
  empty tangle, nor to the U-turn with other states, nor to the U-turn with the heights of its
  ends with the states `+` and `-` exchanged.
-/

namespace BoundaryTangleSanity

open scoped Manifold ContDiff
open Set Skein

/-! ### General properties of stated boundary tangles -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- The end points of a stated boundary tangle, whatever their labels, are exactly the points of
its bands that lie on the boundary of the thickened surface. -/
theorem setOf_mem_ends_eq (T : StatedTangle I X L) :
    {p | ∃ l, p ∈ T.1.2 l} = T.1.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
  T.iUnion_ends_eq_inter_boundary

/-- The boundary points of a stated boundary tangle lie over the end locus. -/
theorem fst_mem_of_mem_boundary (T : StatedTangle I X L) {p : S × ℝ} (hp : p ∈ T.1.1)
    (hb : p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) : p.1 ∈ X := by
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  rw [hB] at hp
  obtain ⟨j, t, ht, s, hs, rfl⟩ := h.exists_end_of_mem_boundary hp hb
  exact (h.2.1 j t ht s hs).1

/-- Two boundary points of a stated boundary tangle that lie over one connected component of the
end locus and have the same height are equal: over a component the end points have pairwise
distinct heights. -/
theorem eq_of_snd_eq (T : StatedTangle I X L) {p q : S × ℝ} (hp : p ∈ T.1.1) (hq : q ∈ T.1.1)
    (hpb : p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ))
    (hqb : q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ))
    (hc : connectedComponentIn X p.1 = connectedComponentIn X q.1) (hh : p.2 = q.2) : p = q := by
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  rw [hB] at hp hq
  exact h.2.2.2 p hp q hq hpb hqb hc hh

/-- The ends of a stated boundary tangle are vertical: through each boundary point of the tangle
there is a vertical segment of positive length that lies in the tangle. -/
theorem exists_vertical_segment (T : StatedTangle I X L) {p : S × ℝ} (hp : p ∈ T.1.1)
    (hb : p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) :
    ∃ α β : ℝ, α < β ∧ p.2 ∈ Icc α β ∧ ∀ h ∈ Icc α β, (p.1, h) ∈ T.1.1 := by
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  rw [hB] at hp
  obtain ⟨j, t, ht, s, hs, rfl⟩ := h.exists_end_of_mem_boundary hp hb
  have ht01 : t ∈ Icc (0 : ℝ) 1 := by
    rcases ht with rfl | rfl
    · exact left_mem_Icc.2 zero_le_one
    · exact right_mem_Icc.2 zero_le_one
  have hmono := h.2.2.1 j t ht
  have hcont : ContinuousOn (fun s' : ℝ => (a j (t, s')).2) (Icc (-1) 1) := by
    have h1 : ContinuousOn (a j) bandRect := (h.1.2.1 j).continuousOn
    have h2 : ContinuousOn (fun s' : ℝ => a j (t, s')) (Icc (-1) 1) :=
      h1.comp (by fun_prop) fun s' hs' => ⟨ht01, hs'⟩
    exact continuous_snd.comp_continuousOn h2
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := left_mem_Icc.2 (by norm_num)
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := right_mem_Icc.2 (by norm_num)
  refine ⟨(a j (t, -1)).2, (a j (t, 1)).2, hmono hm1 h1 (by norm_num),
    ⟨hmono.monotoneOn hm1 hs hs.1, hmono.monotoneOn hs h1 hs.2⟩, fun k hk => ?_⟩
  obtain ⟨s', hs', e⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont hk
  have hpt : ((a j (t, s)).1, k) = a j (t, s') := by
    refine Prod.ext ?_ e.symm
    change (a j (t, s)).1 = (a j (t, s')).1
    rw [(h.2.1 j t ht s hs).2, (h.2.1 j t ht s' hs').2]
  rw [hpt, hB]
  exact Or.inr (mem_iUnion.2 ⟨j, (t, s'), ⟨ht01, hs'⟩, rfl⟩)

/-- The set of points of a stated boundary tangle is compact. -/
theorem isCompact_bands (T : StatedTangle I X L) : IsCompact T.1.1 := by
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  rw [hB]
  refine IsCompact.union ?_ ?_
  · rw [bandSet_eq_iUnion]
    exact isCompact_iUnion fun i => h.1.1.isCompact_band i
  · refine isCompact_iUnion fun j => ?_
    have hK : IsCompact bandRect := isCompact_Icc.prod isCompact_Icc
    exact hK.image_of_continuousOn (h.1.2.1 j).continuousOn

/-- A stated boundary tangle without points has no ends. -/
theorem ends_eq_empty_of_bands_eq_empty (T : StatedTangle I X L) (h : T.1.1 = ∅) (l : L) :
    T.1.2 l = ∅ := by
  rw [StatedTangle.eq_empty_of_fst_eq_empty h]
  rfl

end General

/-! ### Stated tangles of a surface -/

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- The stated tangles of a surface are the stated boundary tangles whose end locus is the
boundary of the surface and whose labels are the two signs. -/
theorem statedSurfaceTangle_eq : StatedSurfaceTangle I S = StatedTangle I (I.boundary S) ℤˣ :=
  rfl

/-- The end points of a stated tangle of a surface with the state `+` and those with the state
`-` are together the points of the tangle on the boundary of the thickened surface: every
boundary point of the tangle has a state. -/
theorem ends_one_union_ends_neg_one (T : StatedSurfaceTangle I S) :
    T.1.2 1 ∪ T.1.2 (-1) = T.1.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
  rw [← T.iUnion_ends_eq_inter_boundary]
  ext p
  constructor
  · rintro (h | h)
    · exact ⟨1, h⟩
    · exact ⟨-1, h⟩
  · rintro ⟨l, hl⟩
    rcases Int.units_eq_one_or l with rfl | rfl
    · exact Or.inl hl
    · exact Or.inr hl

/-- No end point of a stated tangle of a surface has both states. -/
theorem disjoint_ends_one_ends_neg_one (T : StatedSurfaceTangle I S) :
    Disjoint (T.1.2 1) (T.1.2 (-1)) := by
  rw [Set.disjoint_left]
  intro p h1 h2
  have hp := T.ends_subset_inter_boundary 1 h1
  exact absurd ((T.existsUnique_mem_ends hp.1 hp.2).unique h1 h2) (by decide)

/-- The heights of the end points: two boundary points of a stated tangle of a surface that lie
over the same connected component of the boundary of the surface, a boundary edge, and have the
same height are equal. -/
theorem eq_of_snd_eq_of_boundary (T : StatedSurfaceTangle I S) {p q : S × ℝ} (hp : p ∈ T.1.1)
    (hq : q ∈ T.1.1) (hpb : p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ))
    (hqb : q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ))
    (hc : connectedComponentIn (I.boundary S) p.1 = connectedComponentIn (I.boundary S) q.1)
    (hh : p.2 = q.2) : p = q :=
  eq_of_snd_eq T hp hq hpb hqb hc hh

/-- The framing at the end points: through each boundary point of a stated tangle of a surface
there is a vertical segment of positive length that lies in the tangle. -/
theorem exists_vertical_segment_of_boundary (T : StatedSurfaceTangle I S) {p : S × ℝ}
    (hp : p ∈ T.1.1) (hb : p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) :
    ∃ α β : ℝ, α < β ∧ p.2 ∈ Icc α β ∧ ∀ h ∈ Icc α β, (p.1, h) ∈ T.1.1 :=
  exists_vertical_segment T hp hb

/-- The set of points of a stated tangle of a surface is compact, and there is exactly one
stated tangle without points, the empty tangle. -/
theorem isCompact_bands_and_existsUnique_empty :
    (∀ T : StatedSurfaceTangle I S, IsCompact T.1.1) ∧
      ∃! T : StatedSurfaceTangle I S, T.1.1 = ∅ :=
  ⟨fun T => isCompact_bands T,
    StatedTangle.empty I (I.boundary S) ℤˣ, rfl,
    fun _ hT => StatedTangle.eq_empty_of_fst_eq_empty hT⟩

/-- The components of a stated tangle of a surface are pairwise disjoint, so that a connected
tangle is a single component, with at most two ends: of any three boundary points of a
connected stated tangle, two lie over the same point of the surface. -/
theorem fst_eq_or_of_isPreconnected [T2Space S] (T : StatedSurfaceTangle I S)
    (hT : IsPreconnected T.1.1) {p₁ p₂ p₃ : S × ℝ}
    (h₁ : p₁ ∈ T.1.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ))
    (h₂ : p₂ ∈ T.1.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ))
    (h₃ : p₃ ∈ T.1.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) :
    p₁.1 = p₂.1 ∨ p₁.1 = p₃.1 ∨ p₂.1 = p₃.1 :=
  T.fst_eq_or_of_isPreconnected hT h₁ h₂ h₃

end Surface

/-! ### Framed links and tangles without states -/

section Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- With an empty end locus a stated boundary tangle has no ends. -/
theorem ends_eq_empty_of_locus_eq_empty (T : StatedTangle I (∅ : Set S) L) (l : L) :
    T.1.2 l = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
  have hmem : p ∈ {p | ∃ l, p ∈ T.1.2 l} := ⟨l, hp⟩
  rw [setOf_mem_ends_eq] at hmem
  exact fst_mem_of_mem_boundary T hmem.1 hmem.2

/-- With an empty end locus the stated boundary tangles are the framed links of the thickened
surface: a subset of `S × ℝ` is the set of points of such a tangle exactly when it is the set of
points of a framed link. -/
theorem exists_bands_eq_iff_exists_framedLink [T2Space S] [IsManifold I ∞ S] (B : Set (S × ℝ)) :
    (∃ T : StatedTangle I (∅ : Set S) L, T.1.1 = B) ↔
      ∃ K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), (K : Set (S × ℝ)) = B := by
  constructor
  · rintro ⟨T, rfl⟩
    obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
    have hm : m = 0 := by
      by_contra hm
      have j : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
      exact (h.2.1 j 0 (Or.inl rfl) 0 ⟨by norm_num, by norm_num⟩).1
    subst hm
    exact ⟨⟨bandSet c, n, c, h.1.1, rfl⟩, (hB.trans (bandSystemSet_fin_zero_right c a)).symm⟩
  · rintro ⟨K, rfl⟩
    obtain ⟨n, b, hb, hK⟩ := K.exists_bands
    exact ⟨linkTangle ∅ L hb, hK.symm⟩

/-- Every framed link of the thickened surface is a stated boundary tangle without ends,
whatever the end locus and the labels. -/
theorem exists_bands_eq_framedLink (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    ∃ T : StatedTangle I X L, T.1.1 = K ∧ ∀ l, T.1.2 l = ∅ := by
  obtain ⟨n, b, hb, hK⟩ := K.exists_bands
  exact ⟨linkTangle X L hb, hK.symm, fun _ => rfl⟩

/-- Closed components are allowed in a stated tangle of a surface: every framed link of the
thickened surface is the set of points of a stated tangle of the surface, which has no end with
either state. -/
theorem exists_statedSurfaceTangle_bands_eq_framedLink [IsManifold I ∞ S]
    (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    ∃ T : StatedSurfaceTangle I S, T.1.1 = K ∧ ∀ ε, T.1.2 ε = ∅ :=
  exists_bands_eq_framedLink K

/-- With the one-point type of labels a stated boundary tangle is a tangle without states: it is
determined by the set of points of its bands. -/
theorem eq_of_bands_eq {T T' : StatedTangle I X Unit} (h : T.1.1 = T'.1.1) : T = T' :=
  StatedTangle.ext_of_fst_eq h

/-- Forgetting the states: every stated boundary tangle has the bands of a tangle without
states. -/
theorem exists_unit_bands_eq (T : StatedTangle I X L) :
    ∃ T' : StatedTangle I X Unit, T'.1.1 = T.1.1 := by
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  exact ⟨⟨(bandSystemSet c a, bandEnds a fun _ _ => ()), n, m, c, a, fun _ _ => (), h, rfl, rfl⟩,
    hB.symm⟩

end Links

/-! ### Real examples -/

section Examples

variable {L : Type*}

open HalfPlaneBand

/-- The empty set is a stated boundary tangle, and it is the only one without points. -/
theorem existsUnique_bands_eq_empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {S : Type*}
    [TopologicalSpace S] [ChartedSpace H S] (X : Set S) (L : Type*) :
    ∃! T : StatedTangle I X L, T.1.1 = ∅ :=
  ⟨StatedTangle.empty I X L, rfl, fun _ hT => StatedTangle.eq_empty_of_fst_eq_empty hT⟩

/-- A real example with ends: the U-turn in the thickened half-plane.  Its band lies over the
arc `t ↦ (t (1 - t), t)`, `0 ≤ t ≤ 1`, which joins the boundary points `(0, 0)` and `(0, 1)`,
within `1 / 2` of the height `h₀ + (h₁ - h₀) t`; its two ends are the vertical segments around
the heights `h₀` and `h₁` over the two boundary points, with the states `ε₀` and `ε₁`.  The two
ends must not overlap in height: `1 < |h₀ - h₁|`. -/
theorem exists_uTurn (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : ℤˣ) :
    ∃ T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2),
      T.1.1 = {q | ∃ t ∈ Icc (0 : ℝ) 1, q.1.val 0 = t * (1 - t) ∧ q.1.val 1 = t ∧
        |q.2 - (h₀ + (h₁ - h₀) * t)| ≤ 1 / 2} ∧
      ∀ l, T.1.2 l = {q | q.1.val 0 = 0 ∧ ((ε₀ = l ∧ q.1.val 1 = 0 ∧ |q.2 - h₀| ≤ 1 / 2) ∨
        (ε₁ = l ∧ q.1.val 1 = 1 ∧ |q.2 - h₁| ≤ 1 / 2))} :=
  ⟨uTurnTangle h₀ h₁ hh ε₀ ε₁, uTurnTangle_bands hh ε₀ ε₁, uTurnTangle_ends hh ε₀ ε₁⟩

/-- Each of the two states occurs on an end of some stated tangle of the half-plane, all of
whose boundary points carry a state. -/
theorem exists_ends_nonempty (l : ℤˣ) :
    ∃ T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2),
      (T.1.2 l).Nonempty ∧
        T.1.2 1 ∪ T.1.2 (-1) =
          T.1.1 ∩ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) := by
  refine ⟨uTurnTangle 2 0 (by norm_num) l l, ⟨(pt 0 0, 2), ?_⟩,
    ends_one_union_ends_neg_one _⟩
  rw [uTurnTangle_ends]
  exact ⟨by rw [pt_val_zero, max_self], Or.inl ⟨rfl, pt_val_one 0 0, by norm_num⟩⟩

/-- A real example with two ends over one boundary point: the teardrop in the thickened
half-plane has two boundary points over the point `(0, 0)`, at the different heights `0` and
`1`.  They lie on two different ends: the point at the height `1 / 2` between them is not a
point of the tangle. -/
theorem exists_two_ends_over_point (ε₀ ε₁ : ℤˣ) :
    ∃ T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2),
      (pt 0 0, (0 : ℝ)) ∈ T.1.1 ∧ (pt 0 0, (1 : ℝ)) ∈ T.1.1 ∧
        (pt 0 0, (1 / 2 : ℝ)) ∉ T.1.1 ∧
        pt 0 0 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  refine ⟨teardropTangle ε₀ ε₁, ?_, ?_, ?_, pt_mem_boundary_iff.2 le_rfl⟩
  · rw [teardropTangle_bands]
    exact ⟨0, left_mem_Icc.2 zero_le_one, by rw [pt_val_zero]; norm_num,
      by rw [pt_val_one]; norm_num, by norm_num⟩
  · rw [teardropTangle_bands]
    exact ⟨1, right_mem_Icc.2 zero_le_one, by rw [pt_val_zero]; norm_num,
      by rw [pt_val_one]; norm_num, by norm_num⟩
  · rw [teardropTangle_bands]
    rintro ⟨t, -, h0, -, hq⟩
    rw [pt_val_zero, max_self] at h0
    rw [abs_le] at hq
    dsimp only at hq
    rcases mul_eq_zero.1 h0.symm with h | h
    · linarith [hq.2]
    · linarith [hq.1]

/-- A real example with ends over two components of the boundary: the strip `[0, 1] × ℝ` has a
stated tangle, an arc across the thickened strip, with two different boundary points at the
same height.  They lie over the two boundary lines of the strip. -/
theorem exists_boundary_points_same_height :
    ∃ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
      ∃ p ∈ T.1.1, ∃ q ∈ T.1.1,
        p ∈ (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) × ℝ) ∧
        q ∈ (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) × ℝ) ∧
        p.2 = q.2 ∧ p ≠ q := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨stripTangle 0 0 1 one_pos 1 1, ((⟨0, z0⟩, 0), 0), ?_, ((⟨1, z1⟩, 0), 0), ?_, ?_, ?_,
    rfl, ?_⟩
  · rw [mem_stripTangle_bands]
    exact ⟨rfl, by norm_num⟩
  · rw [mem_stripTangle_bands]
    exact ⟨rfl, by norm_num⟩
  · rw [TangleStack.mem_boundary_prod_real_iff, mem_boundary_strip_iff]
    exact Or.inl rfl
  · rw [TangleStack.mem_boundary_prod_real_iff, mem_boundary_strip_iff]
    exact Or.inr rfl
  · intro h
    have h1 : ((⟨0, z0⟩ : Icc (0 : ℝ) 1) : ℝ) = ((⟨1, z1⟩ : Icc (0 : ℝ) 1) : ℝ) :=
      congrArg (fun x : (Icc (0 : ℝ) 1 × ℝ) × ℝ => (x.1.1 : ℝ)) h
    norm_num at h1

/-- A real example without ends: the cylinder of half-height `1` over the unit circle of the
plane is a stated boundary tangle, for every end locus and every type of labels. -/
theorem exists_cylinder (X : Set ℂ) (L : Type*) :
    ∃ T : StatedTangle 𝓘(ℝ, ℂ) X L,
      T.1.1 = Metric.sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 ∧ ∀ l, T.1.2 l = ∅ := by
  refine ⟨linkTangle X L CircleBand.isBandFamily_band, ?_, fun _ => rfl⟩
  change bandSet (fun _ : Fin 1 => CircleBand.band) = _
  rw [CircleBand.bandSet_band]
  ext p
  simp [abs_le]

/-- A real example with a closed component: the cylinder of half-height `1` over the unit circle
of the plane, a surface without boundary, is the set of points of a stated tangle of the plane,
which has no end with either state. -/
theorem exists_statedSurfaceTangle_cylinder :
    ∃ T : StatedSurfaceTangle 𝓘(ℝ, ℂ) ℂ,
      T.1.1 = Metric.sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 ∧ ∀ ε, T.1.2 ε = ∅ :=
  exists_cylinder _ _

end Examples

/-! ### Things that fail -/

section Failures

variable {L : Type*}

open HalfPlaneBand

/-- Something that fails: the band over the arc `t ↦ (t (1 - t), t)` at the constant height `0`
is not the set of points of a stated tangle of the half-plane.  Its two ends lie over the
connected boundary line at the same heights. -/
theorem not_exists_bands_eq_level_uTurn :
    ¬ ∃ T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2),
      T.1.1 = {q | ∃ t ∈ Icc (0 : ℝ) 1, q.1.val 0 = t * (1 - t) ∧ q.1.val 1 = t ∧
        |q.2| ≤ 1 / 2} := by
  rintro ⟨T, hT⟩
  have hp : (pt 0 0, (0 : ℝ)) ∈ T.1.1 := by
    rw [hT]
    exact ⟨0, left_mem_Icc.2 zero_le_one, by rw [pt_val_zero]; norm_num,
      by rw [pt_val_one], by norm_num⟩
  have hq : (pt 0 1, (0 : ℝ)) ∈ T.1.1 := by
    rw [hT]
    exact ⟨1, right_mem_Icc.2 zero_le_one, by rw [pt_val_zero]; norm_num,
      by rw [pt_val_one], by norm_num⟩
  have hb0 : pt 0 0 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := pt_mem_boundary_iff.2 le_rfl
  have hb1 : pt 0 1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := pt_mem_boundary_iff.2 le_rfl
  have hc : connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (pt 0 0) =
      connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (pt 0 1) := by
    rw [isPreconnected_boundary_halfPlane.connectedComponentIn hb0,
      isPreconnected_boundary_halfPlane.connectedComponentIn hb1]
  have h := eq_of_snd_eq T hp hq (TangleStack.mem_boundary_prod_real_iff.2 hb0)
    (TangleStack.mem_boundary_prod_real_iff.2 hb1) hc rfl
  have h1 : pt 0 0 = pt 0 1 := congrArg Prod.fst h
  rw [pt_zero_eq_iff] at h1
  norm_num at h1

/-- Something that fails: the band of the U-turn, which ends over the boundary points `(0, 0)`
and `(0, 1)`, is not a stated boundary tangle for an end locus that misses the point `(0, 1)`. -/
theorem not_exists_bands_eq_uTurn_of_notMem {X : Set (EuclideanHalfSpace 2)} (hX : pt 0 1 ∉ X)
    (h₀ h₁ : ℝ) :
    ¬ ∃ T : StatedTangle (𝓡∂ 2) X L,
      T.1.1 = {q | ∃ t ∈ Icc (0 : ℝ) 1, q.1.val 0 = t * (1 - t) ∧ q.1.val 1 = t ∧
        |q.2 - (h₀ + (h₁ - h₀) * t)| ≤ 1 / 2} := by
  rintro ⟨T, hT⟩
  have hq : (pt 0 1, h₁) ∈ T.1.1 := by
    rw [hT]
    exact ⟨1, right_mem_Icc.2 zero_le_one, by rw [pt_val_zero]; norm_num,
      by rw [pt_val_one], by norm_num⟩
  exact hX (fst_mem_of_mem_boundary T hq
    (TangleStack.mem_boundary_prod_real_iff.2 (pt_mem_boundary_iff.2 le_rfl)))

/-- Something that fails: a flat band, lying at height `0` over the rectangle
`0 ≤ x ≤ 1`, `|y| ≤ 1` of the half-plane, is not the set of points of a stated tangle of the
half-plane.  It meets the boundary in a horizontal segment, while the ends of a tangle are
vertical. -/
theorem not_exists_bands_eq_flat :
    ¬ ∃ T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2),
      T.1.1 = {q | q.1.val 0 ≤ 1 ∧ |q.1.val 1| ≤ 1 ∧ q.2 = 0} := by
  rintro ⟨T, hT⟩
  have hp : (pt 0 0, (0 : ℝ)) ∈ T.1.1 := by
    rw [hT]
    exact ⟨by rw [pt_val_zero]; norm_num, by rw [pt_val_one]; norm_num, rfl⟩
  obtain ⟨α, β, hαβ, -, hseg⟩ := exists_vertical_segment T hp
    (TangleStack.mem_boundary_prod_real_iff.2 (pt_mem_boundary_iff.2 le_rfl))
  have hα := hseg α (left_mem_Icc.2 hαβ.le)
  have hβ := hseg β (right_mem_Icc.2 hαβ.le)
  rw [hT] at hα hβ
  have e1 : α = 0 := hα.2.2
  have e2 : β = 0 := hβ.2.2
  rw [e1, e2] at hαβ
  exact lt_irrefl _ hαβ

/-- The framing at the end points is upward, not merely vertical: a stated tangle of the
half-plane that lies in the vertical plane `y = 0` has no end points.  A band in this plane with
its two ends on the boundary is framed upwards at one end and downwards at the other. -/
theorem ends_eq_empty_of_vertical_plane (T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2))
    (hT : ∀ q ∈ T.1.1, q.1.val 1 = 0) (l : ℤˣ) : T.1.2 l = ∅ :=
  T.ends_eq_empty_of_vertical_plane hT l

/-- Something that fails: a band with vertical ends whose framing is upward at one end and
downward at the other.  The half-annulus `1 ≤ x ^ 2 + h ^ 2 ≤ 4` of the vertical plane `y = 0`
is a band around a half-circle; its ends are the vertical segments of heights `1 ≤ h ≤ 2` and
`-2 ≤ h ≤ -1` over the boundary point `(0, 0)`, and its framing, which points away from the
centre of the half-circle, is upward at the upper end and downward at the lower end.  It is not
the set of points of a stated tangle of the half-plane. -/
theorem not_exists_bands_eq_halfAnnulus :
    ¬ ∃ T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2),
      T.1.1 = {q | q.1.val 1 = 0 ∧ 1 ≤ q.1.val 0 ^ 2 + q.2 ^ 2 ∧
        q.1.val 0 ^ 2 + q.2 ^ 2 ≤ 4} := by
  rintro ⟨T, hT⟩
  have hp : (pt 0 0, (1 : ℝ)) ∈ T.1.1 := by
    rw [hT]
    exact ⟨pt_val_one 0 0, by rw [pt_val_zero]; norm_num, by rw [pt_val_zero]; norm_num⟩
  have hmem : (pt 0 0, (1 : ℝ)) ∈ T.1.2 1 ∪ T.1.2 (-1) := by
    rw [ends_one_union_ends_neg_one]
    exact ⟨hp, TangleStack.mem_boundary_prod_real_iff.2 (pt_mem_boundary_iff.2 le_rfl)⟩
  have hplane : ∀ q ∈ T.1.1, q.1.val 1 = 0 := fun q hq => by
    rw [hT] at hq
    exact hq.1
  rw [ends_eq_empty_of_vertical_plane T hplane, ends_eq_empty_of_vertical_plane T hplane,
    union_empty] at hmem
  exact hmem

/-- Something that fails: two bands that cross.  The U-turn over the arc `t ↦ (t (1 - t), t)`
at the heights `2 - 2 t` and the U-turn over the arc `t ↦ (t (1 - t), t + 1 / 2)` at the heights
`4 - 14 t` have four vertical ends, at different heights, over four boundary points; they cross
over the point `(3 / 16, 3 / 4)` of the half-plane, where both are at the height `1 / 2`.  Their
union is not the set of points of a stated tangle of the half-plane: the components of a tangle
are embedded and pairwise disjoint. -/
theorem not_exists_bands_eq_crossing_uTurns :
    ¬ ∃ T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2),
      T.1.1 = {q | ∃ t ∈ Icc (0 : ℝ) 1, q.1.val 0 = t * (1 - t) ∧
        ((q.1.val 1 = t ∧ |q.2 - (2 - 2 * t)| ≤ 1 / 2) ∨
          (q.1.val 1 = t + 1 / 2 ∧ |q.2 - (4 - 14 * t)| ≤ 1 / 2))} := by
  rintro ⟨T, hT⟩
  have hpre : ∀ g η : ℝ → ℝ, ContDiff ℝ ∞ g → Continuous η →
      IsPreconnected (verticalBand (arch g) η (1 / 2) '' bandRect) := by
    intro g η hg hη
    have hrect : IsPreconnected bandRect :=
      ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).isPreconnected
    have h1 : ContinuousOn (fun p : ℝ × ℝ => arch g p.1) bandRect :=
      (contMDiffOn_arch hg).continuousOn.comp continuous_fst.continuousOn fun p hp => hp.1
    have h2 : Continuous fun p : ℝ × ℝ => η p.1 + 1 / 2 * p.2 := by fun_prop
    exact hrect.image _ (h1.prodMk h2.continuousOn)
  have hB : T.1.1 = verticalBand (arch id) (fun t => 2 - 2 * t) (1 / 2) '' bandRect ∪
      verticalBand (arch fun t => t + 1 / 2) (fun t => 4 - 14 * t) (1 / 2) '' bandRect := by
    rw [hT, image_verticalBand_bandRect _ _ (by norm_num),
      image_verticalBand_bandRect _ _ (by norm_num)]
    ext q
    constructor
    · rintro ⟨t, ht, e0, ⟨e1, hq⟩ | ⟨e1, hq⟩⟩
      · exact Or.inl ⟨t, ht, (eq_arch_iff _ ht _).2 ⟨e0, e1⟩, hq⟩
      · exact Or.inr ⟨t, ht, (eq_arch_iff _ ht _).2 ⟨e0, e1⟩, hq⟩
    · rintro (⟨t, ht, e, hq⟩ | ⟨t, ht, e, hq⟩)
      · obtain ⟨e0, e1⟩ := (eq_arch_iff _ ht _).1 e
        exact ⟨t, ht, e0, Or.inl ⟨e1, hq⟩⟩
      · obtain ⟨e0, e1⟩ := (eq_arch_iff _ ht _).1 e
        exact ⟨t, ht, e0, Or.inr ⟨e1, hq⟩⟩
  have hconn : IsPreconnected T.1.1 := by
    rw [hB]
    refine IsPreconnected.union
      (verticalBand (arch id) (fun t => 2 - 2 * t) (1 / 2) (3 / 4, 0)) ?_ ?_
      (hpre _ _ contDiff_id (by fun_prop)) (hpre _ _ (by fun_prop) (by fun_prop))
    · exact mem_image_of_mem _ ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    · refine ⟨(1 / 4, 0), ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
        Prod.ext ?_ ?_⟩
      · refine (eq_arch_iff _ ⟨by norm_num, by norm_num⟩ _).2 ⟨?_, ?_⟩
        · change (arch (fun t => t + 1 / 2) (1 / 4)).val 0 = _
          rw [arch_val_zero]
          norm_num
        · change (arch (fun t => t + 1 / 2) (1 / 4)).val 1 = _
          rw [arch_val_one]
          norm_num
      · change (4 : ℝ) - 14 * (1 / 4) + 1 / 2 * 0 = 2 - 2 * (3 / 4) + 1 / 2 * 0
        norm_num
  have hb : ∀ (y h : ℝ), (pt 0 y, h) ∈
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) := fun y h =>
    TangleStack.mem_boundary_prod_real_iff.2 (pt_mem_boundary_iff.2 le_rfl)
  have h₁ : (pt 0 0, (2 : ℝ)) ∈ T.1.1 := by
    rw [hT]
    exact ⟨0, left_mem_Icc.2 zero_le_one, by rw [pt_val_zero]; norm_num,
      Or.inl ⟨pt_val_one 0 0, by norm_num⟩⟩
  have h₂ : (pt 0 1, (0 : ℝ)) ∈ T.1.1 := by
    rw [hT]
    exact ⟨1, right_mem_Icc.2 zero_le_one, by rw [pt_val_zero]; norm_num,
      Or.inl ⟨pt_val_one 0 1, by norm_num⟩⟩
  have h₃ : (pt 0 (1 / 2), (4 : ℝ)) ∈ T.1.1 := by
    rw [hT]
    exact ⟨0, left_mem_Icc.2 zero_le_one, by rw [pt_val_zero]; norm_num,
      Or.inr ⟨by rw [pt_val_one]; norm_num, by norm_num⟩⟩
  have := t2Space_euclideanHalfSpace 2
  rcases fst_eq_or_of_isPreconnected T hconn ⟨h₁, hb _ _⟩ ⟨h₂, hb _ _⟩ ⟨h₃, hb _ _⟩ with
    e | e | e
  · have e' : pt 0 0 = pt 0 1 := e
    rw [pt_zero_eq_iff] at e'
    norm_num at e'
  · have e' : pt 0 0 = pt 0 (1 / 2) := e
    rw [pt_zero_eq_iff] at e'
    norm_num at e'
  · have e' : pt 0 1 = pt 0 (1 / 2) := e
    rw [pt_zero_eq_iff] at e'
    norm_num at e'

/-- Something that fails: a closed band that meets two U-turns.  The annulus of the points
`(5 / 4 + cos θ, 3 / 2 + s)` of the half-plane at the heights `sin θ`, `|s| ≤ 1`, lies in the
interior of the thickened half-plane and meets the U-turn over the arc `t ↦ (t (1 - t), t)` at the
heights `2 - 4 t` and the disjoint U-turn over the arc `t ↦ (t (1 - t), t + 2)` at the heights
`5 - 10 t`, over `(1 / 4, 1 / 2)` and `(1 / 4, 5 / 2)` at the height `0`.  The union of the three
bands is not the set of points of a stated tangle of the half-plane: the closed components of a
tangle are disjoint from the components with end points. -/
theorem not_exists_bands_eq_annulus_meeting_uTurns :
    ¬ ∃ T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2),
      T.1.1 = {q | (∃ t ∈ Icc (0 : ℝ) 1, q.1.val 0 = t * (1 - t) ∧
          ((q.1.val 1 = t ∧ |q.2 - (2 - 4 * t)| ≤ 1 / 2) ∨
            (q.1.val 1 = t + 2 ∧ |q.2 - (5 - 10 * t)| ≤ 1 / 2))) ∨
        ∃ θ : ℝ, ∃ s ∈ Icc (-1 : ℝ) 1, q.1.val 0 = 5 / 4 + Real.cos θ ∧
          q.1.val 1 = 3 / 2 + s ∧ q.2 = Real.sin θ} := by
  rintro ⟨T, hT⟩
  have hpre : ∀ g η : ℝ → ℝ, ContDiff ℝ ∞ g → Continuous η →
      IsPreconnected (verticalBand (arch g) η (1 / 2) '' bandRect) := by
    intro g η hg hη
    have hrect : IsPreconnected bandRect :=
      ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).isPreconnected
    have h1 : ContinuousOn (fun p : ℝ × ℝ => arch g p.1) bandRect :=
      (contMDiffOn_arch hg).continuousOn.comp continuous_fst.continuousOn fun p hp => hp.1
    have h2 : Continuous fun p : ℝ × ℝ => η p.1 + 1 / 2 * p.2 := by fun_prop
    exact hrect.image _ (h1.prodMk h2.continuousOn)
  have hu : ∀ θ : ℝ, (0 : ℝ) ≤ 5 / 4 + Real.cos θ := fun θ => by
    linarith [Real.neg_one_le_cos θ]
  let c : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ := fun p =>
    (pt (5 / 4 + Real.cos p.1) (3 / 2 + p.2), Real.sin p.1)
  have hc : IsPreconnected (c '' univ ×ˢ Icc (-1 : ℝ) 1) := by
    refine (isPreconnected_univ.prod isPreconnected_Icc).image c (Continuous.continuousOn ?_)
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
    fun_prop
  have hB : T.1.1 = (verticalBand (arch id) (fun t => 2 - 4 * t) (1 / 2) '' bandRect ∪
      c '' univ ×ˢ Icc (-1 : ℝ) 1) ∪
      verticalBand (arch fun t => t + 2) (fun t => 5 - 10 * t) (1 / 2) '' bandRect := by
    rw [hT, image_verticalBand_bandRect _ _ (by norm_num),
      image_verticalBand_bandRect _ _ (by norm_num)]
    ext q
    constructor
    · rintro (⟨t, ht, e0, ⟨e1, hq⟩ | ⟨e1, hq⟩⟩ | ⟨θ, s, hs, e0, e1, e2⟩)
      · exact Or.inl (Or.inl ⟨t, ht, (eq_arch_iff _ ht _).2 ⟨e0, e1⟩, hq⟩)
      · exact Or.inr ⟨t, ht, (eq_arch_iff _ ht _).2 ⟨e0, e1⟩, hq⟩
      · refine Or.inl (Or.inr ⟨(θ, s), ⟨mem_univ _, hs⟩, Prod.ext ?_ e2.symm⟩)
        refine Subtype.ext (PiLp.ext fun i => ?_)
        fin_cases i
        · change (pt _ _).val 0 = q.1.val 0
          rw [pt_val_zero, max_eq_left (hu θ), e0]
        · change (pt _ _).val 1 = q.1.val 1
          rw [pt_val_one, e1]
    · rintro ((⟨t, ht, e, hq⟩ | ⟨⟨θ, s⟩, ⟨-, hs⟩, rfl⟩) | ⟨t, ht, e, hq⟩)
      · obtain ⟨e0, e1⟩ := (eq_arch_iff _ ht _).1 e
        exact Or.inl ⟨t, ht, e0, Or.inl ⟨e1, hq⟩⟩
      · refine Or.inr ⟨θ, s, hs, ?_, pt_val_one _ _, rfl⟩
        rw [show (c (θ, s)).1 = pt _ _ from rfl, pt_val_zero, max_eq_left (hu θ)]
      · obtain ⟨e0, e1⟩ := (eq_arch_iff _ ht _).1 e
        exact Or.inl ⟨t, ht, e0, Or.inr ⟨e1, hq⟩⟩
  have hhalf : ((1 / 2 : ℝ), (0 : ℝ)) ∈ bandRect :=
    ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have hmeet : ∀ (g η : ℝ → ℝ) (s : ℝ), g (1 / 2) = 3 / 2 + s → η (1 / 2) = 0 →
      verticalBand (arch g) η (1 / 2) (1 / 2, 0) = c (Real.pi, s) := by
    intro g η s hg hη
    refine Prod.ext (Subtype.ext (PiLp.ext fun i => ?_)) ?_
    · fin_cases i
      · change (arch g (1 / 2)).val 0 = (pt _ _).val 0
        rw [arch_val_zero, pt_val_zero, Real.cos_pi]
        norm_num
      · change (arch g (1 / 2)).val 1 = (pt _ _).val 1
        rw [arch_val_one, pt_val_one, hg]
    · change η (1 / 2) + 1 / 2 * 0 = Real.sin Real.pi
      rw [Real.sin_pi, hη]
      norm_num
  have hconn : IsPreconnected T.1.1 := by
    rw [hB]
    refine IsPreconnected.union (c (Real.pi, 1))
      (Or.inr (mem_image_of_mem c ⟨mem_univ _, by norm_num, le_rfl⟩))
      ⟨_, hhalf, hmeet _ _ 1 (by norm_num) (by norm_num)⟩ ?_ (hpre _ _ (by fun_prop) (by fun_prop))
    exact IsPreconnected.union (c (Real.pi, -1))
      ⟨_, hhalf, hmeet _ _ (-1) (by norm_num) (by norm_num)⟩
      (mem_image_of_mem c ⟨mem_univ _, le_rfl, by norm_num⟩)
      (hpre _ _ contDiff_id (by fun_prop)) hc
  have hb : ∀ (y h : ℝ), (pt 0 y, h) ∈
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) := fun y h =>
    TangleStack.mem_boundary_prod_real_iff.2 (pt_mem_boundary_iff.2 le_rfl)
  have h₁ : (pt 0 0, (2 : ℝ)) ∈ T.1.1 := by
    rw [hT]
    exact Or.inl ⟨0, left_mem_Icc.2 zero_le_one, by rw [pt_val_zero]; norm_num,
      Or.inl ⟨pt_val_one 0 0, by norm_num⟩⟩
  have h₂ : (pt 0 1, (-2 : ℝ)) ∈ T.1.1 := by
    rw [hT]
    exact Or.inl ⟨1, right_mem_Icc.2 zero_le_one, by rw [pt_val_zero]; norm_num,
      Or.inl ⟨pt_val_one 0 1, by norm_num⟩⟩
  have h₃ : (pt 0 2, (5 : ℝ)) ∈ T.1.1 := by
    rw [hT]
    exact Or.inl ⟨0, left_mem_Icc.2 zero_le_one, by rw [pt_val_zero]; norm_num,
      Or.inr ⟨by rw [pt_val_one]; norm_num, by norm_num⟩⟩
  have := t2Space_euclideanHalfSpace 2
  rcases fst_eq_or_of_isPreconnected T hconn ⟨h₁, hb _ _⟩ ⟨h₂, hb _ _⟩ ⟨h₃, hb _ _⟩ with
    e | e | e
  · have e' : pt 0 0 = pt 0 1 := e
    rw [pt_zero_eq_iff] at e'
    norm_num at e'
  · have e' : pt 0 0 = pt 0 2 := e
    rw [pt_zero_eq_iff] at e'
    norm_num at e'
  · have e' : pt 0 1 = pt 0 2 := e
    rw [pt_zero_eq_iff] at e'
    norm_num at e'

/-- The band of `not_exists_bands_eq_cuspedUTurn`: the image of the rectangle under the smooth
injective map `(u, s) ↦ ((1 / 4 - u ^ 2) (2 + s), u ^ 3, s + 16 u ^ 3)`, whose derivative in
`u` vanishes at `u = 0`. -/
def cuspedUTurn : Set (EuclideanHalfSpace 2 × ℝ) :=
  {q | ∃ u ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∃ s ∈ Icc (-1 : ℝ) 1,
    q.1.val 0 = (1 / 4 - u ^ 2) * (2 + s) ∧ q.1.val 1 = u ^ 3 ∧ q.2 = s + 16 * u ^ 3}

/-- Three independent affine functions attain their maximum on the cusped U-turn at the point
`((3 / 4, 0), 1)`. -/
theorem le_of_mem_cuspedUTurn {q : EuclideanHalfSpace 2 × ℝ} (hq : q ∈ cuspedUTurn) :
    q.1.val 0 + q.1.val 1 ≤ 3 / 4 ∧ q.1.val 0 - q.1.val 1 ≤ 3 / 4 ∧
      q.1.val 0 + q.2 / 8 ≤ 7 / 8 := by
  obtain ⟨u, hu, s, hs, h0, h1, h2⟩ := hq
  rw [h0, h1, h2]
  have hsu : 0 ≤ (1 + s) * u ^ 2 := mul_nonneg (by linarith [hs.1]) (sq_nonneg u)
  have hle : 0 ≤ (1 / 2 - u) * u ^ 2 := mul_nonneg (by linarith [hu.2]) (sq_nonneg u)
  have hge : 0 ≤ (1 / 2 + u) * u ^ 2 := mul_nonneg (by linarith [hu.1]) (sq_nonneg u)
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [hs.2, sq_nonneg u]

/-- Something that fails: a band with a cusp.  The cusped U-turn has two vertical ends, upward
and at the heights `[-3, -1]` and `[1, 3]`, but it is not the set of points of a stated tangle:
its point `((3 / 4, 0), 1)` is an interior point of the thickened half-plane at which three
independent affine functions are maximal on the band, so no band with injective differential
passes through it.  The components of a tangle are smooth submanifolds, not only embedded
images of rectangles. -/
theorem not_exists_bands_eq_cuspedUTurn :
    ¬ ∃ T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2), T.1.1 = cuspedUTurn := by
  rintro ⟨⟨⟨B, e⟩, n, m, c, a, σ, h, hB, -⟩, rfl⟩
  dsimp only at hB
  have hp : (pt (3 / 4) 0, (1 : ℝ)) ∈ bandSystemSet c a := by
    rw [← hB]
    refine ⟨0, by norm_num, 1, by norm_num, ?_, ?_, by norm_num⟩
    · rw [pt_val_zero]; norm_num
    · rw [pt_val_one]; norm_num
  have key : ∀ (Φ : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) (p : ℝ × ℝ),
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Φ bandRect → p ∈ bandRect →
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ bandRect p) →
      Φ p = (pt (3 / 4) 0, 1) →
      (∀ (W : ℝ × ℝ → ℝ), DifferentiableWithinAt ℝ W bandRect p →
        (∀ a₀ a₁ a₂ b : ℝ, (W = fun q => a₀ * (Φ q).1.val 0 + a₁ * (Φ q).1.val 1 + a₂ * (Φ q).2) →
          (∀ q ∈ cuspedUTurn, a₀ * q.1.val 0 + a₁ * q.1.val 1 + a₂ * q.2 ≤ b) →
          W p = b → fderivWithin ℝ W bandRect p (1, 0) = 0)) → False := by
    intro Φ p hΦ hp hinj hval hcrit
    have hd0 := (contDiffOn_fst_val hΦ 0).differentiableOn one_ne_zero p hp
    have hd1 := (contDiffOn_fst_val hΦ 1).differentiableOn one_ne_zero p hp
    have hd2 := (contDiffOn_snd hΦ).differentiableOn one_ne_zero p hp
    have hzero : ∀ a₀ a₁ a₂ b : ℝ,
        (∀ q ∈ cuspedUTurn, a₀ * q.1.val 0 + a₁ * q.1.val 1 + a₂ * q.2 ≤ b) →
        a₀ * (3 / 4) + a₂ = b →
        a₀ * fderivWithin ℝ (fun q => (Φ q).1.val 0) bandRect p (1, 0) +
          a₁ * fderivWithin ℝ (fun q => (Φ q).1.val 1) bandRect p (1, 0) +
          a₂ * fderivWithin ℝ (fun q => (Φ q).2) bandRect p (1, 0) = 0 := by
      intro a₀ a₁ a₂ b hle heq
      have hd := ((hd0.hasFDerivWithinAt.const_mul a₀).add
        (hd1.hasFDerivWithinAt.const_mul a₁)).add (hd2.hasFDerivWithinAt.const_mul a₂)
      have h0 := hcrit _ hd.differentiableWithinAt a₀ a₁ a₂ b rfl hle
        (by
          simp only [Pi.add_apply, hval, pt_val_zero, pt_val_one,
            max_eq_left (show (0 : ℝ) ≤ 3 / 4 by norm_num)]
          linarith)
      rw [hd.fderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.1
        (Skein.uniqueMDiffOn_bandRect p hp))] at h0
      simpa using h0
    have e₀ := hzero 1 1 0 (3 / 4)
      (fun q hq => by linarith [(le_of_mem_cuspedUTurn hq).1]) (by norm_num)
    have e₁ := hzero 1 (-1) 0 (3 / 4)
      (fun q hq => by linarith [(le_of_mem_cuspedUTurn hq).2.1]) (by norm_num)
    have e₂ := hzero 1 0 (1 / 8) (7 / 8)
      (fun q hq => by linarith [(le_of_mem_cuspedUTurn hq).2.2]) (by norm_num)
    have hv := eq_zero_of_fderivWithin_coord_eq_zero hΦ hp hinj (v := (1, 0))
      (by linarith) (by linarith) (by linarith)
    exact one_ne_zero (congrArg Prod.fst hv)
  obtain ⟨⟨hcs, hper, hcinj, -, hint⟩, has, hainj, -, hbd, -⟩ := h.1
  rcases hp with ⟨i, u, s, hs, hus⟩ | hp
  · have hper' : Function.Periodic (fun x : ℝ => c i (x, s)) 1 := fun x => hper i x s
    have hfr : c i (Int.fract u, s) = (pt (3 / 4) 0, 1) := by
      rw [← hus, Int.fract]
      simpa using hper'.sub_int_mul_eq ⌊u⌋ (x := u)
    have hmem : ((Int.fract u, s) : ℝ × ℝ) ∈ bandRect :=
      ⟨⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, abs_le.1 hs⟩
    refine key (c i) (Int.fract u, s) (hcs i).contMDiffOn hmem ?_ hfr ?_
    · rw [mfderivWithin_eq_mfderiv (Skein.uniqueMDiffOn_bandRect _ hmem)
        (((hcs i) (Int.fract u, s)).mdifferentiableAt (by simp))]
      exact hcinj i _ _ hs
    · intro W hW a₀ a₁ a₂ b hWeq hle heq
      subst hWeq
      have hall : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (c i) := hcs i
      have hco : ∀ k, DifferentiableAt ℝ (fun q => (c i q).1.val k) (Int.fract u, s) := fun k =>
        mdifferentiableAt_iff_differentiableAt.1 <|
          (Manifold.mdifferentiableAt_halfSpace_coord k _).comp _
            ((hall (Int.fract u, s)).mdifferentiableAt (by simp)).fst
      have hz : DifferentiableAt ℝ (fun q => (c i q).2) (Int.fract u, s) :=
        mdifferentiableAt_iff_differentiableAt.1
          ((hall (Int.fract u, s)).mdifferentiableAt (by simp)).snd
      have hWd : DifferentiableAt ℝ
          (fun q => a₀ * (c i q).1.val 0 + a₁ * (c i q).1.val 1 + a₂ * (c i q).2)
          (Int.fract u, s) :=
        (((hco 0).const_mul a₀).add ((hco 1).const_mul a₁)).add (hz.const_mul a₂)
      rw [hWd.fderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.1
        (Skein.uniqueMDiffOn_bandRect _ hmem))]
      have hline := hWd.hasFDerivAt.comp_hasDerivAt (Int.fract u)
        ((hasDerivAt_id (Int.fract u)).prodMk (hasDerivAt_const (Int.fract u) s))
      refine IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun x => ?_) hline
      change _ ≤ _
      simp only [Function.comp_apply, id]
      refine le_of_le_of_eq ?_ heq.symm
      exact hle _ (by rw [hB]; exact Or.inl ⟨i, x, s, hs, rfl⟩)
  · obtain ⟨j, ⟨t, s⟩, hts, hval⟩ := mem_iUnion.1 hp
    refine key (a j) (t, s) (has j) hts (hainj j _ hts) hval ?_
    intro W hW a₀ a₁ a₂ b hWeq hle heq
    have hmax : IsMaxOn W bandRect (t, s) := fun q hq => by
      change W q ≤ W (t, s)
      rw [heq, hWeq]
      exact hle _ (by rw [hB]; exact Or.inr (mem_iUnion.2 ⟨j, q, hq, rfl⟩))
    have hnb : ¬ (t = 0 ∨ t = 1) := fun ht => by
      have hb := (hbd j (t, s) hts).2 ht
      rw [hval, TangleStack.mem_boundary_prod_real_iff, pt_mem_boundary_iff] at hb
      norm_num at hb
    have t0 : 0 < t := lt_of_le_of_ne hts.1.1 fun h => hnb (Or.inl h.symm)
    have t1 : 0 < 1 - t := by
      have : t < 1 := lt_of_le_of_ne hts.1.2 fun h => hnb (Or.inr h)
      linarith
    have l0 := fderivWithin_sub_nonpos_of_isMaxOn (q := (0, s)) hts
      ⟨left_mem_Icc.2 zero_le_one, hts.2⟩ hW hmax
    have l1 := fderivWithin_sub_nonpos_of_isMaxOn (q := (1, s)) hts
      ⟨right_mem_Icc.2 zero_le_one, hts.2⟩ hW hmax
    rw [show ((0 : ℝ), s) - (t, s) = (-t) • ((1 : ℝ), (0 : ℝ)) by ext <;> simp, map_smul,
      smul_eq_mul] at l0
    rw [show ((1 : ℝ), s) - (t, s) = (1 - t) • ((1 : ℝ), (0 : ℝ)) by ext <;> simp, map_smul,
      smul_eq_mul] at l1
    nlinarith

/-- Something that fails: a rough band.  The vertical rectangle over the U-turn
`t ↦ (t (1 - t), t)` whose height is `s + s |s|` is injective, immersed, once continuously
differentiable and meets the boundary exactly in its two ends, but it is not smooth, and it is not
a system of bands. -/
theorem not_isBandSystem_roughRect :
    ¬ IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => roughRect) :=
  fun h => not_contMDiffOn_roughRect (h.2.1 0)

/-- Something that fails: a band that is not immersed at its ends.  The vertical rectangle over
the U-turn `(u (1 - u), u)` run through by `u = 3 t² - 2 t³` is smooth and injective, meets the
boundary exactly in its two ends and is immersed off them, but at the ends its differential along
the rectangle is not injective, so it is not a system of bands. -/
theorem not_isBandSystem_easedRect :
    ¬ IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => easedRect) := fun h => by
  have hp : ((0, 0) : ℝ × ℝ) ∈ bandRect := ⟨by simp, by norm_num⟩
  have h3 := fderivWithin_easedRect_end
  have hv := eq_zero_of_fderivWithin_coord_eq_zero contMDiffOn_easedRect hp (h.2.2.1 0 _ hp)
    (v := (1, 0)) h3.1 h3.2.1 h3.2.2
  exact one_ne_zero (congrArg Prod.fst hv)

/-- The bands of a stated tangle of the half-plane are smooth and immersed up to their ends: every
such tangle is swept out by a system of bands, and neither the rough band nor the eased band above
is one. -/
theorem statedSurfaceTangle_exists_isBandSystem :
    (∀ T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2),
      ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
        (a : Fin m → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ),
        IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a ∧ T.1.1 = bandSystemSet c a) ∧
      ¬ IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun i : Fin 0 => i.elim0)
        (fun _ : Fin 1 => roughRect) ∧
      ¬ IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun i : Fin 0 => i.elim0)
        (fun _ : Fin 1 => easedRect) :=
  ⟨fun T => by
    obtain ⟨n, m, c, a, σ, h, hB, -⟩ := T.2
    exact ⟨n, m, c, a, h.1, hB⟩, not_isBandSystem_roughRect, not_isBandSystem_easedRect⟩

end Failures

/-! ### Isotopy -/

section Isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- A stated boundary tangle is isotopic to itself. -/
theorem isotopic_refl (T : StatedTangle I X L) : T.IsotopicB T :=
  TangleStack.isotopic_refl T

/-- Isotopy of stated boundary tangles is symmetric: run the deformation backwards. -/
theorem isotopic_symm {T T' : StatedTangle I X L} (h : T.IsotopicB T') : T'.IsotopicB T := by
  obtain ⟨n, m, c, a, σ, hs, ht, e, e'⟩ := h
  refine ⟨n, m, fun u => c (1 - u), fun u => a (1 - u), σ,
    HalfPlaneBand.isSmoothBandDeformation_reverse hs,
    fun u hu => ht (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_, ?_⟩
  · have h1 : (1 : ℝ) - 0 = 1 := sub_zero 1
    change T'.1 = (bandSystemSet (c (1 - 0)) (a (1 - 0)), bandEnds (a (1 - 0)) σ)
    rw [h1]
    exact e'
  · have h0 : (1 : ℝ) - 1 = 0 := sub_self 1
    change T.1 = (bandSystemSet (c (1 - 1)) (a (1 - 1)), bandEnds (a (1 - 1)) σ)
    rw [h0]
    exact e

/-- Moving a stated boundary tangle along a change of heights, smooth with positive derivative,
gives an isotopic tangle: the deformation moves the heights gradually. -/
theorem isotopic_of_push {T U : StatedTangle I X L} {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ t, 0 < deriv h t)
    (hU : U.1 = (Prod.map (id : S → S) h '' T.1.1,
      fun l => Prod.map (id : S → S) h '' T.1.2 l)) : T.IsotopicB U := by
  have hdiff : Differentiable ℝ h := hh.differentiable (by simp)
  refine TangleStack.isotopic_push T T U
    (Hf := fun u t => (1 - Real.smoothTransition u) * t + Real.smoothTransition u * h t)
    ?_ (fun u t => ?_) ?_ ?_
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition q.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub h1).mul contDiff_snd).add (h1.mul (hh.comp contDiff_snd))
  · have hderiv : deriv (fun t => (1 - Real.smoothTransition u) * t +
        Real.smoothTransition u * h t) t =
        (1 - Real.smoothTransition u) + Real.smoothTransition u * deriv h t := by
      have h1 : HasDerivAt (fun t : ℝ => (1 - Real.smoothTransition u) * t)
          ((1 - Real.smoothTransition u) * 1) t := (hasDerivAt_id t).const_mul _
      have h2 : HasDerivAt (fun t : ℝ => Real.smoothTransition u * h t)
          (Real.smoothTransition u * deriv h t) t := (hdiff t).hasDerivAt.const_mul _
      have h3 := (h1.add h2).deriv
      rw [mul_one] at h3
      exact h3
    rw [hderiv]
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    rcases h0.eq_or_lt with e | hpos
    · rw [← e]
      norm_num
    · have := mul_pos hpos (hd t)
      linarith
  · simp only [Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero]
    refine Prod.ext ?_ (funext fun l => ?_)
    · exact (image_id _).symm.trans (by rw [← Prod.map_id]; rfl)
    · exact (image_id _).symm.trans (by rw [← Prod.map_id]; rfl)
  · simp only [Real.smoothTransition.one, sub_self, zero_mul, one_mul, zero_add]
    exact hU

/-- Isotopic stated boundary tangles are empty together. -/
theorem IsotopicB.bands_eq_empty_iff {T T' : StatedTangle I X L} (h : T.IsotopicB T') :
    T.1.1 = ∅ ↔ T'.1.1 = ∅ := by
  obtain ⟨n, m, c, a, σ, -, -, e, e'⟩ := h
  have h1 : T.1.1 = bandSystemSet (c 0) (a 0) := congrArg Prod.fst e
  have h2 : T'.1.1 = bandSystemSet (c 1) (a 1) := congrArg Prod.fst e'
  rw [h1, h2, HalfPlaneBand.bandSystemSet_eq_empty_iff, HalfPlaneBand.bandSystemSet_eq_empty_iff]

/-- The empty tangle is isotopic only to itself: a stated tangle of a surface that is isotopic
to a stated tangle without points is equal to it. -/
theorem eq_of_isotopic_of_bands_eq_empty [IsManifold I ∞ S] {T T' : StatedSurfaceTangle I S}
    (h : T.IsotopicB T') (hT' : T'.1.1 = ∅) : T = T' :=
  (StatedTangle.eq_empty_of_fst_eq_empty ((IsotopicB.bands_eq_empty_iff h).2 hT')).trans
    (StatedTangle.eq_empty_of_fst_eq_empty hT').symm

/-- An isotopy keeps the labels of the ends: isotopic stated boundary tangles have ends with a
given label together. -/
theorem IsotopicB.ends_nonempty_iff {T T' : StatedTangle I X L} (h : T.IsotopicB T') (l : L) :
    (T.1.2 l).Nonempty ↔ (T'.1.2 l).Nonempty := by
  obtain ⟨n, m, c, a, σ, -, -, e, e'⟩ := h
  have h1 : T.1.2 = bandEnds (a 0) σ := congrArg Prod.snd e
  have h2 : T'.1.2 = bandEnds (a 1) σ := congrArg Prod.snd e'
  have key : ∀ u : ℝ, (bandEnds (a u) σ l).Nonempty ↔ ∃ x : Fin m × Bool, σ x.1 x.2 = l := by
    intro u
    constructor
    · rintro ⟨p, hp⟩
      obtain ⟨x, hx, -⟩ := mem_bandEnds_iff.1 hp
      exact ⟨x, hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨a u x.1 (endParam x.2, 0),
        mem_bandEnds_iff.2 ⟨x, hx, 0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  rw [h1, h2, key 0, key 1]

/-- Over a connected end locus an isotopy keeps the order of the heights of ends with different
labels: if some end labelled `l` lies above all ends labelled `l'` in a stated boundary tangle,
the same holds in every isotopic one. -/
theorem IsotopicB.exists_end_above_iff (hX : IsPreconnected X) {l l' : L} (hl : l ≠ l')
    {T T' : StatedTangle I X L} (h : T.IsotopicB T') :
    (∃ p ∈ T.1.2 l, ∀ p' ∈ T.1.2 l', p'.2 < p.2) ↔
      ∃ p ∈ T'.1.2 l, ∀ p' ∈ T'.1.2 l', p'.2 < p.2 :=
  h.hasEndAbove_iff hX hl

/-- Over an end locus in which no point can move, such as a finite set of marked points, an
isotopy keeps the end points in place: isotopic stated boundary tangles have their ends with a
given label over the same points of the surface. -/
theorem IsotopicB.image_fst_ends_eq (hX : IsTotallyDisconnected X) {T T' : StatedTangle I X L}
    (h : T.IsotopicB T') (l : L) : Prod.fst '' T.1.2 l = Prod.fst '' T'.1.2 l := by
  obtain ⟨n, m, c, a, σ, hsm, hpar, hT, hT'⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have key : ∀ (e : Fin m × Bool), ∀ u ∈ Icc (0 : ℝ) 1,
      (a u e.1 (endParam e.2, 0)).1 = (a 0 e.1 (endParam e.2, 0)).1 := by
    intro e u hu
    have hcont : ContinuousOn (fun u : ℝ => (a u e.1 (endParam e.2, 0)).1) (Icc 0 1) := by
      refine continuous_fst.comp_continuousOn ?_
      exact (hsm.2 e.1).continuousOn.comp (f := fun u : ℝ => (u, (endParam e.2, (0 : ℝ))))
        (by fun_prop) fun u _ => ⟨mem_univ _, endParam_mem_bandRect e.2 h0⟩
    have hsub : (fun u : ℝ => (a u e.1 (endParam e.2, 0)).1) '' Icc 0 1 ⊆ X := by
      rintro _ ⟨v, hv, rfl⟩
      exact ((hpar v hv).2.1 e.1 _ (endParam_mem e.2) 0 h0).1
    exact hX _ hsub (isPreconnected_Icc.image _ hcont) (mem_image_of_mem _ hu)
      (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
  have tr : ∀ u ∈ Icc (0 : ℝ) 1, Prod.fst '' bandEnds (a u) σ l =
      {x | ∃ e : Fin m × Bool, σ e.1 e.2 = l ∧ x = (a 0 e.1 (endParam e.2, 0)).1} := by
    intro u hu
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨e, he, s, hs, rfl⟩ := mem_bandEnds_iff.1 hp
      exact ⟨e, he, ((hpar u hu).2.1 e.1 _ (endParam_mem e.2) s hs).2.trans (key e u hu)⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨_, mem_bandEnds_iff.2 ⟨e, he, 0, h0, rfl⟩, key e u hu⟩
  have e1 : T.1.2 = bandEnds (a 0) σ := congrArg Prod.snd hT
  have e2 : T'.1.2 = bandEnds (a 1) σ := congrArg Prod.snd hT'
  rw [e1, e2, tr 0 (left_mem_Icc.2 zero_le_one), tr 1 (right_mem_Icc.2 zero_le_one)]

/-- Isotopic stated boundary tangles have the same isotopy class. -/
theorem class_eq_of_isotopic {T T' : StatedTangle I X L} (h : T.IsotopicB T') :
    (Quot.mk _ T : StatedTangle.Class I X L) = Quot.mk _ T' :=
  Quot.sound h

/-- Emptiness is a property of the isotopy class of a stated boundary tangle: two tangles with
the same class are empty together, also when they are joined by a chain of isotopies only. -/
theorem bands_eq_empty_iff_of_class_eq {T T' : StatedTangle I X L}
    (h : (Quot.mk _ T : StatedTangle.Class I X L) = Quot.mk _ T') :
    T.1.1 = ∅ ↔ T'.1.1 = ∅ := by
  have key : ∀ x y : StatedTangle I X L,
      Relation.EqvGen StatedTangle.IsotopicB x y → (x.1.1 = ∅ ↔ y.1.1 = ∅) := by
    intro x y hg
    induction hg with
    | rel x y hxy => exact IsotopicB.bands_eq_empty_iff hxy
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact key T T' (Quot.eqvGen_exact h)

/-- Isotopies can be run one after the other: two smooth deformations through boundary tangles,
the second starting with the parametrisation at which the first one stops, give an isotopy from
the first tangle of the first to the last tangle of the second. -/
theorem isotopic_of_deformations {n m : ℕ} {c c' : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {a a' : ℝ → Fin m → ℝ × ℝ → S × ℝ} (σ : Fin m → Bool → L)
    (hd : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a)
    (hd' : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c' a')
    (ht : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I X (c u) (a u))
    (ht' : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I X (c' u) (a' u))
    (hc : c 1 = c' 0) (ha : a 1 = a' 0) {T T' : StatedTangle I X L}
    (hT : T.1 = (bandSystemSet (c 0) (a 0), bandEnds (a 0) σ))
    (hT' : T'.1 = (bandSystemSet (c' 1) (a' 1), bandEnds (a' 1) σ)) : T.IsotopicB T' := by
  have hφ1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun p : ℝ × ℝ × ℝ => (Real.smoothTransition (3 * p.1), p.2)) :=
    ((Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).prodMk
      contDiff_snd).contMDiff
  have hφ2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun p : ℝ × ℝ × ℝ => (Real.smoothTransition (3 * p.1 - 2), p.2)) :=
    ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd).contMDiff
  have hlo : ∀ p : ℝ × ℝ × ℝ, p.1 < 1 / 2 → {q : ℝ × ℝ × ℝ | q.1 < 1 / 2} ∈ nhds p :=
    fun p hp => (isOpen_lt continuous_fst continuous_const).mem_nhds hp
  have hhi : ∀ p : ℝ × ℝ × ℝ, 1 / 3 < p.1 → {q : ℝ × ℝ × ℝ | 1 / 3 < q.1} ∈ nhds p :=
    fun p hp => (isOpen_lt continuous_const continuous_fst).mem_nhds hp
  have hone : ∀ u : ℝ, 1 / 3 < u → Real.smoothTransition (3 * u) = 1 :=
    fun u hu => Real.smoothTransition.one_of_one_le (by linarith)
  have hzero : ∀ u : ℝ, u < 1 / 2 → Real.smoothTransition (3 * u - 2) = 0 :=
    fun u hu => Real.smoothTransition.zero_of_nonpos (by linarith)
  refine ⟨n, m, fun u => if u < 1 / 2 then c (Real.smoothTransition (3 * u))
      else c' (Real.smoothTransition (3 * u - 2)),
    fun u => if u < 1 / 2 then a (Real.smoothTransition (3 * u))
      else a' (Real.smoothTransition (3 * u - 2)), σ, ⟨fun i p => ?_, fun j p hp => ?_⟩,
    fun u hu => ?_, ?_, ?_⟩
  · rcases lt_or_ge p.1 (1 / 2) with h | h
    · refine (((hd.1 i).comp hφ1) p).congr_of_eventuallyEq ?_
      filter_upwards [hlo p h] with q hq
      simp only [Function.comp_apply]
      rw [if_pos hq]
    · have h3 : (1 : ℝ) / 3 < p.1 := by linarith
      refine (((hd'.1 i).comp hφ2) p).congr_of_eventuallyEq ?_
      filter_upwards [hhi p h3] with q hq
      simp only [Function.comp_apply]
      split_ifs with hq2
      · rw [hone q.1 hq, hzero q.1 hq2, hc]
      · rfl
  · rcases lt_or_ge p.1 (1 / 2) with h | h
    · refine (((hd.2 j).comp hφ1.contMDiffOn fun q hq => ⟨mem_univ _, hq.2⟩) p
        hp).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (hlo p h)] with q hq
        simp only [Function.comp_apply]
        rw [if_pos hq]
      · simp only [Function.comp_apply]
        rw [if_pos h]
    · have h3 : (1 : ℝ) / 3 < p.1 := by linarith
      refine (((hd'.2 j).comp hφ2.contMDiffOn fun q hq => ⟨mem_univ _, hq.2⟩) p
        hp).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (hhi p h3)] with q hq
        simp only [Function.comp_apply]
        split_ifs with hq2
        · rw [hone q.1 hq, hzero q.1 hq2, ha]
        · rfl
      · simp only [Function.comp_apply]
        rw [if_neg (not_lt.2 h)]
  · have hmem : ∀ x : ℝ, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 :=
      fun x => ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
    by_cases h : u < 1 / 2
    · simp only [if_pos h]
      exact ht _ (hmem _)
    · simp only [if_neg h]
      exact ht' _ (hmem _)
  · have h0 : (0 : ℝ) < 1 / 2 := by norm_num
    simp only [if_pos h0, mul_zero, Real.smoothTransition.zero]
    exact hT
  · have h1 : ¬ (1 : ℝ) < 1 / 2 := by norm_num
    have e : (3 : ℝ) * 1 - 2 = 1 := by norm_num
    simp only [if_neg h1, e, Real.smoothTransition.one]
    exact hT'

/-- The isotopy classes are the classes of the equivalence relation generated by isotopy: two
stated boundary tangles have the same class exactly when a finite chain of isotopies joins
them. -/
theorem class_eq_iff_eqvGen (T T' : StatedTangle I X L) :
    (Quot.mk _ T : StatedTangle.Class I X L) = Quot.mk _ T' ↔
      Relation.EqvGen StatedTangle.IsotopicB T T' :=
  Quot.eq

end Isotopy

/-! ### Examples of isotopic and of non-isotopic tangles -/

section IsotopyExamples

variable {L : Type*}

open HalfPlaneBand

/-- The image of a subset of `F × ℝ` under the translation of the heights by `d`. -/
theorem image_prodMap_add {F : Type*} (B : Set (F × ℝ)) (d : ℝ) :
    Prod.map (id : F → F) (fun t : ℝ => t + d) '' B = {q | (q.1, q.2 - d) ∈ B} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa using hp
  · intro hq
    exact ⟨(q.1, q.2 - d), hq, by simp⟩

/-- A real example of an isotopy: the U-turn and the U-turn moved up by one unit of height are
two different stated tangles of the half-plane, and they are isotopic. -/
theorem exists_isotopic_ne :
    ∃ T T' : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2),
      T.IsotopicB T' ∧ T ≠ T' := by
  refine ⟨uTurnTangle 2 0 (by norm_num) (1 : ℤˣ) 1, uTurnTangle 3 1 (by norm_num) (1 : ℤˣ) 1,
    ?_, ?_⟩
  · refine isotopic_of_push (h := fun t : ℝ => t + 1) (contDiff_id.add contDiff_const)
      (fun t => ?_) (Prod.ext ?_ (funext fun l => ?_))
    · have h1 : HasDerivAt (fun t : ℝ => t + 1) 1 t := (hasDerivAt_id t).add_const 1
      rw [h1.deriv]
      exact one_pos
    · change (uTurnTangle 3 1 _ (1 : ℤˣ) 1).1.1 =
        Prod.map id (fun t : ℝ => t + 1) '' (uTurnTangle 2 0 _ (1 : ℤˣ) 1).1.1
      rw [image_prodMap_add, uTurnTangle_bands, uTurnTangle_bands]
      ext q
      constructor
      · rintro ⟨t, ht, e0, e1, hq⟩
        refine ⟨t, ht, e0, e1, ?_⟩
        have e : q.2 - 1 - (2 + (0 - 2) * t) = q.2 - (3 + (1 - 3) * t) := by ring
        change |q.2 - 1 - (2 + (0 - 2) * t)| ≤ 1 / 2
        rw [e]
        exact hq
      · rintro ⟨t, ht, e0, e1, hq⟩
        refine ⟨t, ht, e0, e1, ?_⟩
        have e : q.2 - 1 - (2 + (0 - 2) * t) = q.2 - (3 + (1 - 3) * t) := by ring
        change |q.2 - 1 - (2 + (0 - 2) * t)| ≤ 1 / 2 at hq
        rw [e] at hq
        exact hq
    · change (uTurnTangle 3 1 _ (1 : ℤˣ) 1).1.2 l =
        Prod.map id (fun t : ℝ => t + 1) '' (uTurnTangle 2 0 _ (1 : ℤˣ) 1).1.2 l
      rw [image_prodMap_add, uTurnTangle_ends, uTurnTangle_ends]
      ext q
      have e2 : q.2 - 1 - 2 = q.2 - 3 := by ring
      have e0 : q.2 - 1 - 0 = q.2 - 1 := by ring
      simp only [mem_ofPred_eq, e2, e0]
  · intro h
    have hb : (uTurnTangle 2 0 (by norm_num) (1 : ℤˣ) 1).1.1 =
        (uTurnTangle 3 1 (by norm_num) (1 : ℤˣ) 1).1.1 := by
      rw [h]
    have hp : (pt 0 0, (2 : ℝ) - 1 / 2) ∈ (uTurnTangle 2 0 (by norm_num) (1 : ℤˣ) 1).1.1 := by
      rw [uTurnTangle_bands]
      exact ⟨0, left_mem_Icc.2 zero_le_one, by rw [pt_val_zero]; norm_num, by rw [pt_val_one],
        by norm_num⟩
    rw [hb, uTurnTangle_bands] at hp
    obtain ⟨t, -, -, e1, hq⟩ := hp
    rw [pt_val_one] at e1
    rw [← e1] at hq
    norm_num at hq

/-- An isotopy may move the end points along the end locus.  The U-turn, with ends over the
boundary points `(0, 0)` and `(0, 1)`, is isotopic to its translate by `d` along the boundary
line, a tangle with ends over `(0, d)` and `(0, 1 + d)`: the arcs `t ↦ (t (1 - t), t + u d)`,
`0 ≤ u ≤ 1`, with the heights of the U-turn, form an isotopy. -/
theorem exists_isotopic_uTurn_slide (d : ℝ) (ε₀ ε₁ : ℤˣ) :
    ∃ T' : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2),
      (uTurnTangle 2 0 (by norm_num) ε₀ ε₁).IsotopicB T' ∧
      T'.1.1 = {q | ∃ t ∈ Icc (0 : ℝ) 1, q.1.val 0 = t * (1 - t) ∧ q.1.val 1 = t + d ∧
        |q.2 - (2 + (0 - 2) * t)| ≤ 1 / 2} ∧
      ∀ l, T'.1.2 l = {q | q.1.val 0 = 0 ∧ ((ε₀ = l ∧ q.1.val 1 = d ∧ |q.2 - 2| ≤ 1 / 2) ∨
        (ε₁ = l ∧ q.1.val 1 = 1 + d ∧ |q.2 - 0| ≤ 1 / 2))} := by
  have hg : ∀ u : ℝ, ContDiff ℝ ∞ (fun t : ℝ => t + u * d) := fun u => by fun_prop
  have hg' : ∀ u : ℝ, deriv (fun t : ℝ => t + u * d) (1 / 2) ≠ 0 := fun u => by
    have h1 : HasDerivAt (fun t : ℝ => t + u * d) 1 (1 / 2) := (hasDerivAt_id _).add_const _
    rw [h1.deriv]
    exact one_ne_zero
  have hinj : ∀ u : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      arch (fun t : ℝ => t + u * d) t = arch (fun t : ℝ => t + u * d) t' →
      t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0) := fun u t _ t' _ e => by
    have := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
    simp only [arch_val_one] at this
    exact Or.inl (by linarith)
  have hP : ∀ u : ℝ, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand (arch (fun t : ℝ => t + u * d))
        (fun t => 2 + (0 - 2) * t) (1 / 2)) := fun u =>
    isTangleParam_arch (hg u) (hg' u) (by norm_num) (by norm_num) (hinj u) _
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨arcTangle (hP 1) ε₀ ε₁, ⟨0, 1, fun _ i => i.elim0,
    fun u _ => verticalBand (arch (fun t : ℝ => t + u * d)) (fun t => 2 + (0 - 2) * t) (1 / 2),
    fun _ b => bif b then ε₁ else ε₀, ⟨fun i => i.elim0, fun _ => ?_⟩, fun u _ => hP u, ?_, rfl⟩,
    ?_, fun l => ?_⟩
  · have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (HalfPlaneBand.band (fun p : ℝ × ℝ × ℝ => p.2.1 * (1 - p.2.1)) (fun p => p.2.1 + p.1 * d)
          (fun p => 2 + (0 - 2) * p.2.1 + 1 / 2 * p.2.2)) (univ ×ˢ bandRect) :=
      contMDiffOn_band (by fun_prop) (by fun_prop) (by fun_prop)
        fun q hq => mul_nonneg hq.2.1.1 (by linarith [hq.2.1.2])
    refine hsm.congr fun p hp => ?_
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    change (arch (fun t : ℝ => t + p.1 * d) p.2.1).val =
      (pt (p.2.1 * (1 - p.2.1)) (p.2.1 + p.1 * d)).val
    rw [pt_val]
    rfl
  · have e : (fun t : ℝ => t + 0 * d) = id := funext fun t => by simp
    simp only [e]
    rfl
  · rw [arcTangle_bands, image_verticalBand_bandRect _ _ (by norm_num)]
    ext q
    constructor
    · rintro ⟨t, ht, e, hq⟩
      obtain ⟨e0, e1⟩ := (eq_arch_iff _ ht _).1 e
      exact ⟨t, ht, e0, by rw [e1, one_mul], hq⟩
    · rintro ⟨t, ht, e0, e1, hq⟩
      exact ⟨t, ht, (eq_arch_iff _ ht _).2 ⟨e0, by rw [e1, one_mul]⟩, hq⟩
  · ext q
    have key := mem_bandEnds_verticalBand (arch (fun t : ℝ => t + 1 * d))
      (fun t => 2 + (0 - 2) * t) (by norm_num : (0 : ℝ) < 1 / 2) ε₀ ε₁ l q
    have hmem : q ∈ (arcTangle (hP 1) ε₀ ε₁).1.2 l ↔
        q ∈ bandEnds (fun _ : Fin 1 => verticalBand (arch (fun t : ℝ => t + 1 * d))
          (fun t => 2 + (0 - 2) * t) (1 / 2)) (fun _ b => bif b then ε₁ else ε₀) l := Iff.rfl
    rw [hmem, key, mem_ofPred_eq]
    simp only [eq_arch_iff _ h0, eq_arch_iff _ h1, mul_zero, add_zero, mul_one, sub_self,
      one_mul, zero_mul, zero_add, add_sub_cancel]
    tauto

/-- Something that fails: a U-turn, like every stated tangle of the half-plane with a point, is
not isotopic to a stated tangle without points. -/
theorem not_isotopic_uTurn_empty (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : ℤˣ)
    (T T' : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2))
    (hT : T = uTurnTangle h₀ h₁ hh ε₀ ε₁) (hT' : T'.1.1 = ∅) : ¬ T.IsotopicB T' := by
  subst hT
  intro h
  have he : (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.1 = ∅ := (IsotopicB.bands_eq_empty_iff h).2 hT'
  have hp : (pt 0 0, h₀) ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.1 := by
    rw [uTurnTangle_bands]
    exact ⟨0, left_mem_Icc.2 zero_le_one, by rw [pt_val_zero]; norm_num, by rw [pt_val_one],
      by norm_num⟩
  rw [he] at hp
  exact hp

/-- The states matter: two U-turns with the same band, both ends with the state `ε` in the first
and with the other state `δ ≠ ε` in the second, are stated tangles of the half-plane with the
same points that are not isotopic. -/
theorem not_isotopic_uTurn_of_ne (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) {ε δ : ℤˣ} (hne : ε ≠ δ)
    (T T' : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2))
    (hT : T = uTurnTangle h₀ h₁ hh ε ε) (hT' : T' = uTurnTangle h₀ h₁ hh δ δ) :
    T.1.1 = T'.1.1 ∧ ¬ T.IsotopicB T' := by
  subst hT hT'
  refine ⟨by rw [uTurnTangle_bands, uTurnTangle_bands], fun h => ?_⟩
  have h1 : ((uTurnTangle h₀ h₁ hh ε ε).1.2 ε).Nonempty := by
    refine ⟨(pt 0 0, h₀), ?_⟩
    rw [uTurnTangle_ends]
    exact ⟨by rw [pt_val_zero, max_self], Or.inl ⟨rfl, pt_val_one 0 0, by norm_num⟩⟩
  obtain ⟨q, hq⟩ := (IsotopicB.ends_nonempty_iff h ε).1 h1
  rw [uTurnTangle_ends] at hq
  rcases hq.2 with ⟨e, -⟩ | ⟨e, -⟩
  · exact hne e.symm
  · exact hne e.symm

/-- The order of the heights matters: over the connected boundary line, the U-turn whose end
with the state `+` is the higher one is not isotopic to the U-turn over the same arc whose end
with the state `+` is the lower one, as stated tangles of the half-plane. -/
theorem not_isotopic_uTurn_swap (T T' : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2))
    (hT : T = uTurnTangle 2 0 (by norm_num) 1 (-1))
    (hT' : T' = uTurnTangle 0 2 (by norm_num) 1 (-1)) : ¬ T.IsotopicB T' := by
  subst hT hT'
  intro h
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  have key := IsotopicB.exists_end_above_iff isPreconnected_boundary_halfPlane
    (l := (1 : ℤˣ)) (l' := -1) hne h
  have h1 : ∃ p ∈ (uTurnTangle 2 0 (by norm_num) (1 : ℤˣ) (-1)).1.2 1,
      ∀ p' ∈ (uTurnTangle 2 0 (by norm_num) (1 : ℤˣ) (-1)).1.2 (-1), p'.2 < p.2 := by
    refine ⟨(pt 0 0, 2), ?_, fun p' hp' => ?_⟩
    · rw [uTurnTangle_ends]
      exact ⟨by rw [pt_val_zero, max_self], Or.inl ⟨rfl, pt_val_one 0 0, by norm_num⟩⟩
    · rw [uTurnTangle_ends] at hp'
      rcases hp'.2 with ⟨e, -⟩ | ⟨-, -, hq⟩
      · exact absurd e hne
      · rw [sub_zero, abs_le] at hq
        linarith [hq.2]
  obtain ⟨p, hp, hall⟩ := key.1 h1
  rw [uTurnTangle_ends] at hp
  have hq : (pt 0 1, (2 : ℝ)) ∈ (uTurnTangle 0 2 (by norm_num) (1 : ℤˣ) (-1)).1.2 (-1) := by
    rw [uTurnTangle_ends]
    exact ⟨by rw [pt_val_zero, max_self], Or.inr ⟨rfl, pt_val_one 0 1, by norm_num⟩⟩
  have hlt := hall _ hq
  rcases hp.2 with ⟨-, -, hp2⟩ | ⟨e, -⟩
  · rw [sub_zero, abs_le] at hp2
    linarith [hp2.2]
  · exact absurd e hne.symm

end IsotopyExamples

/-! ### `P`-tangles -/

section MarkedTangles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {P : Set S}

/-- The `P`-tangles are the boundary tangles with end locus `P` and without states. -/
theorem markedTangle_eq : MarkedTangle I P = StatedTangle I P Unit :=
  rfl

/-- The end points of a `P`-tangle lie over marked points: a point of the tangle on the boundary
of the thickened surface lies over a point of `P`. -/
theorem markedTangle_fst_mem_of_mem_boundary (T : MarkedTangle I P) {p : S × ℝ}
    (hp : p ∈ T.1.1) (hb : p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) : p.1 ∈ P :=
  fst_mem_of_mem_boundary T hp hb

/-- The second component of a `P`-tangle is the set of its end points: the points of the tangle
on the boundary of the thickened surface. -/
theorem markedTangle_ends_eq_inter_boundary (T : MarkedTangle I P) :
    T.1.2 () = T.1.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
  StatedTangle.ends_eq_inter_boundary T

/-- A `P`-tangle carries no states: it is determined by its set of points. -/
theorem markedTangle_eq_of_bands_eq {T T' : MarkedTangle I P} (h : T.1.1 = T'.1.1) : T = T' :=
  eq_of_bands_eq h

/-- The framing of a `P`-tangle is vertical at its end points: through each point of the tangle
on the boundary there is a vertical segment of positive length that lies in the tangle. -/
theorem markedTangle_exists_vertical_segment (T : MarkedTangle I P) {p : S × ℝ}
    (hp : p ∈ T.1.1) (hb : p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) :
    ∃ α β : ℝ, α < β ∧ p.2 ∈ Icc α β ∧ ∀ h ∈ Icc α β, (p.1, h) ∈ T.1.1 :=
  exists_vertical_segment T hp hb

/-- A `P`-tangle is compact. -/
theorem markedTangle_isCompact_bands (T : MarkedTangle I P) : IsCompact T.1.1 :=
  isCompact_bands T

/-- The notion of the source.  When the marked points are isolated, as the points of a finite
set are, the sets of points of the `P`-tangles are exactly the sets of points of the systems of
bands (embedded annuli in the interior and embedded rectangles meeting the boundary exactly in
their two ends) whose ends are vertical segments over marked points, run through upwards: no
condition on the heights of the end points remains. -/
theorem exists_markedTangle_bands_eq_iff (hP : ∀ x ∈ P, connectedComponentIn P x = {x})
    (B : Set (S × ℝ)) :
    (∃ T : MarkedTangle I P, T.1.1 = B) ↔
      ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ),
        IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a ∧
        (∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
          (a j (t, s)).1 ∈ P ∧ (a j (t, s)).1 = (a j (t, 0)).1) ∧
        (∀ j, ∀ t ∈ ({0, 1} : Set ℝ), StrictMonoOn (fun s => (a j (t, s)).2) (Icc (-1) 1)) ∧
        B = bandSystemSet c a := by
  constructor
  · rintro ⟨T, rfl⟩
    obtain ⟨n, m, c, a, σ, h, hB, -⟩ := T.2
    exact ⟨n, m, c, a, h.1, h.2.1, h.2.2.1, hB⟩
  · rintro ⟨n, m, c, a, hsys, hends, hmono, rfl⟩
    have key : ∀ p ∈ bandSystemSet c a, p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) → p.1 ∈ P := by
      rintro p (hp | hp) hb
      · exact absurd hb (((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint p).1
          (HalfPlaneBand.bandSet_subset_interior hsys.1 hp))
      · obtain ⟨j, x, hx, rfl⟩ := mem_iUnion.1 hp
        exact (hends j x.1 ((hsys.2.2.2.2.1 j x hx).1 hb) x.2 hx.2).1
    refine ⟨⟨(bandSystemSet c a, bandEnds a fun _ _ => ()), n, m, c, a, fun _ _ => (),
      ⟨hsys, hends, hmono, fun p hp x hx hpb hxb hc hh => ?_⟩, rfl, rfl⟩, rfl⟩
    have h1 : p.1 ∈ connectedComponentIn P x.1 :=
      hc ▸ mem_connectedComponentIn (key p hp hpb)
    rw [hP _ (key x hx hxb)] at h1
    exact Prod.ext h1 hh

/-- More marked points, more tangles: if `P ⊆ P'` and the points of `P'` are isolated, every
`P`-tangle is a `P'`-tangle. -/
theorem exists_markedTangle_eq_of_subset {P' : Set S} (hPP' : P ⊆ P')
    (hP' : ∀ x ∈ P', connectedComponentIn P' x = {x}) (T : MarkedTangle I P) :
    ∃ T' : MarkedTangle I P', T'.1 = T.1 := by
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  refine ⟨⟨T.1, n, m, c, a, σ, ⟨h.1, fun j t ht s hs => ⟨hPP' (h.2.1 j t ht s hs).1,
    (h.2.1 j t ht s hs).2⟩, h.2.2.1, fun p hp x hx hpb hxb hc hh => ?_⟩, hB, he⟩, rfl⟩
  have mem : ∀ y ∈ bandSystemSet c a, y ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) → y.1 ∈ P' := by
    intro y hy hyb
    obtain ⟨j, t, ht, s, hs, rfl⟩ := h.exists_end_of_mem_boundary hy hyb
    exact hPP' (h.2.1 j t ht s hs).1
  have h1 : p.1 ∈ connectedComponentIn P' x.1 := hc ▸ mem_connectedComponentIn (mem p hp hpb)
  rw [hP' _ (mem x hx hxb)] at h1
  exact Prod.ext h1 hh

open HalfPlaneBand

/-- A real example: the level U-turn of the half-plane with the two marked boundary points
`(0, 0)` and `(0, 1)`.  Its band lies over the arc `t ↦ (t (1 - t), t)`, `0 ≤ t ≤ 1`, which
joins the two marked points, within `1 / 2` of the height `0`.  Ends over different marked
points may have the same height. -/
theorem exists_markedTangle_level_uTurn :
    ∃ T : MarkedTangle (𝓡∂ 2)
        {x : EuclideanHalfSpace 2 | x.val 0 = 0 ∧ (x.val 1 = 0 ∨ x.val 1 = 1)},
      T.1.1 = {q | ∃ t ∈ Icc (0 : ℝ) 1, q.1.val 0 = t * (1 - t) ∧ q.1.val 1 = t ∧
        |q.2| ≤ 1 / 2} := by
  have h : IsTangleParam (𝓡∂ 2) MarkedHalfPlane.marks (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (arch id) (fun _ => (0 : ℝ)) (1 / 2)) := by
    refine isTangleParam_verticalArcs (γ := fun _ : Fin 1 => arch id)
      (η := fun _ _ => (0 : ℝ)) (r := fun _ => 1 / 2)
      (isBandFamily_fin_zero _ _) ?_ (fun _ => contMDiffOn_arch contDiff_id) ?_
      (fun _ => contDiffOn_const) (fun _ => by norm_num) ?_
      (fun _ t ht => arch_mem_boundary_iff id ht) ?_ ?_
    · rw [bandSet_fin_zero]
      exact disjoint_bot_left
    · intro _ t ht
      exact mfderivWithin_arch_ne_zero contDiff_id ht (Or.inr (by simp))
    · intro j j' t ht t' ht' e
      exact Or.inl ⟨Subsingleton.elim _ _, injective_arch_id e⟩
    · intro _
      exact ⟨MarkedHalfPlane.arch_mem_marks (Or.inl rfl) (Or.inl rfl),
        MarkedHalfPlane.arch_mem_marks (Or.inr rfl) (Or.inr rfl)⟩
    · rintro j j' t (rfl | rfl) t' (rfl | rfl) hc
      · exact Or.inl ⟨Subsingleton.elim _ _, rfl⟩
      · exact absurd hc MarkedHalfPlane.connectedComponentIn_marks_ne
      · exact absurd hc.symm MarkedHalfPlane.connectedComponentIn_marks_ne
      · exact Or.inl ⟨Subsingleton.elim _ _, rfl⟩
  refine ⟨arcTangle h () (), (MarkedHalfPlane.arcTangle_arch_fst h () ()).trans ?_⟩
  ext q
  constructor
  · rintro ⟨t, ht, s, hs, h0, h1, h2⟩
    refine ⟨t, ht, h0, h1, ?_⟩
    rw [h2, abs_le]
    constructor <;> linarith [hs.1, hs.2]
  · rintro ⟨t, ht, h0, h1, h2⟩
    rw [abs_le] at h2
    exact ⟨t, ht, 2 * q.2, ⟨by linarith [h2.1], by linarith [h2.2]⟩, h0, h1, by ring⟩

/-- A real example with two ends over one marked point: the teardrop, the arc over the closed
curve `t ↦ (t (1 - t), t (1 - t) (1 - 2 t))`, leaves the marked point `(0, 0)` at the height `0`
and comes back to it at the height `1`.  These are two different ends: the point at the height
`1 / 2` between them is not a point of the tangle. -/
theorem exists_markedTangle_two_ends_over_marked_point :
    ∃ T : MarkedTangle (𝓡∂ 2)
        {x : EuclideanHalfSpace 2 | x.val 0 = 0 ∧ (x.val 1 = 0 ∨ x.val 1 = 1)},
      (pt 0 0, (0 : ℝ)) ∈ T.1.1 ∧ (pt 0 0, (1 : ℝ)) ∈ T.1.1 ∧
        (pt 0 0, (1 / 2 : ℝ)) ∉ T.1.1 := by
  have e : MarkedHalfPlane.teardrop.1.1 = _ := MarkedHalfPlane.arcTangle_arch_fst _ () ()
  refine ⟨MarkedHalfPlane.teardrop, ?_, ?_, ?_⟩
  · rw [e]
    exact ⟨0, left_mem_Icc.2 zero_le_one, 0, ⟨by norm_num, by norm_num⟩,
      by rw [pt_val_zero]; norm_num, by rw [pt_val_one]; simp [teardropCoord], by norm_num⟩
  · rw [e]
    exact ⟨1, right_mem_Icc.2 zero_le_one, 0, ⟨by norm_num, by norm_num⟩,
      by rw [pt_val_zero]; norm_num, by rw [pt_val_one]; simp [teardropCoord], by norm_num⟩
  · rw [e]
    rintro ⟨t, -, s, hs, h0, -, hq⟩
    rw [pt_val_zero, max_self] at h0
    dsimp only at hq
    rcases mul_eq_zero.1 h0.symm with h | h
    · linarith [hs.1, hs.2]
    · linarith [hs.1, hs.2]

/-- Something that fails: the U-turn, which ends over the boundary points `(0, 0)` and `(0, 1)`,
is not a `P`-tangle when the point `(0, 1)` is not marked. -/
theorem not_exists_markedTangle_bands_eq_uTurn_of_notMem {P : Set (EuclideanHalfSpace 2)}
    (hP : pt 0 1 ∉ P) (h₀ h₁ : ℝ) :
    ¬ ∃ T : MarkedTangle (𝓡∂ 2) P,
      T.1.1 = {q | ∃ t ∈ Icc (0 : ℝ) 1, q.1.val 0 = t * (1 - t) ∧ q.1.val 1 = t ∧
        |q.2 - (h₀ + (h₁ - h₀) * t)| ≤ 1 / 2} := by
  rintro ⟨T, hT⟩
  have hq : (pt 0 1, h₁) ∈ T.1.1 := by
    rw [hT]
    exact ⟨1, right_mem_Icc.2 zero_le_one, by rw [pt_val_zero]; norm_num,
      by rw [pt_val_one], by norm_num⟩
  exact hP (markedTangle_fst_mem_of_mem_boundary T hq
    (TangleStack.mem_boundary_prod_real_iff.2 (pt_mem_boundary_iff.2 le_rfl)))

/-- Something that fails: a flat band, lying at height `0` over the rectangle `0 ≤ x ≤ 1`,
`|y| ≤ 1` of the half-plane, is not a `P`-tangle, whatever the set `P` of marked points.  It
meets the boundary in a horizontal segment, while the ends of a tangle are vertical. -/
theorem not_exists_markedTangle_bands_eq_flat (P : Set (EuclideanHalfSpace 2)) :
    ¬ ∃ T : MarkedTangle (𝓡∂ 2) P,
      T.1.1 = {q | q.1.val 0 ≤ 1 ∧ |q.1.val 1| ≤ 1 ∧ q.2 = 0} := by
  rintro ⟨T, hT⟩
  have hp : (pt 0 0, (0 : ℝ)) ∈ T.1.1 := by
    rw [hT]
    exact ⟨by rw [pt_val_zero]; norm_num, by rw [pt_val_one]; norm_num, rfl⟩
  obtain ⟨α, β, hαβ, -, hseg⟩ := markedTangle_exists_vertical_segment T hp
    (TangleStack.mem_boundary_prod_real_iff.2 (pt_mem_boundary_iff.2 le_rfl))
  have hα := hseg α (left_mem_Icc.2 hαβ.le)
  have hβ := hseg β (right_mem_Icc.2 hαβ.le)
  rw [hT] at hα hβ
  have e1 : α = 0 := hα.2.2
  have e2 : β = 0 := hβ.2.2
  rw [e1, e2] at hαβ
  exact lt_irrefl _ hαβ

/-- The framing of a `P`-tangle is upward at its end points, not merely vertical: a `P`-tangle
of the half-plane that lies in the vertical plane `y = 0` has no end points, whatever the
marked points.  A band in this plane with its two ends on the boundary is framed upwards at one
end and downwards at the other. -/
theorem markedTangle_ends_eq_empty_of_vertical_plane {P : Set (EuclideanHalfSpace 2)}
    (T : MarkedTangle (𝓡∂ 2) P) (hT : ∀ q ∈ T.1.1, q.1.val 1 = 0) : T.1.2 () = ∅ :=
  T.ends_eq_empty_of_vertical_plane hT ()

/-- Something that fails: the half-annulus `1 ≤ x ^ 2 + h ^ 2 ≤ 4` of the vertical plane
`y = 0`, a band whose two ends are vertical segments over the boundary point `(0, 0)`, framed
upwards at the upper end and downwards at the lower end, is not a `P`-tangle, whatever the set
`P` of marked points. -/
theorem not_exists_markedTangle_bands_eq_halfAnnulus (P : Set (EuclideanHalfSpace 2)) :
    ¬ ∃ T : MarkedTangle (𝓡∂ 2) P,
      T.1.1 = {q | q.1.val 1 = 0 ∧ 1 ≤ q.1.val 0 ^ 2 + q.2 ^ 2 ∧
        q.1.val 0 ^ 2 + q.2 ^ 2 ≤ 4} := by
  rintro ⟨T, hT⟩
  have hp : (pt 0 0, (1 : ℝ)) ∈ T.1.1 := by
    rw [hT]
    exact ⟨pt_val_one 0 0, by rw [pt_val_zero]; norm_num, by rw [pt_val_zero]; norm_num⟩
  have hmem : (pt 0 0, (1 : ℝ)) ∈ T.1.2 () := by
    rw [markedTangle_ends_eq_inter_boundary]
    exact ⟨hp, TangleStack.mem_boundary_prod_real_iff.2 (pt_mem_boundary_iff.2 le_rfl)⟩
  have hplane : ∀ q ∈ T.1.1, q.1.val 1 = 0 := fun q hq => by
    rw [hT] at hq
    exact hq.1
  rw [markedTangle_ends_eq_empty_of_vertical_plane T hplane] at hmem
  exact hmem

/-- Closed components are allowed in a `P`-tangle: every framed link of the thickened surface is
the set of points of a `P`-tangle without ends, whatever the set `P` of marked points is. -/
theorem exists_markedTangle_bands_eq_framedLink (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    ∃ T : MarkedTangle I P, T.1.1 = K ∧ T.1.2 () = ∅ := by
  obtain ⟨T, hT, h⟩ := exists_bands_eq_framedLink (X := P) (L := Unit) K
  exact ⟨T, hT, h ()⟩

/-- A real example with a closed component: the cylinder of half-height `1` over the unit circle
of the plane is the set of points of a `P`-tangle without ends, for every set `P` of marked
points of the plane. -/
theorem exists_markedTangle_cylinder (P : Set ℂ) :
    ∃ T : MarkedTangle 𝓘(ℝ, ℂ) P,
      T.1.1 = Metric.sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 ∧ T.1.2 () = ∅ := by
  obtain ⟨T, hT, h⟩ := exists_cylinder P Unit
  exact ⟨T, hT, h ()⟩

end MarkedTangles

end BoundaryTangleSanity
