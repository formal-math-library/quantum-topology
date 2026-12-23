/-
Tests of corner arcs, of the ideal of bad arcs and of the reduced stated skein algebra.
-/
import Canon.Lemmas.QuantumTrace.BadArc.CornerInverse
import Canon.Lemmas.Skein.BadArcs
import Canon.Lemmas.Skein.CornerEnd
import Canon.Skein.ReducedStated
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.Skein.PuncturedHalfPlane
import Canon.Lemmas.Skein.PuncturedInversion
import Canon.Lemmas.Skein.PuncturedBadArcs
import Canon.Lemmas.Skein.EndHeightOrder
import Canon.Lemmas.Skein.F9
import Canon.Lemmas.Skein.MonogonEndChart
import Canon.Lemmas.Skein.OneEdge
import Canon.Lemmas.Skein.ThreeEdgesCorner
import Canon.Lemmas.Skein.PuncturedEdges
import Canon.Lemmas.Skein.StatedSkeinHom
import Canon.Lemmas.Skein.TriangleTorusCorners
import Canon.Lemmas.Surface.PuncturedBorderedCompl
import Canon.Surface.PuncturedBordered.Sanity
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# Tests of the reduced stated skein algebra

* Points of the standard corner arc, of its two ends and of the standard curve; the corner arc is
  the standard trivial arc with the heights reversed.
* A chart at a boundary point is not a chart at a boundary puncture, and a corner arc is not a
  trivial arc: the identity of the half-plane is the example.
* The monogon without interior punctures has a trivial arc around its puncture: the chart at the
  point at infinity of the half-plane is not a chart with a corner arc.
* The ends of a corner arc: their labels and their order of heights.
* Bad arcs, an isotopy invariant notion: a bad arc has ends with both states; if they lie over
  one boundary edge, the end with the state `-` is below the end with the state `+`; the empty
  tangle is not a bad arc, and a surface without boundary has none.
* The ideal of bad arcs as the smallest two-sided ideal containing the bad arcs; the quotient map
  is surjective with this ideal as kernel; the universal property of the reduced stated skein
  algebra; without boundary punctures nothing is divided out.
* A surface without boundary at `r² + r⁻² = 1`, as the plane over `ZMod 13` at `r = 2`: the
  class of a stated tangle is not in the ideal of bad arcs and does not vanish in the reduced
  stated skein algebra, which is therefore not zero.
* The half-plane without the origin, a disc without two points of its boundary, the origin and
  the point at infinity: the origin is a boundary puncture of it, the arc of parabola around the
  origin is a corner arc, with the states `-`, `+` it is a bad arc and vanishes in the reduced
  stated skein algebra, with the states `+`, `-` it is one as well, for the other puncture, and
  with two equal states it is none.
* The half-plane without two boundary points, a triangle: of the four stated arcs around a
  corner only the one with `-` on the leaving and `+` on the arriving edge is a bad arc.
* Theorem 7.11 of Costantino and Lê: the reduced stated skein algebra of the ideal triangle is
  the quantum torus of the triangle, and so it is not zero over any nontrivial ring.
* The half-plane without an interior point, an annulus with one boundary puncture and one
  boundary edge: around the puncture the arc with `-` at the lower end, on the leaving side, and
  `+` at the higher end is a bad arc; the same arc with the heights reversed is none, nor is the
  one with the states exchanged.
* The point at infinity is the second boundary puncture of the half-plane without the origin:
  the inversion `z ↦ 1 / z` is a chart at it, the image of the standard corner arc is a corner
  arc there, and with the states `-`, `+` a bad arc.  It is isotopic to the arc around the origin
  with the states `+`, `-`, whose class therefore lies in the ideal of bad arcs as well: both
  arcs around the origin with two different states vanish in the reduced stated skein algebra,
  one for each puncture.
* The reduced stated skein algebra of the half-plane without the origin, a surface with two
  boundary punctures, at `r² = -1` in characteristic three, as over the field with nine
  elements: the ideal of bad arcs is neither zero nor the whole stated skein algebra, the unit
  and the arcs around the origin with two equal states do not vanish in the reduced stated
  skein algebra, and the quotient map is not injective.
* The product of the reduced stated skein algebra is stacking, its unit the empty tangle.
* At a puncture between two different boundary edges the corner arcs with the states `+`, `+`
  and `-`, `-` are inverse to each other in the reduced stated skein algebra.
* Between two different edges the order of the heights of the two ends does not matter: with the
  end with the state `-` as the higher one the arc around the puncture is still a bad arc.
* A compact surface without finitely many marked points: a boundary puncture is a marked point
  of the boundary, and without such a point nothing is divided out; the surfaces of the examples
  are of this kind.
-/

namespace Skein.ReducedStatedSanity

open Set
open scoped Manifold ContDiff

/-! ### The standard pictures -/

/-- The point `(a, b)` of the half-plane `{x₀ ≥ 0}`, for `a ≥ 0`. -/
abbrev hp (a b : ℝ) (h : 0 ≤ a) : EuclideanHalfSpace 2 :=
  ⟨!₂[a, b], by simpa using h⟩

/-- The standard curve starts at the boundary point `(0, -1)`. -/
theorem start_mem_cornerCurve : hp 0 (-1) le_rfl ∈ cornerCurve := by
  norm_num

/-- The standard curve passes through the point `(1/4, 0)`. -/
theorem apex_mem_cornerCurve : hp (1 / 4) 0 (by norm_num) ∈ cornerCurve := by
  norm_num

/-- The standard curve ends at the boundary point `(0, 1)`. -/
theorem stop_mem_cornerCurve : hp 0 1 le_rfl ∈ cornerCurve := by
  norm_num

/-- The origin, which stands for the puncture, is not on the standard curve. -/
theorem origin_notMem_cornerCurve : hp 0 0 le_rfl ∉ cornerCurve := by
  norm_num

/-- The standard curve lies in the standard half-disc. -/
theorem cornerCurve_subset_standardHalfDisc : cornerCurve ⊆ standardHalfDisc := by
  intro x hx
  have h0 : 0 ≤ x.1 0 := x.2
  have h1 : 4 * x.1 0 = 1 - x.1 1 ^ 2 := hx
  have h2 : x.1 1 ^ 2 ≤ 1 := by linarith
  have h3 : |x.1 1| ≤ 1 := by
    rw [← abs_one, ← sq_le_sq]
    simpa using h2
  intro k
  fin_cases k
  · change |x.1 0| ≤ 3
    rw [abs_of_nonneg h0]
    nlinarith [sq_nonneg (x.1 1)]
  · change |x.1 1| ≤ 3
    linarith

/-- The corner arc starts over the boundary point `(0, -1)` at height `0`. -/
theorem start_mem_cornerArc : (hp 0 (-1) le_rfl, (0 : ℝ)) ∈ cornerArc := by
  norm_num

/-- The corner arc passes over the point `(1/4, 0)` at height `1/2`. -/
theorem apex_mem_cornerArc : (hp (1 / 4) 0 (by norm_num), (1 / 2 : ℝ)) ∈ cornerArc := by
  norm_num

/-- The corner arc ends over the boundary point `(0, 1)` at height `1`. -/
theorem stop_mem_cornerArc : (hp 0 1 le_rfl, (1 : ℝ)) ∈ cornerArc := by
  norm_num

/-- Over the boundary point `(0, 1)` the corner arc is not at height `0`: the end on the edge
that arrives at the puncture is the higher one. -/
theorem low_stop_notMem_cornerArc : (hp 0 1 le_rfl, (0 : ℝ)) ∉ cornerArc := by
  norm_num

/-- The point `(1, 0)` at height `1/2` is not on the corner arc. -/
theorem far_notMem_cornerArc : (hp 1 0 zero_le_one, (1 / 2 : ℝ)) ∉ cornerArc := by
  norm_num

/-- The lower end of the corner arc contains the point over `(0, -1)` at height `0`. -/
theorem middle_mem_cornerStart : (hp 0 (-1) le_rfl, (0 : ℝ)) ∈ cornerStart := by
  norm_num

/-- The lower end of the corner arc does not reach the height `1`. -/
theorem high_notMem_cornerStart : (hp 0 (-1) le_rfl, (1 : ℝ)) ∉ cornerStart := by
  norm_num

/-- The higher end of the corner arc contains the point over `(0, 1)` at height `1`. -/
theorem middle_mem_cornerEnd : (hp 0 1 le_rfl, (1 : ℝ)) ∈ cornerEnd := by
  norm_num

/-- The higher end of the corner arc does not reach the height `0`. -/
theorem low_notMem_cornerEnd : (hp 0 1 le_rfl, (0 : ℝ)) ∉ cornerEnd := by
  norm_num

/-- Every point of the lower end is below every point of the higher end. -/
theorem cornerStart_below_cornerEnd (p q : EuclideanHalfSpace 2 × ℝ) (hp : p ∈ cornerStart)
    (hq : q ∈ cornerEnd) : p.2 < q.2 := by
  have h1 := (abs_le.1 hp.2.2).2
  have h2 := (abs_le.1 hq.2.2).1
  linarith

/-- The corner arc contains its two ends. -/
theorem ends_subset_cornerArc : cornerStart ∪ cornerEnd ⊆ cornerArc := by
  rintro p (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
  · refine ⟨by rw [h1, h2]; norm_num, ?_⟩
    rw [h2]
    norm_num
    exact h3
  · refine ⟨by rw [h1, h2]; norm_num, ?_⟩
    rw [h2]
    norm_num
    exact h3

/-- The corner arc meets the boundary of the thickened half-plane exactly in its two ends. -/
theorem cornerArc_boundary (p : EuclideanHalfSpace 2 × ℝ) (hp : p ∈ cornerArc)
    (h0 : p.1.1 0 = 0) : p ∈ cornerStart ∪ cornerEnd := by
  obtain ⟨h1, h2⟩ := hp
  rw [h0] at h1
  have h3 : (p.1.1 1 + 1) * (p.1.1 1 - 1) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · have h4 : p.1.1 1 = -1 := by linarith
    left
    refine ⟨h0, h4, ?_⟩
    rw [h4] at h2
    norm_num at h2
    exact h2
  · have h4 : p.1.1 1 = 1 := by linarith
    right
    refine ⟨h0, h4, ?_⟩
    rw [h4] at h2
    norm_num at h2
    exact h2

/-- The corner arc stands over the standard curve. -/
theorem fst_image_cornerArc : Prod.fst '' cornerArc = cornerCurve := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp.1
  · intro hx
    exact ⟨(x, (1 + x.1 1) / 2), ⟨hx, by simp⟩, rfl⟩

/-- The standard trivial arc stands over the standard curve as well. -/
theorem fst_image_returnArc : Prod.fst '' returnArc = cornerCurve := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp.1
  · intro hx
    exact ⟨(x, (1 - x.1 1) / 2), ⟨hx, by simp⟩, rfl⟩

/-- The corner arc is the standard trivial arc with the heights reversed by `h ↦ 1 - h`: the
trivial arc descends from the point `(0, -1)` to the point `(0, 1)`, the corner arc rises. -/
theorem mem_cornerArc_iff (p : EuclideanHalfSpace 2 × ℝ) :
    p ∈ cornerArc ↔ (p.1, 1 - p.2) ∈ returnArc := by
  have h : |1 - p.2 - (1 - p.1.1 1) / 2| = |p.2 - (1 + p.1.1 1) / 2| := by
    rw [← abs_neg]
    congr 1
    ring
  change _ ∧ _ ↔ _ ∧ _
  rw [h]

/-! ### Charts at a boundary puncture -/

section Corner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {L : Type*} (o : Manifold.Orientation I S)

/-- The identity is an orientation-preserving chart of the half-plane at a boundary point. -/
theorem isOrientedHalfDisc_id : IsOrientedHalfDisc halfPlaneOrientation id :=
  ⟨contMDiff_id, fun x => Manifold.Orientation.preservesAt_id _ x, injOn_id _,
    fun x => Manifold.mem_boundary_euclideanHalfSpace_iff x⟩

/-- A chart at a boundary point is not a chart at a boundary puncture: the standard curve cuts
off a half-disc in it. -/
theorem not_isOrientedCorner_of_isOrientedHalfDisc {ψ : EuclideanHalfSpace 2 → S}
    (h : IsOrientedHalfDisc o ψ) : ¬IsOrientedCorner o ψ := fun hc =>
  hc.2.2.2.2 ⟨ψ, h, rfl⟩

/-- The origin is not a puncture of the half-plane: the identity is not a chart at a boundary
puncture. -/
theorem not_isOrientedCorner_id : ¬IsOrientedCorner halfPlaneOrientation id :=
  not_isOrientedCorner_of_isOrientedHalfDisc _ isOrientedHalfDisc_id

/-- **The monogon without interior punctures.**  At the point at infinity of the half-plane there
is a chart of the end, orientation-preserving and closed near the puncture, but the arc around
the puncture cuts off a half-disc, so it is not a corner arc. -/
theorem not_isOrientedCorner_monogonEnd :
    ¬IsOrientedCorner halfPlaneOrientation MonogonEnd.chart := fun h =>
  h.2.2.2.2 ⟨id, isOrientedHalfDisc_id, by rw [image_id]; exact MonogonEnd.image_cornerCurve.symm⟩

/-- A chart at a boundary puncture is injective on the standard half-disc without the origin. -/
theorem injOn_of_isOrientedCorner {ψ : EuclideanHalfSpace 2 → S} (h : IsOrientedCorner o ψ) :
    InjOn ψ (standardHalfDisc \ {0}) := by
  intro x hx y hy hxy
  have := h.2.2.1.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy
  exact congrArg Subtype.val this

/-- The image of the punctured standard half-disc under a chart at a boundary puncture is
closed: a point tending to the origin leaves every compact part of the surface. -/
theorem isClosed_image_of_isOrientedCorner {ψ : EuclideanHalfSpace 2 → S}
    (h : IsOrientedCorner o ψ) : IsClosed (ψ '' (standardHalfDisc \ {0})) := by
  have := h.2.2.1.isClosed_range
  rwa [Set.range_domRestrict] at this

/-- A chart at a boundary puncture sends the two end points of the standard curve to the
boundary and its middle point to the interior. -/
theorem boundary_of_isOrientedCorner {ψ : EuclideanHalfSpace 2 → S} (h : IsOrientedCorner o ψ) :
    ψ (hp 0 (-1) le_rfl) ∈ I.boundary S ∧ ψ (hp 0 1 le_rfl) ∈ I.boundary S ∧
      ψ (hp (1 / 4) 0 (by norm_num)) ∉ I.boundary S := by
  have hne : ∀ (a b : ℝ) (ha : 0 ≤ a), b ≠ 0 ∨ a ≠ 0 → hp a b ha ≠ 0 := by
    intro a b ha hab he
    have h0 : (hp a b ha).1 0 = 0 := by rw [he]; rfl
    have h1 : (hp a b ha).1 1 = 0 := by rw [he]; rfl
    rcases hab with hb | ha'
    · exact hb (by simpa using h1)
    · exact ha' (by simpa using h0)
  refine ⟨(h.2.2.2.1 _ (hne _ _ _ (Or.inl (by norm_num)))).2 (by simp),
    (h.2.2.2.1 _ (hne _ _ _ (Or.inl one_ne_zero))).2 (by simp), fun hb => ?_⟩
  have := (h.2.2.2.1 _ (hne _ _ _ (Or.inr (by norm_num)))).1 hb
  norm_num at this

/-! ### Corner arcs -/

/-- A corner arc has bands, an end with its first label and an end with its second label. -/
theorem nonempty_of_isCornerArc {μ ν : L} {T : StatedTangle I (I.boundary S) L}
    (h : T.IsCornerArc o μ ν) : T.1.1.Nonempty ∧ (T.1.2 μ).Nonempty ∧ (T.1.2 ν).Nonempty := by
  obtain ⟨ψ, f, -, -, hb, he⟩ := h
  rw [hb, he]
  refine ⟨⟨Prod.map ψ f (hp 0 (-1) le_rfl, 0), mem_image_of_mem _ start_mem_cornerArc⟩,
    ⟨Prod.map ψ f (hp 0 (-1) le_rfl, 0), ?_⟩, ⟨Prod.map ψ f (hp 0 1 le_rfl, 1), ?_⟩⟩
  · exact Or.inl (Or.inr ⟨mem_image_of_mem _ middle_mem_cornerStart, rfl⟩)
  · exact Or.inr ⟨mem_image_of_mem _ middle_mem_cornerEnd, rfl⟩

/-- A corner arc has no end with a third label. -/
theorem ends_eq_empty_of_isCornerArc {μ ν l : L} {T : StatedTangle I (I.boundary S) L}
    (h : T.IsCornerArc o μ ν) (hμ : μ ≠ l) (hν : ν ≠ l) : T.1.2 l = ∅ := by
  obtain ⟨ψ, f, -, -, -, he⟩ := h
  rw [he]
  refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
  rcases hp with (hp | ⟨-, hp⟩) | ⟨-, hp⟩
  · exact hp
  · exact hμ hp
  · exact hν hp

/-- In a corner arc with two different labels, the end with the first label, on the edge that
leaves the puncture, is below the end with the second label, on the edge that arrives at it. -/
theorem snd_lt_of_isCornerArc {μ ν : L} {T : StatedTangle I (I.boundary S) L}
    (h : T.IsCornerArc o μ ν) (hμν : μ ≠ ν) (p q : S × ℝ) (hp : p ∈ T.1.2 μ)
    (hq : q ∈ T.1.2 ν) : p.2 < q.2 := by
  obtain ⟨ψ, f, -, ⟨hf, hf'⟩, -, he⟩ := h
  have hmono : StrictMono f := strictMono_of_deriv_pos hf'
  rw [he] at hp hq
  have hp' : p ∈ Prod.map ψ f '' cornerStart := by
    rcases hp with (hp | ⟨hp, -⟩) | ⟨-, hp⟩
    · exact absurd hp (notMem_empty p)
    · exact hp
    · exact absurd hp.symm hμν
  have hq' : q ∈ Prod.map ψ f '' cornerEnd := by
    rcases hq with (hq | ⟨-, hq⟩) | ⟨hq, -⟩
    · exact absurd hq (notMem_empty q)
    · exact absurd hq hμν
    · exact hq
  obtain ⟨p₀, hp₀, rfl⟩ := hp'
  obtain ⟨q₀, hq₀, rfl⟩ := hq'
  exact hmono (cornerStart_below_cornerEnd p₀ q₀ hp₀ hq₀)

/-- A corner arc is not a trivial arc: it is not the union of a tangle without bands with a
trivial arc at the boundary, whatever the labels. -/
theorem not_isTrivialArcUnion_of_isCornerArc {μ ν μ' ν' : L}
    {T₀ T : StatedTangle I (I.boundary S) L} (h : T.IsCornerArc o μ ν) (h0 : T₀.1.1 = ∅) :
    ¬StatedTangle.IsTrivialArcUnion o μ' ν' T₀ T := by
  obtain ⟨ψ, f, hψ, -, hb, -⟩ := h
  rintro ⟨ψ', f', hψ', -, -, -, hb', -⟩
  rw [h0, empty_union] at hb'
  refine hψ.2.2.2.2 ⟨ψ', hψ', ?_⟩
  have h1 : Prod.fst '' (Prod.map ψ f '' cornerArc) = ψ '' cornerCurve := by
    rw [image_image, ← fst_image_cornerArc, image_image]
    rfl
  have h2 : Prod.fst '' (Prod.map ψ' f' '' returnArc) = ψ' '' cornerCurve := by
    rw [image_image, ← fst_image_returnArc, image_image]
    rfl
  rw [← h1, ← h2, ← hb, ← hb']

/-! ### Bad arcs -/

/-- A bad arc has bands, an end with the state `-` and an end with the state `+`. -/
theorem nonempty_of_isBadArc {T : StatedTangle I (I.boundary S) ℤˣ} (h : T.IsBadArc o) :
    T.1.1.Nonempty ∧ (T.1.2 (-1)).Nonempty ∧ (T.1.2 1).Nonempty := by
  obtain ⟨T₀, hT₀, hq⟩ := h
  obtain ⟨-, hm, hp⟩ := nonempty_of_isCornerArc o hT₀
  have hm' := StatedTangle.nonempty_ends_of_class_eq hq hm
  exact ⟨hm'.mono (T.ends_subset_bands _), hm', StatedTangle.nonempty_ends_of_class_eq hq hp⟩

/-- In a bad arc whose two ends lie over one boundary edge the end with the state `-`, on the
side that leaves the puncture, is below the end with the state `+`, on the side that arrives at
it: the heights increase in the direction of the edge. -/
theorem snd_lt_of_isBadArc {T : StatedTangle I (I.boundary S) ℤˣ} (h : T.IsBadArc o)
    (p q : S × ℝ) (hp : p ∈ T.1.2 (-1)) (hq : q ∈ T.1.2 1)
    (he : connectedComponentIn (I.boundary S) p.1 = connectedComponentIn (I.boundary S) q.1) :
    p.2 < q.2 := by
  obtain ⟨T₀, hT₀, hcl⟩ := h
  exact StatedTangle.forall_snd_lt_of_class_eq hcl (by decide)
    (fun p' hp' q' hq' _ => snd_lt_of_isCornerArc o hT₀ (by decide) p' q' hp' hq') p hp q hq he

/-- Being a bad arc depends only on the isotopy class of the stated tangle. -/
theorem isBadArc_iff_of_isotopicB {T T' : StatedTangle I (I.boundary S) ℤˣ} (h : T.IsotopicB T') :
    T.IsBadArc o ↔ T'.IsBadArc o := by
  have e : (Quot.mk _ T : StatedTangle.Class I (I.boundary S) ℤˣ) = Quot.mk _ T' := Quot.sound h
  exact ⟨fun ⟨T₀, h₀, e₀⟩ => ⟨T₀, h₀, e₀.trans e⟩, fun ⟨T₀, h₀, e₀⟩ => ⟨T₀, h₀, e₀.trans e.symm⟩⟩

/-- The empty stated tangle is not a bad arc. -/
theorem not_isBadArc_empty : ¬(StatedTangle.empty I (I.boundary S) ℤˣ).IsBadArc o := fun h =>
  (nonempty_of_isBadArc o h).1.ne_empty rfl

/-- A surface without boundary has no bad arc. -/
theorem not_isBadArc_of_boundary_eq_empty (hS : I.boundary S = ∅)
    (T : StatedTangle I (I.boundary S) ℤˣ) : ¬T.IsBadArc o := by
  rintro ⟨T₀, ⟨ψ, -, hψ, -⟩, -⟩
  have := (boundary_of_isOrientedCorner o hψ).1
  rw [hS] at this
  exact this

end Corner

/-! ### The ideal of bad arcs and the quotient -/

section Quotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

/-- The class of a bad arc lies in the ideal of bad arcs. -/
theorem mk_mem_badArcIdeal {T : StatedTangle I (I.boundary S) ℤˣ} (h : T.IsBadArc o) :
    StatedSkein.mk o R r T ∈ StatedSkein.badArcIdeal o R r :=
  TwoSidedIdeal.subset_span ⟨T, h, rfl⟩

/-- The ideal of bad arcs is the smallest two-sided ideal containing the classes of the bad
arcs. -/
theorem badArcIdeal_le_iff (J : TwoSidedIdeal (StatedSkein o R r)) :
    StatedSkein.badArcIdeal o R r ≤ J ↔
      ∀ T : StatedTangle I (I.boundary S) ℤˣ, T.IsBadArc o → StatedSkein.mk o R r T ∈ J := by
  unfold StatedSkein.badArcIdeal
  rw [TwoSidedIdeal.span_le]
  constructor
  · intro h T hT
    exact h ⟨T, hT, rfl⟩
  · rintro h _ ⟨T, hT, rfl⟩
    exact h T hT

/-- A product with a bad arc, on either side, lies in the ideal of bad arcs. -/
theorem mul_mk_mul_mem_badArcIdeal {T : StatedTangle I (I.boundary S) ℤˣ}
    (h : T.IsBadArc o) (x y : StatedSkein o R r) :
    x * StatedSkein.mk o R r T * y ∈ StatedSkein.badArcIdeal o R r :=
  TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ (mk_mem_badArcIdeal o R r h))

/-- The quotient map onto the reduced stated skein algebra is surjective. -/
theorem ofStatedSkein_surjective :
    Function.Surjective (ReducedStatedSkein.ofStatedSkein o R r) :=
  RingCon.mkₐ_surjective _

/-- The kernel of the quotient map is the ideal of bad arcs. -/
theorem ofStatedSkein_eq_zero_iff (x : StatedSkein o R r) :
    ReducedStatedSkein.ofStatedSkein o R r x = 0 ↔ x ∈ StatedSkein.badArcIdeal o R r := by
  rw [TwoSidedIdeal.mem_iff]
  exact RingCon.eq _

/-- Two elements have the same image in the reduced stated skein algebra exactly when they differ
by an element of the ideal of bad arcs. -/
theorem ofStatedSkein_eq_iff (x y : StatedSkein o R r) :
    ReducedStatedSkein.ofStatedSkein o R r x = ReducedStatedSkein.ofStatedSkein o R r y ↔
      x - y ∈ StatedSkein.badArcIdeal o R r := by
  rw [← TwoSidedIdeal.rel_iff]
  exact RingCon.eq _

/-- The class of a bad arc vanishes in the reduced stated skein algebra. -/
theorem ofStatedSkein_mk_eq_zero {T : StatedTangle I (I.boundary S) ℤˣ} (h : T.IsBadArc o) :
    ReducedStatedSkein.ofStatedSkein o R r (StatedSkein.mk o R r T) = 0 :=
  (ofStatedSkein_eq_zero_iff o R r _).2 (mk_mem_badArcIdeal o R r h)

/-- **Universal property of the reduced stated skein algebra.**  A homomorphism of algebras on the
stated skein algebra that vanishes on the bad arcs factors through the quotient map, by a unique
homomorphism of algebras. -/
theorem existsUnique_lift {B : Type*} [Ring B] [Algebra R B] (φ : StatedSkein o R r →ₐ[R] B)
    (h : ∀ T : StatedTangle I (I.boundary S) ℤˣ, T.IsBadArc o →
      φ (StatedSkein.mk o R r T) = 0) :
    ∃! φ' : ReducedStatedSkein o R r →ₐ[R] B,
      ∀ x, φ' (ReducedStatedSkein.ofStatedSkein o R r x) = φ x := by
  have hle : StatedSkein.badArcIdeal o R r ≤ TwoSidedIdeal.ker φ.toRingHom :=
    (badArcIdeal_le_iff o R r _).2 fun T hT => (TwoSidedIdeal.mem_ker _).2 (h T hT)
  have H : (StatedSkein.badArcIdeal o R r).ringCon ≤ RingCon.ker φ.toRingHom := by
    intro x y hxy
    have h1 := (TwoSidedIdeal.mem_ker _).1 (hle ((TwoSidedIdeal.rel_iff _ x y).1 hxy))
    rw [map_sub, sub_eq_zero] at h1
    exact h1
  refine ⟨RingCon.liftₐ _ φ H, fun x => rfl, fun φ' hφ' => ?_⟩
  refine AlgHom.ext fun y => ?_
  obtain ⟨x, rfl⟩ := ofStatedSkein_surjective o R r y
  rw [hφ']
  rfl

/-- On a surface without boundary punctures there is no bad arc, the ideal of bad arcs is zero
and the quotient map onto the reduced stated skein algebra is bijective. -/
theorem ofStatedSkein_bijective_of_forall_not_isOrientedCorner
    (h : ∀ ψ : EuclideanHalfSpace 2 → S, ¬IsOrientedCorner o ψ) :
    StatedSkein.badArcIdeal o R r = ⊥ ∧
      Function.Bijective (ReducedStatedSkein.ofStatedSkein o R r) := by
  have hbot : StatedSkein.badArcIdeal o R r = ⊥ := by
    refine le_bot_iff.1 ((badArcIdeal_le_iff o R r _).2 fun T hT => ?_)
    obtain ⟨T₀, ⟨ψ, -, hψ, -⟩, -⟩ := hT
    exact absurd hψ (h ψ)
  refine ⟨hbot, fun x y hxy => ?_, ofStatedSkein_surjective o R r⟩
  have h1 := (ofStatedSkein_eq_iff o R r x y).1 hxy
  rw [hbot] at h1
  exact sub_eq_zero.1 ((TwoSidedIdeal.mem_bot _).1 h1)

/-! ### The product -/

/-- In the reduced stated skein algebra the product of the classes of two stated tangles is the
class of the first stacked above the second. -/
theorem ofStatedSkein_mk_mul_mk (T₁ T₂ : StatedSurfaceTangle I S) :
    ReducedStatedSkein.ofStatedSkein o R r (StatedSkein.mk o R r T₁) *
        ReducedStatedSkein.ofStatedSkein o R r (StatedSkein.mk o R r T₂) =
      ReducedStatedSkein.ofStatedSkein o R r (StatedSkein.mk o R r (T₁.stack T₂)) := by
  rw [← map_mul]
  exact congrArg _ (StatedSkein.mk_mul_mk o R r T₁ T₂)

/-- The unit of the reduced stated skein algebra is the class of the empty tangle, and its
scalars are the classes of the scalars of the stated skein algebra. -/
theorem ofStatedSkein_one_and_algebraMap (c : R) :
    (1 : ReducedStatedSkein o R r) = ReducedStatedSkein.ofStatedSkein o R r
        (StatedSkein.mk o R r (StatedTangle.empty I (I.boundary S) ℤˣ)) ∧
      algebraMap R (ReducedStatedSkein o R r) c =
        ReducedStatedSkein.ofStatedSkein o R r (algebraMap R (StatedSkein o R r) c) :=
  ⟨(map_one (ReducedStatedSkein.ofStatedSkein o R r)).symm,
    ((ReducedStatedSkein.ofStatedSkein o R r).commutes c).symm⟩

/-- In the reduced stated skein algebra a product with the class of a bad arc, on either side,
is zero. -/
theorem ofStatedSkein_mul_badArc_mul {T : StatedTangle I (I.boundary S) ℤˣ}
    (h : T.IsBadArc o) (x y : ReducedStatedSkein o R r) :
    x * ReducedStatedSkein.ofStatedSkein o R r (StatedSkein.mk o R r T) * y = 0 := by
  rw [ofStatedSkein_mk_eq_zero o R r h, mul_zero, zero_mul]

end Quotient

/-! ### A surface without boundary -/

section Boundaryless

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

/-- On a surface without boundary, when `r² + r⁻² = 1` and the ground ring is not zero, the class
of a stated tangle does not vanish in the reduced stated skein algebra: the homomorphism of the
stated skein algebra to the ground ring that is `1` on every tangle vanishes on the bad arcs,
there being none, and so factors through the quotient map. -/
theorem ofStatedSkein_mk_ne_zero_of_boundary_eq_empty [Nontrivial R] (hS : I.boundary S = ∅)
    (hr : ((r ^ 2 : Rˣ) : R) + (((r ^ 2)⁻¹ : Rˣ) : R) = 1)
    (T : StatedTangle I (I.boundary S) ℤˣ) :
    ReducedStatedSkein.ofStatedSkein o R r (StatedSkein.mk o R r T) ≠ 0 := by
  obtain ⟨φ, hφ⟩ := StatedSkein.exists_algHom_mk_eq_one o hS r hr
  obtain ⟨φ', hφ', -⟩ := existsUnique_lift o R r φ fun T' hT' =>
    absurd hT' (not_isBadArc_of_boundary_eq_empty o hS T')
  intro h0
  have h1 := hφ' (StatedSkein.mk o R r T)
  rw [h0, map_zero, hφ T] at h1
  exact zero_ne_one h1

/-- On a surface without boundary, when `r² + r⁻² = 1` and the ground ring is not zero, the class
of a stated tangle does not lie in the ideal of bad arcs: this ideal is not the whole stated
skein algebra. -/
theorem mk_notMem_badArcIdeal_of_boundary_eq_empty [Nontrivial R] (hS : I.boundary S = ∅)
    (hr : ((r ^ 2 : Rˣ) : R) + (((r ^ 2)⁻¹ : Rˣ) : R) = 1)
    (T : StatedTangle I (I.boundary S) ℤˣ) :
    StatedSkein.mk o R r T ∉ StatedSkein.badArcIdeal o R r := fun h =>
  ofStatedSkein_mk_ne_zero_of_boundary_eq_empty o R r hS hr T
    ((ofStatedSkein_eq_zero_iff o R r _).2 h)

/-- The reduced stated skein algebra of the complex plane over `ZMod 13`, at `r = 2`, where
`q = r² = 4` and `q + q⁻¹ = 1`, is not the zero ring, for any of the two orientations of the
plane. -/
theorem nontrivial_plane (b : Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ))) :
    Nontrivial (ReducedStatedSkein (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) b) (ZMod 13)
      twoZMod13) := by
  have : Fact (1 < 13) := ⟨by norm_num⟩
  have h := ofStatedSkein_mk_ne_zero_of_boundary_eq_empty (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) b)
    (ZMod 13) twoZMod13 ModelWithCorners.Boundaryless.boundary_eq_empty twoZMod13_sq_add_inv
    (StatedTangle.empty 𝓘(ℝ, ℂ) ((𝓘(ℝ, ℂ)).boundary ℂ) ℤˣ)
  exact nontrivial_of_ne _ _ h

end Boundaryless

/-! ### A boundary puncture: the half-plane without the origin -/

section Puncture

open PuncturedHalfPlane

/-- The origin is a boundary puncture of the half-plane without the origin, with its orientation
as an open part of the half-plane: the identity is an orientation-preserving chart at this
puncture.  The arc of parabola around the origin joins the two half-lines of the boundary, so it
cuts off no half-disc. -/
theorem isOrientedCorner_incl :
    IsOrientedCorner (halfPlaneOrientation.restrictOpens puncturedHalfPlane) incl := by
  have hD : IsClosed standardHalfDisc := by
    have h : standardHalfDisc = ⋂ k : Fin 2, {x : EuclideanHalfSpace 2 | |x.1 k| ≤ 3} := by
      ext x
      simp [standardHalfDisc]
    rw [h]
    exact isClosed_iInter fun k => isClosed_le
      (continuous_abs.comp ((EuclideanSpace.proj k).continuous.comp continuous_subtype_val))
      continuous_const
  refine ⟨contMDiffOn_incl, fun x hx => preservesAt_incl _ hx, isClosedEmbedding_incl hD,
    fun x hx => incl_mem_boundary_iff hx, ?_⟩
  rintro ⟨ψ', hψ', he⟩
  exact image_ne_image_of_boundary_iff hψ'.1.continuous hψ'.2.2.2 he

/-- The vertical ribbon over the arc of parabola around the origin is a corner arc of the
half-plane without the origin, with the label `μ` on its lower end, over `(0, -1)`, and the label
`ν` on its higher end, over `(0, 1)`. -/
theorem isCornerArc_cornerTangle {L : Type*} (μ ν : L) :
    (cornerTangle μ ν).IsCornerArc (halfPlaneOrientation.restrictOpens puncturedHalfPlane) μ ν :=
  ⟨incl, id, isOrientedCorner_incl, ⟨contDiff_id, fun h => by simp⟩, cornerTangle_bands μ ν,
    cornerTangle_ends μ ν⟩

/-- The arc around the origin is not a trivial arc: it is not the union of a tangle without
bands with a trivial arc at the boundary. -/
theorem not_isTrivialArcUnion_cornerTangle {L : Type*} (μ ν μ' ν' : L)
    {T₀ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) L} (h0 : T₀.1.1 = ∅) :
    ¬StatedTangle.IsTrivialArcUnion (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
      μ' ν' T₀ (cornerTangle μ ν) :=
  not_isTrivialArcUnion_of_isCornerArc _ (isCornerArc_cornerTangle μ ν) h0

/-- The arc around the origin with the state `-` on its lower end, on the boundary edge that
leaves the puncture, and the state `+` on its higher end, on the boundary edge that arrives at
it, is a bad arc. -/
theorem isBadArc_cornerTangle :
    (cornerTangle (-1 : ℤˣ) 1).IsBadArc (halfPlaneOrientation.restrictOpens puncturedHalfPlane) :=
  (isCornerArc_cornerTangle (-1) 1).isBadArc

/-- The bad arc around the origin of the half-plane without the origin is given by the identity,
an orientation-preserving chart at that puncture: it is run through counterclockwise. -/
theorem isOrientedCorner_incl_and_isBadArc :
    IsOrientedCorner (halfPlaneOrientation.restrictOpens puncturedHalfPlane) incl ∧
      (cornerTangle (-1 : ℤˣ) 1).IsBadArc (halfPlaneOrientation.restrictOpens puncturedHalfPlane) :=
  ⟨isOrientedCorner_incl, isBadArc_cornerTangle⟩

/-- In the monogon without interior punctures the chart at the end at infinity is no corner, as
the arc there cuts off a half-disc, and the empty tangle is not a bad arc. -/
theorem not_isOrientedCorner_monogonEnd_and_not_isBadArc_empty :
    ¬IsOrientedCorner halfPlaneOrientation MonogonEnd.chart ∧
      ¬(StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ℤˣ).IsBadArc
        halfPlaneOrientation :=
  ⟨not_isOrientedCorner_monogonEnd, not_isBadArc_empty _⟩

/-- **The bad arc on its picture.**  The surface is the half-plane without the origin, in which
the half-plane is included by the identity away from the origin.  The point over `(0, -1)` at
height `0` lies on the standard corner arc and on its lower end, and the point over `(0, 1)` at
height `1` lies on it and on its higher end.  The bands of the arc around the origin are the
standard corner arc, its ends are the two standard ends, and with the state `-` on its lower end
and the state `+` on its higher end this arc is a bad arc. -/
theorem isBadArc_cornerTangle_picture :
    (∀ x : EuclideanHalfSpace 2, (x ∈ puncturedHalfPlane ↔ x ≠ 0) ∧
        (x ≠ 0 → (incl x : EuclideanHalfSpace 2) = x)) ∧
      (hp 0 (-1) le_rfl, (0 : ℝ)) ∈ cornerArc ∩ cornerStart ∧
      (hp 0 1 le_rfl, (1 : ℝ)) ∈ cornerArc ∩ cornerEnd ∧
      (cornerTangle (-1 : ℤˣ) 1).1.1 = Prod.map incl id '' cornerArc ∧
      (cornerTangle (-1 : ℤˣ) 1).1.2 = addEnds (fun _ => ∅) (Prod.map incl id '' cornerStart)
        (Prod.map incl id '' cornerEnd) (-1) 1 ∧
      (cornerTangle (-1 : ℤˣ) 1).IsBadArc
        (halfPlaneOrientation.restrictOpens puncturedHalfPlane) :=
  ⟨fun x => ⟨mem_iff x, fun h => coe_incl h⟩, ⟨start_mem_cornerArc, middle_mem_cornerStart⟩,
    ⟨stop_mem_cornerArc, middle_mem_cornerEnd⟩, cornerTangle_bands (-1) 1,
    cornerTangle_ends (-1) 1, isBadArc_cornerTangle⟩

/-- The arc around the origin with one and the same state `ε` on both ends is not a bad arc: it
has no end with the other state. -/
theorem not_isBadArc_cornerTangle_same (ε : ℤˣ) :
    ¬(cornerTangle ε ε).IsBadArc (halfPlaneOrientation.restrictOpens puncturedHalfPlane) := by
  intro h
  obtain ⟨-, ⟨p, hp⟩, ⟨q, hq⟩⟩ := nonempty_of_isBadArc _ h
  rw [cornerTangle_ends] at hp hq
  have h1 : ε = -1 := by
    rcases hp with (hp | ⟨-, hp⟩) | ⟨-, hp⟩
    · exact absurd hp (notMem_empty p)
    · exact hp
    · exact hp
  have h2 : ε = 1 := by
    rcases hq with (hq | ⟨-, hq⟩) | ⟨-, hq⟩
    · exact absurd hq (notMem_empty q)
    · exact hq
    · exact hq
  rw [h1] at h2
  exact absurd h2 (by decide)

/-- The class of the bad arc around the origin lies in the ideal of bad arcs and vanishes in the
reduced stated skein algebra. -/
theorem ofStatedSkein_mk_cornerTangle (R : Type*) [CommRing R] (r : Rˣ) :
    StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (cornerTangle (-1) 1) ∈
      StatedSkein.badArcIdeal (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r ∧
    ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
      (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (cornerTangle (-1) 1)) = 0 :=
  ⟨mk_mem_badArcIdeal _ R r isBadArc_cornerTangle,
    ofStatedSkein_mk_eq_zero _ R r isBadArc_cornerTangle⟩

/-! ### The second boundary puncture of the half-plane without the origin -/

/-- The point at infinity is a second boundary puncture of the half-plane without the origin,
which is a disc without two points of its boundary: the inversion `z ↦ 1 / z` is an
orientation-preserving chart at it.  The ribbon over the image of the arc of parabola is a
corner arc at the point at infinity, with the label `μ` on its lower end, over `(0, 1)`, and the
label `ν` on its higher end, over `(0, -1)`. -/
theorem isCornerArc_farTangle {L : Type*} (μ ν : L) :
    (farTangle μ ν).IsCornerArc (halfPlaneOrientation.restrictOpens puncturedHalfPlane) μ ν :=
  ⟨incl ∘ PuncturedInversion.inv, id, PuncturedInversion.isOrientedCorner_incl_comp_inv,
    ⟨contDiff_id, fun h => by simp⟩, PuncturedInversion.farTangle_bands μ ν,
    PuncturedInversion.farTangle_ends μ ν⟩

/-- The arc around the point at infinity with the state `-` on its lower end, over `(0, 1)` on
the boundary edge that leaves the point at infinity, and the state `+` on its higher end, over
`(0, -1)` on the boundary edge that arrives at it, is a bad arc. -/
theorem isBadArc_farTangle :
    (farTangle (-1 : ℤˣ) 1).IsBadArc (halfPlaneOrientation.restrictOpens puncturedHalfPlane) :=
  (isCornerArc_farTangle (-1) 1).isBadArc

/-- The arc around the origin with the state `+` on its lower and `-` on its higher end is a bad
arc as well, of the point at infinity: the two ends lie over different boundary edges, so an
isotopy may exchange their heights, and it carries the arc to the bad arc around that puncture. -/
theorem isBadArc_cornerTangle_pos_neg :
    (cornerTangle (1 : ℤˣ) (-1)).IsBadArc
      (halfPlaneOrientation.restrictOpens puncturedHalfPlane) :=
  ⟨farTangle (-1) 1, isCornerArc_farTangle (-1) 1, PuncturedInversion.class_farTangle_eq (-1) 1⟩

/-- The arc around the origin with the states `+`, `-` has the class of the bad arc at the point
at infinity: both tangles carry the state `+` over `(0, -1)` and the state `-` over `(0, 1)`,
the heights of two ends over different boundary edges can be exchanged by an isotopy, and the
arc of parabola is isotopic to its image under the inversion.  So this class lies in the ideal
of bad arcs and vanishes in the reduced stated skein algebra.  Both arcs around the origin with
two different states are thus divided out, one for each of the two boundary punctures, as in the
bigon of Costantino and Lê. -/
theorem ofStatedSkein_mk_cornerTangle_pos_neg (R : Type*) [CommRing R] (r : Rˣ) :
    StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (cornerTangle 1 (-1)) =
      StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (farTangle (-1) 1) ∧
    StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (cornerTangle 1 (-1)) ∈
      StatedSkein.badArcIdeal (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r ∧
    ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
      (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (cornerTangle 1 (-1))) = 0 := by
  have e : StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
      (cornerTangle 1 (-1)) =
        StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
          (farTangle (-1) 1) := by
    unfold StatedSkein.mk
    rw [PuncturedInversion.class_farTangle_eq (-1) 1]
  refine ⟨e, ?_, ?_⟩
  · rw [e]
    exact mk_mem_badArcIdeal _ R r isBadArc_farTangle
  · rw [e]
    exact ofStatedSkein_mk_eq_zero _ R r isBadArc_farTangle

/-! ### The reduced stated skein algebra of the half-plane without the origin is not zero

Let `3 = 0` in the ring `R` and let `r` be a unit with `r² = -1`, as in the field with nine
elements `Skein.F9` with its unit `Skein.F9.i`.  The stated skein algebra of the half-plane
without the origin then carries a linear form with the value `1` on the unit and the value
`μ + ν` on the arc around the origin with the states `μ`, `ν`, which vanishes on the ideal of
bad arcs (`Skein.PuncturedHalfPlane.edgeWeight`): a corner arc of this surface joins its two
boundary edges, whatever the chart at the puncture.  A second linear form has the value
`r⁻¹ (μ - ν)` on that arc. -/

section NonZero

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- **The ideal of bad arcs of a surface with boundary punctures is a proper ideal.**  In the
stated skein algebra of the half-plane without the origin, the unit is not in the ideal of bad
arcs, when `3 = 0` and `r² = -1` in a non-trivial ring of coefficients. -/
theorem one_notMem_badArcIdeal_puncturedHalfPlane [Nontrivial R] (h3 : (3 : R) = 0)
    (hr : (r : R) ^ 2 = -1) :
    (1 : StatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r) ∉
      StatedSkein.badArcIdeal (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r := by
  intro h
  have h1 := edgeWeight_eq_zero_of_mem_badArcIdeal h3 hr h
  rw [edgeWeight_one] at h1
  exact one_ne_zero h1

/-- The arc around the origin with one and the same state on both ends is not in the ideal of
bad arcs. -/
theorem mk_cornerTangle_same_notMem_badArcIdeal [Nontrivial R] (h3 : (3 : R) = 0)
    (hr : (r : R) ^ 2 = -1) (ε : ℤˣ) :
    StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (cornerTangle ε ε) ∉
      StatedSkein.badArcIdeal (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r := by
  intro h
  have h1 := edgeWeight_eq_zero_of_mem_badArcIdeal h3 hr h
  rw [edgeWeight_neg_one_mk_cornerTangle] at h1
  have h2 : (1 : R) = 0 := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp only [Units.val_one, Int.cast_one] at h1
      linear_combination h3 - h1
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1
      linear_combination h3 + h1
  exact one_ne_zero h2

/-- The quotient map onto the reduced stated skein algebra of the half-plane without the origin
does not send the class of the empty tangle, the unit, to zero, when `3 = 0` and `r² = -1` in a
non-trivial ring of coefficients. -/
theorem ofStatedSkein_mk_empty_ne_zero_puncturedHalfPlane [Nontrivial R] (h3 : (3 : R) = 0)
    (hr : (r : R) ^ 2 = -1) :
    ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
      (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) ℤˣ)) ≠ 0 := by
  intro h
  rw [ofStatedSkein_eq_zero_iff, ← StatedSkein.one_def] at h
  exact one_notMem_badArcIdeal_puncturedHalfPlane h3 hr h

/-- **The reduced stated skein algebra of a surface with boundary punctures is not zero.**  The
reduced stated skein algebra of the half-plane without the origin is not the zero ring, when
`3 = 0` and `r² = -1` in a non-trivial ring of coefficients. -/
theorem nontrivial_puncturedHalfPlane [Nontrivial R] (h3 : (3 : R) = 0)
    (hr : (r : R) ^ 2 = -1) :
    Nontrivial (ReducedStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
      R r) :=
  nontrivial_of_ne _ _ (ofStatedSkein_mk_empty_ne_zero_puncturedHalfPlane h3 hr)

/-- In the reduced stated skein algebra of the half-plane without the origin, the class of the
arc around the origin with one and the same state on both ends is not zero: of the four stated
arcs around the origin, exactly the two with two different states are divided out. -/
theorem ofStatedSkein_mk_cornerTangle_same_ne_zero [Nontrivial R] (h3 : (3 : R) = 0)
    (hr : (r : R) ^ 2 = -1) (ε : ℤˣ) :
    ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
      (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (cornerTangle ε ε)) ≠ 0 := fun h =>
  mk_cornerTangle_same_notMem_badArcIdeal h3 hr ε ((ofStatedSkein_eq_zero_iff _ R r _).1 h)

/-- The class of the arc around the origin with two different states is not zero in the stated
skein algebra of the half-plane without the origin. -/
theorem mk_cornerTangle_neg_ne_zero [Nontrivial R] (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1)
    (ε : ℤˣ) :
    StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
      (cornerTangle ε (-ε)) ≠ 0 := by
  intro h
  have h1 := congrArg (edgeWeight 1 h3 hr) h
  rw [edgeWeight_one_mk_cornerTangle, map_zero, Units.mul_right_eq_zero] at h1
  have h2 : (1 : R) = 0 := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1
      linear_combination h3 - h1
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_neg] at h1
      linear_combination h3 + h1
  exact one_ne_zero h2

/-- **The bad arcs are not zero before the quotient.**  In the stated skein algebra of the
half-plane without the origin the ideal of bad arcs is not the zero ideal, and the quotient map
onto the reduced stated skein algebra is not injective: it sends the class of the bad arc
around the origin, which is not zero, to zero. -/
theorem not_injective_ofStatedSkein_puncturedHalfPlane [Nontrivial R] (h3 : (3 : R) = 0)
    (hr : (r : R) ^ 2 = -1) :
    StatedSkein.badArcIdeal (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r ≠ ⊥ ∧
      ¬Function.Injective (ReducedStatedSkein.ofStatedSkein
        (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r) := by
  have hne : StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
      (cornerTangle (-1) 1) ≠ 0 := by
    have h := mk_cornerTangle_neg_ne_zero h3 hr (-1)
    rwa [neg_neg] at h
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := (ofStatedSkein_mk_cornerTangle R r).1
    rw [h] at h1
    exact hne ((TwoSidedIdeal.mem_bot _).1 h1)
  · exact hne (h ((ofStatedSkein_mk_cornerTangle R r).2.trans (map_zero _).symm))

/-- The same over the field with nine elements `𝔽₃[i]`, for its unit `i`: there `3 = 0` and
`i² = -1`.  The reduced stated skein algebra of the half-plane without the origin is not zero;
in it the classes of the arcs around the origin with the states `+`, `+` and `-`, `-` are not
zero and the class of the bad arc, with the states `-`, `+`, is zero, although this class is
not zero in the stated skein algebra. -/
theorem reducedStatedSkein_puncturedHalfPlane_F9 :
    (3 : F9) = 0 ∧ ((F9.i : F9ˣ) : F9) ^ 2 = -1 ∧
      Nontrivial (ReducedStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
        F9 F9.i) ∧
      (∀ ε : ℤˣ, ReducedStatedSkein.ofStatedSkein
        (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
        (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
          (cornerTangle ε ε)) ≠ 0) ∧
      ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
        F9 F9.i (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
          (cornerTangle (-1) 1)) = 0 ∧
      StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
        (cornerTangle (-1) 1) ≠ 0 := by
  refine ⟨F9.three_eq_zero, F9.i_sq, nontrivial_puncturedHalfPlane F9.three_eq_zero F9.i_sq,
    ofStatedSkein_mk_cornerTangle_same_ne_zero F9.three_eq_zero F9.i_sq,
    (ofStatedSkein_mk_cornerTangle F9 F9.i).2, ?_⟩
  have h := mk_cornerTangle_neg_ne_zero F9.three_eq_zero F9.i_sq (-1)
  rwa [neg_neg] at h

end NonZero

end Puncture

/-! ### Three boundary edges: which end has which state -/

/-- In the half-plane without two boundary points, a triangle, the arc around the corner `(0, 0)`
with the state `μ` on the edge that leaves the corner and the state `ν` on the edge that arrives
at it is a bad arc exactly when `μ` is `-` and `ν` is `+`: no other corner has these two edges in
this or in the opposite order. -/
theorem isBadArc_originArc_iff (μ ν : ℤˣ) :
    (ThreeEdges.originArc μ ν).IsBadArc
      (halfPlaneOrientation.restrictOpens ThreeEdges.surface) ↔ μ = -1 ∧ ν = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hμν
    exact ThreeEdges.mk_originArc_ne_mk_of_isBadArc (r := F9.i) F9.three_eq_zero F9.i_sq hμν h
      rfl
  · rintro ⟨rfl, rfl⟩
    exact (ThreeEdges.isCornerArc_originArc (-1) 1).isBadArc

/-- In a triangle the arc around a corner with the state `+` on the edge that leaves the corner
and the state `-` on the edge that arrives at it is not a bad arc. -/
theorem not_isBadArc_originArc_pos_neg :
    ¬(ThreeEdges.originArc 1 (-1)).IsBadArc
      (halfPlaneOrientation.restrictOpens ThreeEdges.surface) := fun h =>
  absurd ((isBadArc_originArc_iff 1 (-1)).1 h).1 (by decide)

/-! ### The triangle gives a quantum torus -/

section Triangle

universe u

open TriangleQuantumTorus in
/-- **Theorem 7.11 of Costantino and Lê.**  The reduced stated skein algebra of an ideal triangle
is isomorphic to the quantum torus of the triangle: an arc around a corner with two equal states
`ε` goes to the `ε`-th power of the generator of that corner, with the states `-`, `+` to `0`, and
with the states `+`, `-` to `r⁻¹` times the generator of the next corner times the inverse of the
generator of the third one. -/
theorem exists_algEquiv_triangle (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ e : ReducedStatedSkein Surface.ModelTriangle.orientation.{u} R r ≃ₐ[R]
        TriangleQuantumTorus R (r ^ 2),
      ∀ (i : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) Surface.ModelTriangle.{u})
        (p₁ p₂ : Surface.ModelTriangle.{u} × ℝ),
        p₁.1 ∈ Surface.ModelTriangle.triangulation.{u}.edgeSet (i + 2) →
        p₂.1 ∈ Surface.ModelTriangle.triangulation.{u}.edgeSet (i + 1) →
        (∀ ε : ℤˣ, K.IsVerticalArc p₁ p₂ ε ε →
          e (ReducedStatedSkein.ofStatedSkein _ R r (StatedSkein.mk _ R r K)) =
            ((genUnit (r ^ 2) i ^ (ε : ℤ) : (TriangleQuantumTorus R (r ^ 2))ˣ) :
              TriangleQuantumTorus R (r ^ 2))) ∧
        (K.IsVerticalArc p₁ p₂ (-1) 1 →
          e (ReducedStatedSkein.ofStatedSkein _ R r (StatedSkein.mk _ R r K)) = 0) ∧
        (K.IsVerticalArc p₁ p₂ 1 (-1) →
          e (ReducedStatedSkein.ofStatedSkein _ R r (StatedSkein.mk _ R r K)) =
            ((r⁻¹ : Rˣ) : R) • ((genUnit (r ^ 2) (i + 1) : TriangleQuantumTorus R (r ^ 2)) *
              ((genUnit (r ^ 2) (i + 2))⁻¹ : (TriangleQuantumTorus R (r ^ 2))ˣ))) :=
  ReducedStatedSkein.exists_algEquiv_triangleTorus.{u} R r

/-- In the reduced stated skein algebra of the triangle the unit differs from zero over every
nontrivial ring and for every unit. -/
theorem one_ne_zero_triangle (R : Type*) [CommRing R] [Nontrivial R] (r : Rˣ) :
    (1 : ReducedStatedSkein Surface.ModelTriangle.orientation.{u} R r) ≠ 0 := by
  obtain ⟨e, -⟩ := exists_algEquiv_triangle.{u} R r
  intro h
  have h' : (1 : QuantumTorus R (r ^ 2) triangleTorusForm) = 0 :=
    ((map_one e).symm.trans (congrArg e h)).trans (map_zero e)
  exact QuantumTorus.e_ne_zero (0 : Fin 3 → ℤ) (QuantumTorus.e_zero.trans h')

end Triangle

/-! ### One boundary edge on both sides: the order of heights -/

section OneEdge

/-- The point at infinity is a boundary puncture of the half-plane without an interior point, and
one boundary edge both leaves and reaches it. -/
theorem isOrientedCorner_oneEdge_chart :
    IsOrientedCorner (halfPlaneOrientation.restrictOpens OneEdge.surface) OneEdge.chart :=
  OneEdge.chart_spec

/-- With one boundary edge on both sides of a puncture, the arc around it whose height rises
along it, with `-` at its start and `+` at its end, is a bad arc. -/
theorem isBadArc_oneEdge_risingArc :
    (OneEdge.risingArc (-1 : ℤˣ) 1).IsBadArc
      (halfPlaneOrientation.restrictOpens OneEdge.surface) :=
  StatedTangle.IsCornerArc.isBadArc ⟨OneEdge.chart, id, isOrientedCorner_oneEdge_chart,
    ⟨contDiff_id, fun h => by simp⟩, OneEdge.risingArc_bands _ _, OneEdge.risingArc_ends _ _⟩

/-- A stated tangle of the surface with one boundary edge which has a point of an end with the
state `-` at the height `1` and a point of an end with the state `+` at the height `0` is not a
bad arc. -/
theorem not_isBadArc_oneEdge_of_mem {T : StatedSurfaceTangle (𝓡∂ 2) OneEdge.surface}
    {p q : OneEdge.surface × ℝ} (hp : p ∈ T.1.2 (-1)) (hp' : p.2 = 1) (hq : q ∈ T.1.2 1)
    (hq' : q.2 = 0) (hpb : p.1 ∈ (𝓡∂ 2).boundary OneEdge.surface)
    (hqb : q.1 ∈ (𝓡∂ 2).boundary OneEdge.surface) :
    ¬T.IsBadArc (halfPlaneOrientation.restrictOpens OneEdge.surface) := fun h => by
  have := snd_lt_of_isBadArc _ h p q hp hq (OneEdge.connectedComponentIn_boundary_eq hpb hqb)
  rw [hp', hq'] at this
  norm_num at this

/-- **Reversed heights give no bad arc.**  With one boundary edge on both sides of a puncture,
the arc around it with `-` at its start and `+` at its end, but with the height falling along it,
is not a bad arc. -/
theorem not_isBadArc_oneEdge_fallingArc :
    ¬(OneEdge.fallingArc (-1 : ℤˣ) 1).IsBadArc
      (halfPlaneOrientation.restrictOpens OneEdge.surface) := by
  refine not_isBadArc_oneEdge_of_mem (p := (OneEdge.chart (hp 0 (-1) le_rfl), 1))
    (q := (OneEdge.chart (hp 0 1 le_rfl), 0)) ?_ rfl ?_ rfl
    (boundary_of_isOrientedCorner _ isOrientedCorner_oneEdge_chart).1
    (boundary_of_isOrientedCorner _ isOrientedCorner_oneEdge_chart).2.1
  · rw [OneEdge.fallingArc_ends]
    exact Or.inl (Or.inr ⟨⟨(hp 0 (-1) le_rfl, 1), by norm_num, rfl⟩, rfl⟩)
  · rw [OneEdge.fallingArc_ends]
    exact Or.inr ⟨⟨(hp 0 1 le_rfl, 0), by norm_num, rfl⟩, rfl⟩

/-- With one boundary edge on both sides of a puncture, the rising arc around it with `+` at its
start and `-` at its end is not a bad arc. -/
theorem not_isBadArc_oneEdge_risingArc_pos_neg :
    ¬(OneEdge.risingArc (1 : ℤˣ) (-1)).IsBadArc
      (halfPlaneOrientation.restrictOpens OneEdge.surface) := by
  refine not_isBadArc_oneEdge_of_mem (p := (OneEdge.chart (hp 0 1 le_rfl), 1))
    (q := (OneEdge.chart (hp 0 (-1) le_rfl), 0)) ?_ rfl ?_ rfl
    (boundary_of_isOrientedCorner _ isOrientedCorner_oneEdge_chart).2.1
    (boundary_of_isOrientedCorner _ isOrientedCorner_oneEdge_chart).1
  · rw [OneEdge.risingArc_ends]
    exact Or.inr ⟨⟨(hp 0 1 le_rfl, 1), by norm_num, rfl⟩, rfl⟩
  · rw [OneEdge.risingArc_ends]
    exact Or.inl (Or.inr ⟨⟨(hp 0 (-1) le_rfl, 0), by norm_num, rfl⟩, rfl⟩)

end OneEdge

/-! ### Corner arcs with equal states are units -/

section Units

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

omit [FiniteDimensional ℝ E] in
/-- **No height order between different edges.**  At a puncture between two different boundary
edges the ribbon around it with the state `-` on the leaving and `+` on the arriving edge is a bad
arc also when its height falls along it, so that the end with the state `-` is the higher one. -/
theorem isBadArc_reversed_heights {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedCorner o ψ)
    (hne : connectedComponentIn (I.boundary S) (ψ (halfPlanePt 0 (-1))) ≠
      connectedComponentIn (I.boundary S) (ψ (halfPlanePt 0 1))) :
    (arcTangle hψ.isTangleParam_arch_return (-1 : ℤˣ) 1).IsBadArc o :=
  ⟨_, isCornerArc_arcTangle_arch hψ hψ.isTangleParam_arch (-1) 1,
    (class_arcTangle_verticalBand_eq (by norm_num) (by norm_num) hψ.isTangleParam_arch_return
      hψ.isTangleParam_arch hψ.injOn_arch (connectedComponentIn_arch_ne hne) (-1) 1).symm⟩

/-- **Proposition 7.4 of Costantino and Lê.**  At a boundary puncture between two different
boundary edges the classes of the corner arc with the states `+`, `+` and of the corner arc with
the states `-`, `-` are inverse to each other in the reduced stated skein algebra. -/
theorem ofStatedSkein_mk_mul_mk_corner_eq_one [T2Space S] {ψ : EuclideanHalfSpace 2 → S}
    (hψ : IsOrientedCorner o ψ)
    (hne : connectedComponentIn (I.boundary S) (ψ (halfPlanePt 0 (-1))) ≠
      connectedComponentIn (I.boundary S) (ψ (halfPlanePt 0 1))) (ε : ℤˣ) :
    ReducedStatedSkein.ofStatedSkein o R r
        (StatedSkein.mk o R r (arcTangle hψ.isTangleParam_arch ε ε)) *
      ReducedStatedSkein.ofStatedSkein o R r
        (StatedSkein.mk o R r (arcTangle hψ.isTangleParam_arch (-ε) (-ε))) = 1 := by
  obtain ⟨h1, h2⟩ := StatedSkein.mk_arcTangle_arch_mul_sub_one_mem_badArcIdeal R r hψ hne
    hψ.isTangleParam_arch
  rw [← map_mul, ← map_one (ReducedStatedSkein.ofStatedSkein o R r), ofStatedSkein_eq_iff]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact h1
  · rw [neg_neg]
    exact h2

open PuncturedHalfPlane in
/-- In the bigon, the half-plane without the origin, the arcs with the states `+`, `+` and `-`,
`-` around the origin are inverse to each other in the reduced stated skein algebra. -/
theorem ofStatedSkein_mk_cornerTangle_mul_eq_one (ε : ℤˣ) :
    ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
          (cornerTangle ε ε)) *
      ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
          (cornerTangle (-ε) (-ε))) = 1 := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have hne : connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane)
        (incl (halfPlanePt 0 (-1))) ≠
      connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) (incl (halfPlanePt 0 1)) := by
    rw [← arch_zero_eq_halfPlanePt, ← arch_one_eq_halfPlanePt, ← curve_eq, ← curve_eq]
    exact PuncturedInversion.connectedComponentIn_boundary_ne
  have e : ∀ μ : ℤˣ, arcTangle isOrientedCorner_incl.isTangleParam_arch μ μ = cornerTangle μ μ :=
    fun μ => Subtype.ext (Prod.ext ((arcTangle_arch_bands _ μ μ).trans
      (cornerTangle_bands μ μ).symm) ((arcTangle_arch_ends _ μ μ).trans
        (cornerTangle_ends μ μ).symm))
  rw [← e, ← e]
  exact ofStatedSkein_mk_mul_mk_corner_eq_one _ R r isOrientedCorner_incl hne ε

end Units

/-! ### Compact marked surfaces -/

section Marked

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]

omit [FiniteDimensional ℝ E] in
/-- **The punctures of a compact marked surface are its marked points.**  Let `S` be a compact
surface `M` without a finite set of marked points.  A chart of `S` at a boundary puncture tends
to one of the marked points, one that is in the closure of the boundary. -/
theorem exists_tendsto_marked_of_isOrientedCorner {i : S → M} (hi : Topology.IsEmbedding i)
    (hP : (range i)ᶜ.Finite) {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedCorner o ψ) :
    ∃ p ∈ (range i)ᶜ, p ∈ closure (i '' I.boundary S) ∧
      Filter.Tendsto (fun x => i (ψ x)) (nhdsWithin 0 {0}ᶜ) (nhds p) :=
  hψ.exists_tendsto_marked hi hP

/-- A compact surface whose marked points all stay away from the boundary has no bad arc and its
reduced stated skein algebra is its stated skein algebra: only marked points of the boundary
count. -/
theorem ofStatedSkein_bijective_of_forall_notMem_closure {i : S → M}
    (hi : Topology.IsEmbedding i) (hP : (range i)ᶜ.Finite)
    (h : ∀ p ∈ (range i)ᶜ, p ∉ closure (i '' I.boundary S)) (R : Type*) [CommRing R] (r : Rˣ) :
    StatedSkein.badArcIdeal o R r = ⊥ ∧
      Function.Bijective (ReducedStatedSkein.ofStatedSkein o R r) :=
  ofStatedSkein_bijective_of_forall_not_isOrientedCorner o R r fun ψ hψ => by
    obtain ⟨p, hp, hpc, -⟩ := hψ.exists_tendsto_marked hi hP
    exact h p hp hpc

end Marked

open PuncturedHalfPlane in
/-- **The examples are surfaces of the sources.**  The half-plane without the origin and the
half-plane without an interior point are compact surfaces without finitely many points, with a
puncture on every boundary circle: a disc with two marked boundary points, and an annulus one of
whose circles has one marked point and the other is shrunk to a puncture. -/
theorem isPuncturedBordered_examples :
    Surface.IsPuncturedBordered (halfPlaneOrientation.restrictOpens puncturedHalfPlane) ∧
      Surface.IsPuncturedBordered (halfPlaneOrientation.restrictOpens OneEdge.surface) :=
  ⟨(Surface.PuncturedBorderedSanity.isPuncturedBordered_halfPlane
      halfPlaneOrientation).restrictOpens (finite_singleton 0) _ rfl,
    (Surface.PuncturedBorderedSanity.isPuncturedBordered_halfPlane
      halfPlaneOrientation).restrictOpens (finite_singleton (pt (1 / 4) 0 (by norm_num))) _ rfl⟩

/-! ### Values -/

open PuncturedHalfPlane in
/-- The reduced stated skein algebra of the half-plane without the origin, a surface with two
boundary punctures, over the field with nine elements `𝔽₃[i]` at `r = i`, is not the zero
algebra. -/
theorem nontrivial_puncturedHalfPlane_F9 :
    Nontrivial (ReducedStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
      F9 F9.i) :=
  nontrivial_puncturedHalfPlane F9.three_eq_zero F9.i_sq

open PuncturedHalfPlane in
/-- In the reduced stated skein algebra of the half-plane without the origin the classes of both
arcs around the origin with two different states are zero: the arc with the states `-`, `+` is a
bad arc at the origin, and the arc with the states `+`, `-` is isotopic to a bad arc at the point
at infinity. -/
theorem ofStatedSkein_mk_cornerTangle_neg (R : Type*) [CommRing R] (r : Rˣ) (ε : ℤˣ) :
    ReducedStatedSkein.ofStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
      (StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (cornerTangle ε (-ε))) = 0 := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact (ofStatedSkein_mk_cornerTangle_pos_neg R r).2.2
  · rw [neg_neg]
    exact (ofStatedSkein_mk_cornerTangle R r).2

end Skein.ReducedStatedSanity
