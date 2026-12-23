import Canon.Lemmas.Skein.RoundArcLink
import Canon.Published3.Skein.SimpleArcLink
import Canon.Skein.MulticurveLink.Sanity

/-!
# Tests for `Published3.IsSimpleArc`

* Examples: each middle segment of the square with the midpoints of its sides marked, and in the
  plane an arc from a marked point around another one and back.
* Not simple arcs: the empty link, a loop around a marked point, two arcs, an arc which cuts out a
  disc, an arc with a crossing, and an arc with one of its two ends above the other.
* Properties: a simple multicurve is a simple arc as a link exactly when it consists of one arc;
  a simple arc has no crossing, and all its strands at a marked point are simultaneous.
-/

namespace Published3.SimpleArcLinkSanity

open Set Skein Skein.HomotopicMulticurves Skein.MulticurveLinkSanity
open scoped Manifold ContDiff

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- Property. The link of a simple multicurve is a simple arc exactly when the multicurve consists
of one arc. -/
theorem isSimpleArc_ofSimple_iff (X : Multiset (MarkedCurve I S M)) (hX : IsSimpleMulticurve X) :
    IsSimpleArc (MulticurveLink.ofSimple X hX) ↔
      ∃ x : MarkedCurve I S M, x.loop = false ∧ X = {x} := by
  constructor
  · rintro ⟨x, hx, hl, h⟩
    exact ⟨x, hl, congrArg MulticurveLink.curves h⟩
  · rintro ⟨x, hl, rfl⟩
    exact ⟨x, hX, hl, rfl⟩

open Classical in
/-- Property. A simple arc has no crossing: at most one strand passes through a point which is not
marked. -/
theorem subsingleton_strands {X : MulticurveLink I M} (h : IsSimpleArc X) {p : S} (hp : p ∉ M) :
    (multicurveStrands X.curves p).Subsingleton := by
  obtain ⟨x, hx, -, rfl⟩ := h
  exact hx.2.1 p hp

/-- Property. The ends of a simple arc at a marked point are simultaneous. -/
theorem allSimultaneous {X : MulticurveLink I M} (h : IsSimpleArc X) (p : S) :
    AllSimultaneous X p := by
  obtain ⟨x, hx, -, rfl⟩ := h
  exact fun a ha b hb => ⟨p, ha, hb⟩

end General

section Square

open SquareArcModel

attribute [local instance] fact_finrank_square

/-- Example. In the square, with the midpoints of its sides as marked points, the middle segments
are simple arcs. -/
theorem isSimpleArc_middleArc (hor : Bool) :
    IsSimpleArc (MulticurveLink.ofSimple {middleArc hor}
      (SimpleMulticurveClassSanity.isSimpleMulticurve_singleton_of_injOn rfl
        (injOn_middleArc hor))) :=
  ⟨_, _, rfl, rfl⟩

open Classical in
/-- Non-example. In the same square the two middle segments together, the horizontal one on top,
are no simple arc. -/
theorem exists_square_link_not_isSimpleArc : ∃ X : MulticurveLink sqModel sides,
    middleArc true ∈ X.curves ∧ middleArc false ∈ X.curves ∧ ¬IsSimpleArc X := by
  obtain ⟨-, -, -, X, a, b, ha, hb, ha', hb', hab, hba⟩ := exists_square_link
  refine ⟨X, ha' ▸ Multiset.coe_mem, hb' ▸ Multiset.coe_mem, fun h => hba ?_⟩
  exact allSimultaneous h _ _ hb _ ha

end Square

section Plane

attribute [local instance] Complex.finrank_real_complex_fact

/-- Example. In the plane with the marked points `0` and `1`, the arc which runs from `0` around `1`
back to `0` is a simple arc. -/
theorem exists_isSimpleArc_around : ∃ (X : MulticurveLink 𝓘(ℝ, ℂ) ({0, 1} : Set ℂ))
    (c : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0, 1}), X.curves = {c} ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        c.toFun t = 1 - Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)) ∧
      IsSimpleArc X := by
  obtain ⟨c, hl, hc, hs⟩ :=
    SimpleMulticurveClassSanity.exists_isSimpleMulticurve_arc_around_marked_point
  exact ⟨MulticurveLink.ofSimple {c} hs, c, rfl, hc, c, hs, hl, rfl⟩

open Classical in
/-- Non-example. The same arc with one of its two ends at `0` above the other is a link, but no
simple arc. -/
theorem exists_ordered_not_isSimpleArc : ∃ (X : MulticurveLink 𝓘(ℝ, ℂ) ({0, 1} : Set ℂ))
    (c : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0, 1}), X.curves = {c} ∧ c.loop = false ∧
      IsSimpleMulticurve {c} ∧ ¬IsSimpleArc X := by
  obtain ⟨c, hl, hc, hs⟩ :=
    SimpleMulticurveClassSanity.exists_isSimpleMulticurve_arc_around_marked_point
  refine ⟨rankLink {c} hs.1 (fun a => if a.2 = 0 then 1 else 0)
    fun p hp a ha b hb _ => hs.2.1 p hp ha hb, c, rfl, hl, hs, fun h => ?_⟩
  obtain ⟨x, hx⟩ := PlaneMarkedCurve.exists_coe_eq
    (Multiset.mem_singleton_self c)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ MarkedCurve.params x.1.loop := fun t ht => by
    rw [hx, hl]; exact ht
  have e0 : c.toFun 0 = 0 := by rw [hc 0 h0]; simp
  have e1 : c.toFun 1 = 0 := by
    rw [hc 1 h1]
    norm_num [Complex.exp_two_pi_mul_I]
  have hle := (allSimultaneous h (0 : ℂ) (x, 1) ⟨hm 1 h1, by rw [hx]; exact e1⟩ (x, 0)
    ⟨hm 0 h0, by rw [hx]; exact e0⟩).2
  norm_num at hle

/-- Non-example. In the plane with the marked point `0`, a simple loop around `0` is no simple
arc. -/
theorem not_isSimpleArc_loop (c : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0}) (hc : IsSimpleMulticurve {c})
    (hl : c.loop = true) : ¬IsSimpleArc (MulticurveLink.ofSimple {c} hc) := by
  rw [isSimpleArc_ofSimple_iff]
  rintro ⟨x, hx, h⟩
  rw [Multiset.singleton_inj.1 h, hx] at hl
  exact Bool.false_ne_true hl

/-- Non-example. The empty link is no simple arc. -/
theorem not_isSimpleArc_zero (h : IsSimpleMulticurve (0 : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ {0}))) :
    ¬IsSimpleArc (MulticurveLink.ofSimple 0 h) := by
  rw [isSimpleArc_ofSimple_iff]
  rintro ⟨x, -, h⟩
  exact absurd h.symm (Multiset.singleton_ne_zero x)

/-- Non-example. An arc along a circle which cuts out a disc without a marked point inside is a
link, but no simple arc. -/
theorem not_isSimpleArc_roundLink : ¬IsSimpleArc CrossedRoundArc.roundLink := by
  rintro ⟨x, hx, -, h⟩
  have he : ({CrossedRoundArc.round} : Multiset _) = {x} := congrArg MulticurveLink.curves h
  have := (hx.2.2 x (Multiset.mem_singleton_self x)).2
  rw [← Multiset.singleton_inj.1 he] at this
  exact this CrossedRoundArc.isContractibleArc_round

end Plane

end Published3.SimpleArcLinkSanity
