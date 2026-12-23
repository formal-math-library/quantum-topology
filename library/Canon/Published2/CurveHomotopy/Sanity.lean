/-
Tests for homotopic simple closed curves.
-/
import Canon.Lemmas.Links2.Surface.StraightCurves
import Canon.Lemmas.Surface.Curve
import Canon.Published2.CurveHomotopy
import Canon.Surface.Intersection

/-!
# Tests for `Published2.CurveHomotopy.IsHomotopic`

* Homotopy is an equivalence relation on simple closed curves.
* Links: curves homotopic to a contractible curve are the contractible ones; isotopic curves are
  homotopic.
* Examples: parallel circles of a product with a circle; two curves in a contractible space.
* Non-examples: the meridian and the longitude of the torus; an essential curve and one that bounds
  a disc.
-/

namespace Published2.CurveHomotopySanity

open CurveHomotopy Set Surface Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {C D D' : Set X}

/-- Two parametrisations of one curve differ by a homeomorphism of the circle. -/
theorem exists_homeomorph {γ δ : Circle → X} (hγ : IsEmbedding γ) (hδ : IsEmbedding δ)
    (h : range γ = range δ) : ∃ e : Circle ≃ₜ Circle, ∀ z, γ (e z) = δ z :=
  CurveHomotopy.exists_homeomorph hγ hδ h

/-- Property. Every parametrisation of the first curve is homotopic to one of the second. -/
theorem exists_homotopic (h : IsHomotopic C D) {γ : C(Circle, X)} (hγ : IsEmbedding γ)
    (hC : range γ = C) : ∃ δ : C(Circle, X), IsEmbedding δ ∧ range δ = D ∧ γ.Homotopic δ :=
  h.exists_homotopic hγ hC

/-- Property. The relation is reflexive on simple closed curves, and on no other sets. -/
theorem isHomotopic_self_iff : IsHomotopic C C ↔ IsSimpleClosedCurve C := by
  constructor
  · rintro ⟨γ, -, hγ, -, hC, -⟩
    exact ⟨γ, hγ, hC⟩
  · rintro ⟨γ, hγ, hC⟩
    exact ⟨⟨γ, hγ.continuous⟩, ⟨γ, hγ.continuous⟩, hγ, hγ, hC, hC, .refl _⟩

/-- Property. The relation is symmetric. -/
theorem isHomotopic_comm : IsHomotopic C D ↔ IsHomotopic D C :=
  ⟨.symm, .symm⟩

/-- Property. The relation is transitive. -/
theorem isHomotopic_trans (h : IsHomotopic C D) (h' : IsHomotopic D D') : IsHomotopic C D' :=
  h.trans h'

/-- Link. A curve that is homotopic to a contractible one is contractible. -/
theorem isContractibleCurve (h : IsHomotopic C D) (hC : IsContractibleCurve C) :
    IsContractibleCurve D := by
  obtain ⟨γ, hγ, hC, hn⟩ := hC
  obtain ⟨δ, hδ, hD, hh⟩ := exists_homotopic h hγ hC
  exact ⟨δ, hδ, hD, hn.imp fun _ h' => hh.symm.trans h'⟩

/-- Link. Any two contractible curves of a path-connected space are homotopic. -/
theorem isHomotopic_of_isContractibleCurve [PathConnectedSpace X] (hC : IsContractibleCurve C)
    (hD : IsContractibleCurve D) : IsHomotopic C D := by
  obtain ⟨γ, hγ, hC, x, hx⟩ := hC
  obtain ⟨δ, hδ, hD, y, hy⟩ := hD
  exact ⟨γ, δ, hγ, hδ, hC, hD, hx.trans
    ((ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined x y)).trans hy.symm)⟩

/-- Link. Curves that are isotopic are homotopic. -/
theorem isHomotopic_of_isotopic (hC : IsSimpleClosedCurve C)
    (h : IsotopicWithCompactSupport C D) : IsHomotopic C D := by
  obtain ⟨γ, hγ, rfl⟩ := hC
  obtain ⟨k, hk, h0, -, rfl⟩ := h
  refine ⟨⟨γ, hγ.continuous⟩, ⟨k 1 ∘ γ, (k 1).continuous.comp hγ.continuous⟩, hγ,
    (k 1).isEmbedding.comp hγ, rfl, range_comp (k 1) γ, ⟨⟨⟨fun p => k p.1 (γ p.2), ?_⟩, ?_, ?_⟩⟩⟩
  · exact hk.comp (continuous_fst.prodMk (hγ.continuous.comp continuous_snd))
  · exact fun z => by simp [h0]
  · exact fun z => rfl

/-- Example. Parallel circles of a product with a circle are homotopic. -/
theorem isHomotopic_parallel [PathConnectedSpace Y] (y y' : Y) :
    IsHomotopic {p : Circle × Y | p.2 = y} {p : Circle × Y | p.2 = y'} := by
  have h : ∀ y : Y, range (fun z : Circle => (z, y)) = {p : Circle × Y | p.2 = y} := fun y => by
    ext ⟨z, w⟩
    simp [eq_comm]
  refine ⟨⟨fun z => (z, y), by fun_prop⟩, ⟨fun z => (z, y'), by fun_prop⟩,
    isEmbedding_prodMkLeft y, isEmbedding_prodMkLeft y', h y, h y', ?_⟩
  exact .prodMk (.refl (.id Circle))
    (ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined y y'))

/-- Example. Any two simple closed curves of the plane are homotopic. -/
theorem isHomotopic_plane {C D : Set ℂ} (hC : IsSimpleClosedCurve C) (hD : IsSimpleClosedCurve D) :
    IsHomotopic C D :=
  isHomotopic_of_isContractibleCurve hC.isContractibleCurve hD.isContractibleCurve

/-- Non-example. The meridian and the longitude of the torus are not homotopic. -/
theorem not_isHomotopic_torus :
    ¬ IsHomotopic {p : Circle × Circle | p.2 = 1} {p : Circle × Circle | p.1 = 1} := by
  intro h
  obtain ⟨γ, -, hγ, hh⟩ := exists_homotopic (isHomotopic_comm.1 h)
    (γ := ⟨fun w => (1, w), by fun_prop⟩) (isEmbedding_prodMkRight 1)
    (by ext ⟨z, w⟩; simp [eq_comm])
  have h1 : ContinuousMap.snd.comp γ = .const Circle 1 :=
    ContinuousMap.ext fun z => hγ.subset (mem_range_self z)
  exact Circle.not_nullhomotopic_of_comp_eq_id (.id Circle) (.id Circle) (fun _ => rfl)
    ⟨1, h1 ▸ (ContinuousMap.Homotopic.refl ContinuousMap.snd).comp hh⟩

/-- Non-example. The meridian of the torus is not homotopic to a small circle. -/
theorem not_isHomotopic_small_circle :
    ¬ IsHomotopic ((fun z : ℂ => (Circle.exp z.re, Circle.exp z.im)) '' Metric.sphere (0 : ℂ) 1)
      {p : Circle × Circle | p.2 = 1} := fun h =>
  not_isContractibleCurve_torus_meridian
    (isContractibleCurve h isContractibleCurve_torus_small_circle)

end Published2.CurveHomotopySanity
