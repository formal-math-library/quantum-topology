import Canon.Published2.EmbeddedPolygon
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.Links2.EmbeddedPolygon.GreatCircles
import Canon.Models.FloerAnalysis.SquareDomain

/-!
# Tests for embedded polygons

The regions of two great circles on the sphere are embedded bigons; the complement of one of them is
a disc with two concave corners, so no embedded polygon.  The empty polygons of the library are the
embedded polygons with the further conditions on the two generators.
-/

namespace Published2.EmbeddedPolygon.Sanity

open Set Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.GreatCircles
open HeegaardFloer.SphereMaslov Canon.Models.RiemannSphereOnePoint

section General

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {a b : Fin d → Set S} {f : S → ℤ} {n : ℕ}

/-- A domain with coefficients zero and one has a convex corner at a crossing exactly when one of
the four quarters there has coefficient one, in any crossing chart. -/
theorem isConvexCorner_iff {p : S} {c : OpenPartialHomeomorph (univ : Set S) ℂ}
    (hc : IsCrossingChart univ (curveUnion a) (curveUnion b) p c)
    (hf : ∀ R ∈ regions a b, ∀ q ∈ R, ∀ q' ∈ R, f q = f q')
    (h01 : ∀ q ∈ offCurves a b, f q = 0 ∨ f q = 1) :
    IsConvexCorner a b f p ↔ ∃! j, f (quadrantPoint c j) = 1 := by
  rw [IsConvexCorner, and_iff_right ⟨c, hc⟩, pointMeasureAt_eq hc hf]
  have key : ∀ g : Fin 4 → ℤ, (∀ j, g j = 0 ∨ g j = 1) →
      ((∑ j, (g j : ℚ)) / 4 = 1 / 4 ↔ ∃! j, g j = 1) := by
    intro g h
    rw [Fin.sum_univ_four]
    rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1 <;> rcases h 2 with h2 | h2 <;>
      rcases h 3 with h3 | h3 <;>
      simp [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ, h0, h1, h2, h3] <;> norm_num
  exact key _ fun j => h01 _ (quadrantPoint_mem_offCurves hc j)

/-- The zero domain is no embedded polygon. -/
theorem not_isEmbeddedPolygon_zero : ¬ IsEmbeddedPolygon a b n 0 := by
  rintro ⟨-, -, ⟨h⟩, -⟩
  simpa using (h.symm ⟨0, by simp⟩).2

end General

/-- A polygon domain from `x` to `y` is an embedded polygon that is the domain of a class of Whitney
disks from `x` to `y` and has no point of `x` or `y` in its interior. -/
theorem isPolygonDomain_iff {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d n : ℕ} {a b : Fin d → Set S} (ha : ∀ i, IsClosed (a i))
    (hb : ∀ i, IsClosed (b i)) {x y : SymmetricProductSpace S d} {f : S → ℤ} :
    IsPolygonDomain a b n x y f ↔ IsEmbeddedPolygon a b n f ∧
      (∃ φ : WhitneyClass (torus a) (torus b) x y, IsDomain a b φ f) ∧
      ∀ p, p ∈ SymmetricProductSpace.points x ∨ p ∈ SymmetricProductSpace.points y →
        p ∉ interior (closure {q ∈ offCurves a b | f q = 1}) := by
  constructor
  · rintro ⟨⟨φ, hφ⟩, h1, h2, h3, h4, h5⟩
    refine ⟨⟨fun R hR p hp q hq => ?_, h1, h2, h3, h4⟩, ⟨φ, hφ⟩, h5⟩
    rw [hφ.eqOn_region ha hb hR hp, hφ.eqOn_region ha hb hR hq]
  · rintro ⟨⟨-, h1, h2, h3, h4⟩, hφ, h5⟩
    exact ⟨hφ, h1, h2, h3, h4, h5⟩

/-- The upper half of the unit disc is an embedded bigon of the real circle and the unit circle. -/
theorem isEmbeddedPolygon_bigon : IsEmbeddedPolygon realCircle unitCircle 1 bigonWeight := by
  refine ⟨indicator_constant 0, fun p _ => ?_, ?_, ?_, fun p hp => ?_⟩
  · by_cases h : p ∈ sphereRegion 0 <;> simp [bigonWeight, indicator, h]
  · rw [support_bigonWeight]
    exact nonempty_closure_sphereRegion_homeomorph 0
  · have h : {p | IsConvexCorner realCircle unitCircle bigonWeight p} =
        {((1 : ℂ) : OnePoint ℂ), ((-1 : ℂ) : OnePoint ℂ)} := by
      ext p
      refine ⟨fun h => ?_, fun h => ⟨isCrossing_greatCircles_iff.2 ?_, ?_⟩⟩
      · obtain ⟨s, rfl | rfl, rfl⟩ := isCrossing_greatCircles_iff.1 h.1
        exacts [.inl rfl, .inr rfl]
      · exact h.elim (fun h => ⟨1, .inl rfl, h⟩) fun h => ⟨-1, .inr rfl, h⟩
      · rcases h with rfl | rfl
        exacts [pointMeasureAt_indicator 0 (.inl rfl), pointMeasureAt_indicator 0 (.inr rfl)]
    rw [h, Set.encard_pair fun h => by norm_num [OnePoint.coe_injective.eq_iff] at h]
    rfl
  · obtain ⟨s, hs, rfl⟩ := isCrossing_greatCircles_iff.1 hp
    rw [bigonWeight, pointMeasureAt_indicator 0 hs]
    norm_num

/-- The complement of the bigon is a disc with two concave corners and so no embedded polygon. -/
theorem not_isEmbeddedPolygon_complement (n : ℕ) :
    ¬ IsEmbeddedPolygon realCircle unitCircle n complementWeight := by
  rintro ⟨-, -, -, -, h⟩
  exact h _ (isCrossing_greatCircles_iff.2 ⟨1, .inl rfl, rfl⟩) (pointMeasureAt_complement (.inl rfl))

section Square

open PlaneSquare HeegaardFloer.SquareModel

/-- The unit square is an embedded square of two horizontal and two vertical lines. -/
theorem isEmbeddedPolygon_square : IsEmbeddedPolygon hLines vLines 2 squareWeight := by
  have hcl : ∀ k, IsClosed (hLines k) ∧ IsClosed (vLines k) := fun k => by
    fin_cases k <;> exact ⟨isClosed_eq Complex.continuous_im continuous_const,
      isClosed_eq Complex.continuous_re continuous_const⟩
  have hcon : ∀ R ∈ regions hLines vLines, ∀ q ∈ R, ∀ q' ∈ R, squareWeight q = squareWeight q' :=
    fun R hR q hq q' hq' => by
      rw [isDomain_squareClass.eqOn_region (fun k => (hcl k).1) (fun k => (hcl k).2) hR hq,
        isDomain_squareClass.eqOn_region (fun k => (hcl k).1) (fun k => (hcl k).2) hR hq']
  have hm : ∀ s, IsCorner s → pointMeasureAt hLines vLines squareWeight s = 1 / 4 := fun s hs => by
    rw [pointMeasureAt_eq (isCrossingChart_cornerChart hs) hcon]
    have e : ∀ g : ZMod 4 → ℚ, ∑ j, g j = g 0 + g 1 + g 2 + g 3 := fun g => Fin.sum_univ_four g
    simp only [e, quadrantPoint, cornerChart_symm]
    obtain ⟨h | h, h' | h'⟩ := hs <;>
      norm_num [squareWeight, openSquare, Set.indicator, h, h', pow_succ,
        show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
        show (3 : ZMod 4).val = 3 from rfl]
  refine ⟨hcon, fun p _ => ?_, ?_, ?_, fun p hp => ?_⟩
  · by_cases h : p ∈ openSquare <;> simp [squareWeight, h]
  · have h : {q ∈ offCurves hLines vLines | squareWeight q = 1} = openSquare := by
      ext q
      by_cases hq : q ∈ openSquare
      · simp [squareWeight, hq, openSquare_props.2.2 hq]
      · simp [squareWeight, hq]
    rw [h]
    exact nonempty_closure_homeomorph
  · have h : {p | IsConvexCorner hLines vLines squareWeight p} =
        ↑({0, 1, Complex.I, 1 + Complex.I} : Finset ℂ) := by
      ext p
      have h : IsCorner p ↔ p ∈ ({0, 1, Complex.I, 1 + Complex.I} : Finset ℂ) := by
        simp [IsCorner, Complex.ext_iff]
        tauto
      exact ⟨fun hp => h.1 (isCrossing_iff.1 hp.1),
        fun hp => ⟨isCrossing_iff.2 (h.2 hp), hm p (h.2 hp)⟩⟩
    rw [h, Set.encard_coe_eq_coe_finsetCard]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton] <;> simp [Complex.ext_iff]
  · rw [hm p (isCrossing_iff.1 hp)]
    norm_num

end Square

end Published2.EmbeddedPolygon.Sanity
