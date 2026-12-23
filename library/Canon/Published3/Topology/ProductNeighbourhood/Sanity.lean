import Canon.Published3.Topology.MoebiusBand.Sanity
import Canon.Published3.Topology.ProductNeighbourhood
import Canon.Topology.ThreeManifold.TwoSided
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.LocalAtTarget

/-!
# Tests of product neighbourhoods

* Examples: the annulus around the unit circle of the plane, and the solid cylinder around its
  middle disc.
* Non-examples: the core circle of a Möbius band has no product neighbourhood; a line through a
  point of the plane is none; a line is none of a point other than its origin; the solid cylinder is
  none if its side does not count as boundary.
* The submanifold is embedded, and it meets the boundary in its own boundary.
* On the boundary one has a product neighbourhood of the boundary, for a disc an annulus.
* The neighbourhood without the submanifold falls into two open sides.
* Without boundaries the product neighbourhoods are the bicollars of the library.
-/

namespace Published3

open Set Topology Metric

section Examples

/-- Example. The points of the plane other than the origin are a product neighbourhood of the unit
circle: the point `(u, t)` of the annulus `S¹ × ℝ` lies on the ray through `u`, at distance `e ^ t`
from the origin. -/
theorem isProductNeighbourhood_unitCircle :
    IsProductNeighbourhood ∅ (∅ : Set ℂ) (fun u : Circle => (u : ℂ))
      fun q => (Real.exp q.2 : ℂ) * q.1 where
  isOpenEmbedding := by
    have hn : ∀ q : Circle × ℝ, ‖(Real.exp q.2 : ℂ) * q.1‖ = Real.exp q.2 := fun q => by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg (Real.exp_pos _).le]
    let g : {z : ℂ // z ≠ 0} → Circle × ℝ := fun z =>
      (⟨(z : ℂ) / ‖(z : ℂ)‖, by simp [Submonoid.unitSphere, z.2]⟩, Real.log ‖(z : ℂ)‖)
    let e : Circle × ℝ ≃ₜ {z : ℂ // z ≠ 0} :=
      { toFun := fun q => ⟨(Real.exp q.2 : ℂ) * q.1, fun h => (Real.exp_pos q.2).ne'
          ((hn q).symm.trans (by rw [h, norm_zero]))⟩
        invFun := g
        left_inv := fun q => by
          refine Prod.ext (Subtype.ext ?_) ?_
          · change (Real.exp q.2 : ℂ) * q.1 / (‖(Real.exp q.2 : ℂ) * q.1‖ : ℂ) = q.1
            rw [hn, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')]
          · change Real.log ‖(Real.exp q.2 : ℂ) * q.1‖ = q.2
            rw [hn, Real.log_exp]
        right_inv := fun z => by
          refine Subtype.ext ?_
          change (Real.exp (Real.log ‖(z : ℂ)‖) : ℂ) * ((z : ℂ) / ‖(z : ℂ)‖) = z
          rw [Real.exp_log (norm_pos_iff.2 z.2),
            mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.2))]
        continuous_toFun := by fun_prop
        continuous_invFun := by
          refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
          · exact continuous_subtype_val.div (by fun_prop) fun z =>
              Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.2)
          · exact continuous_subtype_val.norm.log fun z => norm_ne_zero_iff.2 z.2 }
    exact (isOpen_ne (x := (0 : ℂ))).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  apply_zero u := by simp
  preimage_eq := by simp

/-- Example. The solid cylinder over the closed unit disc is a product neighbourhood of its middle
disc: it meets the side of the cylinder in the annulus over the boundary circle. -/
theorem isProductNeighbourhood_cylinder :
    IsProductNeighbourhood {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}
      {p : closedBall (0 : ℂ) 1 × ℝ | ‖(p.1 : ℂ)‖ = 1} (fun z => (z, 0)) id where
  isOpenEmbedding := .id
  apply_zero _ := rfl
  preimage_eq := by ext; simp

/-- Non-example. If no point of the solid cylinder counts as a point of the boundary, it is not a
product neighbourhood of the middle disc. -/
theorem not_isProductNeighbourhood_cylinder :
    ¬ IsProductNeighbourhood {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} ∅ (fun z => (z, (0 : ℝ)))
      id := fun h => by
  have h1 : ((⟨1, by simp⟩, 0) : closedBall (0 : ℂ) 1 × ℝ) ∈
      {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} ×ˢ (univ : Set ℝ) := ⟨by simp, trivial⟩
  rw [← h.preimage_eq] at h1
  exact h1

/-- Non-example. A line through a point of the plane is not a product neighbourhood of the point:
the neighbourhood has to be open. -/
theorem not_isProductNeighbourhood_point :
    ¬ IsProductNeighbourhood ∅ (∅ : Set (ℝ × ℝ)) (fun _ : Unit => (0, 0)) fun q => (q.2, 0) :=
  fun h => by
  have h1 := isOpenMap_snd _ h.isOpenEmbedding.isOpen_range
  rw [show Prod.snd '' range (fun q : Unit × ℝ => (q.2, (0 : ℝ))) = {0} by ext; simp [eq_comm]]
    at h1
  exact (inferInstance : (𝓝[≠] (0 : ℝ)).NeBot).ne ((isOpen_singleton_iff_punctured_nhds _).1 h1)

/-- Non-example. The submanifold has to be the level zero: a line with its usual coordinate is a
product neighbourhood of its origin, but not of its point one. -/
theorem not_isProductNeighbourhood_one :
    ¬ IsProductNeighbourhood ∅ (∅ : Set ℝ) (fun _ : Unit => 1) Prod.snd := fun h =>
  zero_ne_one (h.apply_zero ())

/-- The points of the Möbius band near its core, without the core, make up a connected set. -/
private theorem isPreconnected_punctured (ε : ℝ) :
    IsPreconnected {p : moebiusBand | (p : ℂ × Circle).1 ≠ 0 ∧ ‖(p : ℂ × Circle).1‖ < ε} := by
  let g : ℝ × Circle → moebiusBand := fun q => ⟨((q.1 : ℂ) * q.2, q.2 ^ 2), q, rfl⟩
  have hg : Continuous g := by fun_prop
  have hn : ∀ (r : ℝ) (u : Circle), ‖(r : ℂ) * u‖ = |r| := fun r u => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h : {p : moebiusBand | (p : ℂ × Circle).1 ≠ 0 ∧ ‖(p : ℂ × Circle).1‖ < ε} =
      g '' (Ioo 0 ε ×ˢ univ) := by
    ext p
    obtain ⟨_, ⟨r, u⟩, rfl⟩ := p
    simp only [mem_ofPred_eq, ne_eq, hn, ← norm_eq_zero (a := (r : ℂ) * u), abs_eq_zero]
    constructor
    · rintro ⟨h0, h1⟩
      rcases lt_or_gt_of_ne h0 with h | h
      · exact ⟨(-r, -u), ⟨⟨neg_pos.2 h, abs_of_neg h ▸ h1⟩, trivial⟩, Subtype.ext (by simp [g])⟩
      · exact ⟨(r, u), ⟨⟨h, abs_of_pos h ▸ h1⟩, trivial⟩, rfl⟩
    · rintro ⟨⟨s, v⟩, ⟨⟨h0, h1⟩, -⟩, h2⟩
      have h3 : |s| = |r| := by
        rw [← hn s v, ← hn r u]
        exact congrArg (fun p : moebiusBand => ‖(p : ℂ × Circle).1‖) h2
      rw [← h3, abs_of_pos h0]
      exact ⟨fun h => h0.ne' (abs_eq_zero.1 (by rw [h3, h, abs_zero])), h1⟩
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ hg.continuousOn

/-- Non-example. **The core circle of a Möbius band has no product neighbourhood**: it has only one
side. -/
theorem not_isProductNeighbourhood_moebiusBand (c : Circle × ℝ → moebiusBand) :
    ¬ IsProductNeighbourhood ∅ ∅ (fun w : Circle => ⟨(0, w), zero_mem_moebiusBand w⟩) c := by
  intro h
  have hc := h.isOpenEmbedding
  -- the part of the band within a small distance of the core lies in the neighbourhood
  obtain ⟨ε, hε, hsub⟩ : ∃ ε > 0, {p : moebiusBand | ‖(p : ℂ × Circle).1‖ < ε} ⊆ range c := by
    let g : ℝ × Circle → moebiusBand := fun q => ⟨((q.1 : ℂ) * q.2, q.2 ^ 2), q, rfl⟩
    have hg : Continuous g := by fun_prop
    obtain ⟨U, V, hU, -, h0, hV, hUV⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
      (isCompact_univ (X := Circle)) (hc.isOpen_range.preimage hg) (by
        rintro ⟨r, u⟩ ⟨hr, -⟩
        obtain rfl : r = 0 := hr
        refine ⟨(u ^ 2, 0), (h.apply_zero _).trans (Subtype.ext ?_)⟩
        simp [g])
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU 0 (h0 rfl)
    refine ⟨ε, hε, ?_⟩
    rintro ⟨_, ⟨r, u⟩, rfl⟩ hr
    refine hUV (a := (r, u)) ⟨hb ?_, hV trivial⟩
    rw [Metric.mem_ball, dist_zero_right, ← Complex.norm_real, ← mul_one ‖(r : ℂ)‖,
      ← Circle.norm_coe u, ← norm_mul]
    exact hr
  -- it has points on both sides
  have hne : ∀ q : Circle × ℝ, q.2 ≠ 0 → (c q : ℂ × Circle).1 ≠ 0 := fun q hq h0 =>
    hq (congrArg Prod.snd (hc.injective (((h.apply_zero (c q : ℂ × Circle).2).trans
      (Subtype.ext (Prod.ext h0.symm rfl))).symm)))
  have hlim : ∀ᶠ t in 𝓝 (0 : ℝ), ‖(c (1, t) : ℂ × Circle).1‖ < ε := by
    have h1 : Continuous fun t : ℝ => ‖(c (1, t) : ℂ × Circle).1‖ := by
      have := hc.continuous
      fun_prop
    refine h1.continuousAt.eventually_lt continuousAt_const ?_
    rw [h.apply_zero]
    simpa using hε
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 hlim
  have hmem : ∀ t : ℝ, t ≠ 0 → |t| < δ → c (1, t) ∈
      {p : moebiusBand | (p : ℂ × Circle).1 ≠ 0 ∧ ‖(p : ℂ × Circle).1‖ < ε} := fun t h0 h1 =>
    ⟨hne _ h0, hd (by rwa [Real.dist_0_eq_abs])⟩
  have hδ' : |δ / 2| < δ := by rw [abs_of_pos (half_pos hδ)]; exact half_lt_self hδ
  obtain ⟨_, -, ⟨q, hq, rfl⟩, q', hq', he⟩ := isPreconnected_punctured ε (c '' {q | 0 < q.2})
    (c '' {q | q.2 < 0}) (hc.isOpenMap _ (isOpen_lt continuous_const continuous_snd))
    (hc.isOpenMap _ (isOpen_lt continuous_snd continuous_const))
    (fun p hp => by
      obtain ⟨q, rfl⟩ := hsub hp.2
      rcases lt_trichotomy q.2 0 with h0 | h0 | h0
      · exact .inr ⟨q, h0, rfl⟩
      · refine absurd ?_ hp.1
        rw [show q = (q.1, 0) from Prod.ext rfl h0, h.apply_zero]
      · exact .inl ⟨q, h0, rfl⟩)
    ⟨_, hmem (δ / 2) (half_pos hδ).ne' hδ', _, half_pos hδ, rfl⟩
    ⟨_, hmem (-(δ / 2)) (neg_ne_zero.2 (half_pos hδ).ne') (by rwa [abs_neg]), _,
      neg_neg_of_pos (half_pos hδ), rfl⟩
  obtain rfl := hc.injective he
  exact lt_asymm (show 0 < q'.2 from hq) hq'

end Examples

section Properties

variable {F M : Type*} [TopologicalSpace F] [TopologicalSpace M] {B : Set F} {C : Set M} {i : F → M}
  {c : F × ℝ → M} (h : IsProductNeighbourhood B C i c)
include h

/-- Property. The submanifold is embedded. -/
theorem IsProductNeighbourhood.isEmbedding : IsEmbedding i := by
  rw [← funext h.apply_zero]
  exact h.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)

/-- Property. The submanifold is properly embedded: it meets the boundary exactly in its own
boundary. -/
theorem IsProductNeighbourhood.preimage_boundary : i ⁻¹' C = B := by
  ext x
  rw [mem_preimage, ← h.apply_zero]
  exact (Set.ext_iff.1 h.preimage_eq (x, 0)).trans ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

/-- Property. The image is a neighbourhood of the submanifold. -/
theorem IsProductNeighbourhood.range_mem_nhdsSet : range c ∈ 𝓝ˢ (range i) :=
  h.isOpenEmbedding.isOpen_range.mem_nhdsSet.2
    (range_subset_iff.2 fun x => ⟨(x, 0), h.apply_zero x⟩)

/-- Property. The neighbourhood without the submanifold falls into two sides, which are open and
disjoint. -/
theorem IsProductNeighbourhood.sides :
    IsOpen (c '' {q | q.2 < 0}) ∧ IsOpen (c '' {q | 0 < q.2}) ∧
      Disjoint (c '' {q | q.2 < 0}) (c '' {q | 0 < q.2}) ∧
      range c \ range i = c '' {q | q.2 < 0} ∪ c '' {q | 0 < q.2} := by
  refine ⟨h.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_snd continuous_const),
    h.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const continuous_snd),
    (disjoint_image_iff h.isOpenEmbedding.injective).2 (disjoint_left.2 fun _ h1 h2 =>
      lt_asymm (α := ℝ) h1 h2), ?_⟩
  have hi : range i = c '' {q | q.2 = 0} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(x, 0), rfl, h.apply_zero x⟩
    · rintro ⟨⟨x, _⟩, rfl, rfl⟩
      exact ⟨x, (h.apply_zero x).symm⟩
  rw [hi, ← image_univ, ← image_sdiff h.isOpenEmbedding.injective, ← image_union]
  congr 1
  ext q
  exact ⟨fun hq => lt_or_gt_of_ne hq.2,
    fun hq => ⟨trivial, hq.elim (fun h : q.2 < 0 => h.ne) fun h : 0 < q.2 => h.ne'⟩⟩

/-- Property. The boundary of the submanifold has a product neighbourhood in the boundary of the
manifold, the part of the given one on the boundary.  For a disc in a 3-manifold it is an annulus in
the boundary surface. -/
theorem IsProductNeighbourhood.boundary :
    IsProductNeighbourhood ∅ (∅ : Set C)
      (fun x : B => ⟨i x, (Set.ext_iff.1 h.preimage_boundary x).2 x.2⟩)
      fun q => ⟨c (q.1, q.2), (Set.ext_iff.1 h.preimage_eq (q.1, q.2)).2 ⟨q.1.2, trivial⟩⟩ where
  isOpenEmbedding := by
    have h1 : IsOpenEmbedding (C.restrictPreimage c) := h.isOpenEmbedding.restrictPreimage C
    let e : B × ℝ ≃ₜ c ⁻¹' C :=
      { toFun := fun q => ⟨(q.1, q.2), (Set.ext_iff.1 h.preimage_eq (q.1, q.2)).2 ⟨q.1.2, trivial⟩⟩
        invFun := fun q => (⟨q.1.1, ((Set.ext_iff.1 h.preimage_eq q.1).1 q.2).1⟩, q.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact h1.comp e.isOpenEmbedding
  apply_zero x := Subtype.ext (h.apply_zero x)
  preimage_eq := by simp

/-- Property. The direction of the line may be reversed. -/
theorem IsProductNeighbourhood.neg : IsProductNeighbourhood B C i fun q => c (q.1, -q.2) where
  isOpenEmbedding := h.isOpenEmbedding.comp
    ((Homeomorph.refl F).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding
  apply_zero x := by rw [neg_zero, h.apply_zero]
  preimage_eq := by
    ext q
    exact (Set.ext_iff.1 h.preimage_eq (q.1, -q.2)).trans Iff.rfl

end Properties

/-- Property. When neither space has a boundary, the product neighbourhoods of a continuous map are
its bicollars. -/
theorem isProductNeighbourhood_iff_bicollar {F M : Type*} [TopologicalSpace F] [TopologicalSpace M]
    (f : C(F, M)) (c : F × ℝ → M) :
    IsProductNeighbourhood ∅ ∅ f c ↔ ∃ C : f.Bicollar, ⇑C.toFun = c :=
  ⟨fun h => ⟨⟨⟨c, h.isOpenEmbedding.continuous⟩, h.isOpenEmbedding, h.apply_zero⟩, rfl⟩,
    fun ⟨C, hC⟩ => hC ▸ ⟨C.isOpenEmbedding, C.zero, by simp⟩⟩

end Published3
