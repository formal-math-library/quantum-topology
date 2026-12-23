/-
Tests for the bounding pair maps.
-/
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.Links2.TwicePuncturedTorus
import Canon.Lemmas.Surface.BoundingPairPreimage
import Canon.Published2.DehnTwist.BoundingPair
import Canon.Published2.DehnTwist.MappingClass.Sanity
import Canon.Surface.BoundingPair.Sanity

/-!
# Tests for bounding pair maps

* The class of a bounding pair map is the product of a Dehn twist about the one curve and the
  inverse of a Dehn twist about the other, and every such product is the class of a bounding pair
  map.
* The inverse of a bounding pair map is that of the pair in the other order.
* If the bands are disjoint, the map turns the first to the right, the second to the left, and fixes
  the other points.
* Without marked points the curves form a bounding pair of the surface itself.
* The parallel circles over `1` and `-1` on the torus with two punctures are an example, and so are
  those on the torus with two marked points, which are isotopic if the points are forgotten.
-/

namespace Published2.DehnTwist.BoundingPairSanity

open scoped Manifold ContDiff
open Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : Manifold.Orientation I S} {P : Set S}

/-- The mapping class of the bounding pair map: it does not depend on the angle function. -/
theorem mk_map (p : BoundingPair o P) (f : Profile) :
    (QuotientGroup.mk (p.map f) : Surface.Mod o P) =
      p.first.twistClass o p.disjoint_first 1 * (p.second.twistClass o p.disjoint_second 1)⁻¹ := by
  rw [← p.first.mk_twistDiffeo o p.disjoint_first f, ← p.second.mk_twistDiffeo o p.disjoint_second f]
  rfl

/-- The mapping class of the bounding pair map is the product of a Dehn twist about the first curve
and the inverse of a Dehn twist about the second. -/
theorem exists_isDehnTwist (p : BoundingPair o P) (f : Profile) :
    ∃ Ta Tb : Surface.Mod o P, Surface.IsDehnTwist o P (range p.first.core) Ta ∧
      Surface.IsDehnTwist o P (range p.second.core) Tb ∧
      (QuotientGroup.mk (p.map f) : Surface.Mod o P) = Ta * Tb⁻¹ :=
  ⟨_, _, MappingClassSanity.isDehnTwist_twistClass _ o p.disjoint_first p.preserves_first,
    MappingClassSanity.isDehnTwist_twistClass _ o p.disjoint_second p.preserves_second, mk_map p f⟩

/-- A Dehn twist about a curve is the class of the twist along some band around the curve. -/
theorem exists_band_of_isDehnTwist [FiniteDimensional ℝ E] {c : Set S} {φ : Surface.Mod o P}
    (h : Surface.IsDehnTwist o P c φ) :
    ∃ (b : AnnularBand I S) (hb : Disjoint (range b) P),
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b ∧
        range b.core = c ∧ b.twistClass o hb 1 = φ := by
  obtain ⟨e, f, he, hes, heo, heP, rfl, hf, hfo, rfl⟩ := h
  refine ⟨⟨e, he, hes, fun p => (heo p).bijective_mfderiv⟩, heP, heo, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, rfl, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, congrArg e (Prod.ext rfl (Subtype.ext (Eq.symm hp)))⟩
  · rw [← AnnularBand.mk_twistDiffeo _ o _ BandSanity.standard]
    refine congrArg _ (Subtype.ext (AnnularBand.eq_twist (fun p => ?_) hfo).symm)
    rw [BandSanity.annulusTwist_standard, Int.cast_one]
    exact hf p

/-- For every bounding pair of curves off the marked points the product of a Dehn twist about the one
and the inverse of a Dehn twist about the other is the class of a bounding pair map. -/
theorem exists_boundingPair [FiniteDimensional ℝ E] {a b : Set S} {Ta Tb : Surface.Mod o P}
    (hab : Surface.IsBoundingPair (Subtype.val ⁻¹' a : Set ↥Pᶜ) (Subtype.val ⁻¹' b))
    (ha : Surface.IsDehnTwist o P a Ta) (hb : Surface.IsDehnTwist o P b Tb) :
    ∃ p : BoundingPair o P, range p.first.core = a ∧ range p.second.core = b ∧
      ∀ f, (QuotientGroup.mk (p.map f) : Surface.Mod o P) = Ta * Tb⁻¹ := by
  obtain ⟨A, hA, hAo, rfl, rfl⟩ := exists_band_of_isDehnTwist ha
  obtain ⟨B, hB, hBo, rfl, rfl⟩ := exists_band_of_isDehnTwist hb
  exact ⟨⟨A, B, hab, hAo, hBo, hA, hB⟩, rfl, rfl, mk_map _⟩

/-- On a surface without marked points the core curves form a bounding pair of the surface. -/
theorem isBoundingPair_core (p : BoundingPair o (∅ : Set S)) :
    Surface.IsBoundingPair (range p.first.core) (range p.second.core) :=
  Surface.isBoundingPair_preimage_val.1 p.isBoundingPair

/-- The inverse of a bounding pair map is that of the pair in the other order. -/
theorem exists_swap (p : BoundingPair o P) : ∃ q : BoundingPair o P,
    q.first = p.second ∧ q.second = p.first ∧ ∀ f, q.map f = (p.map f)⁻¹ :=
  ⟨⟨p.second, p.first, (Surface.BoundingPairSanity.isBoundingPair_comm).1 p.isBoundingPair,
    p.preserves_second, p.preserves_first, p.disjoint_second, p.disjoint_first⟩, rfl, rfl,
    fun f => by rw [BoundingPair.map, BoundingPair.map, mul_inv_rev, inv_inv]⟩

/-- The map turns the circles of the first of two disjoint bands to the right. -/
theorem map_apply_first (p : BoundingPair o P) (f : Profile)
    (h : Disjoint (range p.first) (range p.second)) (z : Circle) (t : Icc (0 : ℝ) 1) :
    (p.map f : S ≃ₜ S) (p.first (z, t)) = p.first (z * f.turn t, t) := by
  change p.first.twist f 1 ((p.second.twist f 1).symm _) = _
  rw [(Homeomorph.symm_apply_eq _).2 (p.second.twist_apply_of_notMem f 1
    (Set.disjoint_left.1 h ⟨_, rfl⟩)).symm, AnnularBand.twist_apply]
  simp [Profile.annulusTwist]

/-- The map turns the circles of the second of two disjoint bands to the left. -/
theorem map_apply_second (p : BoundingPair o P) (f : Profile)
    (h : Disjoint (range p.first) (range p.second)) (z : Circle) (t : Icc (0 : ℝ) 1) :
    (p.map f : S ≃ₜ S) (p.second (z, t)) = p.second (z * (f.turn t)⁻¹, t) := by
  change p.first.twist f 1 ((p.second.twist f 1).symm _) = _
  have h1 : (p.second.twist f 1).symm (p.second (z, t)) = p.second (z * (f.turn t)⁻¹, t) := by
    rw [Homeomorph.symm_apply_eq, AnnularBand.twist_apply]
    simp [Profile.annulusTwist]
  rw [h1, p.first.twist_apply_of_notMem f 1 (Set.disjoint_right.1 h ⟨_, rfl⟩)]

/-- The map fixes the points off both bands. -/
theorem map_apply_of_notMem (p : BoundingPair o P) (f : Profile) {x : S}
    (h1 : x ∉ range p.first) (h2 : x ∉ range p.second) : (p.map f : S ≃ₜ S) x = x := by
  change p.first.twist f 1 ((p.second.twist f 1).symm x) = x
  rw [(Homeomorph.symm_apply_eq _).2 (p.second.twist_apply_of_notMem f 1 h2).symm,
    p.first.twist_apply_of_notMem f 1 h1]

end General

/-- Example. On the torus with two punctures the parallel circles over `1` and `-1`, which have a
puncture on either side, form a bounding pair, here with disjoint bands. -/
noncomputable def parallelCircles :
    BoundingPair TwicePuncturedTorus.orientation (∅ : Set TwicePuncturedTorus.space) where
  first := TwicePuncturedTorus.band 0 (.inl rfl)
  second := TwicePuncturedTorus.band Real.pi (.inr rfl)
  isBoundingPair := Surface.isBoundingPair_preimage_val.2 TwicePuncturedTorus.isBoundingPair_core
  preserves_first := TwicePuncturedTorus.preserves_band (.inl rfl)
  preserves_second := TwicePuncturedTorus.preserves_band (.inr rfl)
  disjoint_first := disjoint_empty _
  disjoint_second := disjoint_empty _

/-- The curves of the example. -/
theorem range_core_parallelCircles : range parallelCircles.first.core = {x | x.1.2 = 1} ∧
    range parallelCircles.second.core = {x | x.1.2 = -1} :=
  ⟨(TwicePuncturedTorus.range_core (.inl rfl)).trans
      (congrArg TwicePuncturedTorus.circle Circle.exp_zero),
    (TwicePuncturedTorus.range_core (.inr rfl)).trans
      (congrArg TwicePuncturedTorus.circle (Circle.ext (by simp)))⟩

/-- The band of the torus around the circle over `exp (i a)`. -/
noncomputable def torusBand (a : ℝ) : AnnularBand ((𝓡 1).prod (𝓡 1)) (Circle × Circle) where
  toFun := Surface.TorusShear.band a
  isEmbedding := Surface.TorusShear.isEmbedding_band a
  contMDiff := Surface.TorusShear.contMDiff_band a
  bijective_mfderiv := Surface.AnnulusExtension.bijective_mfderiv_of_preserves
    (Surface.TorusShear.preserves_band a)

/-- **Marked points count as punctures.** On the torus with a marked point in each of the two annuli
between them, the parallel circles over `1` and `-1` are the curves of a bounding pair. -/
theorem exists_parallel_marked :
    ∃ p : BoundingPair Surface.torusOrientation {x : Circle × Circle | x ∉ TwicePuncturedTorus.space},
      range p.first.core = {x | x.2 = 1} ∧ range p.second.core = {x | x.2 = -1} := by
  have hcore : ∀ a, range (torusBand a).core = {x : Circle × Circle | x.2 = Circle.exp a} := by
    intro a
    have h : ∀ z, (torusBand a).core z = (z, Circle.exp a) := fun z => by
      change (z, Circle.exp (a + 1 / 2 - 1 / 2)) = _
      rw [add_sub_cancel_right]
    ext x
    exact ⟨by rintro ⟨z, rfl⟩; exact congrArg Prod.snd (h z),
      fun hx => ⟨x.1, (h _).trans (Prod.ext rfl (Eq.symm hx))⟩⟩
  have hpi : Circle.exp Real.pi = -1 := Circle.ext (by simp)
  have hdisj : ∀ {a : ℝ}, a = 0 ∨ a = Real.pi →
      Disjoint (range (torusBand a)) {x : Circle × Circle | x ∉ TwicePuncturedTorus.space} :=
    fun ha => Set.disjoint_left.2 (by
      rintro _ ⟨p, rfl⟩ hp
      exact hp (TwicePuncturedTorus.band_mem_space ha p))
  refine ⟨⟨torusBand 0, torusBand Real.pi, ?_, Surface.TorusShear.preserves_band 0,
    Surface.TorusShear.preserves_band Real.pi, hdisj (.inl rfl), hdisj (.inr rfl)⟩, ?_, ?_⟩
  · rw [hcore, hcore, Circle.exp_zero, hpi]
    exact Surface.isBoundingPair_preimage (Homeomorph.setCongr (by ext x; exact not_not))
      TwicePuncturedTorus.isBoundingPair
  · rw [hcore, Circle.exp_zero]
  · rw [hcore, hpi]

/-- Non-example. A curve of the torus does not form a bounding pair with itself. -/
theorem not_exists_first_eq_second :
    ¬ ∃ p : BoundingPair Surface.torusOrientation (∅ : Set (Circle × Circle)),
      p.first = p.second := by
  rintro ⟨p, hp⟩
  have h := isBoundingPair_core p
  rw [hp] at h
  exact Surface.BoundingPairSanity.not_isBoundingPair_self _ h

/-- The bounding pair map of the example turns the second band to the left. -/
theorem map_parallelCircles (f : Profile) (z : Circle) (t : Icc (0 : ℝ) 1) :
    (parallelCircles.map f : TwicePuncturedTorus.space ≃ₜ TwicePuncturedTorus.space)
      (parallelCircles.second (z, t)) = parallelCircles.second (z * (f.turn t)⁻¹, t) :=
  map_apply_second parallelCircles f TwicePuncturedTorus.disjoint_band z t

end Published2.DehnTwist.BoundingPairSanity
