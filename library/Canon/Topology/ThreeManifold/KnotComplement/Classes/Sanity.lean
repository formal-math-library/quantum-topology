import Canon.Topology.ThreeManifold.KnotComplement.Classes
import Canon.Knot.TorusKnot.Sanity
import Canon.Knot.Satellite.Sanity
import Canon.Lemmas.Knot.SphereCap
import Canon.Lemmas.Knot.WildKnot

/-!
# Tests for `IsTorusKnot` and `KnotTube.IsSatellite`

A point `x` of the 3-sphere, the unit sphere of `ℝ⁴ = ℂ²`, has the complex coordinates
`z₁ = x₀ + i x₁` and `z₂ = x₂ + i x₃`.  The torus of the definition of `IsTorusKnot` is the
Clifford torus `|z₁| = |z₂|`.

A map `f` of the circle into the 3-sphere is a torus knot when it is a simple closed curve whose
image is a torus knot in the sense of `Knot.IsTorusKnot`, the notion for subsets of the sphere;
unfolded, when an ambient isotopy of the sphere carries it to a simple closed curve on the
torus.  Examples: the curves `z ↦ (z ^ q, z ^ p)/√2` for coprime `p` and `q`,
and for no other pair; the trefoil `z ↦ (z ^ 2, z ^ 3)/√2`, which is knotted; the curve of type
`(1, 1)`, which is an unknot; the great circle `z ↦ (z, 0)`, which does not meet the torus.
Properties: a torus knot is an embedding of the circle; the torus is unknotted, being the
frontier of a solid torus about the unknot `z₂ = 0`; the torus may be moved instead of the knot,
and the radius of the tube does not matter; a torus knot lies in two complementary solid tori;
the class is closed under ambient isotopy, under change of parameter, reversal included, and
under the mirror.  Non-examples: a constant map, the curve of type `(2, 2)`, which runs twice
through each of its points, and a discontinuous bijection of the circle onto a torus knot.

A map `f` of the circle into the 3-sphere is a satellite knot when it is a simple closed curve
whose image is a satellite knot in the sense of `Knot.IsSatellite`, the notion for subsets of the
sphere; unfolded, when it is a simple closed curve of the solid torus `S¹ × D²` whose image is a
pattern, followed by an embedding of the solid torus whose core circle goes to a non-trivial
knot.  The subsets of the sphere that are satellite knots are the images of these maps.
Examples, all in the tube `(s, w) ↦ (s² (1 + w / 2), s³)` around the trefoil: the cables that
wind `n` times along the trefoil, `n ≠ 0, 1, -1`; the image of the clasp curve, a knot of the
kind of the Whitehead doubles; the image of the knotted core, a knot of the kind of the connected
sums.  Properties: a satellite knot is a tame embedding of the circle; it lies inside a tube
around a knotted companion, and the torus bounding the tube lies in the complement of the knot;
it may lie in a ball of the sphere, as the cables do, the ball that the pattern avoids being one
of the solid torus; the class is closed under the homeomorphisms of the sphere, hence under
ambient isotopy and under the mirror, and under change of parameter, reversal included.
Non-examples: a constant map, a wild simple closed curve, a cable run through twice, and a
discontinuous bijection of the circle onto a cable.
-/

noncomputable section

open Topology

/-! ### Torus knots: the definition unfolded -/

/-- Property. The definition unfolded: a map `f` of the circle into the 3-sphere is a torus knot
exactly when an ambient isotopy `H` of the 3-sphere, a continuous family of homeomorphisms that
starts at the identity, carries it to a continuous injective map `c` of the circle into the torus
`x₀² + x₁² = x₂² + x₃²`, parameter by parameter. -/
theorem isTorusKnot_iff_exists_isotopy
    (f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsTorusKnot f ↔
      ∃ (H : unitInterval → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (c : C(Circle, Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        Continuous (fun p : unitInterval × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          H p.1 p.2) ∧
        H 0 = Homeomorph.refl (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
        Function.Injective c ∧
        (∀ z, (c z).1 0 ^ 2 + (c z).1 1 ^ 2 = (c z).1 2 ^ 2 + (c z).1 3 ^ 2) ∧
        ∀ z, H 1 (f z) = c z := by
  constructor
  · rintro ⟨hfc, hfi, γ, -, hT, H, hH, h0, h1⟩
    refine ⟨H, ⟨fun z => H 1 (f z), (H 1).continuous.comp hfc⟩, hH, h0,
      (H 1).injective.comp hfi, fun z => ?_, fun z => rfl⟩
    have hz : H 1 (f z) ∈ Set.range γ := h1 ▸ Set.mem_image_of_mem _ ⟨z, rfl⟩
    exact hT hz
  · rintro ⟨H, c, hH, h0, hc, hT, hf⟩
    have hfc : f = (H 1).symm ∘ c := by
      funext z
      rw [Function.comp_apply, ← hf z, Homeomorph.symm_apply_apply]
    refine ⟨?_, ?_, c, (c.continuous.isClosedEmbedding hc).isEmbedding, ?_, H, hH, h0, ?_⟩
    · rw [hfc]
      exact (H 1).symm.continuous.comp c.continuous
    · rw [hfc]
      exact (H 1).symm.injective.comp hc
    · rintro _ ⟨z, rfl⟩
      exact hT z
    · ext x
      constructor
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨z, (hf z).symm⟩
      · rintro ⟨z, rfl⟩
        exact ⟨f z, ⟨z, rfl⟩, hf z⟩

/-! ### Torus knots: properties -/

/-- Property. A torus knot is a knot: a topological embedding of the circle in the 3-sphere. -/
theorem IsTorusKnot.isEmbedding {f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsTorusKnot f) : IsEmbedding f := by
  obtain ⟨hc, hi, -⟩ := h
  exact (hc.isClosedEmbedding hi).isEmbedding

/-- Property. Equivalent knots are torus knots together: if an ambient isotopy `G` of the
3-sphere, a continuous family of homeomorphisms starting at the identity, moves the knot `f` to
the knot `g`, then `f` is a torus knot exactly when `g` is. -/
theorem isTorusKnot_iff_of_isotopy {f g : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (G : unitInterval → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hG : Continuous fun p : unitInterval × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      G p.1 p.2)
    (hG0 : G 0 = Homeomorph.refl (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hfg : ∀ z, G 1 (f z) = g z) : IsTorusKnot f ↔ IsTorusKnot g := by
  have hg : g = G 1 ∘ f := funext fun z => (hfg z).symm
  have hf : f = (G 1).symm ∘ g := by
    funext z
    rw [Function.comp_apply, ← hfg z, Homeomorph.symm_apply_apply]
  have hiso : Knot.AmbientIsotopic (Set.range f) (Set.range g) :=
    ⟨G, hG, hG0, by rw [hg, Set.range_comp]⟩
  have hK := Knot.isTorusKnot_iff_of_ambientIsotopic hiso
  constructor
  · rintro ⟨hc, hi, h⟩
    exact ⟨hg ▸ (G 1).continuous.comp hc, hg ▸ (G 1).injective.comp hi, hK.1 h⟩
  · rintro ⟨hc, hi, h⟩
    exact ⟨hf ▸ (G 1).symm.continuous.comp hc, hf ▸ (G 1).symm.injective.comp hi, hK.2 h⟩

/-- Property. Being a torus knot does not depend on the parametrisation: a torus knot composed
with a homeomorphism of the circle is a torus knot. -/
theorem IsTorusKnot.comp_homeomorph
    {f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : IsTorusKnot f)
    (e : Circle ≃ₜ Circle) : IsTorusKnot (f ∘ e) := by
  obtain ⟨hc, hi, hK⟩ := h
  refine ⟨hc.comp e.continuous, hi.comp e.injective, ?_⟩
  rwa [e.surjective.range_comp]

/-- Property. The reverse of a torus knot, the same curve run through in the opposite direction,
is a torus knot. -/
theorem IsTorusKnot.reverse {f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsTorusKnot f) : IsTorusKnot fun z : Circle => f z⁻¹ :=
  h.comp_homeomorph (Homeomorph.inv Circle)

/-- Property. The mirror image of a torus knot, under the reflection
`(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, x₂, -x₃)` of the 3-sphere, is a torus knot. -/
theorem IsTorusKnot.mirror {f g : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsTorusKnot f)
    (hg : ∀ z, (g z).1 0 = (f z).1 0 ∧ (g z).1 1 = (f z).1 1 ∧ (g z).1 2 = (f z).1 2 ∧
      (g z).1 3 = -(f z).1 3) : IsTorusKnot g := by
  have hgf : g = Knot.sphereMirror ∘ f := by
    funext z
    obtain ⟨h0, h1, h2, h3⟩ := hg z
    obtain ⟨e0, e1, e2, e3⟩ := Knot.sphereMirror_apply (f z)
    exact Knot.sphere_ext_apply (h0.trans e0.symm) (h1.trans e1.symm) (h2.trans e2.symm)
      (h3.trans e3.symm)
  obtain ⟨hc, hi, hK⟩ := h
  refine ⟨hgf ▸ Knot.sphereMirror.continuous.comp hc,
    hgf ▸ Knot.sphereMirror.injective.comp hi, ?_⟩
  have hm := Knot.isTorusKnot_mirror hK
  rwa [← Knot.sphereMirror_image, ← Set.range_comp, ← hgf] at hm

/-- Property. A torus knot lies on an unknotted torus: the 3-sphere is the union of two solid
tori `V₁` and `V₂`, each of them homeomorphic to `D² × S¹` by a homeomorphism under which the
points of the other one are those going to the boundary `S¹ × S¹`, and the knot lies in both. -/
theorem IsTorusKnot.exists_solidTori
    {f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : IsTorusKnot f) :
    ∃ V₁ V₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      V₁ ∪ V₂ = Set.univ ∧ Set.range f ⊆ V₁ ∩ V₂ ∧
      (∃ e : ↥V₁ ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle,
        ∀ x, ‖((e x).1 : ℂ)‖ = 1 ↔ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ V₂) ∧
      ∃ e : ↥V₂ ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle,
        ∀ x, ‖((e x).1 : ℂ)‖ = 1 ↔ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ V₁ :=
  Knot.exists_solidTori_of_isTorusKnot h.2.2

/-- Property. The torus may be moved instead of the knot: a map of the circle into the 3-sphere
is a torus knot exactly when it is a simple closed curve lying on a subset of the 3-sphere that
is ambient isotopic to the torus `|z₁| = |z₂|`. -/
theorem isTorusKnot_iff_exists_ambientIsotopic_torus
    (f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsTorusKnot f ↔ Continuous f ∧ Function.Injective f ∧
      ∃ T : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Knot.AmbientIsotopic T {x | x.1 0 ^ 2 + x.1 1 ^ 2 = x.1 2 ^ 2 + x.1 3 ^ 2} ∧
          Set.range f ⊆ T := by
  have hK := Knot.isTorusKnot_iff_exists_ambientIsotopic_cliffordTorus (Set.range f)
  constructor
  · rintro ⟨hc, hi, h⟩
    obtain ⟨T, hT, hfT, -⟩ := hK.1 h
    exact ⟨hc, hi, T, hT, hfT⟩
  · rintro ⟨hc, hi, T, hT, hfT⟩
    exact ⟨hc, hi, hK.2 ⟨T, hT, hfT, f, (hc.isClosedEmbedding hi).isEmbedding, rfl⟩⟩

/-- Property. The torus of the definition is unknotted: the solid torus `|z₂| ≤ |z₁|` is a
neighbourhood of the unknot `z₂ = 0`, it is homeomorphic to `D² × S¹` by a homeomorphism under
which the points of the unknot are those going to the core `{0} × S¹`, and a map of the circle
into the 3-sphere is a torus knot exactly when it is a simple closed curve that an ambient
isotopy moves into the frontier of this solid torus. -/
theorem isTorusKnot_iff_exists_isotopy_frontier_tube :
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 2 ^ 2 + x.1 3 ^ 2 ≤ x.1 0 ^ 2 + x.1 1 ^ 2} ∈
        nhdsSet {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} ∧
      (∃ e : ↥{x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
            x.1 2 ^ 2 + x.1 3 ^ 2 ≤ x.1 0 ^ 2 + x.1 1 ^ 2} ≃ₜ
          Metric.closedBall (0 : ℂ) 1 × Circle,
        ∀ x, ((e x).1 : ℂ) = 0 ↔ x.1.1 2 = 0 ∧ x.1.1 3 = 0) ∧
      ∀ f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        IsTorusKnot f ↔ Continuous f ∧ Function.Injective f ∧
          ∃ H : unitInterval → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
              Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
            Continuous (fun p : unitInterval × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
              H p.1 p.2) ∧
            H 0 = Homeomorph.refl (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
            ∀ z, H 1 (f z) ∈ frontier {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
              x.1 2 ^ 2 + x.1 3 ^ 2 ≤ x.1 0 ^ 2 + x.1 1 ^ 2} := by
  obtain ⟨hn, hfr, ⟨e, he, -⟩, -, -, -⟩ :=
    Knot.exists_homeomorph_solidTorus_sides_and_isTorusKnot_iff
  refine ⟨hn, ⟨e, he⟩, fun f => ?_⟩
  have hfr' : frontier {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      x.1 2 ^ 2 + x.1 3 ^ 2 ≤ x.1 0 ^ 2 + x.1 1 ^ 2} = Knot.cliffordTorus := hfr
  rw [hfr', isTorusKnot_iff_exists_isotopy]
  constructor
  · rintro ⟨H, c, hH, h0, hc, hT, hf⟩
    have h := (isTorusKnot_iff_exists_isotopy f).2 ⟨H, c, hH, h0, hc, hT, hf⟩
    refine ⟨h.1, h.2.1, H, hH, h0, fun z => ?_⟩
    rw [hf z]
    exact hT z
  · rintro ⟨hc, hi, H, hH, h0, hT⟩
    exact ⟨H, ⟨fun z => H 1 (f z), (H 1).continuous.comp hc⟩, hH, h0,
      (H 1).injective.comp hi, hT, fun z => rfl⟩

/-- Property. The radius of the tube about the unknot does not matter: for `0 < c < 1`, a map of
the circle into the 3-sphere is a torus knot exactly when it is a simple closed curve that an
ambient isotopy moves into the torus `|z₁|² = c`; the torus of the definition is the case
`c = 1/2`. -/
theorem isTorusKnot_iff_exists_isotopy_sq_eq {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsTorusKnot f ↔ Continuous f ∧ Function.Injective f ∧
      ∃ H : unitInterval → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        Continuous (fun p : unitInterval × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          H p.1 p.2) ∧
        H 0 = Homeomorph.refl (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
        ∀ z, (H 1 (f z)).1 0 ^ 2 + (H 1 (f z)).1 1 ^ 2 = c := by
  have hK := Knot.isTorusKnot_iff_exists_range_subset_setOf_sq_eq hc0 hc1 (Set.range f)
  constructor
  · rintro ⟨hc, hi, h⟩
    obtain ⟨γ, -, hT, H, hH, h0, h1⟩ := hK.1 h
    refine ⟨hc, hi, H, hH, h0, fun z => ?_⟩
    have hz : H 1 (f z) ∈ Set.range γ := h1 ▸ Set.mem_image_of_mem _ ⟨z, rfl⟩
    exact hT hz
  · rintro ⟨hc, hi, H, hH, h0, hT⟩
    refine ⟨hc, hi, hK.2 ⟨H 1 ∘ f,
      (H 1).isEmbedding.comp (hc.isClosedEmbedding hi).isEmbedding, ?_, H, hH, h0,
      by rw [Set.range_comp]⟩⟩
    rintro _ ⟨z, rfl⟩
    exact hT z

/-! ### Torus knots: examples -/

/-- Example. The curve of type `(p, q)` on the torus of the definition, the map
`z ↦ (z ^ q, z ^ p)/√2` of the circle, is a torus knot exactly when `p` and `q` are coprime. -/
theorem isTorusKnot_cliffordCurve_iff (p q : ℤ) :
    (∀ z : Circle,
      (⟨(Knot.cliffordCurve p q z).1 0, (Knot.cliffordCurve p q z).1 1⟩ : ℂ) =
          (z : ℂ) ^ q / ((Real.sqrt 2 : ℝ) : ℂ) ∧
        (⟨(Knot.cliffordCurve p q z).1 2, (Knot.cliffordCurve p q z).1 3⟩ : ℂ) =
          (z : ℂ) ^ p / ((Real.sqrt 2 : ℝ) : ℂ)) ∧
      (IsTorusKnot (Knot.cliffordCurve p q) ↔ IsCoprime p q) := by
  refine ⟨fun z => ?_, fun h => ?_, fun hpq => ?_⟩
  · have h := (Knot.cliffordMap_eq_iff (z ^ q) (z ^ p) (Knot.cliffordCurve p q z)).1 rfl
    rwa [Circle.coe_zpow, Circle.coe_zpow] at h
  · by_contra hpq
    obtain ⟨ζ, hζ, hp, hq⟩ : ∃ ζ : Circle, ζ ≠ 1 ∧ ζ ^ p = 1 ∧ ζ ^ q = 1 := by
      have hd : Int.gcd p q ≠ 1 := fun hd => hpq (Int.isCoprime_iff_gcd_eq_one.2 hd)
      rcases Nat.eq_zero_or_pos (Int.gcd p q) with h0 | hpos
      · obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.1 h0
        refine ⟨-1, fun h => ?_, zpow_zero _, zpow_zero _⟩
        have h' := congrArg (fun z : Circle => (z : ℂ).re) h
        norm_num at h'
      · obtain ⟨a, ha⟩ := Int.gcd_dvd_left p q
        obtain ⟨b, hb⟩ := Int.gcd_dvd_right p q
        have hdR : (0 : ℝ) < (Int.gcd p q : ℝ) := by exact_mod_cast hpos
        refine ⟨Circle.exp (2 * Real.pi / (Int.gcd p q : ℝ)), fun h1 => ?_, ?_, ?_⟩
        · obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h1
          have h2 : (1 : ℝ) = n * (Int.gcd p q : ℝ) := by
            rw [div_eq_iff hdR.ne'] at hn
            have hpi := Real.pi_pos
            have h3 : 2 * Real.pi * (1 - n * (Int.gcd p q : ℝ)) = 0 := by linarith
            rcases mul_eq_zero.1 h3 with h4 | h4
            · linarith
            · linarith
          have h3 : (1 : ℤ) = n * (Int.gcd p q : ℤ) := by exact_mod_cast h2
          have h4 : ((Int.gcd p q : ℕ) : ℤ) ∣ 1 := ⟨n, by rw [h3]; ring⟩
          have h5 := Int.le_of_dvd one_pos h4
          omega
        · rw [← Circle.exp_intCast_mul, Circle.exp_eq_one]
          refine ⟨a, ?_⟩
          have hp' : (p : ℝ) = (Int.gcd p q : ℝ) * a := by exact_mod_cast ha
          rw [hp']
          field_simp
        · rw [← Circle.exp_intCast_mul, Circle.exp_eq_one]
          refine ⟨b, ?_⟩
          have hq' : (q : ℝ) = (Int.gcd p q : ℝ) * b := by exact_mod_cast hb
          rw [hq']
          field_simp
    apply hζ
    apply h.isEmbedding.injective
    show Knot.cliffordMap (ζ ^ q) (ζ ^ p) = Knot.cliffordMap (1 ^ q) (1 ^ p)
    rw [hp, hq, one_zpow, one_zpow]
  · refine ⟨Knot.continuous_cliffordCurve p q, Knot.cliffordCurve_injective hpq,
      Knot.cliffordCurve p q, Knot.isEmbedding_cliffordCurve hpq, ?_,
      Knot.AmbientIsotopic.refl _⟩
    rintro _ ⟨z, rfl⟩
    exact (Knot.exists_cliffordMap_eq_iff _).1 ⟨z ^ q, z ^ p, rfl⟩

/-- Example. The trefoil `T(2, 3)`, the curve `z ↦ (z ^ 2, z ^ 3)/√2` of type `(3, 2)` on the
torus, is a torus knot, and it is knotted: no homeomorphism of the 3-sphere onto itself maps it
onto the great circle `z₂ = 0`. -/
theorem isTorusKnot_trefoil_and_knotted :
    IsTorusKnot (Knot.cliffordCurve 3 2) ∧
      ¬ ∃ e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        e '' Set.range (Knot.cliffordCurve 3 2) = {x | x.1 2 = 0 ∧ x.1 3 = 0} := by
  have hs : ∀ s : Circle, Knot.SphereTrefoil.curve s = Knot.cliffordCurve 3 2 s := by
    intro s
    have h2 : ((s ^ (2 : ℤ) : Circle) : ℂ) = (s : ℂ) ^ 2 := by
      rw [zpow_ofNat, Circle.coe_pow]
    have h3 : ((s ^ (3 : ℤ) : Circle) : ℂ) = (s : ℂ) ^ 3 := by
      rw [zpow_ofNat, Circle.coe_pow]
    apply Knot.sphere_ext_apply <;>
      simp only [Knot.cliffordCurve, Knot.cliffordMap, Knot.sphereMk_apply_zero,
        Knot.sphereMk_apply_one, Knot.sphereMk_apply_two, Knot.sphereMk_apply_three, h2, h3,
        Knot.cliffordRadius] <;>
      simp [Knot.SphereTrefoil.curve, Knot.SphereTrefoil.pt, div_eq_inv_mul]
  have hr : Set.range (Knot.cliffordCurve 3 2) = Set.range Knot.SphereTrefoil.curve := by
    congr 1
    funext s
    exact (hs s).symm
  refine ⟨(isTorusKnot_cliffordCurve_iff 3 2).2.2 ⟨1, -1, by norm_num⟩, ?_⟩
  rw [hr]
  exact Knot.SphereTrefoil.not_exists_homeomorph_image_range_curve

/-- Example. The curve of type `(1, 1)`, `z ↦ (z, z)/√2`, is a torus knot, and it is an unknot:
an ambient isotopy of the 3-sphere moves it onto the great circle `z₂ = 0`. -/
theorem isTorusKnot_cliffordCurve_one_one_and_unknot :
    IsTorusKnot (Knot.cliffordCurve 1 1) ∧
      Knot.AmbientIsotopic (Set.range (Knot.cliffordCurve 1 1))
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} := by
  refine ⟨(isTorusKnot_cliffordCurve_iff 1 1).2.2 isCoprime_one_left, ?_⟩
  rw [← Knot.tilt_image_greatCircle]
  exact (Knot.ambientIsotopic_tilt_image _ _).symm

/-- Example. The unknot: there is a map `z ↦ (z, 0)` of the circle onto the great circle
`z₂ = 0`, and it is a torus knot, although none of its points lies on the torus of the
definition. -/
theorem isTorusKnot_of_greatCircle :
    (∃ f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ z : Circle,
      (⟨(f z).1 0, (f z).1 1⟩ : ℂ) = z ∧ (f z).1 2 = 0 ∧ (f z).1 3 = 0) ∧
      ∀ f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, (∀ z : Circle,
        (⟨(f z).1 0, (f z).1 1⟩ : ℂ) = z ∧ (f z).1 2 = 0 ∧ (f z).1 3 = 0) →
        IsTorusKnot f ∧
          ∀ z, (f z).1 0 ^ 2 + (f z).1 1 ^ 2 ≠ (f z).1 2 ^ 2 + (f z).1 3 ^ 2 := by
  have hsq : ∀ z : Circle, (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 + 0 ^ 2 + 0 ^ 2 = 1 := fun z => by
    have := Knot.circle_re_sq_add_im_sq z
    linarith
  have hg : ∀ z : Circle,
      (⟨(Knot.sphereMk (z : ℂ).re (z : ℂ).im 0 0 (hsq z)).1 0,
        (Knot.sphereMk (z : ℂ).re (z : ℂ).im 0 0 (hsq z)).1 1⟩ : ℂ) = z ∧
      (Knot.sphereMk (z : ℂ).re (z : ℂ).im 0 0 (hsq z)).1 2 = 0 ∧
      (Knot.sphereMk (z : ℂ).re (z : ℂ).im 0 0 (hsq z)).1 3 = 0 := fun z =>
    ⟨by rw [Knot.sphereMk_apply_zero, Knot.sphereMk_apply_one], Knot.sphereMk_apply_two ..,
      Knot.sphereMk_apply_three ..⟩
  refine ⟨⟨fun z => Knot.sphereMk (z : ℂ).re (z : ℂ).im 0 0 (hsq z), hg⟩, fun f hf => ?_⟩
  have h0 : ∀ z, (f z).1 0 = (z : ℂ).re := fun z => congrArg Complex.re (hf z).1
  have h1 : ∀ z, (f z).1 1 = (z : ℂ).im := fun z => congrArg Complex.im (hf z).1
  have hfg : f = fun z : Circle => Knot.sphereMk (z : ℂ).re (z : ℂ).im 0 0 (hsq z) := by
    funext z
    exact Knot.sphere_ext_apply ((h0 z).trans (Knot.sphereMk_apply_zero ..).symm)
      ((h1 z).trans (Knot.sphereMk_apply_one ..).symm)
      ((hf z).2.1.trans (Knot.sphereMk_apply_two ..).symm)
      ((hf z).2.2.trans (Knot.sphereMk_apply_three ..).symm)
  have hcont : Continuous f := by
    rw [hfg]
    exact Knot.continuous_sphereMk (a := fun z : Circle => (z : ℂ).re)
      (b := fun z : Circle => (z : ℂ).im) (c := fun _ => 0) (d := fun _ => 0) (by fun_prop)
      (by fun_prop) continuous_const continuous_const _
  have hinj : Function.Injective f := by
    intro z w hzw
    apply Circle.ext
    rw [← (hf z).1, ← (hf w).1, hzw]
  have hrange : Set.range f =
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (hf z).2
    · rintro ⟨h2, h3⟩
      have h2' : x.1 2 = 0 := h2
      have h3' : x.1 3 = 0 := h3
      have hs := Knot.sum_sq_apply_sphere x
      rw [h2', h3'] at hs
      refine ⟨Knot.circleMk (x.1 0) (x.1 1) (by linarith), ?_⟩
      exact Knot.sphere_ext_apply ((h0 _).trans (Knot.circleMk_re ..))
        ((h1 _).trans (Knot.circleMk_im ..)) ((hf _).2.1.trans h2'.symm)
        ((hf _).2.2.trans h3'.symm)
  refine ⟨⟨hcont, hinj, ?_⟩, fun z => ?_⟩
  · rw [hrange]
    exact Knot.isTorusKnot_greatCircle.1
  · have hz := Knot.circle_re_sq_add_im_sq z
    rw [h0, h1, (hf z).2.1, (hf z).2.2, hz]
    norm_num

/-! ### Torus knots: non-examples -/

/-- Non-example. A constant map is not a torus knot. -/
theorem not_isTorusKnot_const (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsTorusKnot fun _ : Circle => x := fun h => by
  have h1 : (-1 : Circle) = 1 := h.isEmbedding.injective rfl
  have h2 := congrArg (fun z : Circle => (z : ℂ).re) h1
  norm_num at h2

/-- Non-example. The curve of type `(2, 2)`, `z ↦ (z ^ 2, z ^ 2)/√2`, lies on the torus of the
definition, but it takes the same value at `z` and at `-z`: it is not a torus knot. -/
theorem not_isTorusKnot_cliffordCurve_two_two :
    (∀ z : Circle, (Knot.cliffordCurve 2 2 z).1 0 ^ 2 + (Knot.cliffordCurve 2 2 z).1 1 ^ 2 =
        (Knot.cliffordCurve 2 2 z).1 2 ^ 2 + (Knot.cliffordCurve 2 2 z).1 3 ^ 2) ∧
      (∀ z : Circle, Knot.cliffordCurve 2 2 (-z) = Knot.cliffordCurve 2 2 z) ∧
      ¬ IsTorusKnot (Knot.cliffordCurve 2 2) := by
  refine ⟨fun z => ?_, fun z => ?_, fun h => ?_⟩
  · show (Knot.cliffordMap (z ^ (2 : ℤ)) (z ^ (2 : ℤ))).1 0 ^ 2 +
        (Knot.cliffordMap (z ^ (2 : ℤ)) (z ^ (2 : ℤ))).1 1 ^ 2 =
      (Knot.cliffordMap (z ^ (2 : ℤ)) (z ^ (2 : ℤ))).1 2 ^ 2 +
        (Knot.cliffordMap (z ^ (2 : ℤ)) (z ^ (2 : ℤ))).1 3 ^ 2
    rw [Knot.cliffordMap_sq_fst, Knot.cliffordMap_sq_snd]
  · show Knot.cliffordMap ((-z) ^ (2 : ℤ)) ((-z) ^ (2 : ℤ)) =
      Knot.cliffordMap (z ^ (2 : ℤ)) (z ^ (2 : ℤ))
    have h2 : (-z) ^ (2 : ℤ) = z ^ (2 : ℤ) := by
      rw [zpow_ofNat, zpow_ofNat, neg_sq]
    rw [h2]
  · have hc := (isTorusKnot_cliffordCurve_iff 2 2).2.1 h
    rw [Int.isCoprime_iff_gcd_eq_one] at hc
    norm_num at hc

/-- Non-example. A torus knot is a parametrised curve, not a set. Exchanging the points `1` and
`-1` of the circle before running through the curve of type `(1, 1)` gives an injective map with
the same image, which is a torus knot as a set; but this map is not continuous, and it is not a
torus knot. -/
theorem not_isTorusKnot_cliffordCurve_comp_swap [DecidableEq Circle] :
    Function.Injective (Knot.cliffordCurve 1 1 ∘ Equiv.swap (1 : Circle) (-1)) ∧
      Knot.IsTorusKnot (Set.range (Knot.cliffordCurve 1 1 ∘ Equiv.swap (1 : Circle) (-1))) ∧
      ¬ IsTorusKnot (Knot.cliffordCurve 1 1 ∘ Equiv.swap (1 : Circle) (-1)) := by
  have hc := Knot.isEmbedding_cliffordCurve (p := 1) (q := 1) isCoprime_one_left
  refine ⟨hc.injective.comp (Equiv.swap (1 : Circle) (-1)).injective, ?_, fun h => ?_⟩
  · rw [(Equiv.swap (1 : Circle) (-1)).surjective.range_comp]
    exact ((isTorusKnot_cliffordCurve_iff 1 1).2.2 isCoprime_one_left).2.2
  · have hσ : Continuous (Equiv.swap (1 : Circle) (-1)) :=
      hc.continuous_iff.2 h.isEmbedding.continuous
    have hne : (-1 : Circle) ≠ 1 := fun h => by
      have h' := congrArg (fun z : Circle => (z : ℂ).re) h
      norm_num at h'
    have : Nontrivial Circle := ⟨⟨1, -1, fun h => hne h.symm⟩⟩
    have hclosed : IsClosed {z : Circle | Equiv.swap (1 : Circle) (-1) z = z} :=
      isClosed_eq hσ continuous_id
    have hdense : Dense (Set.univ \ {1, -1} : Set Circle) :=
      dense_univ.sdiff_finite (Set.toFinite {1, -1})
    have hsub : (Set.univ \ {1, -1} : Set Circle) ⊆
        {z | Equiv.swap (1 : Circle) (-1) z = z} := fun z hz =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hz.2 (Or.inl h)) (fun h => hz.2 (Or.inr h))
    have h1 : Equiv.swap (1 : Circle) (-1) 1 = 1 :=
      (hclosed.closure_subset_iff.2 hsub) (hdense 1)
    rw [Equiv.swap_apply_left] at h1
    exact hne h1

/-! ### Satellite knots: the definition unfolded -/

namespace KnotTube

/-- Property. The definition unfolded, with the pattern as a curve: a map `f` of the circle into
the 3-sphere is a satellite knot exactly when it is the composite `e ∘ k` of a simple closed
curve `k` in the solid torus `S¹ × D²` whose image is a pattern, followed by an embedding `e` of
the solid torus in the sphere whose core circle `S¹ × {0}` goes to a non-trivial knot. -/
theorem isSatellite_iff_exists_comp
    (f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsSatellite f ↔
      ∃ (e : Circle × Metric.closedBall (0 : ℂ) 1 →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (k : Circle → Circle × Metric.closedBall (0 : ℂ) 1),
        IsEmbedding e ∧ Knot.IsKnotted (e '' {p | (p.2 : ℂ) = 0}) ∧ Continuous k ∧
          Function.Injective k ∧ Knot.IsPattern (Set.range k) ∧ f = e ∘ k := by
  constructor
  · rintro ⟨hc, hi, h⟩
    obtain ⟨e, P, he, hK, hP, hr⟩ := Knot.isSatellite_iff_exists_isEmbedding.1 h
    have hmem : ∀ z, ∃ p, p ∈ P ∧ e p = f z := fun z => by
      have hz : f z ∈ e '' P := hr ▸ Set.mem_range_self z
      exact hz
    choose k hkP hk using hmem
    have hf : f = e ∘ k := funext fun z => (hk z).symm
    have hrk : Set.range k = P := by
      apply Set.Subset.antisymm
      · rintro _ ⟨z, rfl⟩
        exact hkP z
      · intro p hp
        have hp' : e p ∈ Set.range f := hr ▸ Set.mem_image_of_mem e hp
        obtain ⟨z, hz⟩ := hp'
        exact ⟨z, he.injective ((hk z).trans hz)⟩
    refine ⟨e, k, he, hK, he.continuous_iff.2 (hf ▸ hc),
      Function.Injective.of_comp (f := e) (hf ▸ hi), hrk ▸ hP, hf⟩
  · rintro ⟨e, k, he, hK, hkc, hki, hP, rfl⟩
    exact ⟨he.continuous.comp hkc, he.injective.comp hki,
      Knot.isSatellite_iff_exists_isEmbedding.2
        ⟨e, Set.range k, he, hK, hP, Set.range_comp e k⟩⟩

/-- Property. The two notions of a satellite knot agree: a subset of the 3-sphere is a satellite
knot in the sense of `Knot.IsSatellite` exactly when it is the image of a map of the circle that
is a satellite knot. -/
theorem exists_isSatellite_range_eq_iff
    (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    (∃ f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsSatellite f ∧ Set.range f = K) ↔ Knot.IsSatellite K := by
  constructor
  · rintro ⟨f, ⟨-, -, h⟩, rfl⟩
    exact h
  · intro hK
    obtain ⟨φ⟩ := hK.nonempty_homeomorph_circle
    have hr : Set.range (fun z : Circle =>
        (φ.symm z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = K := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact (φ.symm z).2
      · intro hx
        refine ⟨φ ⟨x, hx⟩, ?_⟩
        show (φ.symm (φ ⟨x, hx⟩) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = x
        rw [Homeomorph.symm_apply_apply]
    exact ⟨fun z => (φ.symm z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      ⟨continuous_subtype_val.comp φ.symm.continuous,
        Subtype.val_injective.comp φ.symm.injective, by rw [hr]; exact hK⟩, hr⟩

/-! ### Satellite knots: properties -/

/-- Property. A satellite knot is a knot: a topological embedding of the circle in the
3-sphere. -/
theorem IsSatellite.isEmbedding {f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsSatellite f) : IsEmbedding f := by
  obtain ⟨hc, hi, -⟩ := h
  exact (hc.isClosedEmbedding hi).isEmbedding

/-- Property. A satellite knot is tame: it is the core circle of an embedded solid torus that is
a neighbourhood of it. -/
theorem IsSatellite.isTame_range {f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsSatellite f) : Knot.IsTame (Set.range f) :=
  h.2.2.isTame

/-- Property. The torus of a satellite knot. A satellite knot lies inside a tube around a knotted
companion, and the torus that bounds the tube lies in the complement of the knot: there is an
embedding `e` of the solid torus `S¹ × D²` in the sphere whose core circle goes to a non-trivial
knot, such that every point of the knot is in the image of the open solid torus `|w| < 1` and
none is in the image of the boundary torus `|w| = 1`. -/
theorem IsSatellite.exists_tube {f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsSatellite f) :
    ∃ e : Circle × Metric.closedBall (0 : ℂ) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding e ∧ Knot.IsKnotted (e '' {p | (p.2 : ℂ) = 0}) ∧
        (∀ z, f z ∈ e '' {p | ‖(p.2 : ℂ)‖ < 1}) ∧ ∀ z, f z ∉ e '' {p | ‖(p.2 : ℂ)‖ = 1} := by
  obtain ⟨e, he, hK, hsub⟩ := h.2.2.exists_isKnotted_subset
  refine ⟨e, he, hK, fun z => hsub ⟨z, rfl⟩, fun z hz => ?_⟩
  obtain ⟨p, hp, hpz⟩ := hsub ⟨z, rfl⟩
  obtain ⟨q, hq, hqz⟩ := hz
  have hpq : p = q := he.injective (hpz.trans hqz.symm)
  have hp' : ‖(p.2 : ℂ)‖ < 1 := hp
  have hq' : ‖(q.2 : ℂ)‖ = 1 := hq
  rw [hpq, hq'] at hp'
  exact lt_irrefl _ hp'

/-- Property. Every homeomorphism of the 3-sphere onto itself carries satellite knots to
satellite knots. -/
theorem IsSatellite.homeomorph_comp
    {f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : IsSatellite f)
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : IsSatellite (φ ∘ f) := by
  obtain ⟨hc, hi, hK⟩ := h
  refine ⟨φ.continuous.comp hc, φ.injective.comp hi, ?_⟩
  rw [Set.range_comp]
  exact hK.image_homeomorph φ

/-- Property. Equivalent knots are satellite knots together: if an ambient isotopy `G` of the
3-sphere, a continuous family of homeomorphisms starting at the identity, moves the knot `f` to
the knot `g`, then `f` is a satellite knot exactly when `g` is. -/
theorem isSatellite_iff_of_isotopy {f g : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (G : unitInterval → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hG : Continuous fun p : unitInterval × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      G p.1 p.2)
    (hG0 : G 0 = Homeomorph.refl (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hfg : ∀ z, G 1 (f z) = g z) : IsSatellite f ↔ IsSatellite g := by
  have hg : g = G 1 ∘ f := funext fun z => (hfg z).symm
  have hf : f = (G 1).symm ∘ g := by
    funext z
    rw [Function.comp_apply, ← hfg z, Homeomorph.symm_apply_apply]
  have hiso : Knot.AmbientIsotopic (Set.range f) (Set.range g) :=
    ⟨G, hG, hG0, by rw [hg, Set.range_comp]⟩
  constructor
  · rintro ⟨hc, hi, h⟩
    exact ⟨hg ▸ (G 1).continuous.comp hc, hg ▸ (G 1).injective.comp hi,
      h.of_ambientIsotopic hiso⟩
  · rintro ⟨hc, hi, h⟩
    exact ⟨hf ▸ (G 1).symm.continuous.comp hc, hf ▸ (G 1).symm.injective.comp hi,
      h.of_ambientIsotopic hiso.symm⟩

/-- Property. The mirror image of a satellite knot, under the reflection
`(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, x₂, -x₃)` of the 3-sphere, is a satellite knot. -/
theorem IsSatellite.mirror {f g : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsSatellite f)
    (hg : ∀ z, (g z).1 0 = (f z).1 0 ∧ (g z).1 1 = (f z).1 1 ∧ (g z).1 2 = (f z).1 2 ∧
      (g z).1 3 = -(f z).1 3) : IsSatellite g := by
  have hgf : g = Knot.sphereMirror ∘ f := by
    funext z
    obtain ⟨h0, h1, h2, h3⟩ := hg z
    obtain ⟨e0, e1, e2, e3⟩ := Knot.sphereMirror_apply (f z)
    exact Knot.sphere_ext_apply (h0.trans e0.symm) (h1.trans e1.symm) (h2.trans e2.symm)
      (h3.trans e3.symm)
  rw [hgf]
  exact h.homeomorph_comp Knot.sphereMirror

/-- Property. Being a satellite knot does not depend on the parametrisation: a satellite knot
composed with a homeomorphism of the circle is a satellite knot. -/
theorem IsSatellite.comp_homeomorph
    {f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : IsSatellite f)
    (e : Circle ≃ₜ Circle) : IsSatellite (f ∘ e) := by
  obtain ⟨hc, hi, hK⟩ := h
  refine ⟨hc.comp e.continuous, hi.comp e.injective, ?_⟩
  rwa [e.surjective.range_comp]

/-- Property. The reverse of a satellite knot, the same curve run through in the opposite
direction, is a satellite knot. -/
theorem IsSatellite.reverse {f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsSatellite f) : IsSatellite fun z : Circle => f z⁻¹ :=
  h.comp_homeomorph (Homeomorph.inv Circle)

end KnotTube

namespace KnotTube

open Knot.Pattern

/-! ### Satellite knots: examples -/

/-- Property. A tube around the trefoil carries patterns to satellite knots: the tube
`(s, w) ↦ (s² (1 + w / 2), s³)`, pushed radially to the sphere, is a tube around the trefoil
`s ↦ (s², s³) / √2`, and the composite of a simple closed curve `k` of the solid torus whose
image is a pattern with this tube is a satellite knot. -/
theorem isSatellite_trefoilTube_comp {k : Circle → Circle × Metric.closedBall (0 : ℂ) 1}
    (hk : Continuous k) (hki : Function.Injective k) (hP : Knot.IsPattern (Set.range k)) :
    IsSatellite fun z : Circle => Knot.SphereTrefoil.tube (k z) := by
  refine ⟨Knot.SphereTrefoil.continuous_tube.comp hk, Knot.SphereTrefoil.injective_tube.comp hki,
    Knot.isSatellite_iff_exists_isEmbedding.2
      ⟨Knot.SphereTrefoil.tube, Set.range k, Knot.SphereTrefoil.isEmbedding_tube, ?_, hP,
        Set.range_comp Knot.SphereTrefoil.tube k⟩⟩
  rw [Knot.SphereTrefoil.tube_image_core, Knot.SphereTrefoil.range_curve_eq_setOf]
  exact Knot.isKnotted_trefoil

/-- Example. Cables of the trefoil.  The curve `z ↦ (zⁿ, z / 2)` of the solid torus winds `n`
times around it, and the tube around the trefoil carries it to the curve that sends `z` to the
point of the sphere that is a positive multiple of `(z²ⁿ (1 + z / 4), z³ⁿ)`.  This curve runs `n`
times along the trefoil and once around it, and it is a satellite knot for every integer `n`
other than `0`, `1` and `-1`. -/
theorem isSatellite_trefoilCable {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ -1) :
    (∀ z : Circle, ∃ c : ℝ, 0 < c ∧
      (⟨(Knot.SphereTrefoil.tube (windingCurve n z)).1 0,
          (Knot.SphereTrefoil.tube (windingCurve n z)).1 1⟩ : ℂ) =
        c * ((z : ℂ) ^ (2 * n) * (1 + (z : ℂ) / 4)) ∧
      (⟨(Knot.SphereTrefoil.tube (windingCurve n z)).1 2,
          (Knot.SphereTrefoil.tube (windingCurve n z)).1 3⟩ : ℂ) = c * (z : ℂ) ^ (3 * n)) ∧
      IsSatellite fun z : Circle => Knot.SphereTrefoil.tube (windingCurve n z) := by
  refine ⟨fun z => ?_, isSatellite_trefoilTube_comp (continuous_windingCurve n)
    (injective_windingCurve n) ?_⟩
  · obtain ⟨c, hc, e1, e2⟩ := (Knot.SphereTrefoil.tube_eq_iff (windingCurve n z) _).1 rfl
    have p2 : (((z ^ n : Circle) : ℂ)) ^ 2 = (z : ℂ) ^ (2 * n) := by
      rw [Circle.coe_zpow, ← zpow_natCast, ← zpow_mul, mul_comm]
      rfl
    have p3 : (((z ^ n : Circle) : ℂ)) ^ 3 = (z : ℂ) ^ (3 * n) := by
      rw [Circle.coe_zpow, ← zpow_natCast, ← zpow_mul, mul_comm]
      rfl
    have hw : ((windingCurve n z).2 : ℂ) = (z : ℂ) / 2 := rfl
    refine ⟨c, hc, ?_, ?_⟩
    · rw [e1, windingCurve_fst, p2, hw]
      ring
    · rw [e2, windingCurve_fst, p3]
  · rw [range_windingCurve_eq_setOf]
    exact Knot.isPattern_windingCurve h0 h1 h2

/-- Property. A satellite knot may lie in a ball of the 3-sphere: the ball that its pattern must
avoid is a ball of the solid torus.  The cable of the trefoil that winds `n` times along it,
`n ≠ 0, 1, -1`, is a satellite knot, and some embedding `b` of the closed unit ball of `ℝ³` in
the sphere has every point of the cable in the image of the open unit ball. -/
theorem isSatellite_trefoilCable_and_exists_ball {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ -1) :
    IsSatellite (fun z : Circle => Knot.SphereTrefoil.tube (windingCurve n z)) ∧
      ∃ b : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        IsEmbedding b ∧ ∀ z : Circle, Knot.SphereTrefoil.tube (windingCurve n z) ∈
          b '' {y | ‖(y : EuclideanSpace ℝ (Fin 3))‖ < 1} := by
  refine ⟨(isSatellite_trefoilCable h0 h1 h2).2, ?_⟩
  obtain ⟨b, hb, hsub⟩ := Knot.SphereTrefoil.liesInBall_range_tube_comp (windingCurve n)
  exact ⟨b, hb, fun z => hsub ⟨z, rfl⟩⟩

/-- Example. A satellite knot whose pattern does not wind around the solid torus, of the kind of
the Whitehead doubles.  The clasp curve `z ↦ (exp (3π/2 · c), (s / 2) · exp (3π/8 · c))` of the
solid torus, where `c` and `s` are the real and imaginary parts of `z`, is a thin loop whose two
ends hook into each other, and the tube around the trefoil carries it to the curve that sends
`z` to the point of the sphere that is a positive multiple of `(ζ² (1 + (s / 4) η), ζ³)`, where
`ζ = exp (3π/2 · c)` and `η = exp (3π/8 · c)`.  This curve is a satellite knot. -/
theorem isSatellite_trefoilClasp :
    (∀ z : Circle, ∃ r : ℝ, 0 < r ∧
      (⟨(Knot.SphereTrefoil.tube (claspCurve z)).1 0,
          (Knot.SphereTrefoil.tube (claspCurve z)).1 1⟩ : ℂ) =
        r * ((Circle.exp (3 * Real.pi / 2 * (z : ℂ).re) : ℂ) ^ 2 *
          (1 + (((z : ℂ).im / 4 : ℝ) : ℂ) * (Circle.exp (3 * Real.pi / 8 * (z : ℂ).re) : ℂ))) ∧
      (⟨(Knot.SphereTrefoil.tube (claspCurve z)).1 2,
          (Knot.SphereTrefoil.tube (claspCurve z)).1 3⟩ : ℂ) =
        r * (Circle.exp (3 * Real.pi / 2 * (z : ℂ).re) : ℂ) ^ 3) ∧
      IsSatellite fun z : Circle => Knot.SphereTrefoil.tube (claspCurve z) := by
  refine ⟨fun z => ?_, isSatellite_trefoilTube_comp continuous_claspCurve injective_claspCurve ?_⟩
  · obtain ⟨r, hr, e1, e2⟩ := (Knot.SphereTrefoil.tube_eq_iff (claspCurve z) _).1 rfl
    refine ⟨r, hr, ?_, ?_⟩
    · rw [e1, claspCurve_fst, claspCurve_snd]
      push_cast
      ring
    · rw [e2, claspCurve_fst]
  · rw [range_claspCurve_eq_setOf]
    exact Knot.isPattern_claspKnot

/-- Example. A satellite knot whose pattern winds once around the solid torus, of the kind of the
connected sums.  The knotted core `z ↦ (u / ‖u‖, z³ / (2 ‖u‖))` of the solid torus, where
`u = 3 z² - 2 z̄² + 2 z³`, is the core with a trefoil tied in it, and the tube around the trefoil
carries it to the curve that sends `z` to the point of the sphere that is a positive multiple of
`(u² (‖u‖ + z³ / 4), u³)`.  This curve, the trefoil with a second trefoil tied in it, is a
satellite knot. -/
theorem isSatellite_trefoilKnottedCore :
    (∀ (z : Circle) (u : ℂ),
      u = 3 * (z : ℂ) ^ 2 - 2 * (starRingEnd ℂ (z : ℂ)) ^ 2 + 2 * (z : ℂ) ^ 3 →
      ∃ c : ℝ, 0 < c ∧
        (⟨(Knot.SphereTrefoil.tube (knottedCoreCurve z)).1 0,
            (Knot.SphereTrefoil.tube (knottedCoreCurve z)).1 1⟩ : ℂ) =
          c * (u ^ 2 * ((‖u‖ : ℂ) + (z : ℂ) ^ 3 / 4)) ∧
        (⟨(Knot.SphereTrefoil.tube (knottedCoreCurve z)).1 2,
            (Knot.SphereTrefoil.tube (knottedCoreCurve z)).1 3⟩ : ℂ) = c * u ^ 3) ∧
      IsSatellite fun z : Circle => Knot.SphereTrefoil.tube (knottedCoreCurve z) := by
  refine ⟨fun z u hu => ?_, isSatellite_trefoilTube_comp continuous_knottedCoreCurve ?_ ?_⟩
  · have hu' : u = knottedCoreAux z := hu
    subst hu'
    obtain ⟨c, hc, e1, e2⟩ := (Knot.SphereTrefoil.tube_eq_iff (knottedCoreCurve z) _).1 rfl
    have hu0 := knottedCoreAux_ne_zero z
    have hn : (‖knottedCoreAux z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu0)
    have hpos : 0 < ‖knottedCoreAux z‖ := norm_pos_iff.2 hu0
    refine ⟨c / ‖knottedCoreAux z‖ ^ 3, by positivity, ?_, ?_⟩
    · rw [e1, knottedCoreCurve_fst, knottedCoreCurve_snd, coe_direction hu0]
      push_cast
      field_simp
      ring
    · rw [e2, knottedCoreCurve_fst, coe_direction hu0]
      push_cast
      field_simp
  · intro z z' h
    have hc : Knot.SphereTrefoil.curve z = Knot.SphereTrefoil.curve z' := by
      rw [← knottedCoreTube_knottedCoreCurve, ← knottedCoreTube_knottedCoreCurve, h]
    have h2 : (z : ℂ) ^ 2 = (z' : ℂ) ^ 2 := by
      rw [← Knot.SphereTrefoil.zOne_curve, ← Knot.SphereTrefoil.zOne_curve, hc]
    have h3 : (z : ℂ) ^ 3 = (z' : ℂ) ^ 3 := by
      rw [← Knot.SphereTrefoil.zTwo_curve, ← Knot.SphereTrefoil.zTwo_curve, hc]
    have hz : (z : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Circle.coe_ne_zero z)
    apply Circle.ext
    have h4 : (z : ℂ) ^ 2 * (z : ℂ) = (z : ℂ) ^ 2 * (z' : ℂ) := by
      calc (z : ℂ) ^ 2 * (z : ℂ) = (z : ℂ) ^ 3 := by ring
        _ = (z' : ℂ) ^ 3 := h3
        _ = (z' : ℂ) ^ 2 * (z' : ℂ) := by ring
        _ = (z : ℂ) ^ 2 * (z' : ℂ) := by rw [h2]
    exact mul_left_cancel₀ hz h4
  · rw [range_knottedCoreCurve_eq_setOf]
    exact Knot.isPattern_knottedCore

/-! ### Satellite knots: non-examples -/

/-- Non-example. A constant map is not a satellite knot. -/
theorem not_isSatellite_const (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsSatellite fun _ : Circle => x := fun h => by
  have h1 : (-1 : Circle) = 1 := h.isEmbedding.injective rfl
  have h2 := congrArg (fun z : Circle => (z : ℂ).re) h1
  norm_num at h2

/-- Non-example. A simple closed curve need not be a satellite knot: the wild knot, an embedding of
the circle in the sphere whose image has no tube, is not one. -/
theorem exists_isEmbedding_not_isSatellite :
    ∃ f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding f ∧ ¬ IsSatellite f :=
  Knot.exists_isEmbedding_circle_not_isTame.imp fun _ h => ⟨h.1, fun hf => h.2 hf.isTame_range⟩

/-- Non-example. The cable of the trefoil with `n = 2`, run through twice: the map that sends `z`
to the point of the cable with parameter `z²` is continuous, and its image is the cable, a
satellite knot as a set; but it takes the same value at `z` and at `-z`, and it is not a
satellite knot. -/
theorem not_isSatellite_trefoilCable_comp_sq :
    Continuous (fun z : Circle => Knot.SphereTrefoil.tube (windingCurve 2 (z ^ 2))) ∧
      Knot.IsSatellite
        (Set.range fun z : Circle => Knot.SphereTrefoil.tube (windingCurve 2 (z ^ 2))) ∧
      (∀ z : Circle, Knot.SphereTrefoil.tube (windingCurve 2 ((-z) ^ 2)) =
        Knot.SphereTrefoil.tube (windingCurve 2 (z ^ 2))) ∧
      ¬ IsSatellite fun z : Circle => Knot.SphereTrefoil.tube (windingCurve 2 (z ^ 2)) := by
  have hcable := (isSatellite_trefoilCable (n := 2) (by norm_num) (by norm_num) (by norm_num)).2
  have hr : (Set.range fun z : Circle => Knot.SphereTrefoil.tube (windingCurve 2 (z ^ 2))) =
      Set.range fun z : Circle => Knot.SphereTrefoil.tube (windingCurve 2 z) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z ^ 2, rfl⟩
    · rintro ⟨w, rfl⟩
      refine ⟨Circle.exp (Complex.arg (w : ℂ) / 2), ?_⟩
      have hw : Circle.exp (Complex.arg (w : ℂ) / 2) ^ 2 = w := by
        rw [sq, ← Circle.exp_add, add_halves, Circle.exp_arg]
      show Knot.SphereTrefoil.tube (windingCurve 2 (Circle.exp (Complex.arg (w : ℂ) / 2) ^ 2)) =
        Knot.SphereTrefoil.tube (windingCurve 2 w)
      rw [hw]
  refine ⟨Knot.SphereTrefoil.continuous_tube.comp
    ((continuous_windingCurve 2).comp (continuous_pow 2)), hr ▸ hcable.2.2, fun z => ?_,
    fun h => ?_⟩
  · rw [neg_sq]
  · have h1 : (-1 : Circle) = 1 := h.isEmbedding.injective (by
      show Knot.SphereTrefoil.tube (windingCurve 2 ((-1 : Circle) ^ 2)) =
        Knot.SphereTrefoil.tube (windingCurve 2 ((1 : Circle) ^ 2))
      rw [neg_sq])
    have h2 := congrArg (fun z : Circle => (z : ℂ).re) h1
    norm_num at h2

/-- Non-example. A satellite knot is a parametrised curve, not a set. Exchanging the points `1`
and `-1` of the circle before running through the cable of the trefoil with `n = 2` gives an
injective map with the same image, which is a satellite knot as a set; but this map is not
continuous, and it is not a satellite knot. -/
theorem not_isSatellite_trefoilCable_comp_swap [DecidableEq Circle] :
    Function.Injective ((fun z : Circle => Knot.SphereTrefoil.tube (windingCurve 2 z)) ∘
        Equiv.swap (1 : Circle) (-1)) ∧
      Knot.IsSatellite (Set.range ((fun z : Circle => Knot.SphereTrefoil.tube (windingCurve 2 z)) ∘
        Equiv.swap (1 : Circle) (-1))) ∧
      ¬ IsSatellite ((fun z : Circle => Knot.SphereTrefoil.tube (windingCurve 2 z)) ∘
        Equiv.swap (1 : Circle) (-1)) := by
  have hcable := (isSatellite_trefoilCable (n := 2) (by norm_num) (by norm_num) (by norm_num)).2
  have hc := hcable.isEmbedding
  refine ⟨hc.injective.comp (Equiv.swap (1 : Circle) (-1)).injective, ?_, fun h => ?_⟩
  · rw [(Equiv.swap (1 : Circle) (-1)).surjective.range_comp]
    exact hcable.2.2
  · have hσ : Continuous (Equiv.swap (1 : Circle) (-1)) :=
      hc.continuous_iff.2 h.isEmbedding.continuous
    have hne : (-1 : Circle) ≠ 1 := fun h => by
      have h' := congrArg (fun z : Circle => (z : ℂ).re) h
      norm_num at h'
    have : Nontrivial Circle := ⟨⟨1, -1, fun h => hne h.symm⟩⟩
    have hclosed : IsClosed {z : Circle | Equiv.swap (1 : Circle) (-1) z = z} :=
      isClosed_eq hσ continuous_id
    have hdense : Dense (Set.univ \ {1, -1} : Set Circle) :=
      dense_univ.sdiff_finite (Set.toFinite {1, -1})
    have hsub : (Set.univ \ {1, -1} : Set Circle) ⊆
        {z | Equiv.swap (1 : Circle) (-1) z = z} := fun z hz =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hz.2 (Or.inl h)) (fun h => hz.2 (Or.inr h))
    have h1 : Equiv.swap (1 : Circle) (-1) 1 = 1 :=
      (hclosed.closure_subset_iff.2 hsub) (hdense 1)
    rw [Equiv.swap_apply_left] at h1
    exact hne h1

end KnotTube

end
