/-
Tests for coarse equivalence, the unknot of the 3-sphere and ambient isotopy.
-/
import Canon.Topology.Knot.Sphere.Equivalence
import Canon.Knot.Ambient.Sanity
import Canon.Knot.PiecewiseLinear.Sanity
import Canon.Knot.SphereUnknot.Sanity
import Canon.Lemmas.Knot.StandardTube
import Canon.Lemmas.Knot.SphereTrefoil
import Canon.Lemmas.Knot.TameOfTube
import Canon.Lemmas.PiecewiseLinear.Push

/-!
# Tests for `SphereKnot.CoarseEquivalent`, `SphereKnot.IsUnknot`, `SphereKnot.AmbientIsotopic`

Coarse equivalence: it is the relation `Knot.CoarseEquivalent`; it is an equivalence relation;
coarsely equivalent subsets are homeomorphic, have homeomorphic complements and are connected
together; the left-handed and the right-handed trefoil knots of the 3-sphere are coarsely
equivalent, by a reflection; a circle is not coarsely equivalent to two circles, and the trefoil
knot of the 3-sphere is not coarsely equivalent to the great circle.

The unknot: the plane circle `SphereKnot.greatCircle` is an unknot, and its image is the great
circle `x₂ = x₃ = 0`; a map of the circle is an unknot exactly when it is continuous and
injective and its image is coarsely equivalent to the great circle, and then its image is a tame
knot; the notion does not depend on the great circle chosen, and it is invariant under
homeomorphisms of the sphere and of the circle; the trefoil curve has a tube but is not an unknot,
and neither a constant map nor the great circle run twice is an unknot.

Ambient isotopy: it is the relation `Knot.PLAmbientIsotopic`; it is an equivalence relation; the
isotopy may start at the identity; it implies coarse equivalence and continuous ambient isotopy;
a push moves a square knot onto another one; it relates piecewise linear knots to piecewise linear
knots only; the empty link is isotopic to itself alone, a knot is not isotopic to a link of two
components, and the trefoil knot is not isotopic to the great circle.
-/

namespace SphereKnot

open Metric

/-! ### Coarse equivalence -/

section CoarseEquivalent

variable {M : Type*} [TopologicalSpace M]

/-- Link. Coarse equivalence of subsets is the relation `Knot.CoarseEquivalent`. -/
theorem coarseEquivalent_iff_knot_coarseEquivalent {L₁ L₂ : Set M} :
    CoarseEquivalent L₁ L₂ ↔ Knot.CoarseEquivalent L₁ L₂ :=
  Iff.rfl

/-- Property. Two subsets are coarsely equivalent exactly when a map of the space to itself that
is a homeomorphism carries the first onto the second. -/
theorem coarseEquivalent_iff_exists_isHomeomorph {L₁ L₂ : Set M} :
    CoarseEquivalent L₁ L₂ ↔ ∃ f : M → M, IsHomeomorph f ∧ f '' L₁ = L₂ :=
  ⟨fun ⟨f, hf⟩ => ⟨f, f.isHomeomorph, hf⟩, fun ⟨_, hf, h⟩ => ⟨hf.homeomorph, h⟩⟩

/-- Property. Coarse equivalence is an equivalence relation on the subsets of a space. -/
theorem coarseEquivalent_equivalence : Equivalence (CoarseEquivalent (M := M)) :=
  Knot.coarseEquivalent_equivalence

/-- Property. The image of a subset under a homeomorphism of the space is coarsely equivalent to
it, whether or not the homeomorphism preserves an orientation. -/
theorem coarseEquivalent_image (f : M ≃ₜ M) (L : Set M) : CoarseEquivalent L (f '' L) :=
  ⟨f, rfl⟩

/-- Property. Coarsely equivalent subsets are homeomorphic. -/
theorem CoarseEquivalent.nonempty_homeomorph {L₁ L₂ : Set M} (h : CoarseEquivalent L₁ L₂) :
    Nonempty (L₁ ≃ₜ L₂) :=
  Knot.nonempty_homeomorph_of_coarseEquivalent h

/-- Property. Coarsely equivalent subsets have homeomorphic complements. -/
theorem CoarseEquivalent.nonempty_homeomorph_compl {L₁ L₂ : Set M}
    (h : CoarseEquivalent L₁ L₂) : Nonempty ((L₁ᶜ : Set M) ≃ₜ (L₂ᶜ : Set M)) :=
  Knot.nonempty_homeomorph_compl_of_coarseEquivalent h

/-- Property. A subset coarsely equivalent to a connected one is connected: a link equivalent to
a knot is a knot. -/
theorem CoarseEquivalent.isConnected {L₁ L₂ : Set M} (h : CoarseEquivalent L₁ L₂)
    (h₁ : IsConnected L₁) : IsConnected L₂ :=
  Knot.isConnected_of_coarseEquivalent h h₁

/-- Property. A coarse equivalence of links matches their components: for every point `x` of
`L₁` there is a point `y` of `L₂` such that the component of `x` in `L₁` is coarsely equivalent to
the component of `y` in `L₂`, and the rest of `L₁` to the rest of `L₂`. -/
theorem CoarseEquivalent.exists_connectedComponentIn {L₁ L₂ : Set M}
    (h : CoarseEquivalent L₁ L₂) {x : M} (hx : x ∈ L₁) :
    ∃ y ∈ L₂, CoarseEquivalent (connectedComponentIn L₁ x) (connectedComponentIn L₂ y) ∧
      CoarseEquivalent (L₁ \ connectedComponentIn L₁ x) (L₂ \ connectedComponentIn L₂ y) :=
  Knot.exists_coarseEquivalent_connectedComponentIn h hx

/-- Example. The left-handed and the right-handed trefoil knots of the 3-sphere are coarsely
equivalent: a reflection of the sphere, which reverses its orientation, maps the first onto the
second. -/
theorem coarseEquivalent_leftTrefoil_rightTrefoil :
    CoarseEquivalent Knot.leftTrefoil.toSphere.carrier Knot.rightTrefoil.toSphere.carrier :=
  Knot.coarseEquivalent_toSphere_leftTrefoil_rightTrefoil

/-- Example. In the 3-sphere the great circle `x₂ = x₃ = 0` is coarsely equivalent to the great
circle `x₀ = x₁ = 0`, a different subset. -/
theorem coarseEquivalent_greatCircle_dual :
    CoarseEquivalent
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 1 = 0} :=
  Knot.coarseEquivalent_sphereUnknot_dual

/-- Non-example. A knot is not coarsely equivalent to a link of two components: the round circle
`t ↦ (cos t, sin t, 0)` of `ℝ³` is not coarsely equivalent to its union with the round circle
`t ↦ (5 + cos t, sin t, 0)`. -/
theorem not_coarseEquivalent_circle_two_circles :
    ¬ CoarseEquivalent
      (Set.range fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3)))
      (Set.range (fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))) ∪
        Set.range fun t : ℝ => (!₂[5 + Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))) :=
  Knot.not_coarseEquivalent_circle_two_circles

/-- Non-example. The trefoil knot `s ↦ (s², s³) / √2` on the Clifford torus of the 3-sphere is
not coarsely equivalent to the great circle `x₂ = x₃ = 0`, although the two subsets are
homeomorphic: the fundamental group of the complement of the trefoil is not commutative. -/
theorem not_coarseEquivalent_trefoil_greatCircle :
    ¬ CoarseEquivalent (Set.range Knot.SphereTrefoil.curve)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} :=
  Knot.SphereTrefoil.not_exists_homeomorph_image_range_curve

/-- Non-example. A point of the real line is not coarsely equivalent to a pair of points, nor a
pair of points to a point. -/
theorem not_coarseEquivalent_singleton_pair :
    ¬ CoarseEquivalent ({0} : Set ℝ) {0, 1} ∧ ¬ CoarseEquivalent ({0, 1} : Set ℝ) {0} := by
  constructor
  · rintro ⟨f, hf⟩
    have h1 : (1 : ℝ) ∈ f '' ({0} : Set ℝ) := hf ▸ Or.inr rfl
    have h0 : (0 : ℝ) ∈ f '' ({0} : Set ℝ) := hf ▸ Or.inl rfl
    rw [Set.image_singleton, Set.mem_singleton_iff] at h0 h1
    exact one_ne_zero (h1.trans h0.symm)
  · rintro ⟨f, hf⟩
    have h0 : f 0 ∈ ({0} : Set ℝ) := hf ▸ Set.mem_image_of_mem f (Or.inl rfl)
    have h1 : f 1 ∈ ({0} : Set ℝ) := hf ▸ Set.mem_image_of_mem f (Or.inr rfl)
    rw [Set.mem_singleton_iff] at h0 h1
    exact zero_ne_one (f.injective (h0.trans h1.symm))

end CoarseEquivalent

/-! ### The unknot -/

/-- Value. The coordinates of the point of the plane circle at `ζ` are `(Re ζ, Im ζ, 0, 0)`. -/
theorem coe_greatCircle (ζ : Circle) :
    (greatCircle ζ : EuclideanSpace ℝ (Fin 4)) = !₂[(ζ : ℂ).re, (ζ : ℂ).im, 0, 0] :=
  rfl

/-- Value. The image of the plane circle is the great circle of the points of the sphere whose
last two coordinates vanish. -/
theorem range_greatCircle :
    Set.range greatCircle = {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} := by
  ext x
  constructor
  · rintro ⟨ζ, rfl⟩
    simp [greatCircle]
  · rintro ⟨h2, h3⟩
    have hx : ‖(x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by simp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, h2, h3] at hx
    have hmem : (⟨x.1 0, x.1 1⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm]
      have h1 : ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        linarith
      nlinarith [norm_nonneg (⟨x.1 0, x.1 1⟩ : ℂ)]
    refine ⟨⟨⟨x.1 0, x.1 1⟩, hmem⟩, Subtype.ext ?_⟩
    ext i
    fin_cases i <;> simp [greatCircle, h2, h3]

/-- Link. The image of the plane circle is the unknot `Knot.sphereUnknot` of the 3-sphere. -/
theorem range_greatCircle_eq_sphereUnknot : Set.range greatCircle = Knot.sphereUnknot :=
  range_greatCircle

/-- Property. The plane circle is continuous. -/
theorem continuous_greatCircle : Continuous greatCircle := by
  unfold greatCircle
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- Property. The plane circle is injective. -/
theorem injective_greatCircle : Function.Injective greatCircle := by
  intro ζ ξ h
  have h0 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    (x : EuclideanSpace ℝ (Fin 4)) 0) h
  have h1 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    (x : EuclideanSpace ℝ (Fin 4)) 1) h
  simp only [coe_greatCircle] at h0 h1
  exact Circle.coe_injective (Complex.ext (by simpa using h0) (by simpa using h1))

/-- Value. The standard tube of the great circle has the plane circle as its core. -/
theorem sphereTube_zero (ζ : Circle) :
    Knot.sphereTube (ζ, ⟨0, mem_closedBall_self zero_le_one⟩) = greatCircle ζ := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [Knot.sphereTube, Knot.tubeRadius, greatCircle]

/-- Example. The plane circle is an unknot: the standard tube of the great circle has it as its
core. -/
theorem isUnknot_greatCircle : IsUnknot greatCircle :=
  ⟨⟨Knot.sphereTube,
    (Knot.continuous_sphereTube.isClosedEmbedding Knot.injective_sphereTube).isEmbedding,
    sphereTube_zero⟩, Homeomorph.refl _, Set.image_id _⟩

/-- Property. A map of the circle into the 3-sphere is an unknot exactly when it is continuous
and injective and some homeomorphism of the sphere maps its image onto the great circle
`x₂ = x₃ = 0`: the tube of the great circle is carried back along the homeomorphism. -/
theorem isUnknot_iff_continuous_injective {f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    IsUnknot f ↔ Continuous f ∧ Function.Injective f ∧
      CoarseEquivalent (Set.range f) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} := by
  rw [← range_greatCircle]
  constructor
  · rintro ⟨⟨φ, hφ, hφ0⟩, hc⟩
    have hf : f = φ ∘ fun z => (z, ⟨0, mem_closedBall_self zero_le_one⟩) :=
      funext fun z => (hφ0 z).symm
    refine ⟨?_, ?_, hc⟩
    · rw [hf]
      exact hφ.continuous.comp (by fun_prop)
    · rw [hf]
      exact hφ.injective.comp fun z z' h => (Prod.mk.inj h).1
  · rintro ⟨hc, hi, h, hh⟩
    have hg : Topology.IsEmbedding greatCircle :=
      (continuous_greatCircle.isClosedEmbedding injective_greatCircle).isEmbedding
    have hmem : ∀ z, h (f z) ∈ Set.range greatCircle := fun z =>
      hh ▸ Set.mem_image_of_mem h (Set.mem_range_self z)
    choose σ hσ using hmem
    have hσc : Continuous σ := by
      rw [hg.continuous_iff]
      have hcomp : greatCircle ∘ σ = h ∘ f := funext hσ
      rw [hcomp]
      exact h.continuous.comp hc
    have hσi : Function.Injective σ := fun z z' hzz' =>
      hi (h.injective (by rw [← hσ z, ← hσ z', hzz']))
    have h1 : Topology.IsEmbedding
        (fun p : Circle × closedBall (0 : ℂ) 1 => (σ p.1, p.2)) :=
      (Continuous.isClosedEmbedding (by fun_prop) fun p q hpq =>
        Prod.ext (hσi (Prod.mk.inj hpq).1) (Prod.mk.inj hpq).2).isEmbedding
    refine ⟨⟨fun p => h.symm (Knot.sphereTube (σ p.1, p.2)), ?_, fun z => ?_⟩, h, hh⟩
    · exact h.symm.isEmbedding.comp
        ((Knot.continuous_sphereTube.isClosedEmbedding
          Knot.injective_sphereTube).isEmbedding.comp h1)
    · simp only
      rw [sphereTube_zero, hσ, h.symm_apply_apply]

/-- Link. For a continuous injective map of the circle, to be an unknot is for the image to be
coarsely equivalent, in the sense of `Knot.CoarseEquivalent`, to the unknot
`Knot.sphereUnknot`. -/
theorem isUnknot_iff_knot_coarseEquivalent_sphereUnknot
    {f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    IsUnknot f ↔ Continuous f ∧ Function.Injective f ∧
      Knot.CoarseEquivalent (Set.range f) Knot.sphereUnknot :=
  isUnknot_iff_continuous_injective

/-- Property. The image of an unknot is a tame knot of the 3-sphere: the tube is a neighbourhood
of its core. -/
theorem IsUnknot.isTame {f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hf : IsUnknot f) :
    Knot.IsTame (Set.range f) := by
  obtain ⟨⟨φ, hφ, hφ0⟩, -⟩ := hf
  refine Knot.IsTame.of_isEmbedding hφ ?_
  ext x
  constructor
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    have hw' : w = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hw
    rw [hw', hφ0]
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(z, ⟨0, mem_closedBall_self zero_le_one⟩), rfl, hφ0 z⟩

/-- Property. The choice of the great circle is harmless: a map is an unknot exactly when it is
continuous and injective and its image is coarsely equivalent to the great circle of the points
`cos t • u + sin t • v`, for any orthonormal pair `u`, `v` of `ℝ⁴`. -/
theorem isUnknot_iff_coarseEquivalent_greatCircle
    {f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {u v : EuclideanSpace ℝ (Fin 4)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) :
    IsUnknot f ↔ Continuous f ∧ Function.Injective f ∧
      CoarseEquivalent (Set.range f) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∃ t : ℝ, (x : EuclideanSpace ℝ (Fin 4)) = Real.cos t • u + Real.sin t • v} := by
  have h := Knot.coarseEquivalent_sphereUnknot_greatCircle hu hv huv
  rw [isUnknot_iff_continuous_injective]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h' => coarseEquivalent_equivalence.trans h' h,
      fun h' => coarseEquivalent_equivalence.trans h' (coarseEquivalent_equivalence.symm h)⟩

/-- Property. A homeomorphism of the 3-sphere, whether or not it preserves the orientation,
carries unknots to unknots. -/
theorem IsUnknot.homeomorph_comp {f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hf : IsUnknot f)
    (h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsUnknot (h ∘ f) := by
  rw [isUnknot_iff_continuous_injective] at hf ⊢
  obtain ⟨hc, hi, hf⟩ := hf
  refine ⟨h.continuous.comp hc, h.injective.comp hi, ?_⟩
  rw [Set.range_comp]
  exact coarseEquivalent_equivalence.trans
    (coarseEquivalent_equivalence.symm ⟨h, rfl⟩) hf

/-- Property. To be an unknot does not depend on the parametrisation: an unknot composed with a
homeomorphism of the circle, for instance with the inversion that reverses its direction, is an
unknot. -/
theorem IsUnknot.comp_homeomorph {f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hf : IsUnknot f) (σ : Circle ≃ₜ Circle) : IsUnknot (f ∘ σ) := by
  rw [isUnknot_iff_continuous_injective] at hf ⊢
  obtain ⟨hc, hi, hf⟩ := hf
  refine ⟨hc.comp σ.continuous, hi.comp σ.injective, ?_⟩
  rwa [σ.surjective.range_comp]

/-- Example. The plane circle run backwards, `ζ ↦ (Re ζ, -Im ζ, 0, 0)`, is an unknot. -/
theorem isUnknot_greatCircle_inv : IsUnknot fun ζ : Circle => greatCircle ζ⁻¹ :=
  isUnknot_greatCircle.comp_homeomorph (Homeomorph.inv Circle)

/-- Example. The circle in the plane of the last two coordinates, `ζ ↦ (0, 0, Re ζ, Im ζ)`, is an
unknot. -/
theorem isUnknot_dualCircle (f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hf : ∀ ζ, (f ζ : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, (ζ : ℂ).re, (ζ : ℂ).im]) :
    IsUnknot f := by
  let A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.addRight (2 : Fin 4))
  let h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    A.toHomeomorph.subtype (fun x => by simp)
  have hfg : f = h ∘ greatCircle := by
    funext ζ
    apply Subtype.ext
    rw [hf]
    have e1 : (1 : Fin 4) + -2 = 3 := by decide
    have e3 : (3 : Fin 4) + -2 = 1 := by decide
    ext i
    fin_cases i <;> simp [h, A, greatCircle, e1, e3]
  rw [hfg]
  exact isUnknot_greatCircle.homeomorph_comp h

/-- Non-example. The trefoil curve `s ↦ (s², s³) / √2` on the Clifford torus is tame, the core
of a tube, but it is not an unknot: its image is not coarsely equivalent to the great circle. -/
theorem exists_tube_trefoil_and_not_isUnknot :
    (∃ φ : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        Topology.IsEmbedding φ ∧
          ∀ z, φ (z, ⟨0, mem_closedBall_self zero_le_one⟩) = Knot.SphereTrefoil.curve z) ∧
      ¬ IsUnknot Knot.SphereTrefoil.curve := by
  refine ⟨⟨Knot.SphereTrefoil.tube, Knot.SphereTrefoil.isEmbedding_tube, fun s => ?_⟩, ?_⟩
  · apply Subtype.ext
    have h1 : Knot.SphereTrefoil.tubeFun (s, ⟨0, mem_closedBall_self zero_le_one⟩) =
        Knot.SphereTrefoil.pt ((s : ℂ) ^ 2) ((s : ℂ) ^ 3) := by
      unfold Knot.SphereTrefoil.tubeFun
      simp
    have h2 : ‖Knot.SphereTrefoil.pt ((s : ℂ) ^ 2) ((s : ℂ) ^ 3)‖ = 1 :=
      mem_sphere_zero_iff_norm.1 (Knot.SphereTrefoil.curve s).2
    change ‖Knot.SphereTrefoil.tubeFun (s, ⟨0, mem_closedBall_self zero_le_one⟩)‖⁻¹ •
      Knot.SphereTrefoil.tubeFun (s, ⟨0, mem_closedBall_self zero_le_one⟩) =
        Knot.SphereTrefoil.pt ((s : ℂ) ^ 2) ((s : ℂ) ^ 3)
    rw [h1, h2, inv_one, one_smul]
  · intro h
    exact Knot.SphereTrefoil.not_exists_homeomorph_image_range_curve
      (isUnknot_iff_continuous_injective.1 h).2.2

/-- Non-example. A constant map is not an unknot. -/
theorem not_isUnknot_const (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsUnknot fun _ : Circle => p := by
  intro h
  have h1 := (isUnknot_iff_continuous_injective.1 h).2.1 (a₁ := 1) (a₂ := -1) rfl
  exact Circle.neg_ne_self 1 h1.symm

/-- Non-example. The plane circle run twice, `ζ ↦ greatCircle (ζ ^ 2)`, is not an unknot although
its image is the great circle: it is not injective, so it is the core of no tube. -/
theorem range_greatCircle_sq_and_not_isUnknot :
    (Set.range fun ζ : Circle => greatCircle (ζ ^ 2)) = Set.range greatCircle ∧
      ¬ IsUnknot fun ζ : Circle => greatCircle (ζ ^ 2) := by
  constructor
  · apply Set.Subset.antisymm
    · rintro _ ⟨ζ, rfl⟩
      exact ⟨ζ ^ 2, rfl⟩
    · rintro _ ⟨ζ, rfl⟩
      refine ⟨Circle.exp (Complex.arg (ζ : ℂ) / 2), congrArg greatCircle (Circle.ext ?_)⟩
      rw [Circle.coe_pow, Circle.coe_exp, ← Complex.exp_nat_mul]
      have h := Complex.norm_mul_exp_arg_mul_I (ζ : ℂ)
      rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
      conv_rhs => rw [← h]
      congr 1
      push_cast
      ring
  · intro h
    have h1 := (isUnknot_iff_continuous_injective.1 h).2.1 (a₁ := 1) (a₂ := -1) (by simp)
    exact Circle.neg_ne_self 1 h1.symm

/-! ### Ambient isotopy -/

section AmbientIsotopic

variable {K₁ K₂ K₃ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- Link. Ambient isotopy of subsets of the 3-sphere is the relation
`Knot.PLAmbientIsotopic`. -/
theorem ambientIsotopic_iff_plAmbientIsotopic :
    AmbientIsotopic K₁ K₂ ↔ Knot.PLAmbientIsotopic K₁ K₂ :=
  Iff.rfl

/-- Property. Ambient isotopy is an equivalence relation on the subsets of the 3-sphere. -/
theorem ambientIsotopic_equivalence : Equivalence AmbientIsotopic :=
  ⟨Knot.PLAmbientIsotopic.refl, fun h => Knot.PLAmbientIsotopic.symm h,
    fun h h' => Knot.PLAmbientIsotopic.trans h h'⟩

/-- Property. The initial map of the isotopy may be taken to be the identity: two subsets are
ambient isotopic exactly when a piecewise linear family of homeomorphisms of the 3-sphere that
starts at the identity moves the first onto the second. -/
theorem ambientIsotopic_iff_exists_id :
    AmbientIsotopic K₁ K₂ ↔
      ∃ h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval →
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        Knot.IsPiecewiseLinearHomotopy h ∧ (∀ t : unitInterval, IsHomeomorph fun x => h (x, t)) ∧
          (∀ x, h (x, 0) = x) ∧ (fun x => h (x, 1)) '' K₁ = K₂ :=
  Knot.plAmbientIsotopic_iff_exists_id

/-- Property. Ambient isotopic subsets are coarsely equivalent: the final map of the isotopy is
a homeomorphism of the sphere that carries the first onto the second. -/
theorem AmbientIsotopic.coarseEquivalent (h : AmbientIsotopic K₁ K₂) : CoarseEquivalent K₁ K₂ :=
  Knot.PLAmbientIsotopic.coarseEquivalent h

/-- Property. Ambient isotopic subsets are ambient isotopic in the continuous sense of
`Knot.AmbientIsotopic`. -/
theorem AmbientIsotopic.knot_ambientIsotopic (h : AmbientIsotopic K₁ K₂) :
    Knot.AmbientIsotopic K₁ K₂ :=
  Knot.PLAmbientIsotopic.ambientIsotopic h

/-- Property. If a closed subset `K₁` of the 3-sphere is ambient isotopic to `K₂`, the
complements are homeomorphic by a homeomorphism that preserves the orientation. -/
theorem AmbientIsotopic.exists_orientationPreserving_homeomorph_compl
    (h : AmbientIsotopic K₁ K₂) (hK : IsClosed K₁) :
    ∃ f : ↥K₁ᶜ ≃ₜ ↥K₂ᶜ, Sphere.IsOrientationPreserving f :=
  Knot.PLAmbientIsotopic.exists_orientationPreserving_homeomorph_compl h hK

/-- Property. Ambient isotopy is a relation among knots, as in the source: of two ambient
isotopic subsets of the 3-sphere, one is a piecewise linear knot exactly when the other is. -/
theorem AmbientIsotopic.isPiecewiseLinearKnot_iff (h : AmbientIsotopic K₁ K₂) :
    Knot.IsPiecewiseLinearKnot K₁ ↔ Knot.IsPiecewiseLinearKnot K₂ :=
  Knot.PLAmbientIsotopic.isPiecewiseLinearKnot_iff h

/-- Property. Ambient isotopic links have as many components: the final map of the isotopy
matches the connected components of the two subsets. -/
theorem AmbientIsotopic.exists_connectedComponentIn (h : AmbientIsotopic K₁ K₂)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ K₁) :
    ∃ y ∈ K₂, CoarseEquivalent (connectedComponentIn K₁ x) (connectedComponentIn K₂ y) ∧
      CoarseEquivalent (K₁ \ connectedComponentIn K₁ x) (K₂ \ connectedComponentIn K₂ y) :=
  Knot.exists_coarseEquivalent_connectedComponentIn (Knot.PLAmbientIsotopic.coarseEquivalent h) hx

/-- Property. The relation does not depend on the position of the cube among the coordinate
axes: a symmetry `R` of the cube `[-1, 1]⁴`, which permutes the coordinates by `σ` and multiplies
them by signs `ε`, carries ambient isotopic subsets to ambient isotopic subsets. -/
theorem AmbientIsotopic.image_cubeSymmetry (h : AmbientIsotopic K₁ K₂)
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (σ : Equiv.Perm (Fin 4))
    (ε : Fin 4 → ℝ) (hR : ∀ x i, R x i = ε i * x (σ i)) :
    AmbientIsotopic
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∃ y ∈ K₁, (x : EuclideanSpace ℝ (Fin 4)) = R y}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∃ y ∈ K₂, (x : EuclideanSpace ℝ (Fin 4)) = R y} :=
  Knot.PLAmbientIsotopic.image_cubeSymmetry h R σ ε hR

/-- Example. Two different piecewise linear knots that are ambient isotopic: a push along the
first coordinate, supported near the point `(0, 0, 0, 1)`, moves the square knot `x₂ = 0`,
`x₃ > 0`, `max (|x₀|, |x₁|) = x₃ / 4` onto the square knot `x₂ = 0`, `x₃ > 0`,
`max (|x₀ - x₃ / 8|, |x₁|) = x₃ / 4`. -/
theorem ambientIsotopic_square_shift :
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 2 = 0 ∧ 0 < x.1 3 ∧ max |x.1 0| |x.1 1| = x.1 3 / 4} ≠
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 2 = 0 ∧ 0 < x.1 3 ∧ max |x.1 0 - x.1 3 / 8| |x.1 1| = x.1 3 / 4} ∧
    AmbientIsotopic
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 2 = 0 ∧ 0 < x.1 3 ∧ max |x.1 0| |x.1 1| = x.1 3 / 4}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 2 = 0 ∧ 0 < x.1 3 ∧ max |x.1 0 - x.1 3 / 8| |x.1 1| = x.1 3 / 4} :=
  ⟨Knot.square_ne_square_shift, Knot.plAmbientIsotopic_square_shift⟩

/-- Example. Two links of two components that are ambient isotopic: the same push moves the
union of the square knot `x₂ = 0`, `x₃ > 0`, `max (|x₀|, |x₁|) = x₃ / 4` and the great circle
`x₂ = x₃ = 0` onto the union of the square knot `x₂ = 0`, `x₃ > 0`,
`max (|x₀ - x₃ / 8|, |x₁|) = x₃ / 4` and the same great circle, which it does not move. -/
theorem ambientIsotopic_square_union_greatCircle :
    AmbientIsotopic
      ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          x.1 2 = 0 ∧ 0 < x.1 3 ∧ max |x.1 0| |x.1 1| = x.1 3 / 4} ∪
        {x | x.1 2 = 0 ∧ x.1 3 = 0})
      ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          x.1 2 = 0 ∧ 0 < x.1 3 ∧ max |x.1 0 - x.1 3 / 8| |x.1 1| = x.1 3 / 4} ∪
        {x | x.1 2 = 0 ∧ x.1 3 = 0}) := by
  have hfix : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x.1 3 = 0 →
      Knot.cubeLift Knot.squarePush (x, 1) = x := by
    intro x hx
    have h3 : Knot.cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp 3 = 0 := by
      rw [Knot.cubeNormalize_apply]
      simp [hx]
    have hd : Knot.squarePushDisplacement
        (Knot.cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp, ((1 : unitInterval) : ℝ)) = 0 := by
      unfold Knot.squarePushDisplacement
      simp only
      rw [h3, max_eq_left (min_le_right _ _), zero_div]
    show Knot.roundNormalize (Knot.squarePush
      (Knot.cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp, ((1 : unitInterval) : ℝ))) = x
    unfold Knot.squarePush
    simp only
    rw [hd, zero_smul, add_zero, Knot.roundNormalize_cubeNormalize_coe]
  refine ⟨Knot.cubeLift Knot.squarePush, ⟨Knot.continuous_cubeLift_squarePush, ?_⟩,
    Knot.isHomeomorph_cubeLift_squarePush, ?_, ?_⟩
  · obtain ⟨A, hA⟩ := Knot.isAffineSelectionOn_squarePush
    refine ⟨A, fun p => ?_⟩
    obtain ⟨a, ha, h⟩ := hA (Knot.cubeProjection p.1, (p.2 : ℝ)) (Set.mem_univ _)
    exact ⟨a, ha, (Knot.cubeNormalize_cubeLift_squarePush p).trans h⟩
  · convert Set.image_id _ using 1
    exact Set.image_congr fun x _ => Knot.cubeLift_squarePush_zero x
  · rw [Set.image_union, Knot.image_cubeLift_squarePush_one]
    congr 1
    convert Set.image_id _ using 1
    exact Set.image_congr fun x hx => hfix x hx.2

/-- Non-example. A piecewise linear knot is not ambient isotopic to a circle that is not one: the
great circle `x₂ = x₃ = 0` is not ambient isotopic to the round circle `x₀ = 4/5`, `x₃ = 0`. -/
theorem not_ambientIsotopic_greatCircle_latitude :
    ¬ AmbientIsotopic
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 4 / 5 ∧ x.1 3 = 0} :=
  Knot.not_plAmbientIsotopic_greatCircle_latitude

/-- Non-example. A knot is not ambient isotopic to a link of two components: the great circle
`x₂ = x₃ = 0` is not ambient isotopic to its union with the great circle `x₀ = x₁ = 0`, the Hopf
link. -/
theorem not_ambientIsotopic_greatCircle_hopfLink :
    ¬ AmbientIsotopic
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0}
      ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} ∪
        {x | x.1 0 = 0 ∧ x.1 1 = 0}) :=
  Knot.not_plAmbientIsotopic_greatCircle_hopfLink

/-- Non-example. The trefoil knot is not ambient isotopic to the unknot: the piecewise linear
knot over the closed polygon `γ` with twenty vertices on the torus `∂[-1, 1]² × ∂[-1, 1]²`, which
runs twice around the first square while it runs three times around the second, is not ambient
isotopic to the great circle `x₂ = x₃ = 0`. -/
theorem not_ambientIsotopic_trefoil_greatCircle (c : ℝ → ℝ)
    (hc : ∀ u, c u = max (-1) (min 1 (|8 * Int.fract (u / 8) - 4| - 2)))
    (γ : ℝ → Fin 4 → ℝ) (hγ : ∀ t, γ t = ![c (2 * t), c (2 * t - 2), c (3 * t), c (3 * t - 2)]) :
    ¬ AmbientIsotopic (Knot.cubeProjection ⁻¹' Set.range γ)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} :=
  Knot.not_plAmbientIsotopic_trefoil_greatCircle c hc γ hγ

/-- Non-example. The empty link is ambient isotopic to itself only: a subset ambient isotopic to
the empty set, or to which the empty set is ambient isotopic, is empty. -/
theorem ambientIsotopic_empty_iff {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    (AmbientIsotopic K ∅ ↔ K = ∅) ∧ (AmbientIsotopic ∅ K ↔ K = ∅) := by
  refine ⟨Knot.plAmbientIsotopic_empty_iff, fun h => ?_, ?_⟩
  · exact Knot.plAmbientIsotopic_empty_iff.1 (ambientIsotopic_equivalence.symm h)
  · rintro rfl
    exact ambientIsotopic_equivalence.refl ∅

/-- Property. A continuous injective map of the circle whose image is ambient isotopic to the
great circle is an unknot. -/
theorem isUnknot_of_ambientIsotopic {f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : Continuous f) (hi : Function.Injective f)
    (h : AmbientIsotopic (Set.range f) (Set.range greatCircle)) : IsUnknot f :=
  isUnknot_iff_continuous_injective.2 ⟨hc, hi, range_greatCircle ▸ h.coarseEquivalent⟩

end AmbientIsotopic

end SphereKnot
