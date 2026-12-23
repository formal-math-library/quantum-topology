import Canon.Topology.Knot.FiniteType.LoopFiltration
import Canon.Topology.Knot.FiniteType.LoopFiltration.Widening.ExampleUnknotInThreeSphere
import Canon.Topology.ThreeManifold.HomologySphere.Surgery.Sanity
import Canon.Lemmas.ComplementaryLemmas.BentCircleKnot
import Canon.Lemmas.ComplementaryLemmas.PlacedKnots
import Canon.Lemmas.Knot.ParametrizedBridge
import Canon.Lemmas.Topology.CircleDegree

/-!
# Tests for pairs of an integral homology sphere and a knot

* A pair exists: the great circle in the round three-sphere, which passes through the point
  `(1, 0, 0, 0)`.
* The source of a knot is a single circle, so it is connected: a knot has one component.
* The knot of a pair is injective and a closed embedding; its image is a circle: it is
  homeomorphic to the unit circle, compact and connected.
* The knot has a direction: no change of parameter homotopic to the identity turns it into
  `z ↦ K z⁻¹`.
* No pair has a constant knot, and the image of the knot of a pair has more than one point.
* The ambient manifold of a pair is compact and connected, and its singular `1`-cycles and
  `2`-cycles are boundaries.
* Being the same oriented knot is an equivalence relation on pairs, and two pairs give the same
  element of `KnottedHomologySphereClass` exactly when they are related.  Isotopic knots are
  related, smooth or not: the great circle of the three-sphere and the same circle with two
  corners are.  So is the great circle run through the other way.
* The class of a pair determines the oriented homology sphere up to orientation-preserving
  homeomorphism, and the complement of the knot up to homeomorphism.  Every integral homology
  sphere has knots in it, so there are pairs that are not related.
* Every knot type of `ℝ³` has a place in the three-sphere, by whatever map `ℝ³` is identified with
  the sphere without a point.
-/

namespace KnottedHomologySphereSanity

open Set KnottedHomologySphereExample
open scoped Manifold


/-! ### An example -/

/-- There is a pair of an integral homology sphere and a knot: the great circle in the round
three-sphere. -/
theorem nonempty_knottedHomologySphere : Nonempty KnottedHomologySphere :=
  ⟨unknotPair⟩

/-- The knot of the pair of the great circle in the three-sphere passes through the point
`(1, 0, 0, 0)` at the point `1` of the circle. -/
theorem unknotPair_knot_apply_one :
    ((show ThreeSphere.S3 from unknotPair.knot.toFun (.inl ⟨(0 : Fin 1), 1⟩)) : ThreeSphere.E4) =
      !₂[1, 0, 0, 0] :=
  unknotPair_knot_one

/-! ### The knot of a pair is an embedded circle -/

/-- The knot of a pair is injective. -/
theorem knot_injective (X : KnottedHomologySphere) : Function.Injective X.knot.toFun := by
  obtain ⟨T, hT, hc, -⟩ := X.knot.tame
  intro x y h
  exact (Prod.ext_iff.1 (hT ((hc x).trans (h.trans (hc y).symm)))).1

/-- The knot of a pair is a closed embedding of its source, a circle, into the ambient
manifold. -/
theorem knot_isClosedEmbedding (X : KnottedHomologySphere) :
    Topology.IsClosedEmbedding X.knot.toFun :=
  X.knot.toFun.continuous.isClosedEmbedding (knot_injective X)

/-- The source of the pattern of a knot in a `3`-manifold is a single circle: it is
homeomorphic to the unit circle. -/
theorem nonempty_knotPattern_source_homeomorph_circle (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    Nonempty ((KnottedHomologySphere.knotPattern M).Source ≃ₜ Circle) := by
  have hinj : Function.Injective (Sum.elim (fun x => x.2) (fun x => (x.1 : Empty).elim) :
      (KnottedHomologySphere.knotPattern M).Source → Circle) := by
    rintro (⟨i, θ⟩ | ⟨e, _⟩) (⟨j, θ'⟩ | ⟨e', _⟩) h
    · obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
      obtain rfl : θ = θ' := h
      rfl
    · exact (e' : Empty).elim
    · exact (e : Empty).elim
    · exact (e : Empty).elim
  have hsurj : Function.Surjective (Sum.elim (fun x => x.2) (fun x => (x.1 : Empty).elim) :
      (KnottedHomologySphere.knotPattern M).Source → Circle) :=
    fun z => ⟨.inl ⟨(0 : Fin 1), z⟩, rfl⟩
  have hcont : Continuous (Sum.elim (fun x => x.2) (fun x => (x.1 : Empty).elim) :
      (KnottedHomologySphere.knotPattern M).Source → Circle) :=
    Continuous.sumElim (continuous_sigma fun _ => continuous_id)
      (continuous_sigma fun e => (e : Empty).elim)
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩)⟩

/-- The source of the pattern of a knot in a `3`-manifold is connected: a knot has one
component. -/
theorem connectedSpace_knotPattern_source (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    ConnectedSpace (KnottedHomologySphere.knotPattern M).Source := by
  obtain ⟨e⟩ := nonempty_knotPattern_source_homeomorph_circle M
  have hconn : ConnectedSpace Circle := by
    have h : IsConnected (Metric.sphere (0 : ℂ) 1) :=
      isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one
    exact isConnected_iff_connectedSpace.1 h
  exact e.symm.surjective.connectedSpace e.symm.continuous

/-- The image of the knot of a pair is homeomorphic to the unit circle. -/
theorem nonempty_range_knot_homeomorph_circle (X : KnottedHomologySphere) :
    Nonempty (range X.knot.toFun ≃ₜ Circle) := by
  obtain ⟨e⟩ := nonempty_knotPattern_source_homeomorph_circle X.sphere
  exact ⟨((knot_isClosedEmbedding X).isEmbedding.toHomeomorph).symm.trans e⟩

/-- The image of the knot of a pair is compact and connected. -/
theorem isCompact_isConnected_range_knot (X : KnottedHomologySphere) :
    IsCompact (range X.knot.toFun) ∧ IsConnected (range X.knot.toFun) := by
  have := connectedSpace_knotPattern_source X.sphere
  exact ⟨isCompact_range X.knot.toFun.continuous, isConnected_range X.knot.toFun.continuous⟩

/-! ### The orientation of the knot -/

/-- The knot of a pair has a direction: no change of parameter homotopic to the identity of the
circle takes it to the knot `z ↦ K z⁻¹`, which runs the other way. -/
theorem not_exists_reparametrisation_reversed (X : KnottedHomologySphere) :
    ¬ ∃ ψ : Circle ≃ₜ Circle, (ψ : C(Circle, Circle)).Homotopic (ContinuousMap.id Circle) ∧
      ∀ z, X.knot.toFun (.inl ⟨(0 : Fin 1), ψ z⟩) = X.knot.toFun (.inl ⟨(0 : Fin 1), z⁻¹⟩) := by
  rintro ⟨ψ, hψ, h⟩
  have e : (ψ : C(Circle, Circle)) = ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow (-1)⟩ :=
    ContinuousMap.ext fun z => (eq_of_heq (Sigma.mk.inj (Sum.inl_injective
      (knot_injective X (h z)))).2).trans (zpow_neg_one z).symm
  have hd := Circle.degree_eq_of_homotopic hψ
  rw [e, Circle.degree_zpow, Circle.degree_id] at hd
  omega

/-! ### What is not a pair -/

/-- No pair has a constant knot: a knot is not a point. -/
theorem not_exists_knot_eq_const :
    ¬ ∃ (X : KnottedHomologySphere) (p : X.sphere), ∀ x, X.knot.toFun x = p := by
  rintro ⟨X, p, h⟩
  have h1 := knot_injective X
    ((h (.inl ⟨(0 : Fin 1), 1⟩)).trans (h (.inl ⟨(0 : Fin 1), -1⟩)).symm)
  have h2 : (1 : Circle) = -1 := by
    have h3 := Sum.inl_injective h1
    exact eq_of_heq (Sigma.mk.inj h3).2
  have h4 := congrArg (fun z : Circle => (z : ℂ)) h2
  simp only [Circle.coe_one, Circle.coe_neg] at h4
  norm_num at h4

/-- The image of the knot of a pair has more than one point. -/
theorem nontrivial_range_knot (X : KnottedHomologySphere) : (range X.knot.toFun).Nontrivial := by
  by_contra h
  rw [Set.not_nontrivial_iff] at h
  exact not_exists_knot_eq_const ⟨X, X.knot.toFun (.inl ⟨(0 : Fin 1), 1⟩), fun x =>
    h (mem_range_self x) (mem_range_self _)⟩

/-! ### The ambient manifold -/

/-- The ambient manifold of a pair is compact and connected, and every singular `1`-cycle
in it is a boundary. -/
theorem sphere_compact_connected_cycles_bound (X : KnottedHomologySphere) :
    CompactSpace X.sphere ∧ ConnectedSpace X.sphere ∧
      LinearMap.ker ((TopCat.of X.sphere).singularBoundary 0) ≤
        LinearMap.range ((TopCat.of X.sphere).singularBoundary 1) :=
  ⟨inferInstance, inferInstance, X.sphere.h₁⟩

/-! ### When two pairs are the same -/

/-- The orientation of an integral homology sphere is one in the sense of
`Manifold.Orientation`. -/
theorem exists_orientation_toFun_eq (M : IntegralHomologySphere) :
    ∃ o : Manifold.Orientation (𝓡 3) M, o.toFun = M.orientation.toFun :=
  (ManifoldOrientation.exists_toFun_eq_iff (I := 𝓡 3) M.orientation.toFun).1 ⟨M.orientation, rfl⟩

/-- Being the same oriented knot in the same oriented homology sphere is an equivalence relation. -/
theorem equivalence_equivalent : Equivalence KnottedHomologySphere.Equivalent where
  refl X := by
    obtain ⟨o, ho⟩ := exists_orientation_toFun_eq X.sphere
    exact ⟨Homeomorph.refl _, ⟨o, o, ho, ho, o.homeomorphPreserves_refl⟩, Homeomorph.refl _,
      ContinuousMap.Homotopic.refl _, fun _ _ => rfl⟩
  symm := by
    rintro X Y ⟨h, ⟨o, o', ho, ho', hp⟩, ψ, hψ, hK⟩
    refine ⟨h.symm, ⟨o', o, ho', ho, hp.symm⟩, ψ.symm, ?_, fun c z => ?_⟩
    · have h1 := ContinuousMap.Homotopic.comp
        (ContinuousMap.Homotopic.refl (ψ.symm : C(Circle, Circle))) hψ
      have h2 : (ψ.symm : C(Circle, Circle)).comp (ψ : C(Circle, Circle)) = ContinuousMap.id _ :=
        ContinuousMap.ext ψ.symm_apply_apply
      rw [h2, ContinuousMap.comp_id] at h1
      exact h1.symm
    · refine h.symm_apply_eq.2 (Eq.symm ((hK c (ψ.symm z)).trans ?_))
      rw [ψ.apply_symm_apply]
  trans := by
    rintro X Y Z ⟨h, ⟨o, o', ho, ho', hp⟩, ψ, hψ, hK⟩ ⟨h', ⟨p, p', hp', hp'', hq⟩, ψ', hψ', hK'⟩
    obtain rfl : o' = p := Manifold.Orientation.ext fun x => congrFun (ho'.trans hp'.symm) x
    refine ⟨h.trans h', ⟨o, p', ho, hp'', hp.trans hq⟩, ψ.trans ψ', ?_, fun c z => ?_⟩
    · exact hψ'.comp hψ
    · exact (congrArg h' (hK c z)).trans (hK' c (ψ z))

/-- Two pairs give the same element of the set `MK` exactly when an orientation-preserving
homeomorphism carries the one oriented knot to the other. -/
theorem mk_eq_mk_iff (X Y : KnottedHomologySphere) :
    @Eq KnottedHomologySphereClass (Quot.mk _ X) (Quot.mk _ Y) ↔ X.Equivalent Y :=
  equivalence_equivalent.quot_mk_eq_iff X Y

/-- Isotopic knots in an integral homology sphere are the same knot.  The isotopy need not be
smooth, and neither need the knots. -/
theorem equivalent_of_ambientIsotopic (M : IntegralHomologySphere)
    (K K' : (KnottedHomologySphere.knotPattern M).Link) (h : K.AmbientIsotopic K') :
    KnottedHomologySphere.Equivalent ⟨M, K⟩ ⟨M, K'⟩ := by
  obtain ⟨φ, ⟨H⟩, hφ⟩ := h
  obtain ⟨o, ho⟩ := exists_orientation_toFun_eq M
  choose F hF using fun t => (H.prop' t).1
  have hF' : ∀ t x, F t x = H (t, x) := fun t => congrFun (hF t)
  have hc : Continuous fun p : unitInterval × M => F p.1 p.2 := by
    simp only [hF']
    exact H.continuous
  have h0 : F 0 = 1 := Homeomorph.ext fun x => (hF' 0 x).trans (H.apply_zero x)
  refine ⟨F 1, ⟨o, o, ho, ho, Surface.homeomorphPreserves_of_isotopy hc h0
    (fun _ _ _ => BoundarylessManifold.isInteriorPoint) 1⟩, Homeomorph.refl _,
    ContinuousMap.Homotopic.refl _, fun c z => ?_⟩
  exact ((hF' 1 _).trans (H.apply_one _)).trans (DFunLike.congr_fun hφ _)

/-- A round circle in the three-sphere and the same circle with corners at two points are the same
knot: the great circle `(cos θ, sin θ, 0, 0)` and the circle through `(cos θ, sin θ, |sin θ|, 0)`,
divided by the norm. -/
theorem exists_equivalent_bentCircle :
    ∃ K K' : (KnottedHomologySphere.knotPattern RoundSphereHomology.threeSphere).Link,
      (∀ c (z : Circle), Subtype.val (K.toFun (.inl ⟨c, z⟩)) = !₂[(z : ℂ).re, (z : ℂ).im, 0, 0]) ∧
      (∀ c (z : Circle), ∃ r : ℝ, 0 < r ∧ Subtype.val (K'.toFun (.inl ⟨c, z⟩)) =
        r • !₂[(z : ℂ).re, (z : ℂ).im, |(z : ℂ).im|, 0]) ∧
      KnottedHomologySphere.Equivalent ⟨_, K⟩ ⟨_, K'⟩ := by
  obtain ⟨K, hK⟩ := ComplementaryLemmas.BentCircle.exists_greatCircle
  obtain ⟨K', hK'⟩ := ComplementaryLemmas.BentCircle.exists_link_comp K (ComplementaryLemmas.BentCircle.bend 1)
  refine ⟨K, K', hK, fun c z =>
      ⟨‖ComplementaryLemmas.BentCircle.shear 1 (K.toFun (.inl ⟨c, z⟩) : ThreeSphere.E4)‖⁻¹,
        inv_pos.2 (norm_pos_iff.2 (ComplementaryLemmas.BentCircle.shear_ne_zero 1
          (ne_zero_of_mem_unit_sphere _))), (congrArg Subtype.val (hK' _)).trans ?_⟩,
    equivalent_of_ambientIsotopic RoundSphereHomology.threeSphere K K'
      (ComplementaryLemmas.BentCircle.ambientIsotopic_of_eq_bend hK')⟩
  rw [ComplementaryLemmas.BentCircle.coe_bend]
  congr 1
  refine (congrArg (ComplementaryLemmas.BentCircle.shear 1) (hK c z)).trans ?_
  ext i
  fin_cases i <;> simp [ComplementaryLemmas.BentCircle.shear]

/-- Pairs that are the same have homology spheres that are the same element of the set
`HomologySphere.HomeoClass` of integral homology spheres. -/
theorem classOf_eq_of_equivalent {X Y : KnottedHomologySphere} (h : X.Equivalent Y) :
    HomologySphereSurgerySanity.classOf X.sphere = HomologySphereSurgerySanity.classOf Y.sphere := by
  obtain ⟨f, ⟨o, o', ho, ho', hp⟩, -⟩ := h
  refine (HomologySphereSurgerySanity.classOf_eq_iff _ _).2 ⟨f, ?_⟩
  have h1 : (HomologySphereSurgerySanity.toClosedOriented X.sphere).orientation = o :=
    Manifold.Orientation.ext fun x =>
      congrFun ((HomologySphereSurgerySanity.toClosedOriented_toFun X.sphere).trans ho.symm) x
  have h2 : (HomologySphereSurgerySanity.toClosedOriented Y.sphere).orientation = o' :=
    Manifold.Orientation.ext fun x =>
      congrFun ((HomologySphereSurgerySanity.toClosedOriented_toFun Y.sphere).trans ho'.symm) x
  rw [h1, h2]
  exact hp

/-- The complements of the knots of two pairs that are the same are homeomorphic. -/
theorem nonempty_homeomorph_compl_of_equivalent {X Y : KnottedHomologySphere}
    (h : X.Equivalent Y) :
    Nonempty (↥(range X.knot.toFun)ᶜ ≃ₜ ↥(range Y.knot.toFun)ᶜ) := by
  obtain ⟨f, -, ψ, -, hK⟩ := h
  refine ⟨f.subtype fun x => not_congr ⟨?_, ?_⟩⟩
  · rintro ⟨⟨c, z⟩ | ⟨e, _⟩, rfl⟩
    · exact ⟨_, (hK c z).symm⟩
    · exact (e : Empty).elim
  · rintro ⟨⟨c, z⟩ | ⟨e, _⟩, hx⟩
    · exact ⟨.inl ⟨c, ψ.symm z⟩, f.injective ((hK c _).trans (by rw [ψ.apply_symm_apply]; exact hx))⟩
    · exact (e : Empty).elim

/-- Every integral homology sphere has a knot in it, so every one is the first entry of a pair. -/
theorem exists_sphere_eq (M : IntegralHomologySphere) : ∃ X : KnottedHomologySphere, X.sphere = M :=
  ⟨⟨M, (ComplementaryLemmas.BentCircle.nonempty_knot M).some⟩, rfl⟩

/-- The homology sphere of an element of the set `MK` is a well-defined element of the set
`HomologySphere.HomeoClass`, and each element of that set arises: one map takes the class of every
pair `(M, K)` to that of `M`, and it is onto. -/
theorem exists_ambient : ∃ f : KnottedHomologySphereClass → HomologySphere.HomeoClass,
    (∀ X, f (Quot.mk _ X) = HomologySphereSurgerySanity.classOf X.sphere) ∧
      Function.Surjective f := by
  refine ⟨Quot.lift (fun X => HomologySphereSurgerySanity.classOf X.sphere)
    fun _ _ => classOf_eq_of_equivalent, fun _ => rfl, fun x => ?_⟩
  obtain ⟨M, rfl⟩ := HomologySphereSurgerySanity.classOf_surjective x
  obtain ⟨X, rfl⟩ := exists_sphere_eq M
  exact ⟨Quot.mk _ X, rfl⟩

/-- There are pairs that are not the same: one in the Poincaré sphere and one in the round
sphere. -/
theorem exists_mk_ne_mk : ∃ X Y : KnottedHomologySphere,
    X.sphere.carrier = Manifold3.PoincareSphere ∧
      Y.sphere.carrier = Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ∧
      @Ne KnottedHomologySphereClass (Quot.mk _ X) (Quot.mk _ Y) := by
  obtain ⟨M, N, hM, hN, hne⟩ := HomologySphereSurgerySanity.exists_classOf_ne
  obtain ⟨X, rfl⟩ := exists_sphere_eq M
  obtain ⟨Y, rfl⟩ := exists_sphere_eq N
  exact ⟨X, Y, hM, hN, fun h => hne (classOf_eq_of_equivalent ((mk_eq_mk_iff X Y).1 h))⟩

/-- The knot types of `ℝ³` have a place in the three-sphere, by whatever map `ℝ³` is identified with
the sphere without a point: the map need not be smooth. -/
theorem nonempty_knotMap (S : ThreeSphereModel) : Nonempty S.KnotMap := by
  choose K hK using ComplementaryLemmas.PlacedKnots.exists_link_eq_comp S.sphere S.chart
    S.isOpenEmbedding_chart.injective
  refine ⟨⟨fun κ => Quot.mk _ ⟨S.sphere, K (KnotType.mk_surjective κ).choose⟩, fun k =>
    ⟨K k, hK k (0 : Fin 1), (mk_eq_mk_iff _ _).2 (equivalent_of_ambientIsotopic _ _ _
      (ComplementaryLemmas.PlacedKnots.ambientIsotopic_of_isotopic _ S.isOpenEmbedding_chart ?_ (hK _)
        (hK k)))⟩⟩⟩
  exact KnotType.mk_eq_mk_iff.1 (KnotType.mk_surjective _).choose_spec

end KnottedHomologySphereSanity
