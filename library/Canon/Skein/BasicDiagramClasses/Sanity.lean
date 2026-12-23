/-
Tests for `Skein.basicDiagramClasses`.
-/
import Canon.Skein.BasicDiagramClasses
import Canon.Skein.BasicDiagrams.Sanity

/-!
# Tests for the set `B^d(F)` of isotopy classes

`Skein.basicDiagramClasses F` is the set of the isotopy classes of the link diagrams on the
surface `F` without vertices and without trivial components.

* Classes: two link diagrams have the same class exactly when they are isotopic; the round
  circles of the half-plane about two points of a vertical line are different diagrams with one
  class.
* Membership: the class of a diagram is a member exactly when the diagram has no crossing and no
  contractible loop among its components, so that every diagram of a member class is such a
  diagram; the members are the classes of the members of `Skein.basicDiagrams F`, the set of
  these diagrams themselves.
* The class of the empty diagram is a member, on every surface, and all its diagrams are empty.
* The members and the links in `F` without trivial components: the members correspond one to
  one to the isotopy classes of multicurves of `Skein.MulticurveClass`, a member and its class
  of multicurves having the same diagrams, and the members index a basis of the skein module of
  diagrams, the basis vector at the class of a diagram being the class of the diagram in the
  skein module.
* Examples: the class of the circle about the puncture of the punctured half-plane is a member,
  different from the class of the empty diagram; the two circles about the punctures of the
  twice-punctured half-plane form a diagram whose class is a member, and each of them alone is
  the set of curves of a member, the two being different although a diffeomorphism of the surface
  exchanges the circles.  In the half-plane itself the class of a round circle is not a member,
  and the classes of the figure-eight diagrams, which have a crossing, are not members.
-/

namespace Skein.BasicDiagramClassesSanity

open scoped Manifold ContDiff Topology

open SurfaceDiagram

/-! ### All surfaces -/

section General

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Two link diagrams on `F` have the same isotopy class exactly when an isotopy of `F` carries
the first to the second. -/
theorem mk_eq_mk_iff (D D' : SurfaceDiagram (∅ : Set F)) :
    (Quot.mk IsotopicB D : DiagramClass (∅ : Set F)) = Quot.mk IsotopicB D' ↔ D.IsotopicB D' :=
  ⟨fun h => (isotopic_equivalence.eqvGen_iff).1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

/-- The class of a link diagram on `F` is in `B^d(F)` exactly when the diagram has no crossing
and none of its connected components is a contractible loop, in the sense of
`Skein.SurfaceDiagram.IsMulticurve`. -/
theorem mk_mem_iff_isMulticurve (D : SurfaceDiagram (∅ : Set F)) :
    Quot.mk IsotopicB D ∈ basicDiagramClasses F ↔ D.IsMulticurve := by
  refine ⟨?_, fun h => ⟨D, h, rfl⟩⟩
  rintro ⟨D', hD', h⟩
  exact hD'.of_isotopic ((mk_eq_mk_iff D' D).1 h)

/-- Every diagram of a member of `B^d(F)` has no crossing and no contractible loop among its
components: the condition does not depend on the diagram taken in the class. -/
theorem isMulticurve_of_mk_mem {c : DiagramClass (∅ : Set F)} (hc : c ∈ basicDiagramClasses F)
    (D : SurfaceDiagram (∅ : Set F)) (hD : Quot.mk IsotopicB D = c) : D.IsMulticurve :=
  (mk_mem_iff_isMulticurve D).1 (hD ▸ hc)

/-- The class of a link diagram is in `B^d(F)` exactly when the diagram is a member of
`Skein.basicDiagrams F`, the set of the link diagrams without vertices and without trivial
components. -/
theorem mk_mem_iff_mem_basicDiagrams (D : SurfaceDiagram (∅ : Set F)) :
    Quot.mk IsotopicB D ∈ basicDiagramClasses F ↔ D ∈ basicDiagrams F :=
  mk_mem_iff_isMulticurve D

/-- The members of `B^d(F)` are the isotopy classes of the members of `Skein.basicDiagrams F`. -/
theorem basicDiagramClasses_eq_image :
    basicDiagramClasses F = Quot.mk IsotopicB '' basicDiagrams F :=
  rfl

/-- The class of the empty diagram is an element of `B^d(F)`, for every surface `F`: there is a
member all of whose diagrams have no curve. -/
theorem exists_mem_forall_carrier_eq_empty :
    ∃ c ∈ basicDiagramClasses F,
      ∀ D : SurfaceDiagram (∅ : Set F), Quot.mk IsotopicB D = c → D.carrier = ∅ := by
  refine ⟨Quot.mk IsotopicB (ofArcs ∅ ∅ isCompact_empty fun _ hp => absurd hp (Set.notMem_empty _)),
    ⟨_, SurfaceDiagram.isMulticurve_of_carrier_eq_empty rfl, rfl⟩, fun D hD => ?_⟩
  obtain ⟨Φ, -, -, -, him, -⟩ := (mk_eq_mk_iff _ _).1 hD
  exact Set.image_eq_empty.1 him

/-- The function that sends a member of `B^d(F)` to the isotopy class of multicurves of one of
its diagrams. -/
noncomputable def toMulticurveClass (c : basicDiagramClasses F) : MulticurveClass (∅ : Set F) :=
  MulticurveClass.of (Classical.choose c.2) (Classical.choose_spec c.2).1

/-- The class of multicurves of the class of a multicurve `D` is the class of `D`. -/
theorem toMulticurveClass_mk (D : SurfaceDiagram (∅ : Set F)) (hD : D.IsMulticurve) :
    toMulticurveClass ⟨Quot.mk IsotopicB D, D, hD, rfl⟩ = MulticurveClass.of D hD :=
  MulticurveClass.of_eq_of_isotopic
    ((mk_eq_mk_iff _ _).1 (Classical.choose_spec
      (⟨D, hD, rfl⟩ : Quot.mk IsotopicB D ∈ basicDiagramClasses F)).2) _ hD

/-- Sending a member of `B^d(F)` to the class of multicurves of its diagrams is a bijection onto
the isotopy classes of multicurves. -/
theorem toMulticurveClass_bijective : Function.Bijective (toMulticurveClass (F := F)) := by
  constructor
  · rintro ⟨c, D, hD, rfl⟩ ⟨c', D', hD', rfl⟩ h
    rw [toMulticurveClass_mk D hD, toMulticurveClass_mk D' hD',
      MulticurveClass.of_eq_of_iff hD hD'] at h
    exact Subtype.ext (Quot.sound h)
  · intro m
    obtain ⟨D, hD, rfl⟩ := MulticurveClass.exists_of_eq m
    exact ⟨⟨Quot.mk IsotopicB D, D, hD, rfl⟩, toMulticurveClass_mk D hD⟩

/-- **The members of `B^d(F)` are the links in `F` without trivial components, up to isotopy.**
The members of `B^d(F)` correspond one to one to the isotopy classes of multicurves of the
surface `F` without marked points, in the sense of `Skein.MulticurveClass`; the diagrams of a
member are the diagrams of the class of multicurves that corresponds to it. -/
theorem exists_equiv_multicurveClass :
    ∃ e : basicDiagramClasses F ≃ MulticurveClass (∅ : Set F),
      ∀ (c : basicDiagramClasses F) (D : SurfaceDiagram (∅ : Set F)),
        D ∈ e c ↔ Quot.mk IsotopicB D = c.1 := by
  refine ⟨Equiv.ofBijective _ toMulticurveClass_bijective, ?_⟩
  rintro ⟨c, D, hD, rfl⟩ D'
  change D' ∈ toMulticurveClass _ ↔ _
  rw [toMulticurveClass_mk D hD, MulticurveClass.mem_of_iff hD, mk_eq_mk_iff]
  exact ⟨fun h => h.2.symm, fun h => ⟨hD.of_isotopic h.symm, h.symm⟩⟩

/-- **The members of `B^d(F)` index a basis of the skein module of diagrams** (Przytycki's Lemma
3.3).  The skein module of the surface `F`, in its diagram form, has a basis indexed by the
members of `B^d(F)`; the basis vector at the class of a diagram without crossings and without
contractible loops is the class of that diagram in the skein module. -/
theorem exists_basis [T2Space F] (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ b : Module.Basis (basicDiagramClasses F) R (DiagramSkeinModule R A (∅ : Set F)),
      ∀ (D : SurfaceDiagram (∅ : Set F)) (hD : D.IsMulticurve),
        b ⟨Quot.mk IsotopicB D, D, hD, rfl⟩ = DiagramSkeinModule.mk R A D := by
  obtain ⟨b, hb⟩ := exists_basis_multicurveClass (F := F) R A
    (Set.empty_subset ((𝓡∂ 2).boundary F))
  refine ⟨b.reindex (Equiv.ofBijective _ toMulticurveClass_bijective).symm, fun D hD => ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.ofBijective_apply,
    toMulticurveClass_mk D hD]
  exact hb D hD

end General

/-! ### The half-plane: isotopic circles, trivial loops and a crossing -/

/-- Different diagrams can have one class: the round circles of radius `1` about the points
`(2, a)` and `(2, a')` of the half-plane have the same isotopy class. -/
theorem mk_circleDiagram_eq (a a' : ℝ) :
    (Quot.mk IsotopicB (Circle.circleDiagram ∅ a) :
        DiagramClass (∅ : Set (EuclideanHalfSpace 2))) =
      Quot.mk IsotopicB (Circle.circleDiagram ∅ a') :=
  Quot.sound (Circle.isotopic_circleDiagram a a')

/-- The class of a diagram with a trivial component is not in `B^d(F)`: in the half-plane the
round circle of radius `1` about the point `(2, a)` is a contractible loop, so the class of its
diagram is not a member. -/
theorem mk_circleDiagram_notMem (a : ℝ) :
    Quot.mk IsotopicB (Circle.circleDiagram ∅ a) ∉ basicDiagramClasses (EuclideanHalfSpace 2) :=
  fun h => Circle.not_isMulticurve_circleDiagram ∅ a ((mk_mem_iff_isMulticurve _).1 h)

/-- The class of a diagram with a vertex is not in `B^d(F)`: the classes of the two figure-eight
diagrams of the half-plane, which have one crossing, marked in the two possible ways, are not
members. -/
theorem mk_figureEight_notMem :
    Quot.mk IsotopicB (FigureEight.inner ∅) ∉ basicDiagramClasses (EuclideanHalfSpace 2) ∧
      Quot.mk IsotopicB (FigureEight.outer ∅) ∉ basicDiagramClasses (EuclideanHalfSpace 2) :=
  ⟨fun h => BasicDiagramsSanity.figureEight_notMem.1 ((mk_mem_iff_mem_basicDiagrams _).1 h),
    fun h => BasicDiagramsSanity.figureEight_notMem.2.1 ((mk_mem_iff_mem_basicDiagrams _).1 h)⟩

/-! ### The punctured half-plane: an essential circle -/

/-- A member of `B^d(F)` that is not the class of the empty diagram: on the half-plane without
the point `(2, 0)` the class of the round circle of radius `1` about the puncture is in `B^d`,
and it is not the class of a diagram without curves. -/
theorem mk_core_mem :
    Quot.mk IsotopicB PuncturedPlane.core ∈ basicDiagramClasses PuncturedPlane.surface ∧
      ∀ D : SurfaceDiagram (∅ : Set PuncturedPlane.surface), D.carrier = ∅ →
        (Quot.mk IsotopicB PuncturedPlane.core : DiagramClass (∅ : Set PuncturedPlane.surface)) ≠
          Quot.mk IsotopicB D :=
  ⟨⟨_, PuncturedPlane.isMulticurve_core, rfl⟩, fun D hD h =>
    PuncturedPlane.not_isotopic_core_empty D hD ((mk_eq_mk_iff _ _).1 h)⟩

/-! ### The twice-punctured half-plane: a link of two curves -/

/-- A member of `B^d(F)` whose diagrams have two curves: on the half-plane without the points
`(2, 0)` and `(2, 3)` the two round circles of radius `1` about the punctures are together the
set of curves of a diagram whose class is in `B^d`. -/
theorem exists_mk_mem_carrier_eq_cores :
    ∃ D : SurfaceDiagram (∅ : Set TwoPunctures.surface),
      D.carrier = Subtype.val ⁻¹' (Circle.circle 0 ∪ Circle.circle 3) ∧
        Quot.mk IsotopicB D ∈ basicDiagramClasses TwoPunctures.surface := by
  obtain ⟨D, ⟨hD, hDc⟩, -⟩ := BasicDiagramsSanity.existsUnique_mem_carrier_eq_cores.1
  exact ⟨D, hDc, (mk_mem_iff_mem_basicDiagrams D).2 hD⟩

/-- Members are classes for the isotopies of the surface, not for its diffeomorphisms: on the
half-plane without the points `(2, 0)` and `(2, 3)` the round circle about the first puncture and
the round circle about the second are the sets of curves of two diagrams whose classes are
different members of `B^d`, although a diffeomorphism of the surface carries the first circle
onto the second. -/
theorem exists_mk_ne_mk_of_cores :
    ∃ D D' : SurfaceDiagram (∅ : Set TwoPunctures.surface),
      D.carrier = Subtype.val ⁻¹' Circle.circle 0 ∧
        D'.carrier = Subtype.val ⁻¹' Circle.circle 3 ∧
        Quot.mk IsotopicB D ∈ basicDiagramClasses TwoPunctures.surface ∧
        Quot.mk IsotopicB D' ∈ basicDiagramClasses TwoPunctures.surface ∧
        (Quot.mk IsotopicB D : DiagramClass (∅ : Set TwoPunctures.surface)) ≠
          Quot.mk IsotopicB D' ∧
        ∃ φ : TwoPunctures.surface ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ TwoPunctures.surface,
          φ '' D.carrier = D'.carrier := by
  have h0 : ¬ Surface.IsContractibleCurve
      (Subtype.val ⁻¹' Circle.circle 0 : Set TwoPunctures.surface) := by
    have h := Surface.not_isContractibleCurve_of_retraction
      (circleLoop TwoPunctures.surface 0 TwoPunctures.circle_zero_subset_surface)
      (isEmbedding_circleLoop _)
      (Circle.ofNonzero.comp (circleDirection TwoPunctures.surface 0
        TwoPunctures.apply_one_ne_zero))
      (ofNonzero_circleDirection_circleLoop _ _)
    rwa [range_circleLoop] at h
  have h3 : ¬ Surface.IsContractibleCurve
      (Subtype.val ⁻¹' Circle.circle 3 : Set TwoPunctures.surface) := by
    have h := Surface.not_isContractibleCurve_of_retraction
      (circleLoop TwoPunctures.surface 3 TwoPunctures.circle_three_subset_surface)
      (isEmbedding_circleLoop _)
      (Circle.ofNonzero.comp (circleDirection TwoPunctures.surface 3
        TwoPunctures.apply_one_ne_three))
      (ofNonzero_circleDirection_circleLoop _ _)
    rwa [range_circleLoop] at h
  obtain ⟨D, ⟨hD, hDc⟩, -⟩ := BasicDiagramsSanity.existsUnique_mem_carrier_eq_iUnion
    (c := fun _ : Fin 1 => (Subtype.val ⁻¹' Circle.circle 0 : Set TwoPunctures.surface))
    (fun _ => ⟨Surface.TwoPunctures.isSmoothSimpleClosedCurve_core_zero, h0⟩)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  obtain ⟨D', ⟨hD', hDc'⟩, -⟩ := BasicDiagramsSanity.existsUnique_mem_carrier_eq_iUnion
    (c := fun _ : Fin 1 => (Subtype.val ⁻¹' Circle.circle 3 : Set TwoPunctures.surface))
    (fun _ => ⟨Surface.TwoPunctures.isSmoothSimpleClosedCurve_core_three, h3⟩)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  rw [Set.iUnion_const] at hDc hDc'
  refine ⟨D, D', hDc, hDc', (mk_mem_iff_mem_basicDiagrams D).2 hD,
    (mk_mem_iff_mem_basicDiagrams D').2 hD', fun h => ?_, ?_⟩
  · obtain ⟨Φ, hΦ, hΦ0, -, him, -⟩ := (mk_eq_mk_iff D D').1 h
    rw [hDc, hDc'] at him
    exact TwoPunctures.not_exists_isotopy_cores ⟨Φ, hΦ, hΦ0, him⟩
  · rw [hDc, hDc']
    exact Surface.TwoPunctures.exists_diffeomorph_image_core_zero

end Skein.BasicDiagramClassesSanity
