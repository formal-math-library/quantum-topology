/-
Tests for `Skein.basicDiagrams`.
-/
import Canon.Skein.BasicDiagrams
import Canon.Skein.DiagramSkeinSpace
import Canon.Skein.MarkedMulticurve
import Canon.Skein.DiagramSkein.Witnesses.Circle
import Canon.Skein.DiagramSkein.Witnesses.FigureEight
import Canon.Skein.DiagramSkein.Witnesses.PuncturedPlane
import Canon.Lemmas.SurfaceDiagram.SmoothMulticurve
import Canon.Lemmas.Surface.SmoothMulticurveExamples
import Canon.Lemmas.Surface.SmoothMulticurveTwoPunctures

/-!
# Tests for the set `B^d(F)`

`Skein.basicDiagrams F` is the set of the link diagrams on the surface `F` without vertices and
without trivial components.

* Membership: a diagram is a member exactly when it is a multicurve of the surface without marked
  points, in the senses of `Skein.SurfaceDiagram.IsMulticurve` and of `Skein.Multicurve`; when it
  has no crossing and no trivial loop can be removed from it; when it is an arc near each of its
  points and none of its components is a contractible simple closed curve.
* The empty diagram is a member of `B^d(F)` for every surface `F`; the set is closed under
  isotopy of `F`.
* The members and the links in `F` without trivial components: a member marks nothing and is
  determined by its set of curves, and the sets of curves of the members are exactly the compact
  subsets of `F` that are smooth arcs near each of their points and have no contractible simple
  closed curve among their components.  A finite disjoint union of smooth simple closed curves,
  none of them contractible, is the set of curves of exactly one member, and the set of curves of
  a member whose components are smooth simple closed curves is a smooth multicurve.
* Examples: the circle about the puncture of the punctured half-plane is a member, and so are
  the two circles about the punctures of the twice-punctured half-plane, taken together.  In the
  half-plane itself a round circle is not a member, and no member has a simple closed curve
  among its components; the figure-eight, which has a crossing and no trivial component, is not a
  member.  On the punctured half-plane a round circle that does not go round the puncture is not
  the set of curves of a member.
* The classes of the members form a basis of the skein space of diagrams.
-/

namespace Skein.BasicDiagramsSanity

open scoped Manifold ContDiff Topology

open SurfaceDiagram

/-! ### All surfaces -/

section General

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A link diagram on `F` is in `B^d(F)` exactly when it is a multicurve of the surface `F`
without marked points, in the sense of `Skein.SurfaceDiagram.IsMulticurve`. -/
theorem mem_basicDiagrams_iff_isMulticurve (D : SurfaceDiagram (∅ : Set F)) :
    D ∈ basicDiagrams F ↔ D.IsMulticurve :=
  Iff.rfl

/-- The members of `B^d(F)` are the diagrams of the multicurves, in the sense of
`Skein.Multicurve`, of the surface `F` without marked points. -/
theorem basicDiagrams_eq_range_toSurfaceDiagram :
    basicDiagrams F = Set.range (Multicurve.toSurfaceDiagram (B := (∅ : Set F))) := by
  ext D
  exact ⟨fun h => ⟨⟨D, h⟩, rfl⟩, by rintro ⟨C, rfl⟩; exact C.isMulticurve⟩

/-- A link diagram on `F` is in `B^d(F)` exactly when it has no crossing and no trivial loop can
be removed from it. -/
theorem mem_basicDiagrams_iff_isLoopRemoval (D : SurfaceDiagram (∅ : Set F)) :
    D ∈ basicDiagrams F ↔
      D.crossings = ∅ ∧ ∀ D' : SurfaceDiagram (∅ : Set F), ¬ D.IsLoopRemoval D' := by
  constructor
  · exact fun h => ⟨h.1, fun D' h' => h'.not_isMulticurve h⟩
  · rintro ⟨hc, hl⟩
    refine SurfaceDiagram.isMulticurve_iff.2 ⟨hc, Set.not_nonempty_iff_eq_empty.1 fun hne => ?_⟩
    obtain ⟨D', hD'⟩ := exists_isLoopRemovalOf hne
    exact hl D' hD'

/-- A link diagram on `F` is in `B^d(F)` exactly when it has no vertex, so that it is a smooth
arc near each of its points, and none of its connected components is a contractible simple
closed curve of `F`, in the sense of `Surface.IsContractibleCurve`. -/
theorem mem_basicDiagrams_iff_isArcAt (D : SurfaceDiagram (∅ : Set F)) :
    D ∈ basicDiagrams F ↔ (∀ p ∈ D.carrier, IsArcAt D.carrier p) ∧
      ∀ p ∈ D.carrier, ¬ Surface.IsContractibleCurve (connectedComponentIn D.carrier p) := by
  constructor
  · refine fun hD => ⟨fun p hp => ?_, hD.2⟩
    rcases D.local_model p hp with h | h | h
    · exact h
    · exact absurd (show p ∈ D.crossings from h) (by rw [hD.1]; exact Set.notMem_empty p)
    · obtain ⟨-, b, hb, -⟩ := D.end_mem p hp (isBoundaryPoint_of_isEndAt h)
      exact absurd hb (Set.notMem_empty b)
  · rintro ⟨ha, hc⟩
    refine ⟨Set.eq_empty_iff_forall_notMem.2 fun p hp => ?_, hc⟩
    exact not_isCrossingAt_of_isArcAt (ha p (D.crossings_subset hp)) _ hp

/-- A link diagram without curves is in `B^d(F)`. -/
theorem mem_of_carrier_eq_empty (D : SurfaceDiagram (∅ : Set F)) (hD : D.carrier = ∅) :
    D ∈ basicDiagrams F :=
  SurfaceDiagram.isMulticurve_of_carrier_eq_empty hD

/-- The empty diagram is an element of `B^d(F)`, for every surface `F`: there is a member
without curves. -/
theorem exists_mem_carrier_eq_empty : ∃ D ∈ basicDiagrams F, D.carrier = ∅ :=
  ⟨ofArcs ∅ ∅ isCompact_empty fun _ hp => absurd hp (Set.notMem_empty _),
    mem_of_carrier_eq_empty _ rfl, rfl⟩

/-- The set `B^d(F)` is closed under isotopy of the surface: a link diagram isotopic to a member
is a member. -/
theorem mem_of_isotopic {D D' : SurfaceDiagram (∅ : Set F)} (hD : D ∈ basicDiagrams F)
    (h : D.IsotopicB D') : D' ∈ basicDiagrams F :=
  SurfaceDiagram.IsMulticurve.of_isotopic hD h

/-- A member of `B^d(F)` marks nothing: it has no vertex. -/
theorem mark_eq_of_mem {D : SurfaceDiagram (∅ : Set F)} (hD : D ∈ basicDiagrams F) (p : F) :
    D.mark p = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop) :=
  D.mark_eq_false_of_notMem (by rw [hD.1]; exact Set.notMem_empty p)

/-- A member of `B^d(F)` is determined by its set of curves: two members with the same curves
are equal. -/
theorem injOn_carrier : Set.InjOn SurfaceDiagram.carrier (basicDiagrams F) :=
  fun _ hD _ hD' h =>
    ext' h (funext fun p => (mark_eq_of_mem hD p).trans (mark_eq_of_mem hD' p).symm)

/-- **The members of `B^d(F)` are the links in `F` without trivial components.**  The sets of
curves of the members of `B^d(F)` are exactly the compact subsets of `F` that are a smooth arc
near each of their points, the links in `F`, none of whose connected components is a
contractible simple closed curve. -/
theorem image_carrier :
    SurfaceDiagram.carrier '' basicDiagrams F =
      {C : Set F | IsCompact C ∧ (∀ p ∈ C, IsArcAt C p) ∧
        ∀ p ∈ C, ¬ Surface.IsContractibleCurve (connectedComponentIn C p)} := by
  ext C
  constructor
  · rintro ⟨D, hD, rfl⟩
    have h := (mem_basicDiagrams_iff_isArcAt D).1 hD
    exact ⟨D.isCompact_carrier, h.1, h.2⟩
  · rintro ⟨hC, ha, hc⟩
    exact ⟨ofArcs ∅ C hC ha, (mem_basicDiagrams_iff_isArcAt _).2 ⟨ha, hc⟩, rfl⟩

/-- A link in `F` given by its components is in `B^d(F)`: a finite union of pairwise disjoint
smooth simple closed curves of `F`, none of them contractible, is the set of curves of exactly
one member of `B^d(F)`. -/
theorem existsUnique_mem_carrier_eq_iUnion [T2Space F] {n : ℕ} {c : Fin n → Set F}
    (hc : ∀ i, Surface.IsSmoothSimpleClosedCurve (c i) ∧ ¬ Surface.IsContractibleCurve (c i))
    (hd : Pairwise (Function.onFun Disjoint c)) :
    ∃! D : SurfaceDiagram (∅ : Set F), D ∈ basicDiagrams F ∧ D.carrier = ⋃ i, c i := by
  have hC : Surface.IsSmoothMulticurve (⋃ i, c i) :=
    ⟨n, c, fun i => ⟨(hc i).1, fun h => (hc i).2 h.isContractibleCurve⟩, hd, rfl⟩
  obtain ⟨D, hDC, h0⟩ := exists_carrier_eq_of_isSmoothMulticurve hC
  have hD : D ∈ basicDiagrams F := by
    refine ⟨h0, fun p hp => ?_⟩
    rw [hDC] at hp ⊢
    obtain ⟨i, hpi⟩ := Set.mem_iUnion.1 hp
    rw [Surface.connectedComponentIn_iUnion_eq (fun j => (hc j).1) hd hpi]
    exact (hc i).2
  exact ⟨D, ⟨hD, hDC⟩, fun D' hD' => injOn_carrier hD'.1 hD (hD'.2.trans hDC.symm)⟩

/-- The set of curves of a member of `B^d(F)` all of whose components are smooth simple closed
curves is a smooth multicurve of `F`, a link in `F` without trivial components in the sense of
`Surface.IsSmoothMulticurve`: a curve that bounds a smooth disc is contractible. -/
theorem isSmoothMulticurve_carrier [T2Space F] {D : SurfaceDiagram (∅ : Set F)}
    (hD : D ∈ basicDiagrams F)
    (hs : ∀ p ∈ D.carrier, Surface.IsSmoothSimpleClosedCurve (connectedComponentIn D.carrier p)) :
    Surface.IsSmoothMulticurve D.carrier :=
  SurfaceDiagram.isSmoothMulticurve_carrier ⟨hD.1, fun p hp h =>
    h.elim (fun h' => hD.2 p hp h'.isContractibleCurve) fun h' => h' (hs p hp)⟩

/-- On a contractible surface every simple closed curve is contractible: no member of `B^d(F)`
has a simple closed curve among its connected components. -/
theorem not_isSimpleClosedCurve_connectedComponentIn [ContractibleSpace F]
    {D : SurfaceDiagram (∅ : Set F)} (hD : D ∈ basicDiagrams F) {p : F} (hp : p ∈ D.carrier) :
    ¬ Surface.IsSimpleClosedCurve (connectedComponentIn D.carrier p) :=
  fun h => hD.2 p hp h.isContractibleCurve

/-- **The members of `B^d(F)` give a basis of the skein space of diagrams** (Przytycki's Lemma
3.3).  The skein space of diagrams `SD(F; R, A)` has a basis indexed by the isotopy classes of
the members of `B^d(F)`: every class contains a member, and the basis vector at a class is the
class in `SD(F; R, A)` of each member of `B^d(F)` that lies in it. -/
theorem exists_basis [T2Space F] (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ b : Module.Basis (MulticurveClass (∅ : Set F)) R (diagramSkeinSpace R A F),
      (∀ c : MulticurveClass (∅ : Set F), ∃ D ∈ basicDiagrams F, D ∈ c) ∧
        ∀ c : MulticurveClass (∅ : Set F), ∀ D ∈ basicDiagrams F, D ∈ c →
          b c = diagramSkeinSpace.mk R A D := by
  obtain ⟨b, hb⟩ := exists_basis_multicurveClass R A
    (Set.empty_subset ((𝓡∂ 2).boundary F))
  refine ⟨b, fun c => ?_, fun c D _ hDc => ?_⟩
  · obtain ⟨D, hD, rfl⟩ := MulticurveClass.exists_of_eq c
    exact ⟨D, hD, (MulticurveClass.mem_of_iff hD).2 ⟨hD, IsotopicB.refl D⟩⟩
  · obtain ⟨hD', rfl⟩ := MulticurveClass.exists_of_eq_of_mem hDc
    exact hb D hD'

end General

/-! ### The punctured half-plane: an essential circle -/

/-- A member of `B^d(F)` with one curve: on the half-plane without the point `(2, 0)` the diagram
whose curve is the round circle of radius `1` about the puncture is in `B^d`; this loop is not
contractible. -/
theorem core_mem :
    PuncturedPlane.core ∈ basicDiagrams PuncturedPlane.surface ∧
      PuncturedPlane.core.carrier =
        {x : PuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + (x.1.1 1 - 0) ^ 2 = 1} :=
  ⟨PuncturedPlane.isMulticurve_core, rfl⟩

/-- Whether a loop is trivial depends on the loop: on the same punctured half-plane the round
circle of radius `1` about the point `(2, 3)`, which does not go round the puncture, is not the
set of curves of a member of `B^d`. -/
theorem not_exists_mem_carrier_eq_circle_three :
    ¬ ∃ D ∈ basicDiagrams PuncturedPlane.surface,
      D.carrier = Subtype.val ⁻¹' Circle.circle 3 := by
  rintro ⟨D, hD, hDa⟩
  have hb := Surface.boundsSmoothDisk_preimage_circle_three
  obtain ⟨p, hp⟩ := hb.isConnected.nonempty
  refine hD.2 p (hDa ▸ hp) ?_
  rw [hDa, hb.isConnected.isPreconnected.connectedComponentIn hp]
  exact hb.isContractibleCurve

/-- The set `B^d` of the punctured half-plane has members that are not isotopic: the circle about
the puncture is not isotopic to a member without curves. -/
theorem not_isotopic_core_of_carrier_eq_empty :
    ∀ D ∈ basicDiagrams PuncturedPlane.surface, D.carrier = ∅ →
      ¬ PuncturedPlane.core.IsotopicB D :=
  fun D _ hD => PuncturedPlane.not_isotopic_core_empty D hD

/-! ### The twice-punctured half-plane: a link of two curves -/

/-- A member of `B^d(F)` with two curves: on the half-plane without the points `(2, 0)` and
`(2, 3)` the two round circles of radius `1` about the punctures are together the set of curves
of exactly one member of `B^d`, and this set is not connected. -/
theorem existsUnique_mem_carrier_eq_cores :
    (∃! D : SurfaceDiagram (∅ : Set TwoPunctures.surface),
      D ∈ basicDiagrams TwoPunctures.surface ∧
        D.carrier = Subtype.val ⁻¹' (Circle.circle 0 ∪ Circle.circle 3)) ∧
      ¬ IsConnected
        (Subtype.val ⁻¹' (Circle.circle 0 ∪ Circle.circle 3) : Set TwoPunctures.surface) := by
  refine ⟨?_, Surface.TwoPunctures.not_isConnected_cores⟩
  have hU : (Subtype.val ⁻¹' (Circle.circle 0 ∪ Circle.circle 3) : Set TwoPunctures.surface) =
      ⋃ i, (![Subtype.val ⁻¹' Circle.circle 0, Subtype.val ⁻¹' Circle.circle 3] :
        Fin 2 → Set TwoPunctures.surface) i := by
    ext x
    simp only [Set.preimage_union, Set.mem_union, Set.mem_iUnion, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hU]
  refine existsUnique_mem_carrier_eq_iUnion (fun i => ?_) fun i j hij => ?_
  · fin_cases i
    · refine ⟨Surface.TwoPunctures.isSmoothSimpleClosedCurve_core_zero, ?_⟩
      have h := Surface.not_isContractibleCurve_of_retraction
        (circleLoop TwoPunctures.surface 0 TwoPunctures.circle_zero_subset_surface)
        (isEmbedding_circleLoop _)
        (Circle.ofNonzero.comp (circleDirection TwoPunctures.surface 0
          TwoPunctures.apply_one_ne_zero))
        (ofNonzero_circleDirection_circleLoop _ _)
      rwa [range_circleLoop] at h
    · refine ⟨Surface.TwoPunctures.isSmoothSimpleClosedCurve_core_three, ?_⟩
      have h := Surface.not_isContractibleCurve_of_retraction
        (circleLoop TwoPunctures.surface 3 TwoPunctures.circle_three_subset_surface)
        (isEmbedding_circleLoop _)
        (Circle.ofNonzero.comp (circleDirection TwoPunctures.surface 3
          TwoPunctures.apply_one_ne_three))
        (ofNonzero_circleDirection_circleLoop _ _)
      rwa [range_circleLoop] at h
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact TwoPunctures.disjoint_cores
    · exact TwoPunctures.disjoint_cores.symm
    · exact absurd rfl hij

/-! ### The half-plane: trivial loops and a crossing -/

/-- A diagram with a trivial component is not in `B^d(F)`: in the half-plane the round circle of
radius `1` about the point `(2, a)` is a contractible loop, so its diagram is not a member.  The
same circle about a puncture is a member, `core_mem`. -/
theorem circleDiagram_notMem (a : ℝ) :
    Circle.circleDiagram ∅ a ∉ basicDiagrams (EuclideanHalfSpace 2) :=
  Circle.not_isMulticurve_circleDiagram ∅ a

/-- No member of `B^d` of the half-plane has the round circle about the point `(2, a)` as its
set of curves. -/
theorem not_exists_mem_carrier_eq_circle (a : ℝ) :
    ¬ ∃ D ∈ basicDiagrams (EuclideanHalfSpace 2), D.carrier = Circle.circle a := by
  rintro ⟨D, hD, hDa⟩
  have hp := Circle.loop_one_mem_circle a
  refine hD.2 (Circle.loop a 1) (hDa ▸ hp) ?_
  rw [hDa, Circle.connectedComponentIn_circle hp]
  exact Circle.isContractibleCurve_circle a

/-- The half-plane is contractible: no member of its set `B^d` has a simple closed curve among
its connected components. -/
theorem not_isSimpleClosedCurve_connectedComponentIn_halfPlane
    {D : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2))}
    (hD : D ∈ basicDiagrams (EuclideanHalfSpace 2)) {p : EuclideanHalfSpace 2}
    (hp : p ∈ D.carrier) : ¬ Surface.IsSimpleClosedCurve (connectedComponentIn D.carrier p) := by
  have : ContractibleSpace (EuclideanHalfSpace 2) :=
    (EuclideanHalfSpace.convex (n := 2)).contractibleSpace ⟨0, by simp⟩
  exact not_isSimpleClosedCurve_connectedComponentIn hD hp

/-- A diagram with a vertex is not in `B^d(F)`, also when it has no trivial component: the two
figure-eight diagrams of the half-plane, which have one crossing, marked in the two possible
ways, are not members, although no connected component of the figure-eight curve is a
contractible simple closed curve. -/
theorem figureEight_notMem :
    FigureEight.inner ∅ ∉ basicDiagrams (EuclideanHalfSpace 2) ∧
      FigureEight.outer ∅ ∉ basicDiagrams (EuclideanHalfSpace 2) ∧
      ∀ p ∈ FigureEight.curve,
        ¬ Surface.IsContractibleCurve (connectedComponentIn FigureEight.curve p) := by
  refine ⟨fun h => ?_, fun h => ?_,
    fun _ hp => FigureEight.not_isContractibleCurve_connectedComponentIn hp⟩
  · have h1 := h.1
    rw [FigureEight.inner, FigureEight.crossings_figureEight] at h1
    exact Set.singleton_ne_empty _ h1
  · have h1 := h.1
    rw [FigureEight.outer, FigureEight.crossings_figureEight] at h1
    exact Set.singleton_ne_empty _ h1

end Skein.BasicDiagramsSanity
