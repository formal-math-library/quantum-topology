/-
Tests for the set of isotopy classes of even simple diagrams.
-/
import Canon.Surface.DiagramClasses
import Canon.Surface.EvenSimpleDiagram
import Canon.Surface.PeripheralSimpleDiagram.Sanity
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.EndIsotopy
import Canon.Lemmas.Surface.IntersectionValues
import Canon.Lemmas.Surface.PeripheralSimpleDiagram
import Canon.Lemmas.Surface.TorusEvenDegree
import Canon.Lemmas.Surface.TorusEvenMeridians

/-!
# Tests for `Surface.evenDiagramClasses`

* Members.  The class of an even simple diagram lies in `S^ev`, and every class of `S^ev` is
  such a class; the class of a simple diagram lies in `S^ev` exactly when the diagram is
  isotopic to an even one.  The class of the empty diagram lies in `S^ev`.  The set `S^ev` is
  also the set of classes of the even simple diagrams in the sense of
  `Surface.IsEvenSimpleDiagram`, and the set of classes having a member all of whose geometric
  intersection numbers with loops are even.
* The inclusion `S^∂ ⊆ S^ev` near the punctures, the peripheral simple diagrams being those of
  `Surface.IsPeripheralSimpleDiagram`.  A simple diagram lying in the closed part of an end of
  a Hausdorff space, for instance in the union of disjoint punctured discs around the punctures
  of a punctured surface, meets every loop in zero points after a move, and its class lies in
  `S^ev`.  So does a simple diagram of an open set of the plane lying in a punctured disc around
  one of its punctures; in the sphere with three punctures the circle around one puncture is a
  peripheral simple diagram whose class lies in `S^ev` and is not the class of the empty
  diagram.
* The punctured plane, a sphere with two punctures: `S^ev = S`, and the class of the unit
  circle is a class of `S^ev` other than the class of the empty diagram.
* The torus, a closed surface: the class of two parallel meridians lies in `S^ev` and is not
  the class of a peripheral simple diagram; the class of one meridian, and the class of any
  single loop, does not lie in `S^ev`.  So there `S^ev` lies properly between the class of the
  empty diagram and `S`.
-/

namespace Surface.DiagramClassesSanity

open Topology Set

variable {X : Type*} [TopologicalSpace X]

/-! ### Members -/

/-- The class of an even simple diagram lies in `S^ev`. -/
theorem mk_mem_evenDiagramClasses {α : Set X} (h : IsEvenDiagram α) :
    MulticurveClass.mk α h.1 ∈ evenDiagramClasses X :=
  ⟨α, ⟨h.1, rfl⟩, h⟩

/-- The class of a simple diagram lies in `S^ev` exactly when the diagram is isotopic to an
even simple diagram. -/
theorem mk_mem_evenDiagramClasses_iff {α : Set X} (hα : IsMulticurve α) :
    MulticurveClass.mk α hα ∈ evenDiagramClasses X ↔
      ∃ α' : Set X, IsEvenDiagram α' ∧ IsotopicB α' α := by
  constructor
  · rintro ⟨α', ⟨h', e⟩, hev⟩
    exact ⟨α', hev, (MulticurveClass.mk_eq_mk_iff h' hα).1 e⟩
  · rintro ⟨α', hev, hiso⟩
    exact ⟨α', ⟨hev.1, (MulticurveClass.mk_eq_mk_iff hev.1 hα).2 hiso⟩, hev⟩

/-- The class of the empty diagram lies in `S^ev`: the empty diagram meets no loop. -/
theorem mk_empty_mem_evenDiagramClasses :
    MulticurveClass.mk ∅ isMulticurve_empty ∈ evenDiagramClasses X :=
  ⟨∅, ⟨isMulticurve_empty, rfl⟩, isMulticurve_empty,
    fun β _ => ⟨0, ⟨0, rfl⟩, by rw [geometricIntersection_empty_left]; rfl⟩⟩

/-- Every class of `S^ev` is the class of an even simple diagram: `S^ev` is the image of the set
of even simple diagrams under the class map. -/
theorem exists_mk_eq_of_mem_evenDiagramClasses {c : MulticurveClass X}
    (hc : c ∈ evenDiagramClasses X) :
    ∃ (α : Set X) (h : IsEvenDiagram α), MulticurveClass.mk α h.1 = c := by
  obtain ⟨α, ⟨_, e⟩, hev⟩ := hc
  exact ⟨α, hev, e⟩

/-- The set `S^ev` is the set of the classes of the even simple diagrams in the sense of
`Surface.IsEvenSimpleDiagram`, where evenness is the vanishing of the intersection numbers
modulo two. -/
theorem mem_evenDiagramClasses_iff_isEvenSimpleDiagram {c : MulticurveClass X} :
    c ∈ evenDiagramClasses X ↔ ∃ α : Set X, α ∈ c ∧ IsEvenSimpleDiagram α := by
  have key : ∀ α : Set X, IsEvenSimpleDiagram α ↔ IsEvenDiagram α := by
    intro α
    refine and_congr_right fun _ => forall_congr' fun β => imp_congr_right fun _ => ?_
    constructor
    · rintro ⟨n, h, hn⟩
      exact ⟨n, (ZMod.natCast_eq_zero_iff_even).1 hn, h⟩
    · rintro ⟨n, hn, h⟩
      exact ⟨n, h, (ZMod.natCast_eq_zero_iff_even).2 hn⟩
  exact exists_congr fun α => and_congr_right fun _ => (key α).symm

/-- The set `S^ev` in the words of the source: a class lies in it exactly when it has a member
whose geometric intersection number with every loop is an even number. -/
theorem mem_evenDiagramClasses_iff_forall_even {c : MulticurveClass X} :
    c ∈ evenDiagramClasses X ↔ ∃ α : Set X, α ∈ c ∧
      ∀ β : Set X, IsSimpleClosedCurve β → ∃ n : ℕ, Even n ∧ geometricIntersection α β = n :=
  exists_congr fun _ => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.1, h.2⟩⟩

/-! ### Near the punctures: `S^∂ ⊆ S^ev` -/

/-- A simple diagram lying in the closed part of an end is even.  Let `j` be an open embedding
of a product `Y × ℝ`, `Y` compact, in a Hausdorff space `X`, such that the image of
`Y × (-∞, c]` is closed: for a punctured surface, the union of disjoint punctured discs around
the punctures, in polar coordinates.  A simple diagram in that image can be pushed towards the
punctures, off any given loop, so all its geometric intersection numbers vanish. -/
theorem isEvenDiagram_of_subset_end [T2Space X] {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] {j : Y × ℝ → X} (hj : IsOpenEmbedding j) {c : ℝ}
    (hcl : IsClosed (j '' {p : Y × ℝ | p.2 ≤ c})) {α : Set X} (hα : IsMulticurve α)
    (hαj : α ⊆ j '' {p : Y × ℝ | p.2 ≤ c}) :
    IsEvenDiagram α ∧ ∀ β : Set X, IsSimpleClosedCurve β → geometricIntersection α β = 0 := by
  have key : ∀ β : Set X, IsSimpleClosedCurve β → geometricIntersection α β = 0 := fun β hβ =>
    geometricIntersection_eq_zero_of_end hj hcl hα.isCompact hαj hβ.isCompact
  exact ⟨⟨hα, fun β hβ => ⟨0, ⟨0, rfl⟩, by rw [key β hβ]; rfl⟩⟩, key⟩

/-- The class of a peripheral simple diagram lying in the closed part of an end is a class of
`S^ev`: near the punctures, `S^∂ ⊆ S^ev`. -/
theorem mk_mem_evenDiagramClasses_of_subset_end [T2Space X] {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] {j : Y × ℝ → X} (hj : IsOpenEmbedding j) {c : ℝ}
    (hcl : IsClosed (j '' {p : Y × ℝ | p.2 ≤ c})) {α : Set X}
    (hα : IsPeripheralSimpleDiagram α) (hαj : α ⊆ j '' {p : Y × ℝ | p.2 ≤ c}) :
    MulticurveClass.mk α hα.isMulticurve ∈ evenDiagramClasses X :=
  ⟨α, ⟨hα.isMulticurve, rfl⟩, (isEvenDiagram_of_subset_end hj hcl hα.isMulticurve hαj).1⟩

/-- A simple diagram near a puncture of a planar surface is even.  Let `U` be an open set of
the plane and `v` a point outside `U` such that the disc of radius `R` about `v`, without `v`,
lies in `U`.  A simple diagram of `U` lying in that disc has geometric intersection number zero
with every loop of `U`. -/
theorem isEvenDiagram_of_subset_ball {U : Set ℂ} (hU : IsOpen U) {v : ℂ} (hv : v ∉ U) {R : ℝ}
    (hR : 0 < R) (hball : Metric.ball v R \ {v} ⊆ U) {α : Set ↥U} (hα : IsMulticurve α)
    (hαR : ∀ x ∈ α, (x : ℂ) ∈ Metric.ball v R) :
    IsEvenDiagram α ∧ ∀ β : Set ↥U, IsSimpleClosedCurve β → geometricIntersection α β = 0 := by
  have key : ∀ β : Set ↥U, IsSimpleClosedCurve β → geometricIntersection α β = 0 := fun β hβ =>
    geometricIntersection_eq_zero_of_subset_ball hU hv hR hball hα.isCompact hαR hβ.isCompact
  exact ⟨⟨hα, fun β hβ => ⟨0, ⟨0, rfl⟩, by rw [key β hβ]; rfl⟩⟩, key⟩

/-- In the sphere with three punctures, realised as the plane without `0` and `1`, the circle of
radius `1 / 2` about the puncture `0` is a peripheral simple diagram whose class lies in `S^ev`
and is not the class of the empty diagram. -/
theorem mk_thrice_punctured_sphere_circle_mem_evenDiagramClasses :
    ∃ h : IsPeripheralSimpleDiagram
        {x : ↥{z : ℂ | z ≠ 0 ∧ z ≠ 1} | (x : ℂ) ∈ Metric.sphere (0 : ℂ) (1 / 2)},
      MulticurveClass.mk _ h.isMulticurve ∈ evenDiagramClasses ↥{z : ℂ | z ≠ 0 ∧ z ≠ 1} ∧
        MulticurveClass.mk _ h.isMulticurve ≠ MulticurveClass.mk ∅ isMulticurve_empty := by
  have hp := PeripheralSimpleDiagramSanity.isPeripheralSimpleDiagram_thrice_punctured_sphere
  have h := hp.isMulticurve
  have hU : IsOpen {z : ℂ | z ≠ 0 ∧ z ≠ 1} := isOpen_ne.inter isOpen_ne
  have hv : (0 : ℂ) ∉ {z : ℂ | z ≠ 0 ∧ z ≠ 1} := fun h0 => h0.1 rfl
  have hball : Metric.ball (0 : ℂ) 1 \ {0} ⊆ {z : ℂ | z ≠ 0 ∧ z ≠ 1} := by
    rintro z ⟨hz, hz0⟩
    refine ⟨hz0, ?_⟩
    rintro rfl
    rw [mem_ball_zero_iff, norm_one] at hz
    exact lt_irrefl _ hz
  refine ⟨hp, ⟨_, ⟨h, rfl⟩, (isEvenDiagram_of_subset_ball hU hv one_pos hball h ?_).1⟩,
    fun he => ?_⟩
  · intro x hx
    have hx' : ‖(x : ℂ)‖ = 1 / 2 := mem_sphere_zero_iff_norm.1 hx
    rw [mem_ball_zero_iff, hx']
    norm_num
  · have h1 : (⟨1 / 2, by norm_num, by norm_num⟩ : ↥{z : ℂ | z ≠ 0 ∧ z ≠ 1}) ∈
        {x : ↥{z : ℂ | z ≠ 0 ∧ z ≠ 1} | (x : ℂ) ∈ Metric.sphere (0 : ℂ) (1 / 2)} := by
      change (1 / 2 : ℂ) ∈ Metric.sphere (0 : ℂ) (1 / 2)
      rw [mem_sphere_zero_iff_norm]
      norm_num
    rw [(MulticurveClass.mk_empty_eq_mk_iff isMulticurve_empty h).1 he.symm] at h1
    exact h1

/-! ### The punctured plane -/

/-- In the punctured plane, a sphere with two punctures, every class of simple diagrams is
even: `S^ev = S`. -/
theorem evenDiagramClasses_punctured_plane :
    evenDiagramClasses {z : ℂ // z ≠ 0} = univ := by
  refine eq_univ_of_forall fun c => ?_
  obtain ⟨C, hC, rfl⟩ := MulticurveClass.exists_mk_eq c
  refine ⟨C, ⟨hC, rfl⟩, hC, fun β hβ => ⟨0, ⟨0, rfl⟩, ?_⟩⟩
  rw [geometricIntersection_puncturedPlane_eq_zero hC.isCompact hβ.isCompact]
  rfl

/-- The class of the unit circle of the punctured plane is a class of `S^ev`, and it is not the
class of the empty diagram. -/
theorem mk_punctured_plane_unit_circle_mem_evenDiagramClasses :
    MulticurveClass.mk _ isMulticurve_punctured_plane_unit_circle ∈
        evenDiagramClasses {z : ℂ // z ≠ 0} ∧
      MulticurveClass.mk ∅ isMulticurve_empty ≠
        MulticurveClass.mk _ isMulticurve_punctured_plane_unit_circle := by
  refine ⟨?_, fun he => ?_⟩
  · rw [evenDiagramClasses_punctured_plane]
    exact mem_univ _
  · have h1 : (⟨1, one_ne_zero⟩ : {z : ℂ // z ≠ 0}) ∈
        {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1} := by
      change ‖(1 : ℂ)‖ = 1
      exact norm_one
    rw [(MulticurveClass.mk_empty_eq_mk_iff isMulticurve_empty
      isMulticurve_punctured_plane_unit_circle).1 he] at h1
    exact h1

/-! ### The torus -/

/-- The class of two parallel meridians of the torus lies in `S^ev`. -/
theorem mk_torus_two_meridians_mem_evenDiagramClasses :
    MulticurveClass.mk {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1}
      isMulticurve_torus_two_meridians ∈ evenDiagramClasses (Circle × Circle) :=
  ⟨_, ⟨isMulticurve_torus_two_meridians, rfl⟩, TorusEven.isEvenDiagram_torus_two_meridians⟩

/-- No class of a single loop of the torus lies in `S^ev`: every diagram isotopic to a loop is
a loop, and a loop of the torus which is a simple diagram meets some loop once. -/
theorem mk_notMem_evenDiagramClasses_torus_of_isSimpleClosedCurve {C : Set (Circle × Circle)}
    (hC : IsSimpleClosedCurve C) (h : IsMulticurve C) :
    MulticurveClass.mk C h ∉ evenDiagramClasses (Circle × Circle) := by
  rintro ⟨α, ⟨hα, e⟩, hev⟩
  have hiso : IsotopicB α C := (MulticurveClass.mk_eq_mk_iff hα h).1 e
  exact TorusEven.not_isEvenDiagram_of_isSimpleClosedCurve (hiso.symm.isSimpleClosedCurve hC) hev

/-- The class of the meridian of the torus does not lie in `S^ev`: on the torus, `S^ev` is a
proper subset of `S`. -/
theorem mk_torus_meridian_notMem_evenDiagramClasses :
    MulticurveClass.mk {p : Circle × Circle | p.2 = 1} isMulticurve_torus_meridian ∉
      evenDiagramClasses (Circle × Circle) :=
  mk_notMem_evenDiagramClasses_torus_of_isSimpleClosedCurve isSimpleClosedCurve_torus_meridian _

/-- The class of two parallel meridians of the torus is not the class of a peripheral simple
diagram: the torus is compact, so its only peripheral simple diagram is the empty one.  With
`mk_torus_two_meridians_mem_evenDiagramClasses`, on the torus `S^∂` is a proper subset of
`S^ev`. -/
theorem mk_torus_two_meridians_ne_mk_of_isPeripheralSimpleDiagram {α : Set (Circle × Circle)}
    (hα : IsPeripheralSimpleDiagram α) :
    MulticurveClass.mk α hα.isMulticurve ≠
      MulticurveClass.mk {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1}
        isMulticurve_torus_two_meridians := by
  intro he
  have h0 : α = ∅ := isPeripheralSimpleDiagram_iff_eq_empty_of_compactSpace.1 hα
  subst h0
  have h1 : ((1 : Circle), (1 : Circle)) ∈ {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} :=
    Or.inl rfl
  rw [(MulticurveClass.mk_empty_eq_mk_iff hα.isMulticurve
    isMulticurve_torus_two_meridians).1 he] at h1
  exact h1

/-- On the torus the class of the empty diagram lies in `S^ev`, and `S^ev` is neither that class
alone nor the whole of `S`. -/
theorem torus_chain :
    MulticurveClass.mk ∅ isMulticurve_empty ∈ evenDiagramClasses (Circle × Circle) ∧
      evenDiagramClasses (Circle × Circle) ≠ {MulticurveClass.mk ∅ isMulticurve_empty} ∧
      evenDiagramClasses (Circle × Circle) ≠ univ := by
  refine ⟨mk_empty_mem_evenDiagramClasses, fun he => ?_, fun he => ?_⟩
  · have h2 := mk_torus_two_meridians_mem_evenDiagramClasses
    rw [he] at h2
    exact mk_torus_two_meridians_ne_mk_of_isPeripheralSimpleDiagram
      isPeripheralSimpleDiagram_empty h2.symm
  · have h1 := mk_torus_meridian_notMem_evenDiagramClasses
    rw [he] at h1
    exact h1 (mem_univ _)

end Surface.DiagramClassesSanity
