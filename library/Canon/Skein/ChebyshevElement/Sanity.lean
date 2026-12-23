/-
Tests for the notions of `Canon.Skein.ChebyshevElement`.
-/
import Canon.Skein.ChebyshevElement
import Canon.Skein.ThreadedDiagram
import Canon.Lemmas.Skein.ChebyshevFamily
import Canon.Lemmas.Skein.ChebyshevPrimitive
import Canon.Lemmas.Skein.ThreadedIndependent
import Canon.Lemmas.Skein.ThreadedDiagramFiniteType
import Canon.Lemmas.Surface.SmoothIsotopyRound
import Canon.Lemmas.Surface.SmoothMulticurveTwoPunctures
import Canon.Lemmas.Skein.HalfPlaneBall
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Tests for the Chebyshev element of a simple diagram

The examples live on a surface of finite type and on two surfaces with boundary.  The surface of
finite type is the open half-plane without the point `(2, 0)`, an open annulus: a sphere without
two points; the circle `annulusCore` of radius `1` about the removed point is its core.  The
surfaces with boundary are the closed half-plane without the point `(2, 0)`, in which the circle
`puncturedCircle 0` of radius `1` and the circle `halfCircle` of radius `1 / 2` about the puncture
are parallel, while `puncturedCircle 3` bounds a disc; and the closed half-plane without the
points `(2, 0)` and `(2, 3)`, in which the circles `twicePuncturedCircle 0` and
`twicePuncturedCircle 3` go round one puncture each and are not isotopic.

The proofs are in `Canon.Lemmas.Skein.ChebyshevFamily`, where the first part of the condition
`Skein.IsChebyshevFamily` is written out, so that the file does not use the notions tested here,
and in `Canon.Lemmas.Skein.ChebyshevPrimitive`, where its second part, that the curves form a
primitive diagram, is derived from the first.
-/

namespace Skein.ChebyshevElementSanity

open scoped Manifold ContDiff

open Set Surface Skein.SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The round circle of radius `1` about the removed point `(2, 0)` in the open half-plane
without that point: the core of this open annulus. -/
abbrev annulusCore : Set OpenPuncturedPlane.surface :=
  {x | (x.1.1 0 - 2) ^ 2 + (x.1.1 1 - 0) ^ 2 = 1}

/-- The round circle of radius `1` about `(2, a)` in the half-plane without the point `(2, 0)`:
for `a = 0` it goes round the puncture, for `a = 3` it bounds a disc. -/
abbrev puncturedCircle (a : ℝ) : Set PuncturedPlane.surface :=
  {x | (x.1.1 0 - 2) ^ 2 + (x.1.1 1 - a) ^ 2 = 1}

/-- The round circle of radius `1 / 2` about the puncture `(2, 0)` of the punctured half-plane:
a parallel copy of `puncturedCircle 0`. -/
abbrev halfCircle : Set PuncturedPlane.surface :=
  {x | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4}

/-- The round circle of radius `1` about `(2, a)` in the half-plane without the points `(2, 0)`
and `(2, 3)`: for `a = 0` and for `a = 3` it goes round one of the two punctures. -/
abbrev twicePuncturedCircle (a : ℝ) : Set TwoPunctures.surface :=
  {x | (x.1.1 0 - 2) ^ 2 + (x.1.1 1 - a) ^ 2 = 1}

/-! ### Families of components: examples -/

/-- The open half-plane without the point `(2, 0)` is a surface of finite type, of genus `0` with
two punctures; its core is a simple diagram with one component. -/
theorem isSmoothMulticurve_annulusCore :
    IsFiniteType OpenPuncturedPlane.surface ∧ IsSmoothMulticurve annulusCore :=
  ⟨OpenPuncturedPlane.isFiniteType_surface,
    (isSmoothSimpleClosedCurve_preimage_circle
      OpenPuncturedPlane.circle_subset_surface).isSmoothMulticurve
      (not_boundsSmoothDisk_preimage_circle OpenPuncturedPlane.circle_subset_surface
        OpenPuncturedPlane.apply_one_ne_zero)⟩

/-- The class of the empty diagram: the empty family, `k = 0`. -/
theorem isChebyshevFamily_empty (h : IsSmoothMulticurve (∅ : Set F)) (c : Fin 0 → Set F)
    (l : Fin 0 → ℕ) : IsChebyshevFamily c l (SmoothMulticurveClass.mk ∅ h) :=
  componentTypes_and_isSmoothPrimitiveDiagram (componentTypes_empty h rfl)

/-- The class of a diagram with one component `S`: the family is `S` with the integer `1`. -/
theorem isChebyshevFamily_curve {S : Set F} (hS : IsSmoothSimpleClosedCurve S)
    (h : IsSmoothMulticurve S) :
    IsChebyshevFamily (fun _ : Fin 1 => S) (fun _ => 1) (SmoothMulticurveClass.mk S h) :=
  componentTypes_and_isSmoothPrimitiveDiagram
    (componentTypes_curve hS h rfl (fun _ => rfl) fun _ => rfl)

/-- On the surface of finite type, the class of the core of the annulus: the core with the
integer `1`. -/
theorem isChebyshevFamily_annulusCore (h : IsSmoothMulticurve annulusCore) :
    IsChebyshevFamily (fun _ : Fin 1 => annulusCore) (fun _ => 1)
      (SmoothMulticurveClass.mk annulusCore h) :=
  componentTypes_and_isSmoothPrimitiveDiagram (componentTypes_curve
    (isSmoothSimpleClosedCurve_preimage_circle OpenPuncturedPlane.circle_subset_surface) h rfl
    (fun _ => rfl) fun _ => rfl)

/-- On the punctured half-plane, the diagram of the two concentric circles about the puncture
consists of two parallel copies of the circle of radius `1`: the family is this circle with the
integer `2`. -/
theorem isChebyshevFamily_puncturedPlane_parallel
    (h : IsSmoothMulticurve (puncturedCircle 0 ∪ halfCircle)) :
    IsChebyshevFamily (fun _ : Fin 1 => puncturedCircle 0) (fun _ => 2)
      (SmoothMulticurveClass.mk (puncturedCircle 0 ∪ halfCircle) h) :=
  componentTypes_and_isSmoothPrimitiveDiagram
    (componentTypes_union_of_smoothIsotopic isSmoothSimpleClosedCurve_core
      isSmoothSimpleClosedCurve_halfCircle disjoint_core_halfCircle
      PuncturedPlane.smoothIsotopic_core_halfCircle h rfl (fun _ => rfl) fun _ => rfl)

/-- On the twice-punctured half-plane, the diagram of the circles about the two punctures has
two components that are not isotopic: the family is the two circles with the integers `1`. -/
theorem isChebyshevFamily_twoPunctures_cores
    (h : IsSmoothMulticurve (twicePuncturedCircle 0 ∪ twicePuncturedCircle 3)) :
    IsChebyshevFamily ![twicePuncturedCircle 0, twicePuncturedCircle 3] ![1, 1]
      (SmoothMulticurveClass.mk (twicePuncturedCircle 0 ∪ twicePuncturedCircle 3) h) :=
  componentTypes_and_isSmoothPrimitiveDiagram
    (componentTypes_union_of_not_smoothIsotopic TwoPunctures.isSmoothSimpleClosedCurve_core_zero
      TwoPunctures.isSmoothSimpleClosedCurve_core_three SurfaceDiagram.TwoPunctures.disjoint_cores
      TwoPunctures.not_smoothIsotopic_cores h rfl rfl (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- Every isotopy class of simple diagrams has a family: the curves `C_1, …, C_k` and the
integers `l_1, …, l_k` of the definition exist. -/
theorem exists_isChebyshevFamily (α : SmoothMulticurveClass F) :
    ∃ (k : ℕ) (c : Fin k → Set F) (l : Fin k → ℕ), IsChebyshevFamily c l α :=
  let ⟨k, c, l, h⟩ := exists_componentTypes α
  ⟨k, c, l, componentTypes_and_isSmoothPrimitiveDiagram h⟩

/-- On an oriented surface, for every simple closed curve `S` that bounds no disc and every
`m ≥ 1` there is a class of diagrams that consist of `m` parallel copies of `S`: its family is
`S` with the integer `m`. -/
theorem exists_isChebyshevFamily_parallel (o : Manifold.Orientation (𝓡∂ 2) F) {S : Set F}
    (hS : IsSmoothSimpleClosedCurve S) (hdisc : ¬ BoundsSmoothDisk S) {m : ℕ} (hm : 1 ≤ m) :
    ∃ α : SmoothMulticurveClass F, IsChebyshevFamily (fun _ : Fin 1 => S) (fun _ => m) α :=
  let ⟨α, h⟩ := exists_componentTypes_parallel (c := fun _ : Fin 1 => S) (l := fun _ => m) o hS
    hdisc hm (fun _ => rfl) fun _ => rfl
  ⟨α, componentTypes_and_isSmoothPrimitiveDiagram h⟩

/-! ### Families of components: what is excluded -/

/-- A family of the class of the empty diagram is empty: no curve with the integer `0` can be
added to a family. -/
theorem eq_zero_of_isChebyshevFamily_empty (h : IsSmoothMulticurve (∅ : Set F)) {k : ℕ}
    {c : Fin k → Set F} {l : Fin k → ℕ}
    (hc : IsChebyshevFamily c l (SmoothMulticurveClass.mk ∅ h)) : k = 0 :=
  eq_zero_of_componentTypes_empty h hc.1

/-- On the punctured half-plane, a family of the class of the circle about the puncture has
exactly one curve: neither the empty family nor the circle taken twice is a family. -/
theorem eq_one_of_isChebyshevFamily_puncturedPlane_core
    (h : IsSmoothMulticurve (puncturedCircle 0)) {k : ℕ} {c : Fin k → Set PuncturedPlane.surface}
    {l : Fin k → ℕ} (hc : IsChebyshevFamily c l (SmoothMulticurveClass.mk (puncturedCircle 0) h)) :
    k = 1 := by
  obtain ⟨σ, -⟩ := exists_equiv_of_componentTypes hc.1
    (componentTypes_curve (c := fun _ : Fin 1 => puncturedCircle 0) (l := fun _ => 1)
      isSmoothSimpleClosedCurve_core h rfl (fun _ => rfl) fun _ => rfl)
  exact Fin.equiv_iff_eq.1 ⟨σ⟩

/-- The circle about the puncture with the integer `2` is not a family of its own class: the
integer is the number of the components isotopic to the curve. -/
theorem not_isChebyshevFamily_puncturedPlane_core_two
    (h : IsSmoothMulticurve (puncturedCircle 0)) :
    ¬ IsChebyshevFamily (fun _ : Fin 1 => puncturedCircle 0) (fun _ => 2)
      (SmoothMulticurveClass.mk (puncturedCircle 0) h) := by
  intro hc
  obtain ⟨σ, hσ⟩ := exists_equiv_of_componentTypes hc.1
    (componentTypes_curve (c := fun _ : Fin 1 => puncturedCircle 0) (l := fun _ => 1)
      isSmoothSimpleClosedCurve_core h rfl (fun _ => rfl) fun _ => rfl)
  exact absurd (hσ 0).2 (by norm_num)

/-- For the two concentric circles about the puncture, the circle of radius `1` with the integer
`1` is not a family: the diagram has two components isotopic to it. -/
theorem not_isChebyshevFamily_puncturedPlane_parallel_one
    (h : IsSmoothMulticurve (puncturedCircle 0 ∪ halfCircle)) :
    ¬ IsChebyshevFamily (fun _ : Fin 1 => puncturedCircle 0) (fun _ => 1)
      (SmoothMulticurveClass.mk (puncturedCircle 0 ∪ halfCircle) h) := by
  intro hc
  obtain ⟨σ, hσ⟩ := exists_equiv_of_componentTypes hc.1
    (isChebyshevFamily_puncturedPlane_parallel h).1
  exact absurd (hσ 0).2 (by norm_num)

/-- For the two concentric circles about the puncture, the two circles with the integers `1` are
not a family: they are isotopic, and the curves of a family lie in different isotopy classes. -/
theorem not_isChebyshevFamily_puncturedPlane_parallel_both
    (h : IsSmoothMulticurve (puncturedCircle 0 ∪ halfCircle)) :
    ¬ IsChebyshevFamily ![puncturedCircle 0, halfCircle] ![1, 1]
      (SmoothMulticurveClass.mk (puncturedCircle 0 ∪ halfCircle) h) := by
  intro hc
  obtain ⟨σ, -⟩ := exists_equiv_of_componentTypes hc.1
    (isChebyshevFamily_puncturedPlane_parallel h).1
  exact absurd (Fin.equiv_iff_eq.1 ⟨σ⟩) (by norm_num)

/-- For the circles about the two punctures of the twice-punctured half-plane, the first circle
alone is not a family: the second circle is a component that is not isotopic to it, so that the
family is not maximal. -/
theorem not_isChebyshevFamily_twoPunctures_core_zero
    (h : IsSmoothMulticurve (twicePuncturedCircle 0 ∪ twicePuncturedCircle 3)) :
    ¬ IsChebyshevFamily (fun _ : Fin 1 => twicePuncturedCircle 0) (fun _ => 1)
      (SmoothMulticurveClass.mk (twicePuncturedCircle 0 ∪ twicePuncturedCircle 3) h) := by
  intro hc
  obtain ⟨σ, -⟩ := exists_equiv_of_componentTypes hc.1 (isChebyshevFamily_twoPunctures_cores h).1
  exact absurd (Fin.equiv_iff_eq.1 ⟨σ⟩) (by norm_num)

/-- For the circles about the two punctures, the two circles with the integers `2` are not a
family: the integer of a curve counts the components isotopic to it, not all components. -/
theorem not_isChebyshevFamily_twoPunctures_cores_two
    (h : IsSmoothMulticurve (twicePuncturedCircle 0 ∪ twicePuncturedCircle 3)) :
    ¬ IsChebyshevFamily ![twicePuncturedCircle 0, twicePuncturedCircle 3] ![2, 2]
      (SmoothMulticurveClass.mk (twicePuncturedCircle 0 ∪ twicePuncturedCircle 3) h) := by
  intro hc
  obtain ⟨σ, hσ⟩ := exists_equiv_of_componentTypes hc.1 (isChebyshevFamily_twoPunctures_cores h).1
  have h2 := (hσ 0).2
  generalize σ 0 = i at h2
  fin_cases i <;> exact absurd h2 (by norm_num)

/-- A round circle of the punctured half-plane that does not go round the puncture belongs to no
family of any class: it bounds a disc, and is a component of no simple diagram. -/
theorem not_isChebyshevFamily_puncturedPlane_circle_three
    (α : SmoothMulticurveClass PuncturedPlane.surface) (l : Fin 1 → ℕ) :
    ¬ IsChebyshevFamily (fun _ : Fin 1 => puncturedCircle 3) l α := fun hc =>
  not_boundsSmoothDisk_of_componentTypes hc.1 0 boundsSmoothDisk_preimage_circle_three

/-! ### Families of components: general facts -/

section Family

variable {k : ℕ} {c : Fin k → Set F} {l : Fin k → ℕ} {α : SmoothMulticurveClass F}

/-- The integers `l_j` of a family are at least `1`. -/
theorem one_le_of_isChebyshevFamily (h : IsChebyshevFamily c l α) (j : Fin k) : 1 ≤ l j :=
  one_le_of_componentTypes h.1 j

/-- The curves of a family bound no disc. -/
theorem not_boundsSmoothDisk_of_isChebyshevFamily (h : IsChebyshevFamily c l α) (j : Fin k) :
    ¬ BoundsSmoothDisk (c j) :=
  not_boundsSmoothDisk_of_componentTypes h.1 j

/-- Two different curves of a family are disjoint. -/
theorem disjoint_of_isChebyshevFamily (h : IsChebyshevFamily c l α) {i j : Fin k}
    (hij : i ≠ j) : Disjoint (c i) (c j) :=
  disjoint_of_componentTypes h.1 hij

/-- The diagram consists of `l_j` parallel copies of `C_j` for each `j` and of nothing else: if a
diagram of the class is the union of `n` pairwise disjoint simple closed curves, the integers of
a family add up to `n`. -/
theorem sum_eq_of_isChebyshevFamily (h : IsChebyshevFamily c l α) {n : ℕ} {d : Fin n → Set F}
    (hd : ∀ a, IsSmoothSimpleClosedCurve (d a)) (hdis : Pairwise (Function.onFun Disjoint d))
    (hα : (⋃ a, d a) ∈ α) : ∑ j, l j = n :=
  sum_eq_of_componentTypes h.1 hd hdis hα

/-- The family is determined by the class up to the numbering and up to isotopies of its curves:
two families of a class are matched by a bijection of the indices under which the curves are
isotopic and the integers equal. -/
theorem exists_equiv_of_isChebyshevFamily {k' : ℕ} {c' : Fin k' → Set F} {l' : Fin k' → ℕ}
    (h : IsChebyshevFamily c l α) (h' : IsChebyshevFamily c' l' α) :
    ∃ σ : Fin k ≃ Fin k', ∀ j, SmoothIsotopic (c j) (c' (σ j)) ∧ l' (σ j) = l j :=
  exists_equiv_of_componentTypes h.1 h'.1

/-- The curves of a family form a primitive diagram because they are components of a diagram of
the class no two of which are isotopic: curves that cobound an annulus are isotopic.  So the
curves and integers of the families are the ones described by the other conditions alone. -/
theorem isChebyshevFamily_iff :
    IsChebyshevFamily c l α ↔ ∃ C ∈ α, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j :=
  ⟨fun h => h.1, componentTypes_and_isSmoothPrimitiveDiagram⟩

end Family

/-! ### The Chebyshev element -/

section Element

variable (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ)

/-- The Chebyshev element of a class is the product `T_{l_1}(C_1) ⋯ T_{l_k}(C_k)` for every
family of the class: it depends neither on the family nor on the order of its curves. -/
theorem chebyshevElement_eq_prod {k : ℕ} {c : Fin k → Set F} {l : Fin k → ℕ}
    {α : SmoothMulticurveClass F} (h : IsChebyshevFamily c l α) :
    chebyshevElement o R A α =
      (List.ofFn fun j => Polynomial.aeval (curveClass o R A (c j))
        (Polynomial.Chebyshev.C R (l j))).prod := by
  have hex : ∃ (k : ℕ) (c : Fin k → Set F) (l : Fin k → ℕ), IsChebyshevFamily c l α :=
    ⟨k, c, l, h⟩
  unfold chebyshevElement
  rw [dif_pos hex]
  exact prod_aeval_eq_of_componentTypes o R A (fun m => Polynomial.Chebyshev.C R m)
    hex.choose_spec.choose_spec.choose_spec.1 h.1

/-- The conditions of the source alone give the Chebyshev element.  Let curves `C_j` be
components of a diagram of the class, no two of them isotopic, every component of the diagram
being isotopic to one of them, and let `l_j` be the number of components isotopic to `C_j`.  Then
the curves form a primitive diagram, and the Chebyshev element of the class is the product
`T_{l_1}(C_1) ⋯ T_{l_k}(C_k)`. -/
theorem chebyshevElement_eq_prod_of_components {k : ℕ} {c : Fin k → Set F} {l : Fin k → ℕ}
    {α : SmoothMulticurveClass F}
    (h : ∃ C ∈ α, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j) :
    IsSmoothPrimitiveDiagram (⋃ j, c j) ∧
      chebyshevElement o R A α =
        (List.ofFn fun j => Polynomial.aeval (curveClass o R A (c j))
          (Polynomial.Chebyshev.C R (l j))).prod :=
  ⟨isSmoothPrimitiveDiagram_iUnion_of_componentTypes h,
    chebyshevElement_eq_prod o R A (componentTypes_and_isSmoothPrimitiveDiagram h)⟩

/-- The Chebyshev element is a primitive diagram threaded with Chebyshev polynomials: the curves
of every family of the class together are a primitive diagram, no two of them cobound an annulus,
each of them alone is a primitive diagram, and the Chebyshev element is the product of the
polynomials `T_{l_j}` in these curves. -/
theorem chebyshevElement_eq_prod_primitive {k : ℕ} {c : Fin k → Set F} {l : Fin k → ℕ}
    {α : SmoothMulticurveClass F} (h : IsChebyshevFamily c l α) :
    IsSmoothPrimitiveDiagram (⋃ j, c j) ∧ (∀ i j, ¬ CoboundSmoothAnnulus (c i) (c j)) ∧
      (∀ j, IsSmoothPrimitiveDiagram (c j)) ∧
      chebyshevElement o R A α =
        (List.ofFn fun j => Polynomial.aeval (curveClass o R A (c j))
          (Polynomial.Chebyshev.C R (l j))).prod := by
  obtain ⟨C, -, hcomp, -⟩ := h.1
  exact ⟨h.2, not_coboundSmoothAnnulus_of_componentTypes h.1, fun j =>
    (hcomp j).2.isSmoothPrimitiveDiagram (not_boundsSmoothDisk_of_componentTypes h.1 j),
    chebyshevElement_eq_prod o R A h⟩

/-- Every class has a family, and the Chebyshev element of the class is the product
`T_{l_1}(C_1) ⋯ T_{l_k}(C_k)` for it: the curves `C_j` of the definition exist for every class,
so that no class gets the default value of the definition. -/
theorem exists_chebyshevElement_eq_prod (α : SmoothMulticurveClass F) :
    ∃ (k : ℕ) (c : Fin k → Set F) (l : Fin k → ℕ), IsChebyshevFamily c l α ∧
      chebyshevElement o R A α =
        (List.ofFn fun j => Polynomial.aeval (curveClass o R A (c j))
          (Polynomial.Chebyshev.C R (l j))).prod := by
  obtain ⟨k, c, l, h⟩ := exists_isChebyshevFamily α
  exact ⟨k, c, l, h, chebyshevElement_eq_prod o R A h⟩

/-- A diagram of the class is the product `C_1 ^ l_1 ⋯ C_k ^ l_k` in the skein algebra, for
every family of the class. -/
theorem curveClass_eq_prod_pow {k : ℕ} {c : Fin k → Set F} {l : Fin k → ℕ}
    {α : SmoothMulticurveClass F} (h : IsChebyshevFamily c l α) {C : Set F} (hC : C ∈ α) :
    curveClass o R A C = (List.ofFn fun j => curveClass o R A (c j) ^ l j).prod :=
  curveClass_eq_prod_pow_of_componentTypes o R A h.1 hC

/-- `T(∅) = 1`: the Chebyshev element of the class of the empty diagram is the unit of the skein
algebra. -/
theorem chebyshevElement_empty (h : IsSmoothMulticurve (∅ : Set F)) :
    chebyshevElement o R A (SmoothMulticurveClass.mk ∅ h) = 1 := by
  rw [chebyshevElement_eq_prod o R A (isChebyshevFamily_empty h (fun a => a.elim0)
    fun a => a.elim0)]
  rfl

/-- `T(C) = T_1(C) = C` for a diagram with one component `C`. -/
theorem chebyshevElement_curve {S : Set F} (hS : IsSmoothSimpleClosedCurve S)
    (h : IsSmoothMulticurve S) :
    chebyshevElement o R A (SmoothMulticurveClass.mk S h) = curveClass o R A S := by
  rw [chebyshevElement_eq_prod o R A (isChebyshevFamily_curve hS h)]
  simp

/-- For two disjoint isotopic curves, `T(C ∪ C') = T_2(C) = C ^ 2 - 2`. -/
theorem chebyshevElement_union_of_smoothIsotopic {S S' : Set F}
    (hS : IsSmoothSimpleClosedCurve S) (hS' : IsSmoothSimpleClosedCurve S')
    (hdis : Disjoint S S') (hiso : SmoothIsotopic S S') (h : IsSmoothMulticurve (S ∪ S')) :
    chebyshevElement o R A (SmoothMulticurveClass.mk (S ∪ S') h) = curveClass o R A S ^ 2 - 2 := by
  rw [chebyshevElement_eq_prod o R A (componentTypes_and_isSmoothPrimitiveDiagram
    (componentTypes_union_of_smoothIsotopic (c := fun _ : Fin 1 => S) (l := fun _ => 2) hS hS'
      hdis hiso h rfl (fun _ => rfl) fun _ => rfl))]
  simp [Polynomial.Chebyshev.C_two, map_ofNat]

/-- For two disjoint curves that are not isotopic, `T(C ∪ C') = C * C'`. -/
theorem chebyshevElement_union_of_not_smoothIsotopic {S S' : Set F}
    (hS : IsSmoothSimpleClosedCurve S) (hS' : IsSmoothSimpleClosedCurve S')
    (hdis : Disjoint S S') (hiso : ¬ SmoothIsotopic S S') (h : IsSmoothMulticurve (S ∪ S')) :
    chebyshevElement o R A (SmoothMulticurveClass.mk (S ∪ S') h) =
      curveClass o R A S * curveClass o R A S' := by
  rw [chebyshevElement_eq_prod o R A (componentTypes_and_isSmoothPrimitiveDiagram
    (componentTypes_union_of_not_smoothIsotopic (c := ![S, S']) (l := ![1, 1]) hS hS' hdis hiso h
      rfl rfl (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))]
  simp

/-- On an oriented surface, for every simple closed curve `C` that bounds no disc and every
`m ≥ 1`, the class of `m` parallel copies of `C` has the Chebyshev element `T_m(C)`. -/
theorem exists_chebyshevElement_parallel {S : Set F} (hS : IsSmoothSimpleClosedCurve S)
    (hdisc : ¬ BoundsSmoothDisk S) {m : ℕ} (hm : 1 ≤ m) :
    ∃ α : SmoothMulticurveClass F, IsChebyshevFamily (fun _ : Fin 1 => S) (fun _ => m) α ∧
      chebyshevElement o R A α =
        Polynomial.aeval (curveClass o R A S) (Polynomial.Chebyshev.C R m) := by
  obtain ⟨α, hα⟩ := exists_isChebyshevFamily_parallel o hS hdisc hm
  refine ⟨α, hα, ?_⟩
  rw [chebyshevElement_eq_prod o R A hα]
  simp

/-- Parallel copies of the curves of a primitive diagram.  On an oriented surface, the curves
`C_1, …, C_k` of a family of a class, with any integers `m_j ≥ 1` in place of the integers of the
family, are a family of another class, that of the diagrams with `m_j` parallel copies of `C_j`;
its Chebyshev element is `T_{m_1}(C_1) ⋯ T_{m_k}(C_k)`. -/
theorem exists_chebyshevElement_parallel_family {k : ℕ} {c : Fin k → Set F} {l : Fin k → ℕ}
    {α : SmoothMulticurveClass F} (h : IsChebyshevFamily c l α) {m : Fin k → ℕ}
    (hm : ∀ j, 1 ≤ m j) :
    ∃ β : SmoothMulticurveClass F, IsChebyshevFamily c m β ∧
      chebyshevElement o R A β =
        (List.ofFn fun j => Polynomial.aeval (curveClass o R A (c j))
          (Polynomial.Chebyshev.C R (m j))).prod := by
  obtain ⟨C, -, hcomp, hne, -⟩ := id h.1
  obtain ⟨b, hb, hlev⟩ := exists_isBandFamily_bandLevel_eq o (fun j => (hcomp j).2)
    fun i j hij => disjoint_of_componentTypes h.1 hij
  have hβ := componentTypes_and_isSmoothPrimitiveDiagram
    (componentTypes_pushoff hb
      (fun i => (hlev i).symm ▸ not_boundsSmoothDisk_of_componentTypes h.1 i)
      (fun i j hij => hne i j (by rwa [hlev i, hlev j] at hij)) hm (fun i => (hlev i).symm) rfl)
  exact ⟨_, hβ, chebyshevElement_eq_prod o R A hβ⟩

/-- The Chebyshev element of the class is the threaded primitive diagram
(`Skein.ThreadedDiagram.skein`) of every diagram with integers whose curves and integers are a
family of the class. -/
theorem chebyshevElement_eq_skein (w : ThreadedDiagram F) {α : SmoothMulticurveClass F}
    (h : IsChebyshevFamily (fun i => range (w.curves i)) w.colour α) :
    chebyshevElement o R A α = w.skein o R A :=
  chebyshevElement_eq_prod o R A h

/-- **The Chebyshev basis.** On an oriented surface, over any commutative ring, the Chebyshev
elements `T(α)` of the isotopy classes `α` of simple diagrams form a basis of the skein
algebra. -/
theorem exists_basis_chebyshevElement :
    ∃ b : Module.Basis (SmoothMulticurveClass F) R (SkeinModule (thickenedOrientation o) R A),
      ∀ α, b α = chebyshevElement o R A α := by
  obtain ⟨b, hb⟩ := exists_basis_prod_aeval_C_of_componentTypes o R A
  refine ⟨b, fun α => ?_⟩
  obtain ⟨k, c, l, h⟩ := exists_isChebyshevFamily α
  rw [chebyshevElement_eq_prod o R A h]
  exact hb α k c l h.1

/-- Over a nontrivial ring, different classes of simple diagrams have different Chebyshev
elements. -/
theorem chebyshevElement_injective [Nontrivial R] :
    Function.Injective (chebyshevElement o R A (F := F)) := by
  obtain ⟨b, hb⟩ := exists_basis_chebyshevElement o R A (F := F)
  intro α β h
  exact b.injective (by rw [hb, hb, h])

end Element

/-! ### The Chebyshev element: the examples -/

/-- On the surface of finite type, the Chebyshev element of the class of the core of the annulus
is the core. -/
theorem chebyshevElement_annulusCore (o : Manifold.Orientation (𝓡∂ 2) OpenPuncturedPlane.surface)
    (R : Type) [CommRing R] (A : Rˣ) (h : IsSmoothMulticurve annulusCore) :
    chebyshevElement o R A (SmoothMulticurveClass.mk annulusCore h) =
      curveClass o R A annulusCore :=
  chebyshevElement_curve o R A
    (isSmoothSimpleClosedCurve_preimage_circle OpenPuncturedPlane.circle_subset_surface) h

/-- The core of the annulus threaded with `T_m`: on the surface of finite type, with the
orientation that the open annulus has as an open subset of the half-plane, there is for every
`m ≥ 1` a class of diagrams, `m` parallel copies of the core `x`, whose Chebyshev element is
`T_m(x)`. -/
theorem exists_chebyshevElement_annulusCore (R : Type) [CommRing R] (A : Rˣ) (m : ℕ)
    (hm : 1 ≤ m) :
    ∃ (o : Manifold.Orientation (𝓡∂ 2) OpenPuncturedPlane.surface)
      (α : SmoothMulticurveClass OpenPuncturedPlane.surface),
      IsChebyshevFamily (fun _ : Fin 1 => annulusCore) (fun _ => m) α ∧
      chebyshevElement o R A α =
        Polynomial.aeval (curveClass o R A annulusCore) (Polynomial.Chebyshev.C R m) :=
  ⟨HalfPlaneBand.halfPlaneOrientation.restrictOpens OpenPuncturedPlane.surface,
    exists_chebyshevElement_parallel _ R A
      (isSmoothSimpleClosedCurve_preimage_circle OpenPuncturedPlane.circle_subset_surface)
      (not_boundsSmoothDisk_preimage_circle OpenPuncturedPlane.circle_subset_surface
        OpenPuncturedPlane.apply_one_ne_zero) hm⟩

/-- On the punctured half-plane, the Chebyshev element of the two concentric circles about the
puncture is `T_2(x) = x ^ 2 - 2`, where `x` is the class of the circle of radius `1`. -/
theorem chebyshevElement_puncturedPlane_parallel
    (o : Manifold.Orientation (𝓡∂ 2) PuncturedPlane.surface) (R : Type) [CommRing R] (A : Rˣ)
    (h : IsSmoothMulticurve (puncturedCircle 0 ∪ halfCircle)) :
    chebyshevElement o R A (SmoothMulticurveClass.mk (puncturedCircle 0 ∪ halfCircle) h) =
      curveClass o R A (puncturedCircle 0) ^ 2 - 2 :=
  chebyshevElement_union_of_smoothIsotopic o R A isSmoothSimpleClosedCurve_core
    isSmoothSimpleClosedCurve_halfCircle disjoint_core_halfCircle
    PuncturedPlane.smoothIsotopic_core_halfCircle h

/-- The Chebyshev element of a diagram differs from the diagram: over a ring in which `2 ≠ 0`,
for the two concentric circles about the puncture, `T(α) = x ^ 2 - 2` is not the class `x ^ 2`
of the diagram in the skein algebra. -/
theorem chebyshevElement_puncturedPlane_parallel_ne
    (o : Manifold.Orientation (𝓡∂ 2) PuncturedPlane.surface) (R : Type) [CommRing R] (A : Rˣ)
    (h2 : (2 : R) ≠ 0) (h : IsSmoothMulticurve (puncturedCircle 0 ∪ halfCircle)) :
    chebyshevElement o R A (SmoothMulticurveClass.mk (puncturedCircle 0 ∪ halfCircle) h) ≠
      curveClass o R A (puncturedCircle 0 ∪ halfCircle) := by
  have : Nontrivial R := nontrivial_of_ne _ _ h2
  rw [chebyshevElement_puncturedPlane_parallel o R A h,
    curveClass_eq_prod_pow o R A (isChebyshevFamily_puncturedPlane_parallel h) ⟨h, rfl⟩]
  intro heq
  have hinj := ThreadedDiagram.aeval_curveClass_injective o R A isSmoothSimpleClosedCurve_core
    not_boundsSmoothDisk_core
  have h3 : Polynomial.aeval (R := R) (curveClass o R A (puncturedCircle 0))
      (Polynomial.X ^ 2 - 2) =
      Polynomial.aeval (R := R) (curveClass o R A (puncturedCircle 0)) (Polynomial.X ^ 2) := by
    rw [map_sub, map_pow, Polynomial.aeval_X, map_ofNat]
    simpa using heq
  have h4 := congrArg (fun p : Polynomial R => p.coeff 0) (hinj h3)
  simp at h4
  exact h2 h4

/-- On the punctured half-plane, over a nontrivial ring, the Chebyshev element of the circle
about the puncture is not the unit, the Chebyshev element of the empty diagram. -/
theorem chebyshevElement_puncturedPlane_core_ne_one
    (o : Manifold.Orientation (𝓡∂ 2) PuncturedPlane.surface) (R : Type) [CommRing R]
    [Nontrivial R] (A : Rˣ) (h : IsSmoothMulticurve (puncturedCircle 0)) :
    chebyshevElement o R A (SmoothMulticurveClass.mk (puncturedCircle 0) h) ≠ 1 := by
  rw [chebyshevElement_curve o R A (S := puncturedCircle 0) isSmoothSimpleClosedCurve_core h]
  intro heq
  have hinj := ThreadedDiagram.aeval_curveClass_injective o R A isSmoothSimpleClosedCurve_core
    not_boundsSmoothDisk_core
  have h3 : Polynomial.aeval (curveClass o R A (puncturedCircle 0)) (Polynomial.X : Polynomial R) =
      Polynomial.aeval (curveClass o R A (puncturedCircle 0)) (1 : Polynomial R) := by
    simpa using heq
  have h4 := congrArg (fun p : Polynomial R => p.coeff 1) (hinj h3)
  simp [Polynomial.coeff_one] at h4

/-- On the twice-punctured half-plane, the Chebyshev element of the circles `a` and `b` about
the two punctures is the product `a * b`. -/
theorem chebyshevElement_twoPunctures_cores
    (o : Manifold.Orientation (𝓡∂ 2) TwoPunctures.surface) (R : Type) [CommRing R] (A : Rˣ)
    (h : IsSmoothMulticurve (twicePuncturedCircle 0 ∪ twicePuncturedCircle 3)) :
    chebyshevElement o R A
        (SmoothMulticurveClass.mk (twicePuncturedCircle 0 ∪ twicePuncturedCircle 3) h) =
      curveClass o R A (twicePuncturedCircle 0) * curveClass o R A (twicePuncturedCircle 3) :=
  chebyshevElement_union_of_not_smoothIsotopic o R A
    TwoPunctures.isSmoothSimpleClosedCurve_core_zero
    TwoPunctures.isSmoothSimpleClosedCurve_core_three SurfaceDiagram.TwoPunctures.disjoint_cores
    TwoPunctures.not_smoothIsotopic_cores h

/-- On the twice-punctured half-plane, every family of the class of the circles about the two
punctures has all its integers equal to `1`, whatever its curves and their numbering, and the
Chebyshev element of the class is the product of the classes of the curves of the family. -/
theorem chebyshevElement_twoPunctures_cores_of_family
    (o : Manifold.Orientation (𝓡∂ 2) TwoPunctures.surface) (R : Type) [CommRing R] (A : Rˣ)
    (h : IsSmoothMulticurve (twicePuncturedCircle 0 ∪ twicePuncturedCircle 3)) {k : ℕ}
    {c : Fin k → Set TwoPunctures.surface} {l : Fin k → ℕ}
    (hc : IsChebyshevFamily c l
      (SmoothMulticurveClass.mk (twicePuncturedCircle 0 ∪ twicePuncturedCircle 3) h)) :
    (∀ j, l j = 1) ∧
      chebyshevElement o R A
          (SmoothMulticurveClass.mk (twicePuncturedCircle 0 ∪ twicePuncturedCircle 3) h) =
        (List.ofFn fun j => curveClass o R A (c j)).prod := by
  obtain ⟨σ, hσ⟩ := exists_equiv_of_componentTypes hc.1 (isChebyshevFamily_twoPunctures_cores h).1
  have hl : ∀ j, l j = 1 := fun j => by
    have h2 := (hσ j).2
    generalize σ j = i at h2
    fin_cases i <;> exact h2.symm
  refine ⟨hl, ?_⟩
  rw [chebyshevElement_eq_prod o R A hc]
  simp [hl]

/-- The class of the empty diagram has no other family than the empty one, and its Chebyshev
element is the unit: no curve, with the integer `0` or any other, can be added to a family. -/
theorem chebyshevElement_empty_of_family (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*)
    [CommRing R] (A : Rˣ) (h : IsSmoothMulticurve (∅ : Set F)) {k : ℕ} {c : Fin k → Set F}
    {l : Fin k → ℕ} (hc : IsChebyshevFamily c l (SmoothMulticurveClass.mk ∅ h)) :
    k = 0 ∧ chebyshevElement o R A (SmoothMulticurveClass.mk ∅ h) = 1 :=
  ⟨eq_zero_of_componentTypes_empty h hc.1, chebyshevElement_empty o R A h⟩

/-- On the punctured half-plane, every family of the class of the circle about the puncture
consists of exactly one curve, with the integer `1`, and the Chebyshev element of the class is
the class of that curve: neither the empty family, nor the circle taken twice, nor the circle
together with a circle that bounds a disc is a family. -/
theorem chebyshevElement_puncturedPlane_core_of_family
    (o : Manifold.Orientation (𝓡∂ 2) PuncturedPlane.surface) (R : Type) [CommRing R] (A : Rˣ)
    (h : IsSmoothMulticurve (puncturedCircle 0)) {k : ℕ} {c : Fin k → Set PuncturedPlane.surface}
    {l : Fin k → ℕ}
    (hc : IsChebyshevFamily c l (SmoothMulticurveClass.mk (puncturedCircle 0) h)) :
    k = 1 ∧ ∀ j, l j = 1 ∧
      chebyshevElement o R A (SmoothMulticurveClass.mk (puncturedCircle 0) h) =
        curveClass o R A (c j) := by
  obtain ⟨σ, hσ⟩ := exists_equiv_of_componentTypes hc.1
    (componentTypes_curve (c := fun _ : Fin 1 => puncturedCircle 0) (l := fun _ => 1)
      isSmoothSimpleClosedCurve_core h rfl (fun _ => rfl) fun _ => rfl)
  obtain rfl : k = 1 := Fin.equiv_iff_eq.1 ⟨σ⟩
  have hl : ∀ j, l j = 1 := fun j => (hσ j).2.symm
  refine ⟨rfl, fun j => ⟨hl j, ?_⟩⟩
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [chebyshevElement_eq_prod o R A hc]
  simp [hl]

/-- For the two concentric circles about the puncture, the curves of every family of the class
form a primitive diagram, while the diagram itself is none, its two circles cobounding an
annulus: the family has one curve, with the integer `2`, and the Chebyshev element is
`x ^ 2 - 2`, the primitive diagram `x` threaded with `T_2`. -/
theorem chebyshevElement_puncturedPlane_parallel_of_family
    (o : Manifold.Orientation (𝓡∂ 2) PuncturedPlane.surface) (R : Type) [CommRing R] (A : Rˣ)
    (h : IsSmoothMulticurve (puncturedCircle 0 ∪ halfCircle)) {k : ℕ}
    {c : Fin k → Set PuncturedPlane.surface} {l : Fin k → ℕ}
    (hc : IsChebyshevFamily c l (SmoothMulticurveClass.mk (puncturedCircle 0 ∪ halfCircle) h)) :
    IsSmoothPrimitiveDiagram (⋃ j, c j) ∧
      ¬ IsSmoothPrimitiveDiagram (puncturedCircle 0 ∪ halfCircle) ∧ k = 1 ∧ (∀ j, l j = 2) ∧
      chebyshevElement o R A (SmoothMulticurveClass.mk (puncturedCircle 0 ∪ halfCircle) h) =
        curveClass o R A (puncturedCircle 0) ^ 2 - 2 := by
  obtain ⟨σ, hσ⟩ := exists_equiv_of_componentTypes hc.1
    (isChebyshevFamily_puncturedPlane_parallel h).1
  obtain rfl : k = 1 := Fin.equiv_iff_eq.1 ⟨σ⟩
  exact ⟨hc.2, PuncturedPlane.not_isSmoothPrimitiveDiagram_core_union_halfCircle, rfl,
    fun j => (hσ j).2.symm, chebyshevElement_puncturedPlane_parallel o R A h⟩

/-- For the circles `a` and `b` about the two punctures of the twice-punctured half-plane, the
diagram itself is primitive and is, with the integers `1`, a family of its class: the Chebyshev
element is `a * b`. -/
theorem chebyshevElement_twoPunctures_cores_primitive
    (o : Manifold.Orientation (𝓡∂ 2) TwoPunctures.surface) (R : Type) [CommRing R] (A : Rˣ)
    (h : IsSmoothMulticurve (twicePuncturedCircle 0 ∪ twicePuncturedCircle 3)) :
    IsSmoothPrimitiveDiagram (twicePuncturedCircle 0 ∪ twicePuncturedCircle 3) ∧
      IsChebyshevFamily ![twicePuncturedCircle 0, twicePuncturedCircle 3] ![1, 1]
        (SmoothMulticurveClass.mk (twicePuncturedCircle 0 ∪ twicePuncturedCircle 3) h) ∧
      chebyshevElement o R A
          (SmoothMulticurveClass.mk (twicePuncturedCircle 0 ∪ twicePuncturedCircle 3) h) =
        curveClass o R A (twicePuncturedCircle 0) * curveClass o R A (twicePuncturedCircle 3) := by
  refine ⟨?_, isChebyshevFamily_twoPunctures_cores h, chebyshevElement_twoPunctures_cores o R A h⟩
  have h1 := (isChebyshevFamily_twoPunctures_cores h).2
  have h2 : (⋃ j, ![twicePuncturedCircle 0, twicePuncturedCircle 3] j) =
      twicePuncturedCircle 0 ∪ twicePuncturedCircle 3 := by
    ext x
    simp [Fin.exists_fin_two]
  rwa [h2] at h1

/-- Two curves that are not isotopic, one of them twice.  On the twice-punctured half-plane there
is a class of diagrams whose family is the circles `a` and `b` about the two punctures with the
integers `2` and `1`: its diagrams have two parallel copies of `a` and one copy of `b`, and its
Chebyshev element is `(a ^ 2 - 2) * b`. -/
theorem exists_chebyshevElement_twoPunctures_parallel
    (o : Manifold.Orientation (𝓡∂ 2) TwoPunctures.surface) (R : Type) [CommRing R] (A : Rˣ)
    (h : IsSmoothMulticurve (twicePuncturedCircle 0 ∪ twicePuncturedCircle 3)) :
    ∃ β : SmoothMulticurveClass TwoPunctures.surface,
      IsChebyshevFamily ![twicePuncturedCircle 0, twicePuncturedCircle 3] ![2, 1] β ∧
      chebyshevElement o R A β =
        (curveClass o R A (twicePuncturedCircle 0) ^ 2 - 2) *
          curveClass o R A (twicePuncturedCircle 3) := by
  obtain ⟨β, hβ, hv⟩ := exists_chebyshevElement_parallel_family o R A
    (isChebyshevFamily_twoPunctures_cores h) (m := ![2, 1])
    (Fin.forall_fin_two.2 ⟨by decide, by decide⟩)
  refine ⟨β, hβ, ?_⟩
  rw [hv]
  simp [Polynomial.Chebyshev.C_two, map_ofNat]

/-! ### The examples exist

The examples above take the orientation of the surface and the fact that the curves form a
simple diagram as hypotheses.  Both exist: the surfaces are open subsets of the half-plane and
carry its orientation, and the circles are simple diagrams. -/

/-- On the punctured half-plane with the orientation of the half-plane, the two concentric
circles about the puncture are a simple diagram, and the Chebyshev element of its class is
`x ^ 2 - 2`, where `x` is the class of the circle of radius `1`. -/
theorem exists_chebyshevElement_puncturedPlane_parallel (R : Type) [CommRing R] (A : Rˣ) :
    ∃ (o : Manifold.Orientation (𝓡∂ 2) PuncturedPlane.surface)
      (h : IsSmoothMulticurve (puncturedCircle 0 ∪ halfCircle)),
      chebyshevElement o R A (SmoothMulticurveClass.mk (puncturedCircle 0 ∪ halfCircle) h) =
        curveClass o R A (puncturedCircle 0) ^ 2 - 2 :=
  ⟨HalfPlaneBand.halfPlaneOrientation.restrictOpens PuncturedPlane.surface,
    isSmoothMulticurve_core_union_halfCircle,
    chebyshevElement_puncturedPlane_parallel _ R A _⟩

/-- Over the integers at `A = 1`, on the punctured half-plane with the orientation of the
half-plane, the Chebyshev element of the two concentric circles about the puncture is not the
class of the diagram, and the Chebyshev element of the circle of radius `1` is not the unit. -/
theorem exists_chebyshevElement_puncturedPlane_ne :
    ∃ (o : Manifold.Orientation (𝓡∂ 2) PuncturedPlane.surface)
      (h : IsSmoothMulticurve (puncturedCircle 0 ∪ halfCircle))
      (h' : IsSmoothMulticurve (puncturedCircle 0)),
      chebyshevElement o ℤ 1 (SmoothMulticurveClass.mk (puncturedCircle 0 ∪ halfCircle) h) ≠
          curveClass o ℤ 1 (puncturedCircle 0 ∪ halfCircle) ∧
        chebyshevElement o ℤ 1 (SmoothMulticurveClass.mk (puncturedCircle 0) h') ≠ 1 :=
  ⟨HalfPlaneBand.halfPlaneOrientation.restrictOpens PuncturedPlane.surface,
    isSmoothMulticurve_core_union_halfCircle, isSmoothMulticurve_core,
    chebyshevElement_puncturedPlane_parallel_ne _ ℤ 1 (by norm_num) _,
    chebyshevElement_puncturedPlane_core_ne_one _ ℤ 1 _⟩

/-- On the twice-punctured half-plane with the orientation of the half-plane, the circles `a`
and `b` about the two punctures are a simple diagram, and the Chebyshev element of its class is
the product `a * b`. -/
theorem exists_chebyshevElement_twoPunctures_cores (R : Type) [CommRing R] (A : Rˣ) :
    ∃ (o : Manifold.Orientation (𝓡∂ 2) TwoPunctures.surface)
      (h : IsSmoothMulticurve (twicePuncturedCircle 0 ∪ twicePuncturedCircle 3)),
      chebyshevElement o R A
          (SmoothMulticurveClass.mk (twicePuncturedCircle 0 ∪ twicePuncturedCircle 3) h) =
        curveClass o R A (twicePuncturedCircle 0) * curveClass o R A (twicePuncturedCircle 3) :=
  ⟨HalfPlaneBand.halfPlaneOrientation.restrictOpens TwoPunctures.surface,
    TwoPunctures.isSmoothMulticurve_cores, chebyshevElement_twoPunctures_cores _ R A _⟩

end Skein.ChebyshevElementSanity
