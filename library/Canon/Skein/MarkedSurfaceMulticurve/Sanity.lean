import Canon.Lemmas.MarkedSurface.HalfPlaneTangentArc
import Canon.Skein.MarkedSurfaceCurve.Sanity
import Canon.Skein.MarkedSurfaceMulticurve

/-!
# Tests for `Skein.MarkedSurface.IsMulticurve`

* Properties: every member of a multicurve is a curve; a single curve is the multicurve with
  that one member; the empty family is a multicurve; the condition is unchanged by reindexing
  along a bijection, so that the collection is unordered; two multicurves together form a
  multicurve; exactly the boundary points of the sources go to marked points; in a surface
  without marked points every member is a loop; the condition does not depend on the
  orientation.
* Examples in the closed half-plane: the half circle and the boundary segment from `south` to
  `north` together, two arcs which share their ends; the half circle taken twice, a repetition;
  a round circle run twice, a member which crosses itself; two round circles; an arc and loops
  together.
* Non-examples: the half circle and the boundary segment together when the origin, a point in
  the middle of the segment, is marked; the half circle alone when no point is marked.
-/

namespace Skein.MarkedSurface.MulticurveSanity

open Manifold Set
open scoped Manifold ContDiff Real

section Properties

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}
  {ι : Type*} [Finite ι] {E H : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, TopologicalSpace (H i)]
  {J : ∀ i, ModelWithCorners ℝ (E i) (H i)} {C : ι → Type*} [∀ i, TopologicalSpace (C i)]
  [∀ i, T2Space (C i)] [∀ i, CompactSpace (C i)] [∀ i, ConnectedSpace (C i)]
  [∀ i, ChartedSpace (H i) (C i)] [∀ i, IsManifold (J i) ∞ (C i)] {x : ∀ i, C i → F}

/-- Every member of a multicurve is a curve. -/
theorem isCurve_of_isMulticurve {S : MarkedSurface F B} (h : S.IsMulticurve J x) (i : ι) :
    S.IsCurve (J i) (x i) :=
  h i

/-- The empty family is a multicurve. -/
theorem isMulticurve_of_isEmpty [IsEmpty ι] (S : MarkedSurface F B) : S.IsMulticurve J x :=
  fun i => isEmptyElim i

/-- **Unordered.** Reindexing the family along a bijection of the index types does not change
whether it is a multicurve. -/
theorem isMulticurve_comp_equiv {κ : Type*} [Finite κ] (S : MarkedSurface F B) (σ : κ ≃ ι) :
    S.IsMulticurve (fun k => J (σ k)) (fun k => x (σ k)) ↔ S.IsMulticurve J x :=
  ⟨fun h i => by
    have h1 : S.IsCurve (J (σ (σ.symm i))) (x (σ (σ.symm i))) := h (σ.symm i)
    rwa [σ.apply_symm_apply] at h1, fun h k => h (σ k)⟩

/-- Exactly the boundary points of the sources of a multicurve go to marked points. -/
theorem preimage_marked_eq_boundary {S : MarkedSurface F B} (h : S.IsMulticurve J x) (i : ι) :
    x i ⁻¹' B = (J i).boundary (C i) :=
  CurveSanity.preimage_marked_eq_boundary (h i)

/-- In a surface without marked points every member of a multicurve is a loop: its source has
no boundary point. -/
theorem boundary_eq_empty_of_isMulticurve {S : MarkedSurface F ∅} (h : S.IsMulticurve J x)
    (i : ι) : (J i).boundary (C i) = ∅ :=
  CurveSanity.boundary_eq_empty_of_isCurve (h i)

/-- Being a multicurve does not depend on the orientation of the marked surface. -/
theorem isMulticurve_iff_of_marked (S S' : MarkedSurface F B) :
    S.IsMulticurve J x ↔ S'.IsMulticurve J x :=
  Iff.rfl

end Properties

section Single

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {C : Type*} [TopologicalSpace C] [T2Space C] [CompactSpace C]
  [ConnectedSpace C] [ChartedSpace H C] [IsManifold J ∞ C]

/-- **A single curve.** The family with one member `x` is a multicurve exactly when `x` is a
curve. -/
theorem isMulticurve_unit_iff (S : MarkedSurface F B) (x : C → F) :
    S.IsMulticurve (fun _ : Unit => J) (fun _ => x) ↔ S.IsCurve J x :=
  ⟨fun h => h (), fun h _ => h⟩

/-- A family of maps of one source is a multicurve exactly when each of them is a curve. -/
theorem isMulticurve_const_iff {ι : Type*} [Finite ι] (S : MarkedSurface F B) (x : ι → C → F) :
    S.IsMulticurve (fun _ => J) x ↔ ∀ i, S.IsCurve J (x i) :=
  Iff.rfl

/-- **Union.** Two families of maps of one source together form a multicurve exactly when both
are multicurves. -/
theorem isMulticurve_sumElim_iff {ι κ : Type*} [Finite ι] [Finite κ] (S : MarkedSurface F B)
    (x : ι → C → F) (y : κ → C → F) :
    S.IsMulticurve (fun _ => J) (Sum.elim x y) ↔
      S.IsMulticurve (fun _ => J) x ∧ S.IsMulticurve (fun _ => J) y :=
  ⟨fun h => ⟨fun i => h (Sum.inl i), fun k => h (Sum.inr k)⟩,
    fun h s => Sum.casesOn s (fun i => h.1 i) fun k => h.2 k⟩

/-- **Repetition.** A curve taken `n` times is a multicurve. -/
theorem isMulticurve_replicate (S : MarkedSurface F B) {x : C → F} (h : S.IsCurve J x) (n : ℕ) :
    S.IsMulticurve (fun _ : Fin n => J) (fun _ => x) :=
  fun _ => h

end Single

/-- The sources of a family of arcs and loops: the interval `[0, 1]` at the indices of the first
kind and the circle at the indices of the second kind. -/
def MixedSource (ι κ : Type) : ι ⊕ κ → Type :=
  Sum.elim (fun _ => Icc (0 : ℝ) 1) (fun _ => Circle)

/-- The model vector spaces of a family of arcs and loops: the line at every index. -/
def MixedSpace (ι κ : Type) : ι ⊕ κ → Type :=
  Sum.elim (fun _ => EuclideanSpace ℝ (Fin 1)) (fun _ => EuclideanSpace ℝ (Fin 1))

/-- The model spaces of a family of arcs and loops: the half-line for an arc and the line for a
loop. -/
def MixedModelSpace (ι κ : Type) : ι ⊕ κ → Type :=
  Sum.elim (fun _ => EuclideanHalfSpace 1) (fun _ => EuclideanSpace ℝ (Fin 1))

/-- The model vector spaces of a family of arcs and loops are normed groups. -/
@[instance_reducible]
noncomputable def mixedSpaceNormedAddCommGroup {ι κ : Type} (s : ι ⊕ κ) :
    NormedAddCommGroup (MixedSpace ι κ s) :=
  Sum.rec (motive := fun s => NormedAddCommGroup (MixedSpace ι κ s))
    (fun _ => inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin 1))))
    (fun _ => inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin 1)))) s

attribute [local instance] mixedSpaceNormedAddCommGroup

/-- The model vector spaces of a family of arcs and loops are real normed spaces. -/
@[instance_reducible]
noncomputable def mixedSpaceNormedSpace {ι κ : Type} (s : ι ⊕ κ) :
    NormedSpace ℝ (MixedSpace ι κ s) :=
  Sum.rec (motive := fun s => NormedSpace ℝ (MixedSpace ι κ s))
    (fun _ => inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin 1))))
    (fun _ => inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin 1)))) s

attribute [local instance] mixedSpaceNormedSpace

/-- The topology of the model spaces of a family of arcs and loops. -/
@[instance_reducible]
def mixedModelSpaceTopologicalSpace {ι κ : Type} (s : ι ⊕ κ) :
    TopologicalSpace (MixedModelSpace ι κ s) :=
  Sum.rec (motive := fun s => TopologicalSpace (MixedModelSpace ι κ s))
    (fun _ => inferInstanceAs (TopologicalSpace (EuclideanHalfSpace 1)))
    (fun _ => inferInstanceAs (TopologicalSpace (EuclideanSpace ℝ (Fin 1)))) s

attribute [local instance] mixedModelSpaceTopologicalSpace

/-- The models of a family of arcs and loops: the half-line model for an arc and the line model
for a loop. -/
noncomputable def mixedModel (ι κ : Type) (s : ι ⊕ κ) :
    ModelWithCorners ℝ (MixedSpace ι κ s) (MixedModelSpace ι κ s) :=
  Sum.rec (motive := fun s => ModelWithCorners ℝ (MixedSpace ι κ s) (MixedModelSpace ι κ s))
    (fun _ => 𝓡∂ 1) (fun _ => 𝓡 1) s

/-- The topology of the sources of a family of arcs and loops. -/
@[instance_reducible]
def mixedSourceTopologicalSpace {ι κ : Type} (s : ι ⊕ κ) :
    TopologicalSpace (MixedSource ι κ s) :=
  Sum.rec (motive := fun s => TopologicalSpace (MixedSource ι κ s))
    (fun _ => inferInstanceAs (TopologicalSpace (Icc (0 : ℝ) 1)))
    (fun _ => inferInstanceAs (TopologicalSpace Circle)) s

attribute [local instance] mixedSourceTopologicalSpace

/-- The sources of a family of arcs and loops are Hausdorff. -/
theorem mixedSource_t2Space {ι κ : Type} (s : ι ⊕ κ) : T2Space (MixedSource ι κ s) :=
  Sum.rec (motive := fun s => T2Space (MixedSource ι κ s))
    (fun _ => inferInstanceAs (T2Space (Icc (0 : ℝ) 1)))
    (fun _ => inferInstanceAs (T2Space Circle)) s

/-- The sources of a family of arcs and loops are compact. -/
theorem mixedSource_compactSpace {ι κ : Type} (s : ι ⊕ κ) : CompactSpace (MixedSource ι κ s) :=
  Sum.rec (motive := fun s => CompactSpace (MixedSource ι κ s))
    (fun _ => inferInstanceAs (CompactSpace (Icc (0 : ℝ) 1)))
    (fun _ => inferInstanceAs (CompactSpace Circle)) s

/-- The sources of a family of arcs and loops are connected. -/
theorem mixedSource_connectedSpace {ι κ : Type} (s : ι ⊕ κ) :
    ConnectedSpace (MixedSource ι κ s) :=
  Sum.rec (motive := fun s => ConnectedSpace (MixedSource ι κ s))
    (fun _ => inferInstanceAs (ConnectedSpace (Icc (0 : ℝ) 1)))
    (fun _ => inferInstanceAs (ConnectedSpace Circle)) s

attribute [local instance] mixedSource_t2Space mixedSource_compactSpace mixedSource_connectedSpace

/-- The charts of the sources of a family of arcs and loops. -/
@[instance_reducible]
noncomputable def mixedSourceChartedSpace {ι κ : Type} (s : ι ⊕ κ) :
    ChartedSpace (MixedModelSpace ι κ s) (MixedSource ι κ s) :=
  Sum.rec (motive := fun s => ChartedSpace (MixedModelSpace ι κ s) (MixedSource ι κ s))
    (fun _ => inferInstanceAs (ChartedSpace (EuclideanHalfSpace 1) (Icc (0 : ℝ) 1)))
    (fun _ => inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle)) s

attribute [local instance] mixedSourceChartedSpace

/-- The sources of a family of arcs and loops are smooth manifolds. -/
theorem mixedSource_isManifold {ι κ : Type} (s : ι ⊕ κ) :
    IsManifold (mixedModel ι κ s) ∞ (MixedSource ι κ s) :=
  Sum.rec (motive := fun s => IsManifold (mixedModel ι κ s) ∞ (MixedSource ι κ s))
    (fun _ => inferInstanceAs (IsManifold (𝓡∂ 1) ∞ (Icc (0 : ℝ) 1)))
    (fun _ => inferInstanceAs (IsManifold (𝓡 1) ∞ Circle)) s

attribute [local instance] mixedSource_isManifold

/-- A family of maps of the interval and a family of maps of the circle, as one family. -/
def mixedFamily {ι κ : Type} {F : Type*} (x : ι → Icc (0 : ℝ) 1 → F) (y : κ → Circle → F)
    (s : ι ⊕ κ) : MixedSource ι κ s → F :=
  Sum.rec (motive := fun s => MixedSource ι κ s → F) x y s

/-- **Arcs and loops together.** A finite family of maps of the interval and a finite family of
maps of the circle together form a multicurve exactly when all of them are curves. -/
theorem isMulticurve_mixedFamily_iff {ι κ : Type} [Finite ι] [Finite κ] {F : Type*}
    [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}
    (S : MarkedSurface F B) (x : ι → Icc (0 : ℝ) 1 → F) (y : κ → Circle → F) :
    S.IsMulticurve (mixedModel ι κ) (mixedFamily x y) ↔
      (∀ i, S.IsCurve (𝓡∂ 1) (x i)) ∧ ∀ k, S.IsCurve (𝓡 1) (y k) :=
  ⟨fun h => ⟨fun i => h (Sum.inl i), fun k => h (Sum.inr k)⟩,
    fun h s => Sum.casesOn s (fun i => h.1 i) fun k => h.2 k⟩

section HalfPlane

open Manifold.HalfPlane

attribute [local instance] HalfPlane.t2Space HalfPlane.secondCountableTopology

/-- **Example.** In the closed half-plane with the marked points `south` and `north`, the half
circle and the boundary segment from `south` to `north` together form a multicurve: two arcs
which share their two ends. -/
theorem isMulticurve_semicircle_boundarySegment
    (S : MarkedSurface (EuclideanHalfSpace 2) {south, north}) :
    S.IsMulticurve (fun _ : Fin 2 => 𝓡∂ 1) ![semicircle, boundarySegment] := by
  intro i
  fin_cases i
  · exact CurveSanity.isCurve_semicircle S
  · exact CurveSanity.isCurve_boundarySegment S

/-- **Example.** The half circle taken twice is a multicurve: the same curve may occur more than
once. -/
theorem isMulticurve_semicircle_twice (S : MarkedSurface (EuclideanHalfSpace 2) {south, north}) :
    S.IsMulticurve (fun _ : Fin 2 => 𝓡∂ 1) ![semicircle, semicircle] := by
  intro i
  fin_cases i
  · exact CurveSanity.isCurve_semicircle S
  · exact CurveSanity.isCurve_semicircle S

/-- **Example.** The round circle about `(2, 0)` run twice is, alone, a multicurve although it
is not injective: the members of a multicurve may cross themselves. -/
theorem isMulticurve_doubleCircle (S : MarkedSurface (EuclideanHalfSpace 2) {south, north}) :
    S.IsMulticurve (fun _ : Unit => 𝓡 1) (fun _ => doubleCircle 2 one_le_two) :=
  fun _ => CurveSanity.isCurve_halfPlane_doubleCircle S one_lt_two

/-- A round circle of radius one about `(a, 0)`, `1 < a`, is a curve, a loop, whatever the
marked points are. -/
theorem isCurve_roundCircle {B : Set (EuclideanHalfSpace 2)}
    (S : MarkedSurface (EuclideanHalfSpace 2) B) {a : ℝ} (ha : 1 < a) :
    S.IsCurve (𝓡 1) (roundCircle a ha.le) := by
  refine ⟨by simp, contMDiff_roundCircle a ha.le, injective_mfderiv_roundCircle a ha.le,
    fun z hz => ?_, fun z _ hz => roundCircle_notMem_boundary ha z (S.subset_boundary hz)⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hz
  exact hz.elim

/-- **Example.** The round circles about `(2, 0)` and `(3, 0)` together form a multicurve: two
loops. -/
theorem isMulticurve_roundCircles {B : Set (EuclideanHalfSpace 2)}
    (S : MarkedSurface (EuclideanHalfSpace 2) B) :
    S.IsMulticurve (fun _ : Fin 2 => 𝓡 1)
      ![roundCircle 2 one_le_two, roundCircle 3 (by norm_num)] := by
  intro i
  fin_cases i
  · exact isCurve_roundCircle S one_lt_two
  · exact isCurve_roundCircle S (by norm_num)

/-- **Non-example.** When the origin, a point in the middle of the boundary segment, is marked
as well, the half circle and the boundary segment together do not form a multicurve, although
the half circle is a curve: every member has to be a curve. -/
theorem not_isMulticurve_semicircle_boundarySegment
    (S : MarkedSurface (EuclideanHalfSpace 2) {south, origin, north}) :
    ¬ S.IsMulticurve (fun _ : Fin 2 => 𝓡∂ 1) ![semicircle, boundarySegment] := fun h =>
  CurveSanity.not_isCurve_boundarySegment_of_origin_mem S (mem_insert_of_mem _ (mem_insert _ _))
    (h 1)

/-- **Non-example.** In the half-plane without marked points the half circle alone is not a
multicurve: its ends are not marked. -/
theorem not_isMulticurve_semicircle_empty (S : MarkedSurface (EuclideanHalfSpace 2) ∅) :
    ¬ S.IsMulticurve (fun _ : Unit => 𝓡∂ 1) (fun _ => semicircle) := fun h =>
  CurveSanity.not_isCurve_semicircle_empty S (h ())

/-- **Example.** In the closed half-plane with the marked points `south` and `north`, the half
circle from `south` to `north`, the round circle about `(2, 0)` and the round circle about
`(3, 0)` run twice together form a multicurve: an arc and two loops. -/
theorem isMulticurve_semicircle_circles (S : MarkedSurface (EuclideanHalfSpace 2) {south, north}) :
    S.IsMulticurve (mixedModel (Fin 1) (Fin 2))
      (mixedFamily ![semicircle] ![roundCircle 2 one_le_two, doubleCircle 3 (by norm_num)]) := by
  rw [isMulticurve_mixedFamily_iff]
  refine ⟨fun i => ?_, fun k => ?_⟩
  · fin_cases i
    exact CurveSanity.isCurve_semicircle S
  · fin_cases k
    · exact isCurve_roundCircle S one_lt_two
    · exact CurveSanity.isCurve_halfPlane_doubleCircle S (by norm_num)

/-- **Example.** The family without members is a multicurve of the half-plane without marked
points: the empty multicurve. -/
theorem isMulticurve_fin_zero (S : MarkedSurface (EuclideanHalfSpace 2) ∅) :
    S.IsMulticurve (fun _ : Fin 0 => 𝓡∂ 1) (fun _ => semicircle) :=
  isMulticurve_of_isEmpty S

end HalfPlane

end Skein.MarkedSurface.MulticurveSanity
